#!/usr/bin/env python3
"""verify_frontier_code.py -- frozen exact-arithmetic certifier for CSS frontier witnesses.

Pure Python integers (bitsets over F2) and integer arithmetic mod 8.  No floating
point, no sampling, no external solvers.  Every check below is exhaustive or an
exact algebraic identity (documented inline).

Input JSON (supports are lists of qubit indices):

  single-block phase gate
    {"kind": "phase", "n": n, "HX": [[...],...], "HZ": [[...],...],
     "exponents": [e_0..e_{n-1}]   (integers mod 8: physical T^{e_j}),
     "cz": [[i,j],...]             (optional physical CZ pairs, phase 4 x_i x_j),
     "claim": {"w_X": .., "d_X_min": 4, "d_Z_min": 4, "non_clifford": true}}

  three-block matched CCZ
    {"kind": "ccz", "blocks": [B0,B1,B2] with B = {"n","HX","HZ"},
     "triples": [[a,b,c],...]   (a in block0, b in block1, c in block2; each
                                 coordinate used at most once per block),
     "claim": {...}}

Certified invariants (all must hold for exit status 0):
  (i)   HX HZ^T = 0 (mod 2)
  (ii)  k = n - rank HX - rank HZ >= 1
  (iii) max row weight of HX equals claimed w_X (S := rowspace HX by definition)
  (iv)  d_Z >= claim and d_X >= claim by EXHAUSTIVE search over all vectors of
        weight < claim (meet-in-the-middle over column sums); exact distances are
        additionally reported when the relevant space is small enough to enumerate
  (v)   the pair (S, V) is indecomposable: no coordinate partition splits both
        S and V (matroid-component test on reduced echelon forms)
  (vi)  exact code preservation of the diagonal gate on every coset and a
        logical action that is NOT a diagonal Clifford (exact mod-8 Moebius
        coefficients of the logical phase function).
"""
import itertools
import json
import sys
from math import comb

# ----------------------------------------------------------------- F2 algebra
def vec(support):
    v = 0
    for i in support:
        if (v >> i) & 1:
            raise ValueError("repeated index in support %r" % (support,))
        v |= 1 << i
    return v


def wt(v):
    return bin(v).count("1")


def bit(v, i):
    return (v >> i) & 1


def echelon(rows):
    """Return list of (pivot, row) in reduced echelon form (pivot = lowest set bit)."""
    piv = []
    for r in rows:
        for p, b in piv:
            if (r >> p) & 1:
                r ^= b
        if r:
            p = (r & -r).bit_length() - 1
            piv = [(q, b ^ r) if (b >> p) & 1 else (q, b) for q, b in piv]
            piv.append((p, r))
    return piv


def rank(rows):
    return len(echelon(rows))


def in_span(piv, v):
    for p, b in piv:
        if (v >> p) & 1:
            v ^= b
    return v == 0


def kernel(rows, n):
    """Basis of {x in F2^n : <r,x> = 0 for all r in rows}."""
    piv = echelon(rows)
    pivots = {p: b for p, b in piv}
    basis = []
    for f in range(n):
        if f in pivots:
            continue
        x = 1 << f
        for p, b in piv:
            if (b >> f) & 1:
                x |= 1 << p
        basis.append(x)
    for r in rows:
        for x in basis:
            assert wt(r & x) % 2 == 0
    return basis


def complement_basis(sub_rows, sup_rows):
    """Vectors of sup extending a basis of span(sub) to a basis of span(sup)."""
    piv = echelon(sub_rows)
    out = []
    for v in sup_rows:
        if not in_span(piv, v):
            out.append(v)
            piv = echelon([b for _, b in piv] + [v])
    return out


def bits_of(v, n):
    return [i for i in range(n) if (v >> i) & 1]


# ------------------------------------------------------------- distances
def min_logical_weight_upto(n, checks, logicals, wmax):
    """Smallest w <= wmax such that some x of weight w has checks.x = 0 and
    logicals.x != 0; returns None if none exists with weight <= wmax.
    Exhaustive: columns are keyed by their check syndrome; x is a logical iff
    syndrome(x)=0 and logical-syndrome(x) != 0.  Splits x = A + B with
    |A| = ceil(w/2), |B| = floor(w/2) (overlaps only lower the weight, and lower
    weights are tested first, so the first hit is the exact minimum)."""
    col_s = [0] * n
    col_l = [0] * n
    for a, r in enumerate(checks):
        for i in bits_of(r, n):
            col_s[i] |= 1 << a
    for a, r in enumerate(logicals):
        for i in bits_of(r, n):
            col_l[i] |= 1 << a
    tables = {}

    def table(h):
        if h not in tables:
            t = {}
            for sub in itertools.combinations(range(n), h):
                s = l = 0
                for i in sub:
                    s ^= col_s[i]
                    l ^= col_l[i]
                t.setdefault(s, set()).add(l)
            tables[h] = t
        return tables[h]

    for w in range(1, wmax + 1):
        a = (w + 1) // 2
        b = w // 2
        ta = table(a)
        tb = table(b) if b > 0 else {0: {0}}
        for s, ls in ta.items():
            other = tb.get(s)
            if other is None:
                continue
            if len(ls) > 1 or len(other) > 1 or ls != other:
                return w
    return None


def exact_min_weight(space_basis_lo, space_basis_hi_extra, limit_dim=20):
    """Exact min weight of span(lo + extra) minus span(lo), by enumeration, if
    the total dimension is <= limit_dim; else None."""
    lo = space_basis_lo
    ex = space_basis_hi_extra
    d = len(lo) + len(ex)
    if d > limit_dim or not ex:
        return None
    # enumerate span(lo) once
    span_lo = [0]
    for b in lo:
        span_lo += [x ^ b for x in span_lo]
    best = None
    span_ex = [0]
    for b in ex:
        span_ex += [x ^ b for x in span_ex]
    for c in span_ex[1:]:
        m = min(wt(c ^ s) for s in span_lo)
        if best is None or m < best:
            best = m
    return best


# ------------------------------------------------------------- structure
def components(n, gen_rows):
    """Matroid connected components of the binary code spanned by gen_rows:
    union pivot columns with the non-pivot columns of their reduced row."""
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb

    for p, r in echelon(gen_rows):
        for j in bits_of(r, n):
            union(p, j)
    return parent, find, union


def indecomposable(n, S_rows, V_rows):
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for rows in (S_rows, V_rows):
        for p, r in echelon(rows):
            for j in bits_of(r, n):
                ra, rb = find(p), find(j)
                if ra != rb:
                    parent[ra] = rb
    return len({find(i) for i in range(n)}) == 1


# ------------------------------------------------------------- block checks
class Block:
    def __init__(self, n, HX, HZ, label):
        self.n = n
        self.label = label
        self.HX = [vec(r) for r in HX]
        self.HZ = [vec(r) for r in HZ]
        for r in HX + HZ:
            for i in r:
                if not (0 <= i < n):
                    raise ValueError("index out of range")
        self.S = [b for _, b in echelon(self.HX)]          # basis of S
        self.V = kernel(self.HZ, n)                         # basis of V = HZ-perp
        self.L = complement_basis(self.S, self.V)           # logical X reps
        self.Sperp = kernel(self.HX, n)
        self.M = complement_basis([b for _, b in echelon(self.HZ)], self.Sperp)  # logical Z reps


def check_block(B, dmin, wclaim, report):
    ok = True
    n = B.n
    # (i)
    comm = all(wt(x & z) % 2 == 0 for x in B.HX for z in B.HZ)
    report.append("[%s] (i) HX.HZ^T = 0 : %s" % (B.label, comm))
    ok &= comm
    # (ii)
    rx, rz = rank(B.HX), rank(B.HZ)
    k = n - rx - rz
    assert k == len(B.L) == len(B.M)
    report.append("[%s] (ii) n=%d rank HX=%d rank HZ=%d k=%d" % (B.label, n, rx, rz, k))
    ok &= k >= 1
    # (iii)
    wX = max(wt(r) for r in B.HX) if B.HX else 0
    wZ = max(wt(r) for r in B.HZ) if B.HZ else 0
    report.append("[%s] (iii) w_X=%d (claimed %s), w_Z=%d, #X rows=%d" % (B.label, wX, wclaim, wZ, len(B.HX)))
    if wclaim is not None:
        ok &= (wX == wclaim)
    # (iv) Z-logicals: in S-perp (HX.z = 0) and not in V-perp (L.z != 0)
    #      X-logicals: in V (HZ.x = 0) and not in S (M.x != 0)
    dz_hit = min_logical_weight_upto(n, B.HX, B.L, dmin - 1) if k else None
    dx_hit = min_logical_weight_upto(n, B.HZ, B.M, dmin - 1) if k else None
    report.append("[%s] (iv) exhaustive: Z-logical of weight < %d: %s ; X-logical of weight < %d: %s"
                  % (B.label, dmin, "NONE" if dz_hit is None else "weight %d" % dz_hit,
                     dmin, "NONE" if dx_hit is None else "weight %d" % dx_hit))
    ok &= dz_hit is None and dx_hit is None
    # exact distances where cheap: try lower-bound pushes up to weight 6
    for name, ch, lg in (("d_Z", B.HX, B.L), ("d_X", B.HZ, B.M)):
        cap = dmin - 1
        w = 2 * 3
        while w > cap and comb(n, (w + 1) // 2) > 3_000_000:
            w -= 1
        hit = min_logical_weight_upto(n, ch, lg, w) if k else None
        if hit is not None:
            report.append("[%s]      exact %s = %d" % (B.label, name, hit))
        else:
            ex = None
            if name == "d_X":
                ex = exact_min_weight(B.S, B.L)
            else:
                ex = exact_min_weight([b for _, b in echelon(B.HZ)], B.M)
            if ex is not None:
                report.append("[%s]      exact %s = %d (enumeration)" % (B.label, name, ex))
            else:
                report.append("[%s]      %s >= %d (exhaustive)" % (B.label, name, w + 1))
    # (v)
    ind = indecomposable(n, B.S, B.V)
    report.append("[%s] (v) (S,V) indecomposable (not a direct sum): %s" % (B.label, ind))
    ok &= ind
    return ok, k


# ------------------------------------------------------------- phase gate
def moebius_small(func, gens, order, modulus):
    """Return list of (subset, coefficient) with nonzero Moebius coefficient of
    U -> func(sum_{i in U} gens[i]) mod modulus, over all subsets of size 1..order."""
    bad = []
    m = len(gens)
    for t in range(1, order + 1):
        for T in itertools.combinations(range(m), t):
            c = 0
            for u in range(t + 1):
                for U in itertools.combinations(T, u):
                    x = 0
                    for i in U:
                        x ^= gens[i]
                    c += (-1) ** (t - u) * func(x)
            if c % modulus:
                bad.append((T, c % modulus))
    return bad


def check_phase(spec, report):
    n = spec["n"]
    B = Block(n, spec["HX"], spec["HZ"], "block")
    claim = spec.get("claim", {})
    dmin = claim.get("d_min", 4)
    ok, k = check_block(B, dmin, claim.get("w_X"), report)
    e = [int(x) % 8 for x in spec["exponents"]]
    assert len(e) == n
    cz = [tuple(p) for p in spec.get("cz", [])]
    for (i, j) in cz:
        assert 0 <= i < n and 0 <= j < n and i != j

    def phi(x):
        v = 0
        for j in range(n):
            if (x >> j) & 1:
                v += e[j]
        for (i, j) in cz:
            if (x >> i) & 1 and (x >> j) & 1:
                v += 4
        return v % 8

    # Exact preservation.  phi(x) = sum_j e_j [x_j] + 4 sum_cz x_i x_j  (mod 8).
    # phi(x+s) - phi(x) = G(s) + H(x,s), G(s)=phi(s)-phi(0), H = phi(x+s)-phi(x)-phi(s)+phi(0).
    # Over generator subsets the Moebius coefficients of G vanish mod 8 above order 3
    # ([sum]_j has coefficients (-2)^{|T|-1}); those of H vanish mod 8 for |A|+|C| >= 4.
    # Hence: phi constant on all cosets  <=>  all low-order coefficients vanish mod 8.
    Sg = B.S
    Vg = B.V
    badG = moebius_small(lambda s: (phi(s) - phi(0)) % 8, Sg, 3, 8)
    badH = []
    for a_sz, c_sz in ((1, 1), (1, 2), (2, 1)):
        for A in itertools.combinations(range(len(Vg)), a_sz):
            for C in itertools.combinations(range(len(Sg)), c_sz):
                c = 0
                for u in range(a_sz + 1):
                    for U in itertools.combinations(A, u):
                        x = 0
                        for i in U:
                            x ^= Vg[i]
                        for w_ in range(c_sz + 1):
                            for W in itertools.combinations(C, w_):
                                s = 0
                                for i in W:
                                    s ^= Sg[i]
                                h = phi(x ^ s) - phi(x) - phi(s) + phi(0)
                                c += (-1) ** (a_sz - u + c_sz - w_) * h
                if c % 8:
                    badH.append((A, C))
                    break
            if badH:
                break
        if badH:
            break
    pres = not badG and not badH
    # independent brute-force cross-check when V is small: phi(x+g) = phi(x) for all x in V, g gens
    brute = None
    if len(Vg) <= 20:
        brute = True
        span = [0]
        for b in Vg:
            span += [x ^ b for x in span]
        for x in span:
            px = phi(x)
            for g in Sg:
                if phi(x ^ g) != px:
                    brute = False
                    break
            if not brute:
                break
        pres = pres and brute
    report.append("[gate] (vi-a) exact coset-constancy of phase (algebraic): %s ; brute force: %s"
                  % (not badG and not badH, "skipped (dim V > 20)" if brute is None else brute))
    ok &= pres
    # logical phase function f(u) = phi(sum u_i L_i); Moebius degree <= 3 mod 8.
    L = B.L
    coeffs = {}
    nonclif = []
    for t in range(1, min(3, k) + 1):
        for T in itertools.combinations(range(k), t):
            c = 0
            for u in range(t + 1):
                for U in itertools.combinations(T, u):
                    x = 0
                    for i in U:
                        x ^= L[i]
                    c += (-1) ** (t - u) * phi(x)
            c %= 8
            if c:
                coeffs[T] = c
            if (t == 1 and c % 2) or (t == 2 and c % 4) or (t == 3 and c):
                nonclif.append((T, c))
    report.append("[gate] (vi-b) logical phase polynomial (nonzero Moebius coeffs mod 8, first 12): %s"
                  % (sorted(coeffs.items())[:12],))
    report.append("[gate] (vi-b) non-Clifford witnesses (order-1 odd / order-2 not 0 mod 4 / order-3 nonzero): %s"
                  % (nonclif[:6],))
    nonpauli = [(T, c) for T, c in coeffs.items()
                if (len(T) == 1 and c % 4) or (len(T) == 2 and c % 8) or len(T) == 3]
    report.append("[gate] (vi-b) non-Pauli witnesses (order-1 not 0 mod 4 / order-2 or 3 nonzero): %s"
                  % (nonpauli[:6],))
    if claim.get("non_clifford", True):
        ok &= bool(nonclif)
    if claim.get("non_pauli", False):
        ok &= bool(nonpauli)
    return ok


# ------------------------------------------------------------- matched CCZ
def check_ccz(spec, report):
    claim = spec.get("claim", {})
    dmin = claim.get("d_min", 4)
    blocks = [Block(b["n"], b["HX"], b["HZ"], "block%d" % i) for i, b in enumerate(spec["blocks"])]
    ok = True
    ks = []
    for B in blocks:
        okb, k = check_block(B, dmin, None, report)
        ok &= okb
        ks.append(k)
    wX = max(max(wt(r) for r in B.HX) for B in blocks)
    report.append("[ccz] (iii) max w_X over blocks = %d (claimed %s)" % (wX, claim.get("w_X")))
    if claim.get("w_X") is not None:
        ok &= wX == claim["w_X"]
    tr = [tuple(t) for t in spec["triples"]]
    for c in range(3):
        used = [t[c] for t in tr]
        inj = len(set(used)) == len(used) and all(0 <= u < blocks[c].n for u in used)
        ok &= inj
        if not inj:
            report.append("[ccz] matching not injective in block %d" % c)

    def tau(x, y, z):
        return sum(bit(x, a) & bit(y, b) & bit(z, c) for a, b, c in tr) % 2

    # phase 4*tau mod 8; tau is trilinear mod 2, so preservation <=> tau vanishes
    # whenever one argument is a stabilizer generator and the others are V-basis vectors.
    pres = True
    for pos in range(3):
        others = [q for q in range(3) if q != pos]
        for s in blocks[pos].S:
            for y in blocks[others[0]].V:
                for z in blocks[others[1]].V:
                    args = [None] * 3
                    args[pos], args[others[0]], args[others[1]] = s, y, z
                    if tau(*args):
                        pres = False
                        break
                if not pres:
                    break
            if not pres:
                break
    report.append("[ccz] (vi-a) exact preservation (trilinear form vanishes on S x V x V and cyclic): %s" % pres)
    ok &= pres
    Ls = [B.L for B in blocks]
    terms = []
    for i, x in enumerate(Ls[0]):
        for j, y in enumerate(Ls[1]):
            for l, z in enumerate(Ls[2]):
                if tau(x, y, z):
                    terms.append((i, j, l))
    report.append("[ccz] (vi-b) logical CCZ terms (i,j,l) with tau(L0_i,L1_j,L2_l)=1: %d, first %s"
                  % (len(terms), terms[:8]))
    if claim.get("non_clifford", True):
        ok &= bool(terms)
    return ok


def verify(spec):
    report = []
    if spec["kind"] == "phase":
        ok = check_phase(spec, report)
    elif spec["kind"] == "ccz":
        ok = check_ccz(spec, report)
    else:
        raise ValueError("unknown kind")
    return ok, report


def main(argv):
    status = 0
    for path in argv[1:]:
        spec = json.load(open(path))
        ok, rep = verify(spec)
        print("=" * 70)
        print(path, ":", spec.get("name", ""))
        for line in rep:
            print("  " + line)
        print("  VERDICT:", "CERTIFIED" if ok else "REJECTED")
        if not ok:
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv))
