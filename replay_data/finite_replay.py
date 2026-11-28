"""Replay the finite integer checks from the original manuscript.

Run this file with Python 3 and NumPy. Code distances below use exhaustive
enumeration of small linear spaces. Gate phases use exact phase-polynomial
expansions modulo 2^m. The K3 enumeration uses NumPy integer arrays.

The replay checks the frozen verifier's SHA-256 before importing its gate routine.
"""
import hashlib
import importlib.util
import itertools
import json
import random
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE
FAILED = []
T0 = time.time()


def check(name, cond, detail=""):
    tag = "PASS" if cond else "FAIL"
    print(f"[{tag}] {name}" + (f" -- {detail}" if detail else ""))
    if not cond:
        FAILED.append(name)


# ----------------------------------------------------------------- bit algebra
def popcount(x):
    return bin(x).count("1")


def par(x):
    return popcount(x) & 1


def echelon(rows):
    piv = {}
    for r in rows:
        for p in sorted(piv, reverse=True):
            if (r >> p) & 1:
                r ^= piv[p]
        if r:
            piv[r.bit_length() - 1] = r
    return piv


def reduce(x, piv):
    for p in sorted(piv, reverse=True):
        if (x >> p) & 1:
            x ^= piv[p]
    return x


def rank(rows):
    return len(echelon(rows))


def in_span(x, piv):
    return reduce(x, piv) == 0


def kernel_basis(rows, n):
    """Basis of {v in F2^n : <v,r> = 0 for all r in rows}."""
    mat = sorted(echelon(rows).values(), reverse=True)   # independent rows
    pivcols = []
    rowi = 0
    m = len(mat)
    for col in range(n - 1, -1, -1):
        sel = None
        for i in range(rowi, m):
            if (mat[i] >> col) & 1:
                sel = i
                break
        if sel is None:
            continue
        mat[rowi], mat[sel] = mat[sel], mat[rowi]
        for i in range(m):
            if i != rowi and (mat[i] >> col) & 1:
                mat[i] ^= mat[rowi]
        pivcols.append(col)
        rowi += 1
        if rowi == m:
            break
    free = [c for c in range(n) if c not in pivcols]
    basis = []
    for f in free:
        v = 1 << f
        for i, pc in enumerate(pivcols):
            if (mat[i] >> f) & 1:
                v |= 1 << pc
        basis.append(v)
    for v in basis:
        assert all(par(v & r) == 0 for r in rows)
    return basis


def span_words(basis):
    words = [0]
    for b in basis:
        words += [w ^ b for w in words]
    return words


def min_logical_weight(commute_rows, stab_rows, n):
    """Exact min weight of v with <v,commute_rows>=0 and v not in span(stab_rows)."""
    kb = kernel_basis(commute_rows, n)
    piv = echelon(stab_rows)
    best = None
    for w in span_words(kb):
        if w and not in_span(w, piv):
            c = popcount(w)
            if best is None or c < best:
                best = c
    return best, len(kb)


def rows_of(supports):
    out = []
    for s in supports:
        v = 0
        for i in s:
            v |= 1 << i
        out.append(v)
    return out


# ------------------------------------------------- exact diagonal phase gates
def phase_polynomial(basis, exps, mod_exp):
    """Coefficients of f(c) = sum_j e_j * (sum_a c_a b_a)_j  mod 2^mod_exp,
    as a polynomial in the binary coefficient variables c_a.
    Coefficient of prod_{a in T} c_a is (-2)^{|T|-1} sum_j e_j prod_{a in T} b_aj."""
    M = 1 << mod_exp
    terms = {}
    for size in range(1, mod_exp + 1):
        f = (-2) ** (size - 1)
        for T in itertools.combinations(range(len(basis)), size):
            ov = -1
            for a in T:
                ov &= basis[a]
            if ov == 0:
                continue
            s = sum(exps[j] for j in range(len(exps)) if (ov >> j) & 1)
            c = (f * s) % M
            if c:
                terms[T] = c
    return terms


def multi_block_phase(blocks, triples, mod_exp):
    """C^{m-1}Z on matched m-tuples across m blocks: coefficient tensor of
    2^{m-1} * sum_i prod_k y^{(k)}_{t_i[k]} on the product of the given bases.
    Returns dict (a_1..a_m) -> 1 for odd triple products."""
    proj = []
    for k, basis in enumerate(blocks):
        proj.append([sum(((v >> t[k]) & 1) << i for i, t in enumerate(triples)) for v in basis])
    out = {}
    for idx in itertools.product(*[range(len(p)) for p in proj]):
        ov = -1
        for k, a in enumerate(idx):
            ov &= proj[k][a]
        if par(ov):
            out[idx] = 1
    return out


# ====================================================================== start
print("Exact finite calculations accompanying the manuscript")
print("python", sys.version.split()[0])

# ---------------------------------------------------------------- F: frozen
vpath = OUT / "verify_qldpc_ccz.py"
recorded = (OUT / "verify_qldpc_ccz.sha256").read_text(encoding="utf-8").split()[0]
actual = hashlib.sha256(vpath.read_bytes()).hexdigest()
check("F1 frozen verifier SHA-256 unchanged", actual == recorded, actual[:16])
spec = importlib.util.spec_from_file_location("frozen_verifier", vpath)
FV = importlib.util.module_from_spec(spec)
spec.loader.exec_module(FV)

# ---------------------------------------------------------- W: 90-qubit code
data = json.loads((OUT / "gate_frontier" / "S3_code.json").read_text(encoding="utf-8"))
n = data["n"]
HX = rows_of(data["HX"])
HZ = rows_of(data["HZ"])
check("W1 CSS commutation", all(par(x & z) == 0 for x in HX for z in HZ))
rx, rz = rank(HX), rank(HZ)
k = n - rx - rz
check("W2 parameters n=90, k=3", (n, k) == (90, 3), f"rank HX={rx}, rank HZ={rz}")
check("W3 max X-check weight 8", max(popcount(v) for v in HX) == 8)
# Tanner-graph components from the matrices themselves
parent = list(range(n))


def find(a):
    while parent[a] != a:
        parent[a] = parent[parent[a]]
        a = parent[a]
    return a


for r in HX + HZ:
    s = [i for i in range(n) if (r >> i) & 1]
    for i in s[1:]:
        parent[find(i)] = find(s[0])
comps = {}
for i in range(n):
    comps.setdefault(find(i), []).append(i)
comps = sorted(comps.values())
check("W4 Tanner graph splits into three 30-qubit components",
      sorted(len(c) for c in comps) == [30, 30, 30])
dX_list, dZ_list = [], []
for c in comps:
    mask = sum(1 << i for i in c)
    hx = [r for r in HX if r & mask]
    hz = [r for r in HZ if r & mask]
    assert all((r & ~mask) == 0 for r in hx + hz)
    outside = [1 << i for i in range(n) if not (mask >> i) & 1]   # restrict to the component
    dx, dimV = min_logical_weight(hz + outside, hx, n)
    assert dimV == 9
    dX_list.append(dx)
check("W5 exact d_X per component by enumeration of ker HZ (dim 9 each)",
      dX_list == [14, 14, 14], str(dX_list))
# d_Z: exhaustive over weight <= 2, witness of weight 3
pivZ = echelon(HZ)


def is_Zlogical(z):
    return all(par(z & x) == 0 for x in HX) and not in_span(z, pivZ)


low = [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i, j in itertools.combinations(range(n), 2)]
check("W6 no Z logical of weight <= 2 (exhaustive, 4095 vectors)", not any(is_Zlogical(z) for z in low))
check("W7 weight-3 Z logical witness", is_Zlogical(rows_of(data["ZL"])[0]))
xs = FV.quotient(HZ, HX, n, data.get("XL"))
g = FV.certify_gate(data["gate"], n, FV.independent(HX), HZ, xs)
check("W8 frozen exact gate routine: three independent logical CCZ",
      g["action"] == "CCZ" and sorted(g["trilinear_tensor_ones"]) == [[0, 0, 0], [1, 1, 1], [2, 2, 2]])
print("     note: d_X=14 and d_Z=3; the d_Z value equals that of [[15,1,3]] and the code is a direct sum")

# ------------------------------------------------------------ B: baselines
rm = json.loads((OUT / "baselines" / "rm15.json").read_text(encoding="utf-8"))
hx, hz = rows_of(rm["HX"]), rows_of(rm["HZ"])
dx, _ = min_logical_weight(hz, hx, 15)
dz, _ = min_logical_weight(hx, hz, 15)
gx = FV.certify_gate(rm["gate"], 15, FV.independent(hx), hz, FV.quotient(hz, hx, 15, rm.get("XL")))
check("B1 [[15,1,3]] baseline: d_X=7, d_Z=3, max X weight 8, logical T (exact)",
      (dx, dz, max(map(popcount, hx)), gx["action"]) == (7, 3, 8, "T"))
print("     This baseline has Z distance three.")

# ----------------------------------------------- L: finite geometry lemmas
# Points of AG(r,2) are integers 0..2^r-1; affine functions are c + <a,x>.
def affine_tables(r):
    N = 1 << r
    tabs = []
    for a in range(N):
        for c in (0, 1):
            tabs.append(sum(((par(a & x) ^ c) << x) for x in range(N)))
    return tabs


def is_flat(F, r):
    """F (bitmask over AG(r,2)) is an affine subspace."""
    pts = [x for x in range(1 << r) if (F >> x) & 1]
    if not pts:
        return False
    s = set(pts)
    p0 = pts[0]
    return all((p0 ^ p ^ q) in s for p in pts for q in pts)


def affine_dim(pts):
    p0 = pts[0]
    return rank([p ^ p0 for p in pts])


# L1: level m=3 local lemma in AG(4,2): 1_F orthogonal to all products of two
# affine functions  <=>  F in RM(1,4).  Sizes and flatness, all 65536 subsets.
r = 4
N = 1 << r
tabs = affine_tables(r)
quad = set()
for a, b in itertools.combinations_with_replacement(tabs, 2):
    quad.add(a & b)
quad = list(quad)
quad_piv = echelon(quad)
qbasis = list(quad_piv.values())
check("L0 products of two affine functions on AG(4,2) span RM(2,4) (dim 11)", len(qbasis) == 11)
sizes = {}
nonflat_small = 0
for F in range(1 << N):
    if all(par(F & q) == 0 for q in qbasis):
        t = popcount(F)
        sizes[t] = sizes.get(t, 0) + 1
        if 0 < t < 16 and not is_flat(F, r):
            nonflat_small += 1
check("L1 self-orthogonal point sets of AG(4,2): sizes exactly {0:1, 8:30, 16:1}, all 8-sets are 3-flats",
      sizes == {0: 1, 8: 30, 16: 1} and nonflat_small == 0, str(dict(sorted(sizes.items()))))
print("     with 2(r+1) <= t this covers every t <= 11 (r <= 4): reduced X rows of weight <= 11 are 3-flats")

# L1b: the first non-flat configuration, t = 12 in AG(5,2)
r5 = 5
F12 = sum(1 << x for x in range(32) if ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)))
pts12 = [x for x in range(32) if (F12 >> x) & 1]
t5 = affine_tables(r5)
ok12 = all(par(F12 & a & b) == 0 for a in t5 for b in t5)
check("L1b t=12 non-flat configuration in AG(5,2): supp(x1x2+x3x4), affine dim 5, self-orthogonal",
      popcount(F12) == 12 and affine_dim(pts12) == 5 and ok12 and not is_flat(F12, r5))

# L2: level m=2: 1_F orthogonal to all affine functions, t < 6  ->  2-flats only
sizes2, nonflat2 = {}, 0
for F in range(1 << N):
    t = popcount(F)
    if t >= 6:
        continue
    if all(par(F & a) == 0 for a in tabs):
        sizes2[t] = sizes2.get(t, 0) + 1
        if t and not is_flat(F, r):
            nonflat2 += 1
check("L2 level 2: point sets of size < 6 orthogonal to affine functions are 2-flats",
      set(sizes2) == {0, 4} and nonflat2 == 0, str(dict(sorted(sizes2.items()))))
F6 = sum(1 << x for x in range(16) if ((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)))
check("L2b level 2: first non-flat size is 6 (supp(x1x2+x3x4) in AG(4,2))",
      popcount(F6) == 6 and all(par(F6 & a) == 0 for a in tabs) and not is_flat(F6, 4))

# L3: sum-free sets
def sum_free(S):
    s = set(S)
    return 0 not in s and all((p ^ q) not in s for p, q in itertools.combinations(S, 2))


mx = {}
for rr in range(1, 5):
    pts = list(range(1, 1 << rr))
    best = 0
    for size in range(len(pts), 0, -1):
        if any(sum_free(S) for S in itertools.combinations(pts, size)):
            best = size
            break
    mx[rr] = best
check("L3 largest sum-free subset of F2^r \\ 0 has 2^(r-1) points, r=1..4", mx == {1: 1, 2: 2, 3: 4, 4: 8}, str(mx))
eight = [S for S in itertools.combinations(range(1, 16), 8) if sum_free(S)]
hyper = [S for S in eight if is_flat(sum(1 << x for x in S), 4)]
check("L3b the 8-point sum-free sets in F2^4 are the 15 affine hyperplanes avoiding 0",
      len(eight) == 15 and len(hyper) == 15)

# L4: permuted rank count  rank_B + rank_C <= t, rank >= ceil(log2 t)+1
def rmin(t):
    r_ = 1
    while (1 << (r_ - 1)) < t:
        r_ += 1
    return r_


allowed = [t for t in range(1, 13) if 2 * rmin(t) <= t]
check("L4 permuted rank count allows t in {8,10,11,12} only (t<=12)", allowed == [8, 10, 11, 12], str(allowed))
# a [10,5] code with d>=4 and dual distance >=4 (so the count alone does not exclude t=10)
rng = random.Random(20261128)


def min_dist(basis):
    return min(popcount(w) for w in span_words(basis) if w)


found = None
for _ in range(200000):
    A = [rng.getrandbits(5) for _ in range(5)]
    G = [(1 << (5 + i)) | A[i] for i in range(5)]           # [I | A]
    H = [sum(((A[i] >> j) & 1) << (5 + i) for i in range(5)) | (1 << j) for j in range(5)]  # [A^T | I]
    assert all(par(g_ & h) == 0 for g_ in G for h in H)
    if min_dist(G) >= 4 and min_dist(H) >= 4:
        found = A
        break
check("L4b exists [10,5,4] code with [10,5,4] dual (permuted local count is not enough at t=10)",
      found is not None, f"A rows={found}")

# L5: RM duality RM(m-1,m+1)^perp = RM(1,m+1), m = 2,3,4
def rm_basis(deg, M):
    out = []
    for d in range(deg + 1):
        for T in itertools.combinations(range(M), d):
            out.append(sum(1 << x for x in range(1 << M) if all((x >> i) & 1 for i in T)))
    return out


okL5 = True
for m in (2, 3, 4):
    M = m + 1
    A_ = rm_basis(m - 1, M)
    B_ = rm_basis(1, M)
    okL5 &= all(par(a & b) == 0 for a in A_ for b in B_)
    okL5 &= rank(A_) + rank(B_) == (1 << M)
check("L5 RM(m-1,m+1)^perp = RM(1,m+1) for m=2,3,4", okL5)

# L6: Mantel bound for small graphs (triangle-free incidence lemma)
okL6 = True
for v in range(2, 6):
    E = list(itertools.combinations(range(v), 2))
    best = 0
    for mask in range(1 << len(E)):
        es = [E[i] for i in range(len(E)) if (mask >> i) & 1]
        adj = {(a, b) for a, b in es}
        tri = any((a, b) in adj and (b, c) in adj and (a, c) in adj for a, b, c in itertools.combinations(range(v), 3))
        if not tri:
            best = max(best, len(es))
    okL6 &= best == (v * v) // 4 and best < 2 * (v - 1)
check("L6 triangle-free graphs on s+1<=5 vertices have floor((s+1)^2/4) < 2s edges", okL6)

# ---------------------------------- K: independent check of the KK corollary
# A projective code = point set P of F2^m \ 0 spanning F2^m.  Triply even
# (every weight = 0 mod 8) and spanned by weight-8 words.
def kk_ok(P, m):
    if rank(P) != m:
        return False
    w8 = []
    for u in range(1, 1 << m):
        w = sum(par(u & p) for p in P)
        if w % 8:
            return False
        if w == 8:
            w8.append(u)
    return rank(w8) == m


m = 4
sols4 = [mask for mask in range(1 << 15) if kk_ok([p for p in range(1, 16) if (mask >> (p - 1)) & 1], 4)]
check("K1 dimension 4: only the 15-point simplex code", sols4 == [(1 << 15) - 1])
# K2 and K3 enumerate the candidate sets specified by the degree restriction.
sols5 = []
for f in span_words(rm_basis(1, 5)):
    P = [x for x in range(1, 32) if (f >> x) & 1]
    if (f & 1) != (len(P) & 1):
        continue
    if kk_ok(P, 5):
        sols5.append(len(P))
check("K2 dimension 5 (via degree lemma): only the 31 affine hyperplanes avoiding 0, i.e. RM(1,4)",
      sols5 == [16] * 31, f"{len(sols5)} solutions of sizes {sorted(set(sols5))}")
try:
    import numpy as np
    basis6 = rm_basis(2, 6)
    vals = np.zeros(1, dtype=np.uint64)
    for b in basis6:
        vals = np.concatenate([vals, vals ^ np.uint64(b)])
    U = np.array([[par(u & y) for u in range(1, 64)] for y in range(64)], dtype=np.int16)
    positions = np.arange(64, dtype=np.uint64)
    candidates = 0
    sols6 = []
    # Bound temporary memory while keeping the original integer tests on all 2^22 masks.
    for start in range(0, len(vals), 4096):
        bits = ((vals[start:start+4096, None] >> positions) & 1).astype(np.int16)
        origin_bit = bits[:, 0].copy()
        bits[:, 0] = 0
        sizes = bits.sum(axis=1)
        consistent = origin_bit == (sizes & 1)
        # A failed divisibility test discards the candidate before later tests.
        remaining = np.flatnonzero(consistent & (sizes > 0))
        for offset in range(0, U.shape[1], 8):
            if not len(remaining):
                break
            overlaps = bits[remaining] @ U[:, offset:offset+8]
            remaining = remaining[np.all(overlaps % 8 == 0, axis=1)]
        candidates += len(remaining)
        for i in remaining:
            if kk_ok(np.flatnonzero(bits[i]).tolist(), 6):
                sols6.append(start + int(i))
    check("K3 dimension 6 (via degree lemma, 2^22 candidates): no projective triply-even code spanned by octads",
          sols6 == [], f"{candidates} triply-even candidates tested")
except ImportError as error:
    raise RuntimeError("K3 requires NumPy; install it before replaying the finite checks") from error

# ------------------------------------------- S: level-2 sharpness witness
def honeycomb(L):
    idx = {}

    def A(i, j):
        return idx.setdefault(("A", i % L, j % L), len(idx))

    def B(i, j):
        return idx.setdefault(("B", i % L, j % L), len(idx))

    for i in range(L):
        for j in range(L):
            A(i, j); B(i, j)
    hexes = []
    for i in range(L):
        for j in range(L):
            hexes.append(sum(1 << q for q in (A(i, j), B(i, j), A(i + 1, j), B(i + 1, j - 1), A(i + 1, j - 1), B(i, j - 1))))
    signs = [0] * len(idx)
    for key, q in idx.items():
        signs[q] = 1 if key[0] == "A" else 3            # S on A sites, S^dagger on B sites
    return len(idx), hexes, signs


nq, hexes, signs = honeycomb(3)
assert all(popcount(h) == 6 for h in hexes)
assert all(par(a & b) == 0 for a in hexes for b in hexes)
kq = nq - 2 * rank(hexes)
dXq, _ = min_logical_weight(hexes, hexes, nq)
basis = list(echelon(hexes).values())
logs = []
pivh = echelon(hexes)
for v in kernel_basis(hexes, nq):
    if reduce(v, pivh) != 0:
        logs.append(v)
        pivh = echelon(list(pivh.values()) + [v])
terms = phase_polynomial(basis + logs, signs, 2)
s = len(basis)
stab_free = all(min(T) >= s for T in terms)
nonpauli = any((len(T) == 1 and c % 2) or (len(T) == 2 and c % 4 == 2) for T, c in terms.items())
check("S1 6.6.6 colour code on the 3x3 torus: [[18,4,4]], X checks weight 6, d_X=d_Z=4 (exact)",
      (nq, kq, dXq) == (18, 4, 4))
check("S2 signed transversal S preserves the code exactly and acts as a non-Pauli logical Clifford",
      stab_free and nonpauli, f"logical terms {sorted((T, c) for T, c in terms.items() if min(T) >= s)[:6]}")
print("     level-two example: w_X = 6, d_Z = 4, non-Pauli logical gate")

# Steane: theorem hypothesis d_Z >= 4 is necessary at level 2
st = rows_of([[3, 4, 5, 6], [1, 2, 5, 6], [0, 2, 4, 6]])
dst, _ = min_logical_weight(st, st, 7)
lg = [v for v in kernel_basis(st, 7) if reduce(v, echelon(st))][:1]
tst = phase_polynomial(st + lg, [1] * 7, 2)
check("S3 Steane [[7,1,3]]: w_X=4<6 but d_Z=3, transversal S is non-Pauli (hypothesis d_Z>=4 is needed)",
      dst == 3 and any(len(T) == 1 and min(T) >= 3 and c % 2 for T, c in tst.items()))

# Toric code: why Lemma 1 at m=2 needs C_phys = I
L = 4
def e(i, j, d):                      # edge from vertex (i,j) in direction d (0: +x, 1: +y)
    return 2 * ((i % L) * L + (j % L)) + d
stars = [sum(1 << q for q in (e(i, j, 0), e(i, j, 1), e(i - 1, j, 0), e(i, j - 1, 1))) for i in range(L) for j in range(L)]
plaqs = [sum(1 << q for q in (e(i, j, 0), e(i, j, 1), e(i + 1, j, 1), e(i, j + 1, 0))) for i in range(L) for j in range(L)]
nt = 2 * L * L
assert all(par(s_ & p_) == 0 for s_ in stars for p_ in plaqs)
dZt, _ = min_logical_weight(stars, plaqs, nt)
adjacent_overlap = popcount(stars[0] & stars[1])
tt = phase_polynomial(list(echelon(stars).values()), [1] * nt, 2)
check("S4 toric code L=4 (w_X=4, d_Z=4): adjacent stars overlap in 1 qubit, so S^(x)n does not preserve the code;"
      " with correction U^dagger the m=2 identity of Lemma 1 would fail",
      dZt == 4 and adjacent_overlap == 1 and any(c % 4 for c in tt.values()))

# ----------------------------------------------------------------- summary
print(f"elapsed {time.time() - T0:.1f} s")
if FAILED:
    print("FAILED:", ", ".join(FAILED))
    sys.exit(1)
print("ALL CHECKS PASSED")
sys.exit(0)
