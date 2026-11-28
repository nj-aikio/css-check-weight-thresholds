"""Find physical diagonal Clifford correction (S-powers a_j in Z4, CZ pairs) making
T^{e} exactly code-preserving.  Output is checked independently by verify_frontier_code.py."""
import itertools
import verify_frontier_code as V

def solve_z4(rows, rhs, nvar):
    """Solve A u = r over Z/4. rows: list of dict var->coef. Returns list or None."""
    A = [dict((k, v % 4) for k, v in r.items() if v % 4) for r in rows]
    b = [x % 4 for x in rhs]
    pivots = []  # (var, row)
    used = [False]*len(A)
    # unit pivots
    while True:
        found = None
        for i, r in enumerate(A):
            if used[i]: continue
            for k, v in r.items():
                if v % 2:
                    found = (i, k); break
            if found: break
        if not found: break
        i, k = found
        inv = A[i][k]  # 1 or 3, self-inverse mod 4
        A[i] = {kk: (vv*inv) % 4 for kk, vv in A[i].items() if (vv*inv) % 4}
        b[i] = (b[i]*inv) % 4
        for j in range(len(A)):
            if j != i and A[j].get(k, 0):
                c = A[j][k]
                for kk, vv in A[i].items():
                    nv = (A[j].get(kk, 0) - c*vv) % 4
                    if nv: A[j][kk] = nv
                    else: A[j].pop(kk, None)
                b[j] = (b[j] - c*b[i]) % 4
        used[i] = True; pivots.append((k, i))
    pivset = {k for k, _ in pivots}
    # remaining rows: all coefficients even
    rem = []
    for i, r in enumerate(A):
        if used[i]: continue
        if b[i] % 2: return None
        rem.append(({k: v//2 for k, v in r.items() if k not in pivset and v % 4}, b[i]//2,
                    {k: v//2 for k, v in r.items() if k in pivset}))
    # pivot variables appear in remaining rows only with even coefficients; we will set the
    # free parts mod 2 first treating pivot-var low bits as unknown too -> include them.
    # Build mod-2 system over all variables (low bits), coefficient = entry/2.
    allv = sorted({k for r, _, p in rem for k in list(r) + list(p)})
    idx = {k: t for t, k in enumerate(allv)}
    m2rows = []
    for r, rb, p in rem:
        v = 0
        for k, c in list(r.items()) + list(p.items()):
            if c % 2: v ^= 1 << idx[k]
        m2rows.append((v, rb % 2))
    # gaussian elimination mod 2 with rhs bit appended
    big = len(allv)
    vecs = [v | (rb << big) for v, rb in m2rows]
    piv = V.echelon(vecs)
    sol2 = {}
    for p, row in piv:
        if p == big: return None
    # set free vars 0, solve pivots (reduced echelon: pivot is lowest bit)
    for p, row in piv:
        sol2[allv[p]] = (row >> big) & 1
    # Now assign: non-pivot (in Z4 sense) vars = sol2 (low bit), pivot vars determined mod 4 from unit rows,
    # but pivot vars' low bits were also constrained in rem rows -> need consistency: pivot var value is
    # forced by unit rows given free vars; their parity might conflict. Check by full substitution below.
    u = [0]*nvar
    for k in range(nvar):
        if k not in pivset: u[k] = sol2.get(k, 0)
    for k, i in pivots:
        s = b[i]
        for kk, vv in A[i].items():
            if kk != k: s -= vv*u[kk]
        u[k] = s % 4
    for r, rb0 in zip(rows, rhs):
        if sum(v*u[k] for k, v in r.items()) % 4 != rb0 % 4:
            return None
    return u

def find_correction(n, HX, HZ, e):
    B = V.Block(n, HX, HZ, 'x')
    pairs = list(itertools.combinations(range(n), 2))
    nvar = n + len(pairs)
    def phi(x): return sum(e[j] for j in range(n) if (x >> j) & 1) % 8
    xs = [0] + B.V + [a ^ b for a, b in itertools.combinations(B.V, 2)]
    rows, rhs = [], []
    for g in B.S:
        for x in xs:
            D = (phi(x ^ g) - phi(x)) % 8
            if D % 2: return None
            R = (-(D // 2)) % 4
            r = {}
            for j in range(n):
                gj, xj = (g >> j) & 1, (x >> j) & 1
                c = gj - 2*xj*gj
                if c % 4: r[j] = c % 4
            for t, (i, j) in enumerate(pairs):
                c = (((x>>i)&1)*((g>>j)&1) + ((g>>i)&1)*((x>>j)&1) + ((g>>i)&1)*((g>>j)&1)) % 2
                if c: r[n+t] = 2
            rows.append(r); rhs.append(R)
    u = solve_z4(rows, rhs, nvar)
    if u is None: return None
    exps = [(e[j] + 2*u[j]) % 8 for j in range(n)]
    cz = [list(pairs[t]) for t in range(len(pairs)) if u[n+t] % 2]
    return exps, cz
