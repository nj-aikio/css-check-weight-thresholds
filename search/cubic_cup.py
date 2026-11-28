"""Translation-invariant trilinear forms on 1-cochains of the cubic lattice T^3 (L^3) built from
monotone corner-to-corner paths inside cubes.  Solve the exact F2-linear 'code preservation'
conditions tau(delta f, beta, gamma)=0 (all three slots) for cocycles beta, gamma."""
import itertools, sys
import numpy as np
from lib import V as VF
L = int(sys.argv[1]) if len(sys.argv) > 1 else 4
def vid(i, j, k): return ((i % L) * L + (j % L)) * L + (k % L)
E = {}
def eid(v, d):  # edge from vertex coords v in +direction d
    i, j, k = v
    key = (vid(i, j, k), d)
    return E.setdefault(key, len(E))
for i in range(L):
    for j in range(L):
        for k in range(L):
            for d in range(3): eid((i, j, k), d)
nE = len(E); nV = L ** 3
def add(v, d, s=1):
    w = list(v); w[d] += s; return tuple(w)
def edge_between(u, w):
    # u, w adjacent coords (differ by +-1 in one coord)
    for d in range(3):
        if (w[d] - u[d]) % L == 1 and all(w[t] == u[t] for t in range(3) if t != d): return eid(u, d)
        if (u[d] - w[d]) % L == 1 and all(w[t] == u[t] for t in range(3) if t != d): return eid(w, d)
    raise ValueError
# candidate paths in the cube with origin 0: start corner s in {0,1}^3, visit directions sigma, moving away from s
cands = []
for s in itertools.product((0, 1), repeat=3):
    for sig in itertools.permutations(range(3)):
        pts = [s]
        cur = list(s)
        for d in sig:
            cur[d] = 1 - cur[d]; pts.append(tuple(cur))
        cands.append((s, sig, pts))
# coboundary matrix delta0: vertices -> edges ; cocycles = ker(delta1^T)... build plaquettes
def edges_of_cube_path(origin, pts):
    P = [tuple(origin[t] + p[t] for t in range(3)) for p in pts]
    return tuple(edge_between(P[a], P[a + 1]) for a in range(3))
# 1-cocycles: alpha with alpha(boundary of each plaquette) = 0
plaq = []
for i in range(L):
    for j in range(L):
        for k in range(L):
            v = (i, j, k)
            for a, b in ((0, 1), (0, 2), (1, 2)):
                es = [eid(v, a), eid(add(v, a), b), eid(add(v, b), a), eid(v, b)]
                plaq.append(sum(1 << e for e in es))
Z1 = VF.kernel(plaq, nE)          # cocycle basis (bit ints over edges)
print('L', L, 'edges', nE, 'dim Z1', len(Z1))
Zm = np.array([[(z >> e) & 1 for e in range(nE)] for z in Z1], dtype=np.uint8)  # dimZ x E
origins = [(i, j, k) for i in range(L) for j in range(L) for k in range(L)]
trip = {c: [edges_of_cube_path(o, cands[c][2]) for o in origins] for c in range(len(cands))}
# constraint: for vertex u=0 and slot p: M = sum_c T_c sum_{triples with u in e_p} E_{e_q, e_r}; need Z M Z^T = 0
def endpoints(e):
    for (v, d), idx in E.items():
        if idx == e: return v, None
endp = {}
for (vv, d), idx in E.items():
    i, j, k = vv // (L * L), (vv // L) % L, vv % L
    w = add((i, j, k), d); endp[idx] = {vv, vid(*w)}
u0 = 0
rows = []   # each row: coefficients over candidates (F2), from entries of Z M Z^T
for p in range(3):
    q, r = [t for t in range(3) if t != p]
    mats = []
    for c in range(len(cands)):
        M = np.zeros((nE, nE), dtype=np.int64)
        for t in trip[c]:
            if u0 in endp[t[p]]:
                M[t[q], t[r]] += 1
        mats.append((Zm.astype(np.int64) @ M @ Zm.T.astype(np.int64)) % 2)
    stack = np.stack([m.flatten() for m in mats], axis=1)   # entries x cands
    for row in stack:
        if row.any(): rows.append(sum(int(b) << c for c, b in enumerate(row)))
basis = VF.echelon(rows)
print('constraint rank', len(basis), 'of', len(cands))
sol = VF.kernel([b for _, b in basis], len(cands))
print('solution space dim', len(sol))
# logical evaluation: a = x-membrane cocycle, b = y, c = z
def membrane(d):
    return sum(1 << eid(v, d) for v in origins if v[d] == 0)
A, B, C = membrane(0), membrane(1), membrane(2)
def tau_c(c, a, b, cc):
    return sum(((a >> t[0]) & 1) & ((b >> t[1]) & 1) & ((cc >> t[2]) & 1) for t in trip[c]) % 2
logs = [A, B, C]
def logical_tensor(Tset):
    out = []
    for a, b, cc in itertools.product(range(3), repeat=3):
        v = sum(tau_c(c, logs[a], logs[b], logs[cc]) for c in Tset) % 2
        if v: out.append((a, b, cc))
    return out
def mult(Tset):
    m = [np.zeros(nE, dtype=int) for _ in range(3)]
    for c in Tset:
        for t in trip[c]:
            for p in range(3): m[p][t[p]] += 1
    w = []
    for p in range(3):
        wv = [sum(max(1, m[p][e]) for e in range(nE) if v in endp[e]) for v in range(nV)]
        w.append(max(wv))
    return [int(x.max()) for x in m], w
span = [0]
for b in sol: span += [x ^ b for x in span]
best = []
for T in span[1:]:
    Tset = [c for c in range(len(cands)) if (T >> c) & 1]
    lt = logical_tensor(Tset)
    if not lt: continue
    mm, w = mult(Tset)
    best.append((max(w), w, mm, len(Tset), Tset, lt[:4]))
best.sort(key=lambda t: (t[0], t[3]))
print('nontrivial solutions', len(best))
for b in best[:8]: print(b[:4], [cands[c][:2] for c in b[4]], b[5])
