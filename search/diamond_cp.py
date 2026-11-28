"""3-block degenerate matched-CCZ search on the diamond lattice (degree 4): three 3D toric codes (qubits on bond copies,
X checks = vertex stars, Z checks = 6-rings + ZZ ties between copies).  Triples = local
3-bond paths (and optional ring triples).  Exact validity XOR constraints for code preservation
(as in cubic_cp.py); logical trilinear tensor on H^1 x H^1 x H^1 required nonzero."""
from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import itertools, sys, time, json
from ortools.sat.python import cp_model
sys.path.insert(0, _KIT_ROOT)
import verify_frontier_code as VF
L = int(sys.argv[1]); WMAX = int(sys.argv[2]); TL = float(sys.argv[3])
MODE = sys.argv[4] if len(sys.argv) > 4 else 'paths'
B = 4 * L
def norm(p): return tuple(c % B for c in p)
A = [p for p in itertools.product(range(B), repeat=3) if all(c % 2 == 0 for c in p) and sum(p) % 4 == 0]
bonds_dir = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
Vs = {}
for p in A:
    Vs.setdefault(norm(p), len(Vs))
    for d in bonds_dir:
        Vs.setdefault(norm(tuple(p[i] + d[i] for i in range(3))), len(Vs))
nV = len(Vs)
edges = {}
for p in A:
    for k, d in enumerate(bonds_dir):
        q = norm(tuple(p[i] + d[i] for i in range(3)))
        edges[(norm(p), k)] = len(edges)
nE = len(edges)
endp = {}
for (p, k), e in edges.items():
    d = bonds_dir[k]; endp[e] = (Vs[p], Vs[norm(tuple(p[i] + d[i] for i in range(3)))])
assert len(set(tuple(sorted(v)) for v in endp.values())) == nE, 'multi-edges'
inc = {v: [e for e in range(nE) if v in endp[e]] for v in range(nV)}
# 6-rings: closed walks of length 6 in the infinite lattice (track real coordinates)
def nbrs_real(p):
    s = 1 if (norm(p) in [norm(a) for a in []]) else None
Apos = set(norm(p) for p in A)
def step_options(p):
    out = []
    if norm(p) in Apos:
        for k, d in enumerate(bonds_dir): out.append((tuple(p[i] + d[i] for i in range(3)), edges[(norm(p), k)]))
    else:
        for k, d in enumerate(bonds_dir):
            q = tuple(p[i] - d[i] for i in range(3)); out.append((q, edges[(norm(q), k)]))
    return out
rings = set()
for p0 in list(Vs):
    def dfs(path, es):
        if len(es) == 6:
            if path[-1] == path[0]: rings.add(frozenset(es))
            return
        for q, e in step_options(path[-1]):
            if e in es: continue
            if len(es) < 5 and q in path: continue
            dfs(path + [q], es + [e])
    dfs([p0], [])
rings = [r for r in rings if len(r) == 6]
ringvec = [sum(1 << e for e in r) for r in rings]
Z1 = VF.kernel(ringvec, nE); B1 = [b for _, b in VF.echelon([sum(1 << e for e in inc[v]) for v in range(nV)])]
H = VF.complement_basis(B1, Z1)
print('L', L, 'V', nV, 'E', nE, 'rings', len(rings), 'dimZ1', len(Z1), 'dimB1', len(B1), 'dimH1', len(H), flush=True)
dz = len(Z1)
zcol = [sum(((Z1[a] >> e) & 1) << a for a in range(dz)) for e in range(nE)]
cands = set()
for e2 in range(nE):
    u, w = endp[e2]
    for (a, b) in ((u, w), (w, u)):
        for e1 in inc[a]:
            if e1 == e2: continue
            for e3 in inc[b]:
                if e3 == e2 or e3 == e1: continue
                cands.add((e1, e2, e3))
if MODE == 'rings':
    for r in rings:
        for t in itertools.permutations(sorted(r), 3): cands.add(t)
cands = sorted(cands); nc = len(cands)
print('candidates', nc, flush=True)
m = cp_model.CpModel()
T = [m.NewBoolVar('t%d' % c) for c in range(nc)]
def outer(e, f):
    a, b = zcol[e], zcol[f]; out = 0
    for i in range(dz):
        if (a >> i) & 1: out |= b << (i * dz)
    return out
nx = 0
for u in range(nV):
    for p in range(3):
        q, r = [s for s in range(3) if s != p]
        loc = [c for c in range(nc) if u in endp[cands[c][p]]]
        piv, kern = [], []
        for idx, c in enumerate(loc):
            v = outer(cands[c][q], cands[c][r]); comb = 1 << idx
            for pb, pv, pc in piv:
                if (v >> pb) & 1: v ^= pv; comb ^= pc
            if v: piv.append(((v & -v).bit_length() - 1, v, comb))
            else: kern.append(comb)
        for w in VF.kernel(kern, len(loc)):
            lits = [T[loc[i]] for i in range(len(loc)) if (w >> i) & 1]
            par = m.NewIntVar(0, len(lits), 'x%d' % nx); nx += 1
            m.Add(sum(lits) == 2 * par)
print('validity parity constraints', nx, flush=True)
bits = []
for a, b, c in itertools.product(range(len(H)), repeat=3):
    lits = [T[t] for t in range(nc) if (H[a] >> cands[t][0]) & 1 and (H[b] >> cands[t][1]) & 1 and (H[c] >> cands[t][2]) & 1]
    bb = m.NewBoolVar('b%d%d%d' % (a, b, c)); k = m.NewIntVar(0, len(lits) + 1, 'k%d%d%d' % (a, b, c))
    m.Add(sum(lits) == 2 * k + bb); bits.append(bb)
m.AddBoolOr(bits)
for p in range(3):
    cp_ = []
    for e in range(nE):
        mult = sum(T[c] for c in range(nc) if cands[c][p] == e)
        ce = m.NewIntVar(1, 64, 'c%d_%d' % (p, e)); m.Add(ce >= mult); cp_.append(ce)
    for u in range(nV): m.Add(sum(cp_[e] for e in inc[u]) <= WMAX)
sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = TL; sv.parameters.num_workers = 3
t0 = time.time(); st = sv.Solve(m)
res = dict(L=L, wmax=WMAX, mode=MODE, status=sv.StatusName(st), time=round(time.time() - t0, 1), candidates=nc,
           parity_constraints=nx, V=nV, E=nE)
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    res['triples'] = [cands[c] for c in range(nc) if sv.Value(T[c])]
    res['endp'] = [endp[e] for e in range(nE)]; res['rings'] = [sorted(r) for r in rings]
    res['tensor'] = [ (a, b, c) for (a, b, c), bb in zip(itertools.product(range(len(H)), repeat=3), bits) if sv.Value(bb)]
print(json.dumps({k: v for k, v in res.items() if k not in ('triples', 'endp', 'rings')}), flush=True)
json.dump(res, open(_KIT_ROOT + '/outputs_breakthrough/diamond_L%d_w%d_%s.json' % (L, WMAX, MODE), 'w'))
