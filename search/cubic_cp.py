"""Exact CP-SAT search (3-block degenerate matched-CCZ): three 3D toric codes on the cubic L^3 torus, qubits on
edge copies (weight-2 ZZ checks tie copies), X checks = vertex stars, Z checks = plaquettes.
A set T of triples (monotone cube paths: slot-0 edge in block A, slot-1 in B, slot-2 in C) gives
the matched CCZ.  Validity = exact code preservation: for every vertex u and slot p,
sum_{t: u in e_p(t)} beta(e_q) gamma(e_r) = 0 for all cocycles beta, gamma (XOR constraints,
derived exactly).  Non-Clifford: tau(dx,dy,dz)=1 for membranes.  Per-slot copies =
max(1, multiplicity); X-check weight of v in block p = sum over incident edges of copies."""
from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import itertools, sys, time, json
import numpy as np
from ortools.sat.python import cp_model
sys.path.insert(0, _KIT_ROOT)
import verify_frontier_code as VF
L = int(sys.argv[1]); WMAX = int(sys.argv[2]); TL = float(sys.argv[3])
SYM = sys.argv[4] if len(sys.argv) > 4 else 'any'
def vid(c): return ((c[0] % L) * L + (c[1] % L)) * L + (c[2] % L)
E = {}
for i in range(L):
    for j in range(L):
        for k in range(L):
            for d in range(3): E[(vid((i, j, k)), d)] = len(E)
nE = len(E); nV = L ** 3
def eid(c, d): return E[(vid(c), d)]
def edge_between(u, w):
    for d in range(3):
        if all(u[t] == w[t] for t in range(3) if t != d):
            if (w[d] - u[d]) % L == 1: return eid(u, d)
            if (u[d] - w[d]) % L == 1: return eid(w, d)
endp = {}
for (v, d), idx in E.items():
    c = (v // (L * L), (v // L) % L, v % L); w = list(c); w[d] += 1
    endp[idx] = (v, vid(w))
plaq = []
for i in range(L):
    for j in range(L):
        for k in range(L):
            c = (i, j, k)
            for a, b in ((0, 1), (0, 2), (1, 2)):
                ca = list(c); ca[a] += 1; cb = list(c); cb[b] += 1
                plaq.append((1 << eid(c, a)) | (1 << eid(ca, b)) | (1 << eid(cb, a)) | (1 << eid(c, b)))
Z1 = VF.kernel(plaq, nE); dz = len(Z1)
zcol = [sum(((Z1[a] >> e) & 1) << a for a in range(dz)) for e in range(nE)]
cands = []
for i in range(L):
    for j in range(L):
        for k in range(L):
            o = (i, j, k)
            for s in itertools.product((0, 1), repeat=3):
                for sig in itertools.permutations(range(3)):
                    cur = list(s); P = [tuple(o[t] + cur[t] for t in range(3))]
                    for d in sig:
                        cur[d] = 1 - cur[d]; P.append(tuple(o[t] + cur[t] for t in range(3)))
                    cands.append(tuple(edge_between(P[a], P[a + 1]) for a in range(3)))
if SYM == 'allcube':
    cands = []
    for i in range(L):
        for j in range(L):
            for k in range(L):
                o = (i, j, k)
                es = set()
                for s0 in itertools.product((0, 1), repeat=3):
                    for d in range(3):
                        if s0[d] == 0:
                            w0 = list(s0); w0[d] = 1
                            es.add(edge_between(tuple(o[t] + s0[t] for t in range(3)), tuple(o[t] + w0[t] for t in range(3))))
                for t3 in itertools.permutations(sorted(es), 3):
                    cands.append(t3)
cands = sorted(set(cands))
nc = len(cands)
print('L', L, 'edges', nE, 'dimZ1', dz, 'candidates', nc, flush=True)
m = cp_model.CpModel()
T = [m.NewBoolVar('t%d' % c) for c in range(nc)]
def outer(e, f):  # bit-int over dz*dz entries of zcol(e) (x) zcol(f)
    a, b = zcol[e], zcol[f]; out = 0
    for i in range(dz):
        if (a >> i) & 1: out |= b << (i * dz)
    return out
nx = 0
for u in range(nV):
    for p in range(3):
        q, r = [s for s in range(3) if s != p]
        loc = [c for c in range(nc) if u in endp[cands[c][p]]]
        # constraint: sum_c T_c * outer(e_q, e_r) = 0 ; compute row space of the |loc| x (dz^2) map
        vecs = [outer(cands[c][q], cands[c][r]) for c in loc]
        # kernel of combination map: echelon with tracking
        piv = []   # (pivotbit, vec, combo)
        kern = []
        for idx, v in enumerate(vecs):
            comb = 1 << idx
            for pb, pv, pc in piv:
                if (v >> pb) & 1: v ^= pv; comb ^= pc
            if v:
                pb = (v & -v).bit_length() - 1
                piv.append((pb, v, comb))
            else:
                kern.append(comb)
        # allowed T|loc must lie in span(kern): constraint T ⊥ (kern)^perp ; compute perp basis
        perp = VF.kernel(kern, len(loc))
        for w in perp:
            lits = [T[loc[i]] for i in range(len(loc)) if (w >> i) & 1]
            m.AddBoolXOr(lits + [m.NewConstant(0)]) if False else m.Add(sum(lits) % 2 == 0) if False else None
            par = m.NewIntVar(0, len(lits), 'x%d' % nx); nx += 1
            m.Add(sum(lits) == 2 * par)
print('validity parity constraints', nx, flush=True)
def membrane(d): return {eid((i, j, k), d) for i in range(L) for j in range(L) for k in range(L) if (i, j, k)[d] == 0}
MX, MY, MZ = membrane(0), membrane(1), membrane(2)
logical = [T[c] for c in range(nc) if cands[c][0] in MX and cands[c][1] in MY and cands[c][2] in MZ]
lp = m.NewIntVar(0, len(logical), 'lp'); m.Add(sum(logical) == 2 * lp + 1)
for p in range(3):
    cp_ = []
    for e in range(nE):
        mult = sum(T[c] for c in range(nc) if cands[c][p] == e)
        ce = m.NewIntVar(1, 64, 'c%d_%d' % (p, e)); m.Add(ce >= mult); cp_.append(ce)
    for u in range(nV):
        m.Add(sum(cp_[e] for e in range(nE) if u in endp[e]) <= WMAX)
sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = TL; sv.parameters.num_workers = 3
t0 = time.time(); st = sv.Solve(m)
res = dict(L=L, wmax=WMAX, status=sv.StatusName(st), time=round(time.time() - t0, 1), candidates=nc, parity_constraints=nx)
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    res['triples'] = [cands[c] for c in range(nc) if sv.Value(T[c])]
print(json.dumps(res)[:3000], flush=True)
json.dump(res, open(_KIT_ROOT + '/outputs_breakthrough/cubic_cp_L%d_w%d_%s.json' % (L, WMAX, SYM), 'w'))
