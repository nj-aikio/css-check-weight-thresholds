from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import json, sys
sys.argv = ['x', '4', '12', '1']
L = 4
res = json.load(open(_KIT_ROOT + '/outputs_breakthrough/cubic_cp_L4_w12_paths.json'))
assert res['status'] in ('OPTIMAL', 'FEASIBLE')
T = [tuple(t) for t in res['triples']]
# rebuild lattice exactly as cubic_cp.py
def vid(c): return ((c[0] % L) * L + (c[1] % L)) * L + (c[2] % L)
E = {}
for i in range(L):
    for j in range(L):
        for k in range(L):
            for d in range(3): E[(vid((i, j, k)), d)] = len(E)
nE = len(E); nV = L ** 3
def eid(c, d): return E[(vid(c), d)]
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
                plaq.append([eid(c, a), eid(ca, b), eid(cb, a), eid(c, b)])
blocks, pick = [], []
for p in range(3):
    mult = [0] * nE
    for t in T: mult[t[p]] += 1
    copies = [max(1, m) for m in mult]
    base = []; q = 0
    for e in range(nE): base.append(q); q += copies[e]
    n = q
    HX = [[base[e] + c for e in range(nE) if v in endp[e] for c in range(copies[e])] for v in range(nV)]
    HZ = [[base[e] for e in pl] for pl in plaq] + [[base[e], base[e] + c] for e in range(nE) for c in range(1, copies[e])]
    used = [0] * nE; pk = []
    for t in T:
        e = t[p]; pk.append(base[e] + used[e]); used[e] += 1
    blocks.append(dict(n=n, HX=HX, HZ=HZ)); pick.append(pk)
spec = dict(kind='ccz', name='cubic L=4 3D toric codes with edge copies, matched CCZ from CP-SAT path set (w_X=12)',
            blocks=blocks, triples=[[pick[0][i], pick[1][i], pick[2][i]] for i in range(len(T))],
            claim=dict(w_X=12, d_min=4))
json.dump(spec, open(_KIT_ROOT + '/outputs_breakthrough/witness_cubic_L4_w12_ccz.json', 'w'))
print('blocks n', [b['n'] for b in blocks], 'triples', len(T))
