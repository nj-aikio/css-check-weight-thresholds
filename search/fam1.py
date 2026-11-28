from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import sys, time, json
from cpsat_T import search
from lib import *
from punct import join_complex
def color666(L):
    idx = {}
    A = lambda i, j: idx.setdefault(('A', i % L, j % L), len(idx))
    B = lambda i, j: idx.setdefault(('B', i % L, j % L), len(idx))
    for i in range(L):
        for j in range(L): A(i, j); B(i, j)
    hexes = [[A(i,j),B(i,j),A(i+1,j),B(i+1,j-1),A(i+1,j-1),B(i,j-1)] for i in range(L) for j in range(L)]
    return len(idx), hexes
def prism(L, T, cyclic):
    n2, hexes = color666(L)
    q = lambda a, t: a * T + t
    rows = []
    tops = range(T) if cyclic else range(T - 1)
    for h in hexes:
        for t in tops:
            rows.append(vec([q(a, t) for a in h] + [q(a, (t + 1) % T) for a in h]))
    return n2 * T, rows
results = []
def run(name, n, rows, tl=120):
    t = time.time()
    r = search(rows, n, dmin=4, time_limit=tl)
    line = dict(name=name, n=n, wX=max(wt(x) for x in rows), status=r['status'], W=r.get('W'), time=round(time.time()-t,1))
    if r['status'] == 'FOUND': line.update(x=sup(r['x'], n), e=r['e'], dx=r['dx_coset'])
    print(line, flush=True); results.append(line)
for T, cyc in [(2, False), (3, False), (3, True), (4, True), (4, False)]:
    n, rows = prism(3, T, cyc)
    run('prism666 L3 T%d %s' % (T, 'cyc' if cyc else 'path'), n, rows)
for a, b in [(4, 6), (6, 6)]:
    tets, sign, verts = join_complex(a, b)
    rows = [vec([t for t, T in enumerate(tets) if v in T]) for v in verts]
    run('join C%d*C%d' % (a, b), len(tets), rows)
json.dump(results, open(_KIT_ROOT + '/outputs_breakthrough/search_fam1.json', 'w'), indent=1)
