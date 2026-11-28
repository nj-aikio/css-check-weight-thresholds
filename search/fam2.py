from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import sys, time, json
from cpsat_T import search
from lib import *
from punct import join_complex
res = []
for a, b in [(4, 6), (6, 6), (4, 4)]:
    tets, sign, verts = join_complex(a, b)
    rows = [vec([t for t, T in enumerate(tets) if v in T]) for v in verts]
    t = time.time(); r = search(rows, len(tets), dmin=4, time_limit=1500)
    line = dict(name='join C%d*C%d (all vertex stars)' % (a, b), n=len(tets), wX=max(wt(x) for x in rows), status=r['status'], time=round(time.time()-t,1))
    if r['status'] == 'FOUND': line.update(x=sup(r['x'], len(tets)), e=r['e'])
    print(line, flush=True); res.append(line)
json.dump(res, open(_KIT_ROOT + '/outputs_breakthrough/search_fam2_joins.json', 'w'), indent=1)
