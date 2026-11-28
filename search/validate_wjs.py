from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import json, time
from cpsat_T import search
from lib import *
for idx in (2, 4, 8):
    d = json.load(open(_KIT_ROOT + '/outputs_breakthrough/baselines/wjs_%d.json' % idx))
    S = [vec(r) for r in d['HX']]
    t = time.time(); r = search(S, d['n'], dmin=4, time_limit=120)
    print('WJS', idx, r['status'], r.get('dx_coset'), '%.1fs' % (time.time() - t), flush=True)
