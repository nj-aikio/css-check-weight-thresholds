from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import json, collections
from lib import *
from decide_T import decide
d = json.load(open(_KIT_ROOT + '/witness_search/wjs_frontier.json'))
res = collections.Counter(); found = []
for wmax in (12, 13, 14, 15):
    for p in d['protocols']:
        n = p['n']; rows = [int(s, 2) for s in p['generator_matrix_rows'][p['k']:]]
        words = [0]
        for r in rows: words += [r ^ w for w in words]
        small = [b for _, b in V.echelon([w for w in words if 0 < wt(w) <= wmax])]
        if not small: res[(wmax, 'S empty')] += 1; continue
        W = short_dual(small, n)
        Vb = V.kernel(W, n) if W else [1 << i for i in range(n)]
        if V.rank(Vb) == len(small): res[(wmax, 'V=S forced by d_Z')] += 1; continue
        ok, wit = decide(small, Vb, n)
        res[(wmax, 'nonClifford T-powers exist' if ok else 'no T-power pattern (exact)')] += 1
        if ok: found.append((wmax, p['index']))
print(dict(res)); print('found', found)
json.dump({'counts': {str(k): v for k, v in res.items()}, 'found': found},
          open(_KIT_ROOT + '/outputs_breakthrough/wjs_lowweight_decide.json', 'w'), indent=1)
