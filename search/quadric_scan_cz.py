from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import itertools, json
from lib import *
from decide_cz import decide
def monomials(m, r):
    return [T for k in range(r + 1) for T in itertools.combinations(range(m), k)]
res = []
for m in (5, 6):
    pts_all = list(range(2 ** m))
    b = lambda v, i: (v >> i) & 1
    forms = []
    for h in range(1, m // 2 + 1):
        base = lambda v, h=h: sum(b(v, 2*i) & b(v, 2*i+1) for i in range(h)) % 2
        forms.append(('hyp%d' % h, base))
        forms.append(('ell%d' % h, lambda v, h=h, base=base: (base(v) + b(v, 2*h-2) + b(v, 2*h-1)) % 2))
        if 2 * h < m:
            forms.append(('par%d' % h, lambda v, h=h, base=base: (base(v) + b(v, 2*h)) % 2))
    for name, q in forms:
        for val in (0, 1):
            R = [v for v in pts_all if q(v) == val]
            n = len(R)
            if n < 8: continue
            idx = {v: i for i, v in enumerate(R)}
            def ev(f): return sum(1 << i for i, v in enumerate(R) if f(v))
            rows = []
            for a in range(2 ** m):
                for c in (0, 1):
                    w = ev(lambda v: (bin(a & v).count('1') + c) % 2)
                    if 0 < wt(w) <= 15: rows.append(w)
            if not rows: continue
            S = [x for _, x in V.echelon(rows)]
            wX = max(wt(r) for r in rows)
            W = short_dual(S, n)
            for r in range(1, m):
                Vr = [ev(lambda v, T=T: all(b(v, i) for i in T)) for T in monomials(m, r)]
                Vsp = [x for _, x in V.echelon(S + Vr)]
                # intersect with W-perp
                Wp = V.kernel(W, n) if W else [1 << i for i in range(n)]
                # intersection: vectors in span(Vsp) orthogonal to W
                if W:
                    # solve: combination of Vsp orthogonal to all W
                    M = [sum(((wt(vb & w) % 2) << j) for j, vb in enumerate(Vsp)) for w in W]
                    K = V.kernel(M, len(Vsp))
                    Vb = [x for _, x in V.echelon([sum_ for sum_ in
                          [ (lambda kk: (lambda acc: acc)( __import__('functools').reduce(lambda a_, j: a_ ^ (Vsp[j] if (kk >> j) & 1 else 0), range(len(Vsp)), 0)))(kk) for kk in K]])]
                else:
                    Vb = Vsp
                if V.rank(Vb) <= V.rank(S): continue
                if not all(V.in_span(V.echelon(Vb), s) for s in S): continue
                ok, wit = decide(S, Vb, n)
                line = dict(m=m, form=name, val=val, n=n, wX=wX, r=r, dimS=len(S), dimV=len(Vb), W=len(W), nonclifford_possible=ok)
                print(line, flush=True); res.append(line)
json.dump(res, open(_KIT_ROOT + '/outputs_breakthrough/quadric_scan_cz.json', 'w'), indent=0)
