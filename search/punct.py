from lib import *
from tsearch import analyze_T
def join_complex(a, b):
    tets = [(('a', i), ('a', (i+1) % a), ('b', j), ('b', (j+1) % b)) for i in range(a) for j in range(b)]
    sign = [1 if (i + j) % 2 == 0 else 7 for i in range(a) for j in range(b)]
    verts = [('a', i) for i in range(a)] + [('b', j) for j in range(b)]
    return tets, sign, verts
def punctured(tets, sign, verts, removed):
    keep = [t for t in range(len(tets)) if t not in removed]
    pos = {t: i for i, t in enumerate(keep)}
    n = len(keep)
    rem_verts = set(v for t in removed for v in tets[t])
    S = []
    for v in verts:
        if v in rem_verts: continue
        S.append(vec([pos[t] for t in keep if v in tets[t]]))
    e = [sign[t] for t in keep]
    return n, [b for _, b in V.echelon(S)], e, S
if __name__ == '__main__':
    for a, b in [(4,4),(4,6),(6,6)]:
        tets, sign, verts = join_complex(a, b)
        n, S, e, raw = punctured(tets, sign, verts, {0})
        r = analyze_T(S, e, n)
        print((a,b), 'n', n, 'wX', {wt(s) for s in raw}, 'short', len(short_dual(S,n)),
              r if isinstance(r, tuple) else ('solutions', len(r), 'best', r[0][0] if r else None))
