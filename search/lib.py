from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import itertools, sys
sys.path.insert(0, _KIT_ROOT)
import verify_frontier_code as V
wt = V.wt
def sup(v, n): return [i for i in range(n) if (v >> i) & 1]
def vec(s): 
    v = 0
    for i in s: v |= 1 << i
    return v
def short_dual(S, n, maxw=3):
    """basis of span of weight<=maxw (maxw<=3) vectors in S-perp (columns of S)."""
    cols = [0]*n
    for a, r in enumerate(S):
        for i in sup(r, n): cols[i] |= 1 << a
    out = []
    at = {}
    for i, c in enumerate(cols): at.setdefault(c, []).append(i)
    for i, c in enumerate(cols):
        if c == 0: out.append(1 << i)
        if maxw < 2: continue
        for j in at[c]:
            if j > i: out.append((1 << i) | (1 << j))
    if maxw >= 3:
     for i in range(n):
        for j in range(i+1, n):
            for k in at.get(cols[i] ^ cols[j], []):
                if k > j: out.append((1<<i)|(1<<j)|(1<<k))
    return [b for _, b in V.echelon(out)]
def G_ok(S, e, n):
    odd = vec([j for j in range(n) if e[j] % 2])
    def ew(x): return sum(e[j] for j in sup(x, n))
    for s in S:
        if ew(s) % 8: return False, ('w', s)
    for s, t in itertools.combinations(S, 2):
        if ew(s & t) % 4: return False, ('p',)
    for s, t, u in itertools.combinations(S, 3):
        if wt(s & t & u & odd) % 2: return False, ('t',)
    return True, None
