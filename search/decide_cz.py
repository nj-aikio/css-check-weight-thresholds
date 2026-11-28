"""Exact decision with physical CZ corrections: unknowns e_j (Z8) and c_ij (CZ on pair ij, entering as
4 c_ij x_i x_j).  phi is linear in the unknowns; all preservation conditions are Moebius coefficients
of order <= 3 (mod 8) and are therefore Z8-linear.  Non-Clifford-ness depends only on e mod 2."""
from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import itertools
from lib import *
from decide_T import smith_free_cols
def feature(x, n, pairs):
    f = [1 if (x >> j) & 1 else 0 for j in range(n)]
    f += [4 if ((x >> i) & 1 and (x >> j) & 1) else 0 for i, j in pairs]
    return f
def moeb(vecs_list, n, pairs):
    """Moebius coefficient vector of phi over the subset sums of the given vectors (all combos)."""
    k = len(vecs_list); acc = [0] * (n + len(pairs))
    for r in range(k + 1):
        for U in itertools.combinations(range(k), r):
            x = 0
            for i in U: x ^= vecs_list[i]
            sgn = (-1) ** (k - r)
            for t, val in enumerate(feature(x, n, pairs)): acc[t] += sgn * val
    return [a % 8 for a in acc]
def decide(S, Vb, n, pairs=None):
    S = [b for _, b in V.echelon(S)]
    L = V.complement_basis(S, Vb); Vg = S + L
    if pairs is None:
        pairs = sorted({(i, j) for s in S for i, j in itertools.combinations(sup(s, n), 2)})
    rows = []
    for k in (1, 2, 3):
        for T in itertools.combinations(S, k): rows.append(moeb(list(T), n, pairs))
    # H conditions: Moebius over (A from Vg, C from S): phi(x+s)-phi(x)-phi(s)+phi(0) structure
    for a, c in ((1, 1), (1, 2), (2, 1)):
        for A in itertools.combinations(Vg, a):
            for C in itertools.combinations(S, c):
                rows.append(moeb(list(A) + list(C), n, pairs))
    rows = [r for r in rows if any(r)]
    gens = smith_free_cols(rows, n + len(pairs))
    odd = [b for _, b in V.echelon([sum((g[j] % 2) << j for j in range(n)) for g in gens])]
    tests = list(L) + [a & b for a, b in itertools.combinations(L, 2)] + [a & b & c for a, b, c in itertools.combinations(L, 3)]
    for O in odd:
        for tv in tests:
            if wt(O & tv) % 2: return True, len(pairs)
    return False, len(pairs)
if __name__ == '__main__':
    import json
    rm = json.load(open(_KIT_ROOT + '/replay_data/baselines/rm15.json'))
    S = [vec(r) for r in rm['HX']]; print('[[15,1,3]]', decide(S, V.kernel([vec(r) for r in rm['HZ']], 15), 15))
    st = [vec(r) for r in [[3,4,5,6],[1,2,5,6],[0,2,4,6]]]
    print('[[7,1,3]] (expect False)', decide(st, V.kernel(st, 7), 7))
    for idx in (17, 2):
        d = json.load(open(_KIT_ROOT + '/outputs_breakthrough/baselines/wjs_%d.json' % idx))
        S = [vec(r) for r in d['HX']]; Vb = V.kernel([vec(r) for r in d['HZ']], d['n'])
        import time; t = time.time()
        print('WJS', idx, decide(S, Vb, d['n'], pairs=[tuple(p) for p in d.get('cz', [])] + [(0, 1)]), '%.0fs' % (time.time() - t))
