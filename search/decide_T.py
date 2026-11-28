"""Exact decision: given S (generators) and V (basis, S <= V), does there exist e in Z8^n such that
diag(omega^{sum e_j x_j}) preserves the CSS code exactly and acts as a non-Clifford logical?
All preservation conditions are Z8-linear in e (Moebius coefficients of order <= 3); the logical
non-Clifford test depends only on e mod 2 through F2-linear parities.  The mod-2 image of the
solution module is computed from the Smith form, hence the answer is exact."""
from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import itertools
from lib import *
MOD = 8
def val(a):
    a %= MOD
    if a == 0: return 3
    v = 0
    while a % 2 == 0: a //= 2; v += 1
    return v
def inv_unit(a):
    for b in (1, 3, 5, 7):
        if (a * b) % MOD == 1: return b
def smith_free_cols(A, n):
    """Column-reduce A (rows over Z8). Returns Q (n x n) and list of 'free' column indices t such that
    the solution module of A e = 0 contains Q[:,t]*1 (unit multiple), plus divisibility levels."""
    A = [[x % MOD for x in r] for r in A]
    m = len(A)
    Q = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    t = 0
    pivv = []
    while t < min(m, n):
        best = None
        for i in range(t, m):
            row = A[i]
            for j in range(t, n):
                if row[j]:
                    v = val(row[j])
                    if best is None or v < best[0]:
                        best = (v, i, j)
                        if v == 0: break
            if best and best[0] == 0: break
        if best is None: break
        v, i, j = best
        A[t], A[i] = A[i], A[t]
        if j != t:
            for r in A: r[t], r[j] = r[j], r[t]
            for r in Q: r[t], r[j] = r[j], r[t]
        u = inv_unit(A[t][t] >> v)
        A[t] = [(x * u) % MOD for x in A[t]]
        piv = 1 << v
        for i2 in range(m):
            if i2 != t and A[i2][t]:
                c = A[i2][t] // piv
                A[i2] = [(x - c * y) % MOD for x, y in zip(A[i2], A[t])]
        for j2 in range(t + 1, n):
            if A[t][j2]:
                c = A[t][j2] // piv
                for r in A: r[j2] = (r[j2] - c * r[t]) % MOD
                for r in Q: r[j2] = (r[j2] - c * r[t]) % MOD
        pivv.append(v); t += 1
    # solution module: y_t in 2^{3-v_t} Z8 for t < rank, y_t free for t >= rank
    gens = []
    for tt in range(n):
        mult = (1 << (3 - pivv[tt])) % MOD if tt < len(pivv) else 1
        if mult % MOD == 0: continue
        gens.append([(Q[i][tt] * mult) % MOD for i in range(n)])
    return gens
def decide(S, Vb, n, want_witness=True):
    S = [b for _, b in V.echelon(S)]
    L = V.complement_basis(S, Vb)
    Vg = S + L
    rows = []
    def add(vecbits, c):
        r = [c if (vecbits >> j) & 1 else 0 for j in range(n)]
        if any(r): rows.append(r)
    for s in S: add(s, 1)
    for a, b in itertools.combinations(S, 2): add(a & b, 2)
    for a, b, c in itertools.combinations(S, 3): add(a & b & c, 4)
    for v in Vg:
        for s in S: add(v & s, 2)
    for v in Vg:
        for a, b in itertools.combinations(S, 2): add(v & a & b, 4)
    for v, w in itertools.combinations(Vg, 2):
        for s in S: add(v & w & s, 4)
    gens = smith_free_cols(rows, n)
    # mod-2 image of the solution module
    odd_space = [b for _, b in V.echelon([sum((g[j] % 2) << j for j in range(n)) for g in gens])]
    # logical parities: order1 |O & l_a|, order2 |O & l_a & l_b|, order3 |O & l_a & l_b & l_c|
    tests = list(L) + [a & b for a, b in itertools.combinations(L, 2)] + \
            [a & b & c for a, b, c in itertools.combinations(L, 3)]
    for O in odd_space:
        for tv in tests:
            if wt(O & tv) % 2:
                if not want_witness: return True, None
                # build a witness e: take the Z8 generator whose mod-2 is O-combination: search gens directly
                for g in gens:
                    Og = sum((g[j] % 2) << j for j in range(n))
                    for tv2 in tests:
                        if wt(Og & tv2) % 2:
                            return True, g
                return True, None
    return False, len(odd_space)
if __name__ == '__main__':
    import json
    rm = json.load(open(_KIT_ROOT + '/replay_data/baselines/rm15.json'))
    S = [vec(r) for r in rm['HX']]; Vb = V.kernel([vec(r) for r in rm['HZ']], 15)
    print('[[15,1,3]]', decide(S, Vb, 15)[0])
    st = [vec(r) for r in [[3,4,5,6],[1,2,5,6],[0,2,4,6]]]
    print('[[7,1,3]] (expect False)', decide(st, V.kernel(st, 7), 7)[0])
    for idx in (2, 4, 8, 17):
        d = json.load(open(_KIT_ROOT + '/outputs_breakthrough/baselines/wjs_%d.json' % idx))
        S = [vec(r) for r in d['HX']]; Vb = V.kernel([vec(r) for r in d['HZ']], d['n'])
        r = decide(S, Vb, d['n'])
        print('WJS', idx, r[0])
