"""CP-SAT search: given stabilizer generators S (bit ints, n qubits), find exponents e in Z8^n and a
logical x such that V = S + <x> is exactly preserved by diag(omega^{sum e_j x_j}), phi(x) odd
(T-type logical => non-Clifford), x orthogonal to short dual W (=> d_Z>=4), coset weight >= dmin.
Every constraint is an exact congruence (see verify_frontier_code docstring).  Leads only:
positives are re-certified by the frozen verifier."""
from pathlib import Path as _Path
_KIT_ROOT = str(_Path(__file__).resolve().parent.parent)
import itertools, time
from ortools.sat.python import cp_model
from lib import *

def search(S, n, dmin=4, time_limit=60, max_cuts=200, fixed_mask=None, log=False, odd_only=None):
    S = [b for _, b in V.echelon(S)]
    W = short_dual(S, n, dmin - 1)
    spanS = [0]
    if len(S) <= 22:
        for b in S: spanS += [x ^ b for x in spanS]
    m = cp_model.CpModel()
    e = [m.NewIntVar(0, 7, 'e%d' % j) for j in range(n)]
    o = [m.NewBoolVar('o%d' % j) for j in range(n)]
    h = [m.NewIntVar(0, 3, 'h%d' % j) for j in range(n)]
    x = [m.NewBoolVar('x%d' % j) for j in range(n)]
    y = [m.NewIntVar(0, 7, 'y%d' % j) for j in range(n)]   # y = e*x
    z = [m.NewBoolVar('z%d' % j) for j in range(n)]        # z = o and x
    for j in range(n):
        m.Add(e[j] == 2 * h[j] + o[j])
        m.Add(y[j] == e[j]).OnlyEnforceIf(x[j]); m.Add(y[j] == 0).OnlyEnforceIf(x[j].Not())
        m.AddBoolAnd([o[j], x[j]]).OnlyEnforceIf(z[j]); m.AddBoolOr([o[j].Not(), x[j].Not()]).OnlyEnforceIf(z[j].Not())
        if odd_only is not None and not (odd_only >> j) & 1:
            m.Add(o[j] == 0)
    cnt = [0]
    def cong(vars_, mod, rhs=0):
        if not vars_:
            assert rhs % mod == 0; return
        t = m.NewIntVar(0, 7 * len(vars_) // mod + 2, 't%d' % cnt[0]); cnt[0] += 1
        m.Add(sum(vars_) == mod * t + rhs)
    for s in S: cong([e[j] for j in sup(s, n)], 8)
    pairs = []
    for a, b in itertools.combinations(S, 2):
        if a & b: cong([e[j] for j in sup(a & b, n)], 4); pairs.append(a & b)
    for a, b, c in itertools.combinations(S, 3):
        if a & b & c: cong([o[j] for j in sup(a & b & c, n)], 2)
    for s in S:
        cong([y[j] for j in sup(s, n)], 4)
    for p in pairs:
        cong([z[j] for j in sup(p, n)], 2)
    cong([z[j] for j in range(n)], 2, 1)                     # phi(x) odd
    for w in W:                                              # x in W-perp (d_Z >= 4)
        cong([x[j] for j in sup(w, n)], 2)
    if len(S) <= 13:                                         # exact d_X >= dmin on the coset x+S
        sp = [0]
        for b in S: sp += [q ^ b for q in sp]
        for sv in sp:
            m.Add(sum(x[j] for j in range(n) if not (sv >> j) & 1) +
                  sum(1 - x[j] for j in range(n) if (sv >> j) & 1) >= dmin)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_workers = 4
    t0 = time.time(); cuts = 0
    while True:
        st = solver.Solve(m)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            return {'status': solver.StatusName(st), 'cuts': cuts, 'time': time.time() - t0, 'W': len(W)}
        xv = sum(1 << j for j in range(n) if solver.Value(x[j]))
        ev = [solver.Value(e[j]) for j in range(n)]
        if spanS != [0] or not S:
            dx = min(wt(xv ^ s) for s in spanS)
        else:
            dx = None
        if dx is not None and dx >= dmin:
            return {'status': 'FOUND', 'x': xv, 'e': ev, 'dx_coset': dx, 'S': S, 'W': len(W)}
        # nogood: exclude this x coset representative's low-weight equivalents: forbid x == xv
        lits = [x[j] if not (xv >> j) & 1 else x[j].Not() for j in range(n)]
        m.AddBoolOr(lits); cuts += 1
        if cuts >= max_cuts or time.time() - t0 > time_limit:
            return {'status': 'cut-limit', 'cuts': cuts, 'time': time.time() - t0}

if __name__ == '__main__':
    # micro-validation on solved benchmarks (Lock 5): [[15,1,3]] must be FOUND at dmin=3 and
    # rejected at dmin=4 (d_Z = 3 kills it through W); [[7,1,3]] has no T-type solution with d>=3?
    import json
    rm = json.load(open(_KIT_ROOT + '/replay_data/baselines/rm15.json'))
    S15 = [vec(r) for r in rm['HX']]
    for dmin in (3, 4):
        t = time.time(); r = search(S15, 15, dmin=dmin, time_limit=10)
        print('[[15,1,3]] dmin', dmin, r['status'], 'W', r.get('W'), '%.2fs' % (time.time() - t))
    st = [vec(r) for r in [[3,4,5,6],[1,2,5,6],[0,2,4,6]]]
    t = time.time(); r = search(st, 7, dmin=3, time_limit=10)
    print('[[7,1,3]] dmin 3', r['status'], '%.2fs' % (time.time() - t))
    # 6.6.6 colour code [[18,4,4]]: rows weight 6 <= 11 => theorem says no T-type logical
    L = 3; idx = {}
    A = lambda i, j: idx.setdefault(('A', i % L, j % L), len(idx))
    B = lambda i, j: idx.setdefault(('B', i % L, j % L), len(idx))
    for i in range(L):
        for j in range(L): A(i, j); B(i, j)
    hexes = [vec([A(i,j),B(i,j),A(i+1,j),B(i+1,j-1),A(i+1,j-1),B(i,j-1)]) for i in range(L) for j in range(L)]
    t = time.time(); r = search(hexes, 18, dmin=4, time_limit=10)
    print('[[18,4,4]] dmin 4', r['status'], '%.2fs' % (time.time() - t))
