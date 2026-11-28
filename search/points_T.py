"""Projective-point formulation (columns as points of F2^N) of the exact signed-T problem.
Choose a set R of distinct nonzero points (columns of H_X), exponents eps: R -> Z8, logical x: R->F2:
  row r = coordinate functional c -> c_r ; weight(row r) = #{c in R : c_r = 1} <= wmax
  exact preservation of V = S + <x> by diag(omega^{sum eps x}) (all congruences exact)
  phi(x) odd (T-type => non-Clifford); d_X >= dmin over all 2^N functionals; d_Z >= dmin via
  collinear-triple relations (weight-3 dual words) when dmin = 4.
Equal columns are merged WLOG under d_Z >= 3 (Lean: Aligned.factors_through_columns)."""
import itertools, sys, time, json
from ortools.sat.python import cp_model

def run(N, wmax, dmin=4, tl=600, workers=4, min_rows_used=None, seed=0, sym=True, oddcap=False):
    pts = [c for c in range(1, 2 ** N) if (not oddcap) or bin(c).count('1') % 2]
    bit = lambda c, r: (c >> r) & 1
    m = cp_model.CpModel()
    sel = {c: m.NewBoolVar('s%d' % c) for c in pts}
    e = {c: m.NewIntVar(0, 7, 'e%d' % c) for c in pts}
    o = {c: m.NewBoolVar('o%d' % c) for c in pts}
    h = {c: m.NewIntVar(0, 3, 'h%d' % c) for c in pts}
    x = {c: m.NewBoolVar('x%d' % c) for c in pts}
    y = {c: m.NewIntVar(0, 7, 'y%d' % c) for c in pts}
    z = {c: m.NewBoolVar('z%d' % c) for c in pts}
    for c in pts:
        m.Add(e[c] == 2 * h[c] + o[c])
        m.Add(e[c] == 0).OnlyEnforceIf(sel[c].Not())
        m.AddImplication(x[c], sel[c])
        m.Add(y[c] == e[c]).OnlyEnforceIf(x[c]); m.Add(y[c] == 0).OnlyEnforceIf(x[c].Not())
        m.AddBoolAnd([o[c], x[c]]).OnlyEnforceIf(z[c]); m.AddBoolOr([o[c].Not(), x[c].Not()]).OnlyEnforceIf(z[c].Not())
    k = [0]
    def cong(vs, mod, rhs=0):
        t = m.NewIntVar(0, 8 * len(vs), 't%d' % k[0]); k[0] += 1
        m.Add(sum(vs) == mod * t + rhs)
    for r in range(N):
        m.Add(sum(sel[c] for c in pts if bit(c, r)) <= wmax)
        cong([e[c] for c in pts if bit(c, r)], 8)
        cong([y[c] for c in pts if bit(c, r)], 4)
    for r, s in itertools.combinations(range(N), 2):
        cong([e[c] for c in pts if bit(c, r) and bit(c, s)], 4)
        cong([z[c] for c in pts if bit(c, r) and bit(c, s)], 2)
    for r, s, t in itertools.combinations(range(N), 3):
        cong([o[c] for c in pts if bit(c, r) and bit(c, s) and bit(c, t)], 2)
    cong([z[c] for c in pts], 2, 1)
    if dmin >= 4:
        for a, b in itertools.combinations(pts, 2):
            c = a ^ b
            if c > b and c in sel:
                both = [sel[a], sel[b], sel[c]]
                p = m.NewIntVar(0, 1, 'p%d' % k[0]); k[0] += 1
                m.Add(x[a] + x[b] + x[c] == 2 * p).OnlyEnforceIf(both)
    for l in range(2 ** N):   # all linear functionals (= all elements of S)
        m.Add(sum(x[c] for c in pts if not bin(c & l).count('1') % 2) +
              sum(sel[c] - x[c] for c in pts if bin(c & l).count('1') % 2) >= dmin)
    if min_rows_used:
        for r in range(N):
            m.Add(sum(sel[c] for c in pts if bit(c, r)) >= 1)
    if sym:   # mild symmetry breaking: row weights non-increasing
        ws = [sum(sel[c] for c in pts if bit(c, r)) for r in range(N)]
        for r in range(N - 1): m.Add(ws[r] >= ws[r + 1])
    sv = cp_model.CpSolver()
    sv.parameters.max_time_in_seconds = tl
    sv.parameters.num_workers = workers
    sv.parameters.random_seed = seed
    t0 = time.time()
    st = sv.Solve(m)
    out = dict(N=N, wmax=wmax, dmin=dmin, status=sv.StatusName(st), time=round(time.time() - t0, 1))
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        R = [c for c in pts if sv.Value(sel[c])]
        out['points'] = R
        out['eps'] = [sv.Value(e[c]) for c in R]
        out['x'] = [sv.Value(x[c]) for c in R]
    return out

if __name__ == '__main__':
    N, wmax, dmin = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    tl = float(sys.argv[4]) if len(sys.argv) > 4 else 600
    oddcap = len(sys.argv) > 5 and sys.argv[5] == 'oddcap'
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 4
    r = run(N, wmax, dmin, tl, oddcap=oddcap, workers=workers)
    print(json.dumps(r))
