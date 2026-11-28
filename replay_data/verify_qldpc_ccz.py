"""Frozen CSS distance and physical-gate verifier. Supports are zero-indexed.

Usage: python verify_qldpc_ccz.py input.json [--baseline cube8|rm15]
       [--solver auto|cp-sat|highs] [--output report.json]
Input fields: n, HX, HZ, gate, optionally XL and ZL. A supplied ZL must be
dual to XL. Signed_T exponents are integers in units of pi/4. CCZ triples
index three identical code blocks, intra_CCZ triples index one block.
Optional gate.block_XL gives a separate quotient basis for each block.
Only matchings of physical triples qualify as transversal. A matching of
logical cubic terms is required for the clean CCZ profile.

Optional distance_hints.X (or .Z) accepts witnesses (logical supports)
and dual_checks (pairs [dual_basis_index, equivalent_dual_support]).
Every hint is algebraically validated. Distances are found using bounded
integer feasibility queries and explicit witnesses. No timeout is imposed.
"""
import argparse
import hashlib
import itertools
import json
import platform
import sys
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def support(mask):
    result = []
    while mask:
        bit = mask & -mask
        result.append(bit.bit_length() - 1)
        mask ^= bit
    return result


def read_row(indices, n):
    require(isinstance(indices, list), "support must be a list")
    value = 0
    for i in indices:
        require(type(i) is int and 0 <= i < n, "coordinate outside block")
        require(not value & (1 << i), "duplicate coordinate")
        value |= 1 << i
    return value


def read_rows(rows, n):
    require(isinstance(rows, list), "matrix must be a list of supports")
    return [read_row(row, n) for row in rows]


def parity(mask):
    return mask.bit_count() % 2


def reduce_vector(x, pivots):
    for p in sorted(pivots, reverse=True):
        if (x >> p) & 1:
            x ^= pivots[p]
    return x


def extend(pivots, x):
    remainder = reduce_vector(x, pivots)
    if remainder:
        pivots[remainder.bit_length() - 1] = remainder
    return bool(remainder)


def echelon(rows):
    pivots = {}
    for row in rows:
        extend(pivots, row)
    return pivots


def independent(rows):
    pivots = {}
    return [row for row in rows if extend(pivots, row)]


def kernel(pivots, n):
    for i in range(n):
        if i in pivots:
            continue
        v = 1 << i
        for p in sorted(pivots):
            if parity(pivots[p] & v):
                v |= 1 << p
        yield v


def quotient(checks, stabilizers, n, chosen=None):
    pivots = echelon(stabilizers)
    rank_s = len(pivots)
    h = echelon(checks)
    k = n - len(h) - rank_s
    candidates = kernel(h, n) if chosen is None else read_rows(chosen, n)
    rows = []
    for v in candidates:
        require(all(not parity(v & c) for c in checks), "logical outside kernel")
        if extend(pivots, v):
            rows.append(v)
        else:
            require(chosen is None, "dependent supplied logical basis")
    require(len(rows) == k, "incomplete logical basis")
    return rows


def dual_basis(xs, zs):
    # Simultaneously eliminate pairing columns and carry physical representatives.
    cols = [[sum(parity(x & z) << i for i, x in enumerate(xs)), z] for z in zs]
    for i in range(len(xs)):
        j = next(j for j in range(i, len(cols)) if cols[j][0] & (1 << i))
        cols[i], cols[j] = cols[j], cols[i]
        for j in range(len(cols)):
            if i != j and cols[j][0] & (1 << i):
                cols[j][0] ^= cols[i][0]
                cols[j][1] ^= cols[i][1]
    return [z for _, z in cols]


def is_matching(triples, separate):
    seen = set()
    for t in triples:
        if len(t) != 3:
            return False
        for block, i in enumerate(t):
            key = (block if separate else 0, i)
            if key in seen:
                return False
            seen.add(key)
    return True


def certify_gate(obj, n, hx, hz, xs):
    kind = obj["kind"]
    s = len(hx)
    basis = hx + xs
    terms = {}
    if kind == "signed_T":
        exps = obj["exponents"]
        require(len(exps) == n and all(type(e) is int for e in exps),
                "signed_T requires n integer exponents")
        odd_sites = sum((e % 2) << i for i, e in enumerate(exps))
        for arity, factor in ((1, 1), (2, -2), (3, 4)):
            for indices in itertools.combinations(range(len(basis)), arity):
                overlap = basis[indices[0]]
                for i in indices[1:]:
                    overlap &= basis[i]
                if arity == 3:
                    coeff = 4 * parity(odd_sites & overlap)
                else:
                    coeff = factor * sum(exps[t] for t in support(overlap)) % 8
                if coeff:
                    terms[indices] = coeff
    elif kind in ("intra_CCZ", "CCZ"):
        separate = kind == "CCZ"
        triples = obj.get("triples", [[i, i, i] for i in range(n)] if separate else [])
        require(isinstance(triples, list) and all(isinstance(t, list) and
                len(t) == 3 and all(type(i) is int and 0 <= i < n for i in t)
                for t in triples), "bad physical CCZ triples")
        require(is_matching(triples, separate), "physical CCZs must be disjoint")
        if separate:
            blocks = [xs] * 3
            if "block_XL" in obj:
                require(len(obj["block_XL"]) == 3, "need three logical bases")
                blocks = [quotient(hz, hx, n, b) for b in obj["block_XL"]]
            projections = [
                [sum(((v >> t[b]) & 1) << j for j, t in enumerate(triples))
                 for v in hx + blocks[b]] for b in range(3)]
            tensor = []
            for a, u in enumerate(projections[0]):
                for b, v in enumerate(projections[1]):
                    uv = u & v
                    if uv:
                        for c, w in enumerate(projections[2]):
                            if parity(uv & w):
                                require(min(a, b, c) >= s,
                                        "CCZ phase depends on a stabilizer coefficient")
                                tensor.append([a - s, b - s, c - s])
            require(tensor and is_matching(tensor, True),
                    f"logical CCZ tensor must be a nonempty matching, found {tensor}")
            return {"physical": kind, "action": "CCZ", "trilinear_tensor_ones": tensor,
                    "block_XL": [[support(v) for v in basis_b] for basis_b in blocks],
                    "zero_stabilizer_tensor": True}
        columns = [[j for j, v in enumerate(basis) if (v >> i) & 1] for i in range(n)]
        for a, b, c in triples:
            for indices in itertools.product(columns[a], columns[b], columns[c]):
                # Boolean ANF uses y^2=y and addition modulo 2.
                key = tuple(sorted(set(indices)))
                terms[key] = terms.get(key, 0) ^ 4
        terms = {key: c for key, c in terms.items() if c}
    else:
        raise ValueError(f"unknown gate kind {kind}")
    require(all(min(key) >= s for key in terms), "phase varies inside a logical coset")
    logical = {tuple(i - s for i in key): c for key, c in terms.items()}
    cubes = [key for key in logical if len(key) == 3]
    odd_linear = [key for key, c in logical.items() if len(key) == 1 and c % 2]
    require(all(c % 4 == 0 for key, c in logical.items() if len(key) == 2),
            "residual controlled-S term")
    require((cubes and is_matching(cubes, False) and not odd_linear)
            or (odd_linear and not cubes), "logical phase lacks a clean CCZ or T profile")
    return {"physical": kind, "action": "CCZ" if cubes else "T",
            "phase_units": "pi/4", "phase_terms": [
                {"logical_indices": list(key), "coefficient": c}
                for key, c in sorted(logical.items())], "zero_stabilizer_phase": True}


def select_solver(name):
    if name != "highs":
        try:
            from ortools import __version__
            from ortools.sat.python import cp_model
            return "cp-sat", __version__
        except ImportError:
            if name == "cp-sat":
                raise
    from scipy import __version__
    from scipy.optimize import milp
    return "highs", __version__


def cp_sat(n, equations, k, bound):
    from ortools.sat.python import cp_model
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(n)]
    y = [model.NewBoolVar(f"y{i}") for i in range(k)]
    for row, selector in equations:
        if row:
            literals = [x[i] for i in support(row)]
            if selector is None:
                model.AddBoolXOr([literals[0].Not()] + literals[1:])
            else:
                model.AddBoolXOr(literals + [y[selector].Not()])
        elif selector is not None:
            model.Add(y[selector] == 0)
    model.Add(sum(y) >= 1)
    model.Add(sum(x) <= bound)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    status = solver.Solve(model)
    if status == cp_model.INFEASIBLE:
        return None
    require(status in (cp_model.OPTIMAL, cp_model.FEASIBLE),
            f"CP-SAT returned {solver.StatusName(status)}")
    return sum(int(solver.Value(v)) << i for i, v in enumerate(x))


def highs(n, equations, k, bound):
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import lil_matrix
    width = n + k + len(equations)
    mat = lil_matrix((len(equations) + 2, width), dtype=float)
    ub = np.ones(width)
    lo = np.zeros(mat.shape[0])
    hi = np.zeros(mat.shape[0])
    for r, (row, selector) in enumerate(equations):
        for i in support(row):
            mat[r, i] = 1
        if selector is not None:
            mat[r, n + selector] = -1
        mat[r, n + k + r] = -2
        ub[n + k + r] = row.bit_count() // 2
    mat[-2, n:n+k] = 1
    lo[-2], hi[-2] = 1, k
    mat[-1, :n] = 1
    hi[-1] = bound
    result = milp(np.zeros(width), integrality=np.ones(width),
                  bounds=Bounds(np.zeros(width), ub),
                  constraints=LinearConstraint(mat.tocsc(), lo, hi),
                  options={"mip_rel_gap": 0})
    if result.status == 2:
        return None
    require(result.status == 0 and result.x is not None,
            f"HiGHS did not decide bounded model: {result.message}")
    return sum(round(float(value)) << i for i, value in enumerate(result.x[:n]))


def distance(n, checks, logicals, duals, hints, solver, threshold):
    def check_witness(v):
        require(all(not parity(v & h) for h in checks) and
                any(parity(v & d) for d in duals), "invalid logical distance witness")
    candidates = logicals + read_rows(hints.get("witnesses", []), n)
    for v in candidates:
        check_witness(v)
    witness = min(candidates, key=int.bit_count)
    equations = [(h, None) for h in checks] + [(d, i) for i, d in enumerate(duals)]
    pivots = echelon(checks)
    for i, indices in hints.get("dual_checks", []):
        require(type(i) is int and 0 <= i < len(duals), "bad equivalent dual index")
        d = read_row(indices, n)
        require(reduce_vector(d ^ duals[i], pivots) == 0, "inequivalent dual check")
        equations.append((d, i))
    lower = 0  # no solution at or below this bound
    queries = []
    decide = cp_sat if solver == "cp-sat" else highs
    # The first call explicitly tests the target when the witness permits it.
    next_bound = min(threshold - 1, witness.bit_count() - 1)
    while True:
        v = decide(n, equations, len(duals), next_bound)
        if v is None:
            lower = next_bound
            queries.append({"at_most": next_bound, "status": "INFEASIBLE"})
        else:
            check_witness(v)
            require(v.bit_count() <= next_bound, "solver returned overweight witness")
            witness = v
            queries.append({"at_most": next_bound, "status": "FEASIBLE",
                            "witness": support(v)})
        if lower + 1 >= witness.bit_count():
            break
        next_bound = (lower + witness.bit_count()) // 2
    return {"exact": witness.bit_count(), "witness": support(witness),
            "bounded_integer_feasibility": queries}


def verify(data, profile, solver_name):
    n = data["n"]
    require(type(n) is int and 0 < n <= 256, "n outside supported mission bound")
    hx, hz = (read_rows(data[name], n) for name in ("HX", "HZ"))
    require(all(not parity(x & z) for x in hx for z in hz), "CSS commutation failure")
    rx, rz = len(echelon(hx)), len(echelon(hz))
    k = n - rx - rz
    combined = hx + hz
    max_row = max((v.bit_count() for v in combined), default=0)
    columns = [sum((v >> i) & 1 for v in combined) for i in range(n)]
    max_col = max(columns)
    require(max_row <= 8 and max_col <= 8, f"weight violation row={max_row}, col={max_col}")
    if profile:
        expected = {"rm15": (15, 1, 7, 3, "T"), "cube8": (8, 3, 4, 2, "CCZ")}[profile]
        require((n, k) == expected[:2], "incorrect baseline n or k")
    else:
        require(k >= 3, "k below mission threshold")
    xs = quotient(hz, hx, n, data.get("XL"))
    zs = quotient(hx, hz, n, data.get("ZL"))
    if "ZL" not in data:
        zs = dual_basis(xs, zs)
    require(all(parity(x & z) == (i == j) for i, x in enumerate(xs)
                for j, z in enumerate(zs)), "logical bases not dual")
    gate = certify_gate(data["gate"], n, independent(hx), hz, xs)
    solver, version = select_solver(solver_name)
    hints = data.get("distance_hints", {})
    dx = distance(n, hz, xs, zs, hints.get("X", {}), solver, expected[2] if profile else 6)
    dz = distance(n, hx, zs, xs, hints.get("Z", {}), solver, expected[3] if profile else 6)
    if profile:
        passed = (dx["exact"], dz["exact"], gate["action"]) == expected[2:]
    else:
        passed = min(dx["exact"], dz["exact"]) >= 6
    return {"passed": passed, "profile": profile or "mission", "n": n, "k": k,
            "rank_HX": rx, "rank_HZ": rz, "CSS_orthogonal": True,
            "max_row_weight": max_row, "max_combined_column_weight": max_col,
            "XL": list(map(support, xs)), "ZL": list(map(support, zs)),
            "gate": gate, "distance_X": dx, "distance_Z": dz,
            "solver": solver, "solver_package_version": version}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--baseline", choices=("rm15", "cube8"))
    parser.add_argument("--solver", choices=("auto", "cp-sat", "highs"), default="auto")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    raw = args.input.read_bytes()
    report = verify(json.loads(raw), args.baseline, args.solver)
    report.update(input_sha256=digest(raw), verifier_sha256=digest(Path(__file__).read_bytes()),
                  python=platform.python_version())
    encoded = json.dumps(report, indent=2)
    if args.output:
        args.output.write_text(encoded + "\n", encoding="utf-8")
    print(encoded)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, ImportError) as exc:
        sys.exit(f"Verification failed: {exc}")
