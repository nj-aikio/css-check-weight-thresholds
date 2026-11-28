# Extended formalization and witness search outputs

Everything here is reproducible with `python -B replay_breakthrough.py` from the repository root.
The original 28/28 replay (`replay_all.py`) passes unchanged (`replay_all.log`).

## Frozen certifier
* `../verify_frontier_code.py`, SHA-256 in `VERIFIER_FROZEN.sha256`
  (`19e1c551ed73f8b75f3caf6b6935df61084dd28e5eecb9150ba356644975e1b1`). Written and frozen
  (chmod a-w) before any search; it was never edited afterwards. Pure integers and bitsets.
  Exhaustive distance test below the claimed bound, exact mod-8 Moebius preservation test,
  indecomposability of (S, V), exact logical non-Clifford test.
* Baseline gate (`baseline_gate.txt`, inputs in `baselines/`). Every verdict matches expectation:
  - Steane [[7,1,3]] and [[15,1,3]] REJECTED at d_min = 4. [[15,1,3]] CERTIFIED at d_min = 3
    (logical T), and 3 x [[15,1,3]] aligned CCZ CERTIFIED at d_min = 3.
  - 6.6.6 colour code [[18,4,4]], w_X = 6: CERTIFIED as a non-Pauli level-2 gate.
  - [[90,3,14/3]] S3 witness: REJECTED (d_Z = 3, direct sum).
  - All 7 WJS d_Z >= 4 representatives (indices 1, 2, 3, 4, 8, 17, 47): CERTIFIED with w_X = 26,
    24, 26, 24, 24, 24, 24. The exact recomputed d_Z values equal the published ones. Indices 1, 3,
    17 and 47 need physical S-power/CZ corrections, found by an exact Z/8 solve
    (`../solve_correction.py`).

## Lean (all-level local step)
`lake build` (2192 jobs, pinned Mathlib via `lake-manifest.json`) and
`lake env lean -DwarningAsError=true Audit.lean` both pass (`lean_audit.log`):
2170 project declarations (previously 1943), 1356 theorems (previously 1197), and 28,839
transitive declarations rechecked in a fresh kernel. Axioms: propext, Classical.choice,
Quot.sound only. No sorry, no native_decide, no new axiom.

New modules:
* `LeanProof/LowWeight.lean` (Std only)
  - `low_weight`: every nonzero word of RM(n-k, n) of weight < 3 * 2^(k-1) has weight 2^k and
    ternary-closed support (it is an affine k-flat), for every n and k. This is an elementary
    Plotkin induction; Kasami–Tokura is not used.
  - `dual_low_weight`: the level-m local step for every m.
  - `sharp_threshold`: for every m >= 2 there is a non-flat of weight exactly 3 * 2^(m-1).
  - `min_weight`, `rm_monomials` and `dual_of_monomials` (monomial expansion of RM words).
* `LeanProof/LevelBridge.lean` (Mathlib)
  - `moment_flat`: a Finset of points of F_2^n with vanishing moments of order < m and fewer
    than 3 * 2^(m-1) points is empty or an affine m-flat.
  - `reduced_row_level`: the physical CSS-row version, i.e. the level-m analogue of
    `CSS.Chart.reduced_row_flat` without the chart.

Not done: the global step for m >= 4 (classification of projective 2^m-divisible codes generated
by m-flats, plus the level-m pinning and phase bridge). The paper says so explicitly.

## Bounded witness searches
No witness below the known frontier was found. One new exactly certified instance sits at the
frontier:
* `witness_cubic_L4_w12_ccz.json` and `witness_cubic_L4_w12_verify.txt`: three blocks of
  [[384, 3]], exact d_Z = 4, d_X >= 5 (exhaustive; true value larger), w_X = 12, w_Z = 4. They
  are indecomposable 3D toric codes on the 4^3 cubic torus with doubled edge qubits tied by
  weight-2 ZZ checks. The disjoint matched CCZ (384 triples) is exactly code-preserving, with 6
  logical CCZ terms (non-Clifford). Frozen-verifier verdict: CERTIFIED. This equals the
  Vasmer–Browne bulk weight 12; it does not beat it.

Exact decisions (Smith form over Z/8; a "no" covers every T-power pattern):
* `cyclic_scan_*.json`, `cyclic_33_63.log`: cyclic codes, all odd n <= 61 (the n = 63 run was stopped
  unfinished), generator weight <= 15,
  V a cyclic extension inside the d_Z >= 4 envelope. No admissible exponent vector.
* `quadric_scan.json`: 68 quadric-supported codes in AG(m,2), m = 5, 6, 7, rows given by
  hyperplane sections of at most 15 points, V = RM(r) restrictions. No admissible exponent vector.
  `quadric_scan_cz.json` repeats the scan (m = 5, 6) with physical CZ corrections on all pairs inside
  stabilizer supports: again no admissible correction.
* `wjs_lowweight_decide.json`: the WJS spans of stabilizer words of weight <= 12..15. These are
  empty, forced to V = S, or have provably no T-power pattern.

Solver-reported results (CP-SAT, OR-Tools 9.15; INFEASIBLE is solver-reported, not a certificate):
* Cubic 3-torus, triples on monotone cube paths: w_X <= 11 INFEASIBLE at L = 3 and L = 4, and
  w_X = 12 found immediately. In the translation-invariant subfamily the exact F2 solution space
  (dim 8) consists of Serre diagonals only, all with w_X = 12.
* Diamond lattice, smallest torus: path triples need w_X = 24 (<= 16 INFEASIBLE).
* Signed-T CP-SAT on prisms over the 6.6.6 lattice and on cyclic joins C4*C4 and C4*C6:
  INFEASIBLE; C6*C6 UNKNOWN after 1500 s.
* Point-configuration model (columns as points of F_2^N): N = 4 at w_X <= 11 and N = 5 at w_X <= 12
  INFEASIBLE, both in the general model and in the odd-weight-cap model. N = 6, 7 at w_X <= 12 and <= 15
  UNKNOWN after 20-30 min each (`batch_points.log`).
* Cubic L = 3 with all 33,696 in-cube edge triples as candidates, w_X <= 11: UNKNOWN after 3000 s.

Paper-level (not formalized) count, written into `paper.tex`: on an L1 x L2 x L3 cubic torus,
a matched CCZ whose logical form is 1 on all six orderings of (dx, dy, dz) needs >= 6V triples.
So some vertex star has weight >= 12.
