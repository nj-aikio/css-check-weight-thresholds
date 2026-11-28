# Check-Weight Thresholds for Transversal Diagonal Gates in CSS Codes

**Author:** Antton Aikio ([`nj-aikio`](https://github.com/nj-aikio))  
**Paper:** [`paper.pdf`](paper.pdf) (9 pages, [`paper.tex`](paper.tex)) · **One-Page Brief:** [`summary_1page.pdf`](summary_1page.pdf) ([`summary_1page.tex`](summary_1page.tex))  
**Verification:** Lean 4.28.0 (`2,170` declarations, `1,356` theorems, `28,839` transitive declarations, zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]` only)

---

## Summary of Main Theorems ($d_Z \ge 4$)

| Gate / Circuit Model | Extra Hypotheses | Proved Threshold | Primary Lean Declaration |
| :--- | :--- | :--- | :--- |
| Corrected aligned $T^e$ or 3-copy $\mathrm{CCZ}$ | Arbitrary Clifford correction $C$ | $w_X \le 11 \implies$ logical Clifford | `LeanProof.Phase.CSSBridge.corrected_T_logical_eleven` |
| Bare matched $\mathrm{CCZ}$ (3 blocks) | Column-indep. $\le 3$; Clifford $C$ | $w_X \le 9 \implies$ bare layer acts as $I$ | `LeanProof.MatchedPhysical.matched_CCZ_identity` |
| Exact uniform $T^{\otimes n}$ | No correction; non-Clifford | Forces $w_X \ge 16$ | `LeanProof.Phase.CSSBridge.uniform_T_sixteen` |
| Exact level-2 $S^e$ / aligned $CZ$ | No correction | $w_X \le 5 \implies$ Pauli / $I$ (sharp at $6$) | `LeanProof.Phase.LevelTwo.exact_S_five` |
| Exact uniform $S^{\otimes n}$ | No correction; non-Pauli | Forces $w_X \ge 8$ | `LeanProof.Phase.LevelTwo.uniform_S_eight` |
| Local reduced row (any level $m \ge 2$) | Order-$m$ mixed derivatives vanish | $\|P\| < 3 \cdot 2^{m-1} \implies m\text{-flat}$ (sharp) | `LeanProof.LevelBridge.reduced_row_level` |

**Open gaps stated explicitly:**
- Sharpness at $w_X = 12$ for a single-block aligned code remains open after bounded exact/CP-SAT searches.
- For $m \ge 4$, `LowWeight.lean` and `LevelBridge.lean` prove the **local step** in Lean without invoking Kasami–Tokura, while the **global** projective $2^m$-divisible classification and level-$m$ pinning remain unverified (`Remark 5.2` in `paper.pdf`).
- Literature priority for the numerical thresholds (`11/9/16`) remains open (`literature-audit.txt`).

---

## Quick Verification

```bash
# 1. Build Lean 4.28.0 proof library, run kernel axiom audit, and replay finite checks
python3 -B replay_all.py

# 2. Verify frozen exact certifier, 14 baselines, w_X=12 cubic-torus CCZ witness, & Lean audit
python3 -B replay_breakthrough.py

# 3. Compile manuscript PDF (if Tectonic is installed)
tectonic paper.tex
```

*(Note: `replay_breakthrough.py` cleanly skips CP-SAT sweeps if `ortools` is not installed.)*

---

## Repository Structure

- `lean_proof/` — Complete Lean 4.28.0 library (`LeanProof.lean`, `LeanProof/*.lean`, `Audit.lean`, `Statements.lean`, pinned `lean-toolchain` and `lake-manifest.json`).
- `verify_frontier_code.py` — Immutable exact integer/bitset CSS certifier (SHA-256 `19e1c551ed73f8b75f3caf6b6935df61084dd28e5eecb9150ba356644975e1b1`).
- `replay_data/` — Original `28/28` exact finite checks and counterexample probes.
- `witness_search/` — Published Wills–Jain–Singh $d_Z \ge 4$ code screening (`optimal w_X = 24, 26`).
- `outputs_breakthrough/` — Certified baselines and `witness_cubic_L4_w12_ccz.json` (`[[384,3]]` 3D toric blocks at $w_X = 12, d_Z = 4$).
- `kernel-statements.txt`, `verification.txt`, `verification_breakthrough.txt`, `literature-audit.txt` — Captured declarations, kernel outputs, and literature audit.

---

## Disclosure

AI-assisted coding and theorem-proving tools were used during proof search, finite verification, and Lean formalization. Every formal theorem is independently checked by the Lean 4.28.0 kernel with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and all finite witnesses are verified by exact deterministic integer/binary arithmetic.
