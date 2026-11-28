import LeanProof.Bilinear
import LeanProof.Matching
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace LeanProof.MatchedRanks

abbrev F := ZMod 2
abbrev Word (t : ℕ) := Fin t → F

/-- The i-th column is the evaluation functional on the row span. -/
def column {t : ℕ} (B : Submodule F (Word t)) (i : Fin t) : Module.Dual F B :=
  (LinearMap.proj i).comp B.subtype

/-- Binary masks of size one, two, or three cannot annihilate all rows.
Equivalently the coordinate functionals are distinct, nonzero and sum-free.
The possibly repeated indices in the last condition absorb size one. -/
structure Cap {t : ℕ} (B : Submodule F (Word t)) : Prop where
  distinct : Function.Injective (column B)
  sumFree : ∀ i j k, column B i + column B j ≠ column B k

private def double {t : ℕ} (B : Submodule F (Word t)) (p : Fin t) :
    Fin t ⊕ Fin t → Module.Dual F B := Sum.elim (column B) (fun i => column B i + column B p)

private instance finiteDual {t : ℕ} (B : Submodule F (Word t)) : Finite (Module.Dual F B) :=
  Finite.of_injective (fun g : Module.Dual F B => (g : B → F)) DFunLike.coe_injective

private theorem double_inj {t : ℕ} (B : Submodule F (Word t)) (h : Cap B) (p : Fin t) :
    Function.Injective (double B p) := by
    intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (h.distinct eq)
      | inr j => exact False.elim (h.sumFree j p i eq.symm)
    | inr i =>
      cases j with
      | inl j => exact False.elim (h.sumFree i p j eq)
      | inr j => exact congrArg Sum.inr (h.distinct (add_right_cancel eq))
theorem cap_rank_bound {t : ℕ} (B : Submodule F (Word t)) (h : Cap B) (p : Fin t) :
    2 * t ≤ 2 ^ Module.finrank F B := by
  classical
  letI := Fintype.ofFinite (Module.Dual F B)
  have bound := Fintype.card_le_of_injective (double B p) (double_inj B h p)
  rw [Module.card_eq_pow_finrank (K := F) (V := Module.Dual F B),
    Subspace.dual_finrank_eq, ZMod.card] at bound
  simpa [two_mul] using bound

/-- Orthogonality, the short-column-dependence conditions and the maximum
row support size imply the octad and the two rank-four conclusions. -/
theorem matched_rank_eight {t : ℕ} (B C : Submodule F (Word t))
    (hB : Cap B) (hC : Cap C)
    (orth : ∀ b ∈ B, ∀ c ∈ C, ∑ j, b j * c j = 0) (small : t ≤ 9) :
    t = 0 ∨ (t = 8 ∧ Module.finrank F B = 4 ∧ Module.finrank F C = 4) := by
  by_cases empty : t = 0
  · exact Or.inl empty
  let p : Fin t := ⟨0, by omega⟩
  exact LeanProof.Matching.local_rank_squeeze small (LeanProof.Bilinear.orthogonal_rank_bound B C orth)
    (cap_rank_bound B hB p) (cap_rank_bound C hC p)

def wt {t : ℕ} (v : Word t) : ℕ := ∑ i, (v i).val

private theorem binary_cases : ∀ a : F, a = 0 ∨ a = 1 := by decide
private theorem binary_complement : ∀ a : F, a.val + (a + 1).val = 1 := by decide
private theorem binary_weights : ∀ a b : F, (a + b).val + 2 * (a*b).val = a.val + b.val := by decide

theorem weight_add_overlap {t : ℕ} (u v : Word t) :
    wt (u + v) + 2 * wt (u * v) = wt u + wt v := by
  unfold wt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => binary_weights _ _

theorem parity_weight {t : ℕ} (u : Word t) : (∑ j, u j) = 0 ↔ Even (wt u) := by
  simpa [wt] using (ZMod.natCast_eq_zero_iff_even (n := ∑ j, (u j).val))

/-- A cap saturating the rank-four count has only weights 0,4,8. To count a
mixed word, translate the columns once by a zero coordinate and once by a one
coordinate. Both double lists enumerate the same dual space. -/
theorem cap_octad_weights {B : Submodule F (Word 8)} (cap : Cap B)
    (rankB : Module.finrank F B = 4) (b : B) :
    wt (b : Word 8) = 0 ∨ wt (b : Word 8) = 4 ∨ wt (b : Word 8) = 8 := by
  classical
  letI := Fintype.ofFinite (Module.Dual F B)
  have total (p : Fin 8) :
      (∑ f : Module.Dual F B, (f b).val) = wt (b : Word 8) + ∑ i, ((b : Word 8) i + b.val p).val := by
    have surj := (Fintype.bijective_iff_injective_and_card (double B p)).mpr
      ⟨double_inj B cap p, by
        rw [Module.card_eq_pow_finrank (K := F) (V := Module.Dual F B), Subspace.dual_finrank_eq,
          rankB, ZMod.card]
        decide⟩
    let e := Equiv.ofBijective _ surj
    rw [← e.sum_comp (fun f => (f b).val), Fintype.sum_sum_type]
    rfl
  by_cases ez : ∃ p, (b : Word 8) p = 0
  · obtain ⟨p, hp⟩ := ez
    by_cases eo : ∃ q, (b : Word 8) q = 1
    · obtain ⟨q, hq⟩ := eo
      have equal := (total p).symm.trans (total q)
      rw [hp, hq] at equal
      simp only [add_zero] at equal
      have complement : wt (b : Word 8) + ∑ i, (b.val i + 1).val = 8 := by
        unfold wt
        rw [← Finset.sum_add_distrib]
        simp [binary_complement]
      change wt (b : Word 8) + wt (b : Word 8) = _ at equal
      exact Or.inr (Or.inl (by omega))
    · have allZero (j : Fin 8) : b.val j = 0 := (binary_cases _).resolve_right fun h => eo ⟨j,h⟩
      exact Or.inl (by simp [wt, allZero])
  · have allOne (j : Fin 8) : b.val j = 1 := (binary_cases _).resolve_left fun h => ez ⟨j,h⟩
    exact Or.inr (Or.inr (by simp [wt, allOne, show (1 : F).val = 1 by decide]))

theorem cap_octad_self_orthogonal {B : Submodule F (Word 8)} (cap : Cap B)
    (rankB : Module.finrank F B = 4) (u : Word 8) (hu : u ∈ B) (v : Word 8) (hv : v ∈ B) :
    ∑ j, u j * v j = 0 := by
  have four (x : Word 8) (hx : x ∈ B) : 4 ∣ wt x := by
    have casesW : wt x = 0 ∨ wt x = 4 ∨ wt x = 8 := cap_octad_weights cap rankB ⟨x,hx⟩
    omega
  have wu := four u hu
  have wv := four v hv
  have ws := four (u+v) (B.add_mem hu hv)
  have sumID : wt (u+v) + 2 * ∑ j, (u j * v j).val = wt u + wt v := weight_add_overlap u v
  have even : Even (∑ j, (u j*v j).val) := by
    rw [even_iff_two_dvd]
    omega
  simpa using ZMod.natCast_eq_zero_iff_even.mpr even

theorem matched_local_equal {t : ℕ} (B C : Submodule F (Word t))
    (hB : Cap B) (hC : Cap C)
    (orth : ∀ b ∈ B, ∀ c ∈ C, ∑ j, b j * c j = 0) (small : t ≤ 9) (nt : t ≠ 0) :
    B = C ∧ ∀ x, (∀ b ∈ B, ∑ j, x j * b j = 0) ↔ x ∈ B := by
  obtain ⟨et,rb,rc⟩ := (matched_rank_eight B C hB hC orth small).resolve_left nt
  subst t
  have self := cap_octad_self_orthogonal hB rb
  have half : 2 * Module.finrank F B = 8 := by omega
  refine ⟨(LeanProof.Bilinear.complementary_rows_equal B C half (rc.trans rb.symm)
    self (fun c hc b hb => by simpa only [mul_comm] using orth b hb c hc)).symm, ?_⟩
  exact LeanProof.Bilinear.orthogonal_iff_mem B half self

end LeanProof.MatchedRanks
