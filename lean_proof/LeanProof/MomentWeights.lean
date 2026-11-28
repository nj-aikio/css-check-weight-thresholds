import LeanProof.ColumnReduction

namespace Aligned
variable {γ : Type*}

/-- Cutting an octad by a coordinate gives zero, four, or eight points. This
uses only the moment equations and distinctness of the points. -/
theorem octad_slice {P : Finset (γ → F)} (moments : Moments P) (size : P.card = 8)
    (i : γ) : (P.filter fun p => p i = 1).card = 0 ∨
      (P.filter fun p => p i = 1).card = 4 ∨ (P.filter fun p => p i = 1).card = 8 := by
  classical
  let A := P.filter fun p => p i = 1
  let B := P.filter fun p => p i = 0
  have comp (p : γ → F) : (¬ p i = 1) ↔ p i = 0 := by
    rcases binary_cases (p i) with h | h <;> simp [h]
  have parts := Finset.card_filter_add_card_filter_not (s := P) (fun p => p i = 1)
  simp_rw [comp] at parts
  change A.card + B.card = P.card at parts
  change A.card = 0 ∨ A.card = 4 ∨ A.card = 8
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · have a := slice_four moments i ha
      have b := slice_four moments i hb
      change 4 ≤ A.card at a
      change 4 ≤ B.card at b
      omega
    · have : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)
      omega
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ha))

theorem zero_or_eight_below_ten {P : Finset (γ → F)} (moments : Moments P)
    (size : P.card ≤ 9) : P.card = 0 ∨ P.card = 8 := by
  by_cases h : P.Nonempty
  · have hm := eight_le_card_of_moments h moments
    have he := (ZMod.natCast_eq_zero_iff P.card 2).mp moments.1
    omega
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h))

end Aligned
