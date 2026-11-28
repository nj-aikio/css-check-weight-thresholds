import LeanProof.LevelTwo
import LeanProof.AlignedFive

namespace LeanProof.Phase.LevelTwo

open CSSBridge ComplexModel

/-- Exact powers of S at Z distance four and maximum X-check weight five
agree on all complex code vectors with one physical diagonal Pauli. -/
theorem exact_S_five {n} (C : CSS.Code n) (e : Fin n → ZMod 4) (gate : ExactPowers C e)
    {γ : Type} (row : γ → CSS.Word n) (span : C.S = Submodule.span (ZMod 2) (Set.range row))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (row i) ≤ 5) :
    ∃ p : Pauli (Fin n), p.shift = zero ∧ ∀ ψ : Ket (Fin n), css (space C.S) (space C.V) ψ →
      diagonal (exponent (powers e)) ψ = pauli p ψ := by
  apply physical_pauli_of_pairs
  intro x hx y hy
  apply Aligned.css_aligned_five C row span (active e) distance weight _ x y hx hy
  intro i z hz
  apply exact_mixed_pair C e gate _ _ _ hz
  rw [span]; exact Submodule.subset_span ⟨i,rfl⟩

/-- Exact aligned CZ at the same threshold is the identity on the two-block CSS code. -/
theorem exact_CZ_five {n} (C : CSS.Code n) (J : Finset (Fin n)) (gate : ExactCZ C J)
    {γ : Type} (row : γ → CSS.Word n) (span : C.S = Submodule.span (ZMod 2) (Set.range row))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (row i) ≤ 5)
    (ψ : Ket (TwoSites n)) (hψ : css (twoSpace C.S) (twoSpace C.V) ψ) :
    diagonal (fun x => (cz J x).val) ψ = ψ := by
  apply CZ_identity_of_pairs C J _ ψ hψ
  intro x hx y hy
  apply Aligned.css_aligned_five C row span J distance weight _ x y hx hy
  intro i z hz
  apply exact_CZ_mixed_pair C J gate _ _ _ hz
  rw [span]; exact Submodule.subset_span ⟨i,rfl⟩

end LeanProof.Phase.LevelTwo
