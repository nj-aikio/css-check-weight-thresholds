import LeanProof.AlignedEleven
import LeanProof.PhaseCCZ

namespace LeanProof.Phase.CSSBridge
open ComplexModel

/-- Every Clifford-correctable product of T powers at the stated threshold
coincides on the computational support with a physical diagonal that conjugates
Paulis to Paulis in both directions. -/
theorem corrected_T_eleven {n} (C : CSS.Code n) (e : Fin n → ZMod 8)
    (gate : corrected C e) {γ : Type} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (rows i) ≤ 11) :
    ∃ f : CSS.Word n → ZMod 8, (∀ x ∈ C.V, f x = CSS.phase e x) ∧
    CSS.Clifford.TransportsPaulis f ∧ CSS.Clifford.TransportsPaulis (fun x => -f x) := by
  apply CSS.Clifford.physical_extension
  intro x hx y hy z hz
  rw [sum_active]
  apply Aligned.css_aligned_eleven C rows span (active e) distance weight _ x y z hx hy hz
  intro i a ha b hb
  rw [← sum_active]
  apply mixed_moment C e gate _ _ _ _ ha hb
  rw [span]
  exact Submodule.subset_span ⟨i,rfl⟩

/-- The uncorrected aligned CCZ product acts identically on every complex
code vector, whenever some joint physical Clifford restores the code. -/
theorem corrected_CCZ_eleven {n} (C : CSS.Code n) (J : Finset (Fin n))
    (gate : correctedCCZ C J) {γ : Type} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (rows i) ≤ 11)
    (ψ : Ket (Sites n)) (hψ : css (threeSpace C.S) (threeSpace C.V) ψ) :
    diagonal (cczPhase (alignedTriples J)) ψ = ψ := by
  apply identity_of_full_moment C J _ ψ hψ
  intro x hx y hy z hz
  apply Aligned.css_aligned_eleven C rows span J distance weight _ x y z hx hy hz
  intro i a ha b hb
  apply mixed_ccz C J gate _ _ _ _ ha hb
  rw [span]
  exact Submodule.subset_span ⟨i,rfl⟩

end LeanProof.Phase.CSSBridge
