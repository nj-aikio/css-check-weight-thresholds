import LeanProof.ComplexExtension
import LeanProof.LogicalRestriction
import LeanProof.Uniform

namespace LeanProof.Phase.CSSBridge
open ComplexModel LogicalRestriction

/-- The corrected operation is a logical Clifford on the entire complex CSS
    code. Both the hypothesis and the logical conclusion use Pauli central
    phases in {1,i,-1,-i}. The correction itself may mix all coordinates. -/
theorem corrected_T_logical_eleven {n} (C : CSS.Code n) (e : Fin n → ZMod 8)
    (K : Ket (Fin n) ≃ₗ[ℂ] Ket (Fin n))
    (clifford : ∀ p : StandardPauli (Fin n), ∃ q : StandardPauli (Fin n),
      ∀ ψ, K (stdAct q ψ) = stdAct p (K ψ))
    (returns : ∀ ψ, css (space C.S) (space C.V) ψ ↔
      css (space C.S) (space C.V) (K (diagonal (exponent e) ψ)))
    {γ : Type} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (rows i) ≤ 11) :
    LogicalClifford (css (space C.S) (space C.V)) stdAct
      (fun ψ => K (diagonal (exponent e) ψ)) := by
  let code := css (space C.S) (space C.V)
  have Kback := extended_pullback K clifford
  obtain ⟨f, agrees, back, _⟩ := complex_extension_eleven C e ⟨K,Kback,returns⟩ rows span distance weight
  let U := (physicalDiagonalEquiv (CSS.phase e)).toEquiv.trans K.toEquiv
  let W := (physicalDiagonalEquiv f).trans K
  apply restrict code stdAct (finite_standard (Fin n)) U W.toEquiv returns
  · intro ψ h
    exact congrArg K (agrees ψ h)
  · apply standard_pullback W
    intro p
    obtain ⟨q,hq⟩ := Kback p
    obtain ⟨r,hr⟩ := back q
    exact ⟨r,fun ψ => (congrArg K (hr ψ)).trans (hq _)⟩

private noncomputable def diagonalEquiv {ι} (e : Phase.Word ι → Int) : Ket ι ≃ Ket ι where
  toFun := diagonal e
  invFun := diagonal (fun x => -e x)
  left_inv := by
    intro ψ
    funext x
    simp only [diagonal,← mul_assoc,← ComplexModel.phase_add,neg_add_cancel,phase_zero,one_mul]
  right_inv := by
    intro ψ
    funext x
    simp only [diagonal,← mul_assoc,← ComplexModel.phase_add,add_neg_cancel,phase_zero,one_mul]

/-- The aligned operation followed by the supplied joint physical Clifford
    normalizes the ordinary logical Paulis on all three encoded blocks. -/
theorem corrected_CCZ_logical_eleven {n} (C : CSS.Code n) (J : Finset (Fin n))
    (K : Ket (Sites n) ≃ₗ[ℂ] Ket (Sites n))
    (clifford : ∀ p : StandardPauli (Sites n), ∃ q : StandardPauli (Sites n),
      ∀ ψ, K (stdAct q ψ) = stdAct p (K ψ))
    (returns : ∀ ψ, css (threeSpace C.S) (threeSpace C.V) ψ ↔
      css (threeSpace C.S) (threeSpace C.V) (K (diagonal (cczPhase (alignedTriples J)) ψ)))
    {γ : Type} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (rows i) ≤ 11) :
    LogicalClifford (css (threeSpace C.S) (threeSpace C.V)) stdAct
      (fun ψ => K (diagonal (cczPhase (alignedTriples J)) ψ)) := by
  let U := (diagonalEquiv (cczPhase (alignedTriples J))).trans K.toEquiv
  apply restrict _ stdAct (finite_standard (Sites n)) U K.toEquiv returns _ clifford
  intro ψ hψ
  exact congrArg K (corrected_CCZ_eleven C J ⟨K,extended_pullback K clifford,returns⟩
    rows span distance weight ψ hψ).symm

/-- Uniform T version with non-Clifford action stated directly on arbitrary
    complex superpositions of CSS cosets. -/
theorem uniform_T_logical_sixteen {n} (C : CSS.Code n) {γ : Type} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows)) (distance : CSS.ZDistanceAtLeast C 4)
    (exactGate : exactPhase C (fun _ => 1))
    (nonClifford : ¬ LogicalClifford (css (space C.S) (space C.V)) stdAct
      (diagonal (exponent (fun _ => 1)))) : ∃ i, 16 ≤ CSS.weight (rows i) := by
  classical
  by_contra! h
  apply nonClifford
  apply corrected_T_logical_eleven C _ (LinearEquiv.refl ℂ _) (fun p => ⟨p,fun _ => rfl⟩)
    exactGate rows span distance
  intro i
  have hs : rows i ∈ C.S := span ▸ Submodule.subset_span ⟨i,rfl⟩
  have he := uniform_stabilizer_divisibility C exactGate (rows i) hs
  have bound := h i
  omega

end LeanProof.Phase.CSSBridge
