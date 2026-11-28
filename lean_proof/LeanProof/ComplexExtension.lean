import LeanProof.PhysicalEleven
import LeanProof.ComplexDiagonal

namespace LeanProof.Phase.CSSBridge
open ComplexModel

theorem complex_extension_eleven {n} (C : CSS.Code n) (e : Fin n → ZMod 8)
    (gate : corrected C e) {γ : Type} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (rows i) ≤ 11) :
    ∃ f : CSS.Word n → ZMod 8,
      (∀ ψ, css (space C.S) (space C.V) ψ → physicalDiagonal f ψ = diagonal (exponent e) ψ) ∧
      (∀ p : Pauli (Fin n), ∃ q, ∀ ψ : Ket (Fin n),
        physicalDiagonal f (pauli q ψ) = pauli p (physicalDiagonal f ψ)) ∧
      (∀ p : Pauli (Fin n), ∃ q, ∀ ψ : Ket (Fin n),
        physicalDiagonal (fun x => -f x) (pauli q ψ) =
          pauli p (physicalDiagonal (fun x => -f x) ψ)) := by
  obtain ⟨f,agree,forward,back⟩ := corrected_T_eleven C e gate rows span distance weight
  refine ⟨f,diagonal_agrees C e f agree,complex_pullback f back,?_⟩
  apply complex_pullback
  simpa using forward

end LeanProof.Phase.CSSBridge
