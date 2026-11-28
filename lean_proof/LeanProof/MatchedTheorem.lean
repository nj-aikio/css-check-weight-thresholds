import LeanProof.MatchedPhysical
import LeanProof.MatchingConclusion
import LeanProof.PhaseMatched

namespace LeanProof.MatchedPhysical

open Phase.CSSBridge
open Phase.ComplexModel
open Phase

/-- Three arbitrary physical CSS blocks can have different lengths and check
matrices. The three selections of coordinates are independent injections from
the matching index. Any joint physical Clifford correction forces the matched
CCZ layer itself to fix every encoded state. -/
theorem matched_CCZ_identity (A : Block na ra t) (B : Block nb rb t) (C : Block nc rc t)
    (gate : correctedMatch A.code B.code C.code A.pick B.pick C.pick)
    (ψ : Ket (MatchedSites na nb nc))
    (hψ : css (matchedS A.code B.code C.code) (matchedV A.code B.code C.code) ψ) :
    diagonal (cczPhase (matchedTriples A.pick B.pick C.pick)) ψ = ψ := by
  have h : Moments A B C := {
    atA := fun x hx y hy z hz =>
      matched_mixed _ _ _ A.pick B.pick C.pick gate x y z (A.code.stabilizers_le hx) hy hz (.inl hx)
    atB := fun x hx y hy z hz =>
      matched_mixed _ _ _ A.pick B.pick C.pick gate x y z hx (B.code.stabilizers_le hy) hz (.inr (.inl hy))
  }
  let D := asData A B C h
  have deriv : ∀ s ∈ D.A, ∀ y ∈ B.normalizers, ∀ z ∈ C.normalizers, MatchedSpaces.tri s y z = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact h.atA x hx y hy z hz
  have zero := MatchingConclusion.matched_no_go D B.normalizers C.normalizers deriv
  apply matched_identity_of_moment A.code B.code C.code A.pick B.pick C.pick _ ψ hψ
  intro x hx y hy z hz
  exact zero _ (Submodule.mem_map_of_mem hx) _ (Submodule.mem_map_of_mem hy) _ (Submodule.mem_map_of_mem hz)

/-- On the code, the corrected action is exactly the postcorrection's action. -/
theorem matched_corrected_action (A : Block na ra t) (B : Block nb rb t) (C : Block nc rc t)
    (gate : correctedMatch A.code B.code C.code A.pick B.pick C.pick)
    (K : Ket (MatchedSites na nb nc) → Ket (MatchedSites na nb nc))
    (ψ : Ket (MatchedSites na nb nc))
    (hψ : css (matchedS A.code B.code C.code) (matchedV A.code B.code C.code) ψ) :
    K (diagonal (cczPhase (matchedTriples A.pick B.pick C.pick)) ψ) = K ψ :=
  congrArg K (matched_CCZ_identity A B C gate ψ hψ)

end LeanProof.MatchedPhysical
