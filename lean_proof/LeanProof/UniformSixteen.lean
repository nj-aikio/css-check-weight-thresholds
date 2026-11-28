import LeanProof.Uniform
import LeanProof.PhysicalEleven

namespace LeanProof.Phase.CSSBridge

/-- An exact, uncorrected physical uniform T whose induced action on V/S is
non-Clifford forces a physical X-check row of weight at least sixteen. -/
theorem uniform_T_sixteen {n : ℕ} {γ : Type} (C : CSS.Code n) (row : γ → CSS.Word n)
    (spans : C.S = Submodule.span (ZMod 2) (Set.range row)) (distance : CSS.ZDistanceAtLeast C 4)
    (gate : exactPhase C (fun _ => 1))
    (nonClifford : ¬ CSS.Logical.isLogicalClifford C (CSS.phase (fun _ => 1))) :
    ∃ i, 16 ≤ CSS.weight (row i) := by
  classical
  by_contra! all_small
  have w (i : γ) : CSS.weight (row i) ≤ 11 := by
    have hs : row i ∈ C.S := by rw [spans]; exact Submodule.subset_span ⟨i,rfl⟩
    have div := uniform_stabilizer_divisibility C gate (row i) hs
    have bound := all_small i
    omega
  apply nonClifford
  obtain ⟨g,agrees,forward,backward⟩ := corrected_T_eleven C (fun _ => 1) (corrected_of_exact gate)
    row spans distance w
  exact CSS.Logical.logical_of_physical_extension C _ g (exact_coset_constant C _ gate) agrees forward backward

end LeanProof.Phase.CSSBridge
