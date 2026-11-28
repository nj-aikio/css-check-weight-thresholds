import LeanProof.Uniform
import LeanProof.LevelTwo
import LeanProof.AlignedFive

namespace CSS.Logical

/-- A single normalizer Pauli induces this diagonal action on the signed
coset basis of the CSS code. -/
def isLogicalPauli {n} (C : Code n) (f : Word n → ZMod 8) : Prop :=
  ∃ p, normalizesCode C p ∧ ∀ x ∈ C.V, ∀ k,
    label C (Clifford.actDiag f (x,k)) = label C (p.act (x,k))

end CSS.Logical

namespace LeanProof.Phase.LevelTwo

open CSSBridge ComplexModel

variable {n : ℕ}

private theorem uniform_cosets (C : CSS.Code n) (gate : ExactPowers C (fun _ => 1)) :
    CSS.Logical.cosetConstant C (CSS.phase (powers (fun _ => 1))) := by
  intro x hx s hs
  have eq := exact_cosets (space C.S) (space C.V) (fun _ z => C.stabilizers_le z)
    (fun b => CSS.phase (powers (fun _ => 1)) (decode b)) gate (encode x) (encode s)
    (by simpa [space,decode_encode] using hx) (by simpa [space,decode_encode] using hs)
  simpa only [decode_add,decode_encode] using eq

private theorem uniform_phase_twice (x : CSS.Word n) :
    CSS.phase (powers (fun _ => 1)) x = 2 * (CSS.weight x : ZMod 8) := by
  rw [← uniform_phase_is_weight]
  have each (j : Fin n) : powers (fun _ => 1) j = 2 := rfl
  simp only [CSS.phase,each,one_mul,Finset.mul_sum]

theorem uniform_S_divisibility (C : CSS.Code n) (gate : ExactPowers C (fun _ => 1))
    (s : CSS.Word n) (hs : s ∈ C.S) : 4 ∣ CSS.weight s := by
  have h := uniform_cosets C gate 0 C.V.zero_mem s hs
  rw [_root_.zero_add,uniform_phase_twice,phase_at_zero] at h
  have div := (ZMod.natCast_eq_zero_iff (2 * CSS.weight s) 8).mp (by simpa using h)
  omega

/-- The level-two companion of the exact uniform T corollary. -/
theorem uniform_S_eight {γ : Type} (C : CSS.Code n) (row : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range row)) (distance : CSS.ZDistanceAtLeast C 4)
    (gate : ExactPowers C (fun _ => 1))
    (nonPauli : ¬ CSS.Logical.isLogicalPauli C (CSS.phase (powers (fun _ => 1)))) :
    ∃ i, 8 ≤ CSS.weight (row i) := by
  classical
  by_contra! small
  have hrow (i : γ) : row i ∈ C.S := by rw [span]; exact Submodule.subset_span ⟨i,rfl⟩
  have w (i : γ) : CSS.weight (row i) ≤ 5 := by
    have h := uniform_S_divisibility C gate (row i) (hrow i)
    have b := small i
    omega
  have pair_zero (x : CSS.Word n) (hx : x ∈ C.V) (y : CSS.Word n) (hy : y ∈ C.V) :
      pair (active (fun _ => 1)) x y = 0 := by
    apply Aligned.css_aligned_five C row span _ distance w _ x y hx hy
    intro i z hz
    exact exact_mixed_pair C _ gate _ _ (hrow _) hz
  obtain ⟨χ,hχ⟩ := character_of_pairs C.V _ pair_zero
  apply nonPauli
  let p : CSS.Clifford.Pauli n := ⟨0,χ,0,0,by simp⟩
  refine ⟨p,⟨C.V.zero_mem,?_⟩,?_⟩
  · intro s hs
    apply CSS.signExponent_injective
    change CSS.signExponent (χ s) = CSS.signExponent 0
    have hc := uniform_cosets C gate 0 C.V.zero_mem s hs
    rw [_root_.zero_add,phase_at_zero] at hc
    rw [hχ _ (C.stabilizers_le hs),hc,map_zero]
  · intro x hx k
    simp [p,CSS.Logical.label,CSS.Clifford.actDiag,CSS.Clifford.Pauli.act,hχ _ hx]

end LeanProof.Phase.LevelTwo
