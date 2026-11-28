import LeanProof.Folding

/-! The reduced check code is triply even. Its generating rows are either
zero or octads. This proof uses the affine closure of each nonzero row. -/

namespace Aligned.Divisible

open Folding

variable {γ : Type*}

def evaluation (J : Finset γ) (p : Point γ) : F := ∑ i ∈ J, p i

theorem evaluation_add (J : Finset γ) (p q : Point γ) :
    evaluation J (p+q) = evaluation J p + evaluation J q := by
  simp [evaluation, Finset.sum_add_distrib]

theorem octad_restriction {E : Finset (Point γ)} (eight : E.card = 8)
    (closed : ∀ p ∈ E, ∀ q ∈ E, ∀ r ∈ E, r + (p+q) ∈ E)
    (l : Point γ → F) (linear : ∀ p q, l (p+q) = l p + l q) :
    let t := (E.filter fun p => l p = 1).card
    t = 0 ∨ t = 4 ∨ t = 8 := by
  classical
  let A := E.filter fun p => l p = 0
  let B := E.filter fun p => l p = 1
  change B.card = 0 ∨ B.card = 4 ∨ B.card = 8
  have counts : A.card + B.card = E.card := by
    have eq : E.filter (fun p => l p ≠ 0) = B := by
      ext p; rcases binary_cases (l p) with h|h <;> simp [B,h]
    have h := Finset.card_filter_add_card_filter_not (s := E) (fun p => l p = 0)
    rw [eq] at h
    exact h
  by_cases hA : A = ∅
  · simp [hA] at counts
    exact Or.inr (Or.inr (counts.trans eight))
  by_cases hB : B = ∅
  · exact Or.inl (by rw [hB]; rfl)
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr hB
  obtain ⟨haE,la⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbE,lb⟩ := Finset.mem_filter.mp hb
  let v := a+b
  have hv : l v = 1 := by simp [v,linear,la,lb]
  have hE (p) (hp : p ∈ E) : p+v ∈ E := closed a haE b hbE p hp
  have eq : A.image (· + v) = B := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hqE,lq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hE _ hqE, by simp [linear,lq,hv]⟩
    · intro hp
      obtain ⟨hpE,lp⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_image.mpr ⟨p+v, Finset.mem_filter.mpr ⟨hE _ hpE, ?_⟩, ?_⟩
      · simp [linear,lp,hv,CharTwo.add_self_eq_zero]
      · funext j; simp [add_assoc,CharTwo.add_self_eq_zero]
  have heq := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at heq
  omega

/-- Every sum of reduced generator rows has weight divisible by eight. -/
theorem reduced_code_triply_even {ι : Type*} (active : Finset ι) (row : γ → ι → F)
    (w : ∀ i, (active.filter fun j => row i j = 1).card ≤ 11)
    (deriv : ∀ i j k, ∑ a ∈ active, row i a * row j a * row k a = 0) (J : Finset γ) :
    8 ∣ ((reducedColumns active (column row)).filter fun p => evaluation J p = 1).card := by
  classical
  let R := reducedColumns active (column row)
  induction J using Finset.induction_on with
  | empty => simp [evaluation]
  | @insert i J hi ih =>
    let A := R.filter fun p => p i = 1
    let B := R.filter fun p => evaluation J p = 1
    have e : R.filter (fun p => evaluation (insert i J) p = 1) = difference A B := by
      ext p
      have e : evaluation (insert i J) p = p i + evaluation J p := by simp [evaluation,hi]
      rcases binary_cases (p i) with h₁|h₁ <;> rcases binary_cases (evaluation J p) with h₂|h₂ <;>
        simp [difference,A,B,e,h₁,h₂,CharTwo.add_self_eq_zero]
    have overlap : common A B = A.filter fun p => evaluation J p = 1 := by
      ext p; simp [common,A,B]; tauto
    have ht := physical_reduced_octad active row w deriv i
    change A = ∅ ∨ (A.card = 8 ∧ _) at ht
    have divides : 8 ∣ A.card ∧ 4 ∣ (common A B).card := by
      rcases ht with emp | ⟨eight, affine⟩
      · simp [common,emp]
      · have choice := octad_restriction eight affine (evaluation J) (evaluation_add J)
        rw [overlap]
        dsimp only at choice
        omega
    change 8 ∣ B.card at ih
    change 8 ∣ (R.filter fun p => evaluation (insert i J) p = 1).card
    rw [e]
    have count := difference_card A B
    omega

end Aligned.Divisible
