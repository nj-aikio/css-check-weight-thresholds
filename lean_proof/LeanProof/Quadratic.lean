import LeanProof.Phase

namespace LeanProof.Quadratic
open LeanProof.Phase
variable {ι : Type}

def pairWeight (e : ι → Int) (x y : Word ι) : List ι → Int
  | [] => 0
  | j :: js => e j * bit (x j) * bit (y j) + pairWeight e x y js

theorem phase_add (e : ι → Int) (js : List ι) (x y : Word ι) :
    weightedPhase e js (add x y) =
      weightedPhase e js x + weightedPhase e js y - 2 * pairWeight e x y js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [weightedPhase, pairWeight, ih, add]
    cases x j <;> cases y j <;> simp [bit] <;> omega

theorem pair_add (e : ι → Int) (js : List ι) (h x y : Word ι) :
    pairWeight e h (add x y) js = pairWeight e h x js + pairWeight e h y js -
      2 * weightedTriple e h x y js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [pairWeight, weightedTriple, ih, add]
    cases h j <;> cases x j <;> cases y j <;> simp [bit] <;> omega

theorem pair_diagonal (e : ι → Int) (js : List ι) (x y : Word ι) :
    weightedTriple e x y y js = pairWeight e x y js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [weightedTriple, pairWeight, ih]
    cases y j <;> simp [bit]

theorem weight_diagonal (e : ι → Int) (js : List ι) (x : Word ι) :
    pairWeight e x x js = weightedPhase e js x := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [weightedPhase, pairWeight, ih]
    cases x j <;> simp [bit]

def totalWord : List (Word ι) → Word ι
  | [] => zero
  | x :: xs => add x (totalWord xs)

private theorem total_mem (V : BinarySpace ι) (xs : List (Word ι))
    (h : ∀ x ∈ xs, V.mem x) : V.mem (totalWord xs) := by
  induction xs with
  | nil => exact V.zero_mem
  | cons x xs ih =>
    exact V.add_mem (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Evaluates an exponent on the list of basis vectors whose coefficient is 1.
Each unordered pair of chosen indices contributes once. -/
def evaluate (linear : Word ι → Int) (quadratic : Word ι → Word ι → Int) :
    List (Word ι) → Int
  | [] => 0
  | x :: xs => linear x + (xs.map (quadratic x)).sum + evaluate linear quadratic xs

def EvenTriple (V : BinarySpace ι) (e : ι → Int) (js : List ι) : Prop :=
  ∀ x y z, V.mem x → V.mem y → V.mem z → weightedTriple e x y z js % 2 = 0

private theorem pair_zero (e : ι → Int) (js : List ι) (h : Word ι) :
    pairWeight e h zero js = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [pairWeight, ih, zero, bit]

private theorem phase_zero (e : ι → Int) (js : List ι) :
    weightedPhase e js zero = 0 := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [weightedPhase, ih, zero, bit]

private theorem pair_linear_mod_four (V : BinarySpace ι) (e : ι → Int) (js : List ι)
    (even : EvenTriple V e js) (h : Word ι) (hh : V.mem h) (xs : List (Word ι))
    (hx : ∀ x ∈ xs, V.mem x) :
    (-2 * pairWeight e h (totalWord xs) js) % 8 =
      ((xs.map (fun x => -2 * pairWeight e h x js)).sum) % 8 := by
  induction xs with
  | nil => simp [totalWord, pair_zero]
  | cons x xs ih =>
    have tailMem : ∀ y ∈ xs, V.mem y := fun y hy => hx y (by simp [hy])
    have ht := even h x (totalWord xs) hh (hx x (by simp)) (total_mem V xs tailMem)
    specialize ih tailMem
    simp only [totalWord, pair_add, List.map_cons, List.sum_cons]
    omega

/-- On every list of selected basis vectors, the phase has a linear-plus-pair
exponent. Its linear coefficients are even and its pair coefficients divisible
by four: exactly powers of S and CZ in these binary coordinates. -/
theorem diagonal_clifford_form (V : BinarySpace ι) (e : ι → Int) (js : List ι)
    (even : EvenTriple V e js) :
    ∃ (linear : Word ι → Int) (quadratic : Word ι → Word ι → Int),
      (∀ x, V.mem x → linear x % 2 = 0) ∧
      (∀ x y, V.mem x → V.mem y → quadratic x y % 4 = 0) ∧
      ∀ xs : List (Word ι), (∀ x ∈ xs, V.mem x) →
        weightedPhase e js (totalWord xs) % 8 = evaluate linear quadratic xs % 8 := by
  refine ⟨weightedPhase e js, fun x y => -2 * pairWeight e x y js, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [pair_diagonal, weight_diagonal] using even x x x hx hx hx
  · intro x y hx hy
    have h := even x y y hx hy hy
    rw [pair_diagonal] at h
    change (-2 * pairWeight e x y js) % 4 = 0
    omega
  · intro xs h
    induction xs with
    | nil => simp [totalWord, evaluate, phase_zero]
    | cons x xs ih =>
      have tailMem : ∀ y ∈ xs, V.mem y := fun y hy => h y (by simp [hy])
      have hp := pair_linear_mod_four V e js even x (h x (by simp)) xs tailMem
      specialize ih tailMem
      simp only [totalWord, phase_add, evaluate]
      omega

end LeanProof.Quadratic
