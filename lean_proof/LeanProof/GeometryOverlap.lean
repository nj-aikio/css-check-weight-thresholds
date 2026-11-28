import LeanProof.Phase

namespace LeanProof.GeometryOverlap

open Phase

def meet {ι : Type} (a b : Word ι) : Word ι := fun j => a j && b j

def TriplyEven (coords : List ι) (S : BinarySpace ι) : Prop :=
  ∀ x, S.mem x → weight x coords % 8 = 0

theorem weight_xor (coords : List ι) (a b : Word ι) :
    weight (add a b) coords + 2 * weight (meet a b) coords =
      weight a coords + weight b coords := by
  induction coords with
  | nil => rfl
  | cons i coords ih =>
    unfold weight at *
    simp only [List.filter_cons]
    cases ha : a i <;> cases hb : b i <;>
      simp [add, meet, ha, hb] at * <;> omega

theorem meet_le_left (coords : List ι) (a b : Word ι) :
    weight (meet a b) coords ≤ weight a coords := by
  induction coords with
  | nil => exact Nat.le_refl _
  | cons i coords ih =>
    unfold weight at *
    simp only [List.filter_cons]
    cases ha : a i <;> cases hb : b i <;> simp [meet, ha, hb] at * <;> omega

theorem pair_divisibility {S : BinarySpace ι} (h : TriplyEven coords S)
    {a b : Word ι} (ha : S.mem a) (hb : S.mem b) :
    weight (meet a b) coords % 4 = 0 := by
  have hx := weight_xor coords a b
  have hA := h _ ha
  have hB := h _ hb
  have hAB := h _ (S.add_mem ha hb)
  omega

theorem octad_overlap {S : BinarySpace ι} (h : TriplyEven coords S)
    {a b : Word ι} (ha : S.mem a) (hb : S.mem b) (octad : weight a coords = 8) :
    weight (meet a b) coords = 0 ∨ weight (meet a b) coords = 4 ∨ weight (meet a b) coords = 8 := by
  have hd := pair_divisibility h ha hb
  have hm := meet_le_left coords a b
  omega

theorem triple_divisibility {S : BinarySpace ι} (h : TriplyEven coords S)
    {a b c : Word ι} (ha : S.mem a) (hb : S.mem b) (hc : S.mem c) :
    weight (meet (meet a b) c) coords % 2 = 0 := by
  have ha' := pair_divisibility h ha hc
  have hb' := pair_divisibility h hb hc
  have hab := pair_divisibility h (S.add_mem ha hb) hc
  have hw := weight_xor coords (meet a c) (meet b c)
  have elim : add (meet a c) (meet b c) = meet (add a b) c := by
    funext j; simp only [add, meet]; cases a j <;> cases b j <;> cases c j <;> rfl
  have merge : meet (meet a c) (meet b c) = meet (meet a b) c := by
    funext j; simp [meet, Bool.and_left_comm, Bool.and_comm]
  rw [elim, merge] at hw
  omega

end LeanProof.GeometryOverlap
