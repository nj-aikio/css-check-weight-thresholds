import LeanProof.ColumnReduction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Projection along a binary direction, retaining only the odd fibers. -/

namespace Aligned.Folding

variable {γ : Type*}
abbrev Point (γ : Type*) := γ → F

def project (v : Point γ) (i : γ) (p : Point γ) : Point γ := fun j => p j + p i * v j

def low (P : Finset (Point γ)) (i : γ) := P.filter fun p => p i = 0
def high (P : Finset (Point γ)) (i : γ) := P.filter fun p => p i ≠ 0

noncomputable def shifted (P : Finset (Point γ)) (v : Point γ) (i : γ) : Finset (Point γ) := by
  classical
  exact (high P i).image (· + v)

noncomputable def difference {α : Type*} (A B : Finset α) : Finset α := by
  classical
  exact (A \ B) ∪ (B \ A)

noncomputable def common {α : Type*} (A B : Finset α) : Finset α := by
  classical
  exact A ∩ B

private theorem sum_difference {α : Type*} (A B : Finset α) (f : α → F) :
    ∑ q ∈ difference A B, f q = (∑ q ∈ A, f q) + ∑ q ∈ B, f q := by
  classical
  have d : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro q hA hB
    exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
  have hA := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hB := Finset.sum_sdiff (f := f) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  have eA : A \ (A ∩ B) = A \ B := by ext; simp
  have eB : B \ (A ∩ B) = B \ A := by ext; simp
  rw [eA] at hA
  rw [eB] at hB
  rw [difference, Finset.sum_union d, ← hA, ← hB]
  symm
  calc
    _ = ((∑ q ∈ A \ B, f q) + ∑ q ∈ B \ A, f q) + ((∑ q ∈ A ∩ B, f q) + ∑ q ∈ A ∩ B, f q) := by abel
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

private theorem binary_nonzero {x : F} (h : x ≠ 0) : x = 1 := by
  have hh : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact hh _ h

theorem fold_sum (P : Finset (Point γ)) (v : Point γ) (i : γ) (w : Point γ → F) :
    ∑ p ∈ difference (low P i) (shifted P v i), w p = ∑ p ∈ P, w (project v i p) := by
  classical
  rw [sum_difference, shifted, Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p i = 0) (fun p => w (project v i p))]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have eq : project v i p = p := by
      funext j
      simp [project, (Finset.mem_filter.mp hp).2]
    rw [eq]
  · apply Finset.sum_congr rfl
    intro p hp
    have eq : project v i p = p + v := by
      funext j
      simp [project, binary_nonzero (Finset.mem_filter.mp hp).2]
    rw [eq]

theorem fold_moments {P : Finset (Point γ)} (hm : Moments P) (v : Point γ) (i : γ) :
    Moments (difference (low P i) (shifted P v i)) := by
  obtain ⟨h0,h1,h2⟩ := hm
  constructor
  · simpa [h0] using fold_sum P v i (fun _ => 1)
  · constructor
    · intro j
      rw [fold_sum]
      simp [project, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
    · intro j k
      rw [fold_sum]
      calc
        _ = ∑ p ∈ P, (p j * p k + (p j * p i) * v k + (p i * p k) * v j +
            (p i * p i) * (v j * v k)) := by
              apply Finset.sum_congr rfl
              intro p _
              simp only [project]
              ring
        _ = 0 := by simp [Finset.sum_add_distrib, ← Finset.sum_mul, h2]

theorem difference_card {α : Type*} (A B : Finset α) :
    (difference A B).card + 2 * (common A B).card = A.card + B.card := by
  classical
  have d : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro q ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  rw [difference, common, Finset.card_union_of_disjoint d]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

theorem shifted_card (P : Finset (Point γ)) (v : Point γ) (i : γ) :
    (shifted P v i).card = (high P i).card := by
  classical
  exact Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)

theorem slice_card (P : Finset (Point γ)) (i : γ) :
    (low P i).card + (high P i).card = P.card :=
  Finset.card_filter_add_card_filter_not _

/-- If enough fibers are even, the odd support is below the minimum weight
eight. Every point in the lower slice then has exactly one upper partner. -/
theorem periodic_of_overlap {P : Finset (Point γ)} (hm : Moments P) (v : Point γ) (i : γ)
    (small : P.card < 8 + 2 * (common (low P i) (shifted P v i)).card) :
    low P i = shifted P v i := by
  classical
  let A := low P i
  let B := shifted P v i
  have hcard := difference_card A B
  have hp : A.card + B.card = P.card := by rw [show B.card = (high P i).card from shifted_card ..]; exact slice_card ..
  change P.card < 8 + 2 * (common A B).card at small
  have hnone : difference A B = ∅ := by
    by_contra h
    have large := eight_le_card_of_moments (Finset.nonempty_iff_ne_empty.mpr h) (fold_moments hm v i)
    omega
  ext p
  have neg : p ∉ difference A B := by simp [hnone]
  simp [difference] at neg
  change p ∈ A ↔ p ∈ B
  tauto

private theorem add_twice (p v : Point γ) : p + v + v = p := by
  funext j
  simp [add_assoc, CharTwo.add_self_eq_zero]

private theorem eq_add_of_add_eq {a b v : Point γ} (h : a + v = b) : a = b + v := by
  rw [← h, add_twice]

theorem foot_mem {P : Finset (Point γ)} {p v : Point γ} {i : γ} (hv : v i = 1)
    (hp : p ∈ P) (hpv : p + v ∈ P) : project v i p ∈ common (low P i) (shifted P v i) := by
  classical
  rcases binary_cases (p i) with h | h
  · have e : project v i p = p := by funext; simp [project,h]
    rw [e]
    apply Finset.mem_inter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hp,h⟩, Finset.mem_image.mpr ⟨p+v,
      Finset.mem_filter.mpr ⟨hpv,by simp [h,hv]⟩, add_twice p v⟩⟩
  · have e : project v i p = p + v := by funext; simp [project,h]
    rw [e]
    apply Finset.mem_inter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨hpv,by simp [h,hv,CharTwo.add_self_eq_zero]⟩,
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp,by simp [h]⟩,rfl⟩⟩

theorem project_collision {v p q : Point γ} {i : γ} (eq : project v i p = project v i q) :
    p = q ∨ p = q + v := by
  have transform (a : Point γ) : project v i a = if a i = 0 then a else a + v := by
    rcases binary_cases (a i) with ha|ha <;> funext <;> simp [project, ha]
  rw [transform p,transform q] at eq
  split at eq <;> split at eq
  · exact Or.inl eq
  · exact Or.inr eq
  · exact Or.inr (eq_add_of_add_eq eq)
  · exact Or.inl (add_right_cancel eq)

theorem translate_mem {P : Finset (Point γ)} {v : Point γ} {i : γ}
    (hpairs : low P i = shifted P v i) {r : Point γ} (hr : r ∈ P) : r + v ∈ P := by
  classical
  by_cases h : r i = 0
  · have hr' : r ∈ low P i := Finset.mem_filter.mpr ⟨hr,h⟩
    rw [hpairs] at hr'
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hr'
    rw [← eq_add_of_add_eq eq]
    exact (Finset.mem_filter.mp hq).1
  · have hr' : r + v ∈ shifted P v i := Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,h⟩,rfl⟩
    rw [← hpairs] at hr'
    exact (Finset.mem_filter.mp hr').1

/-- Eight points passing the quadratic moments are closed under binary affine
combinations. Thus the support is an affine flat, in arbitrary dimension. -/
theorem octad_affine_closed {P : Finset (Point γ)} (hm : Moments P) (eight : P.card = 8)
    {p q r : Point γ} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) : r + (p + q) ∈ P := by
  classical
  let v := p + q
  by_cases hv : v = 0
  · change r + v ∈ P
    simpa [hv] using hr
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hv1 : v i = 1 := binary_nonzero hi
  have hpv : p + v = q := by funext j; simp [v, ← add_assoc, CharTwo.add_self_eq_zero]
  have hcm := foot_mem hv1 hp (hpv ▸ hq : p+v ∈ P)
  have hl := Finset.card_pos.mpr (show (common (low P i) (shifted P v i)).Nonempty from ⟨_,hcm⟩)
  have per := periodic_of_overlap hm v i (by omega)
  exact translate_mem per hr

private theorem zero_slice_sum {P : Finset (Point γ)} (hm : Moments P) (i : γ) (b : F) (j : γ) :
    ∑ p ∈ P.filter (fun p => p i = b), p j = 0 := by
  rw [slice_sum]
  rcases binary_cases b with hb|hb <;> simp [hb, add_mul, Finset.sum_add_distrib, hm.2.1, hm.2.2]

private theorem slice_even {P : Finset (Point γ)} (hm : Moments P) (i : γ) (b : F) :
    2 ∣ (P.filter fun p => p i = b).card := by
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  have h := slice_sum P i b (fun _ => 1)
  rcases binary_cases b with hb|hb <;> simpa [hb, Finset.sum_add_distrib,hm.1,hm.2.1] using h

private theorem four_subset_at_ten {P : Finset (Point γ)} (hm : Moments P) (ten : P.card = 10) :
    ∃ T ⊆ P, T.card = 4 ∧ ∀ j, ∑ p ∈ T, p j = 0 := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  let A := P.filter fun p => p i = x i
  let B := P.filter fun p => p i = y i
  have ha : 4 ≤ A.card := slice_four hm i (b := x i) ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have hb : 4 ≤ B.card := slice_four hm i (b := y i) ⟨y,Finset.mem_filter.mpr ⟨hy,rfl⟩⟩
  have heA : 2 ∣ A.card := slice_even hm i _
  have heB : 2 ∣ B.card := slice_even hm i _
  have split : (P.filter fun p => p i ≠ x i) = B := by
    ext p
    dsimp [B]
    rcases binary_cases (x i) with h₁|h₁ <;> rcases binary_cases (y i) with h₂|h₂ <;>
      rcases binary_cases (p i) with h₃|h₃ <;> simp_all
  have hcount := Finset.card_filter_add_card_filter_not (s := P) (fun p => p i = x i)
  rw [split] at hcount
  change A.card + B.card = P.card at hcount
  by_cases hA : A.card = 4
  · exact ⟨A, Finset.filter_subset _ _, hA,zero_slice_sum hm i _⟩
  · exact ⟨B, Finset.filter_subset _ _, by omega,zero_slice_sum hm i _⟩

/-- A ten-point support is impossible in every ambient dimension. A four-point
slice supplies two parallel pairs. Quotienting by their common direction leaves
at most six odd fibers, so all fibers are even. The five points in the lower
slice would violate its evenness. -/
theorem not_ten {P : Finset (Point γ)} (hm : Moments P) : P.card ≠ 10 := by
  classical
  intro ten
  obtain ⟨T,hTP,four,hlin⟩ := four_subset_at_ten hm ten
  obtain ⟨p,q,r,s,hpq,hpr,hps,hqr,hqs,hrs,rfl⟩ := Finset.card_eq_four.mp four
  have hsum : p + q + r + s = 0 := by
    funext j
    simpa [hpq,hpr,hps,hqr,hqs,hrs,add_assoc] using hlin j
  let v := p + q
  have p_pair : p + v = q := by funext j; simp [v, ← add_assoc, CharTwo.add_self_eq_zero]
  have r_pair : r + v = s := by
    have eq : r + v + s = 0 := by simpa [v,add_comm,add_left_comm,add_assoc] using hsum
    calc
      r + v = r + v + s + s := (add_twice _ _).symm
      _ = s := by rw [eq,zero_add]
  have hv0 : v ≠ 0 := by
    intro eq
    apply hpq
    simpa [eq] using p_pair
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
  have hv1 := binary_nonzero hi
  have hp : p ∈ P := hTP (by simp)
  have hq : q ∈ P := hTP (by simp)
  have hr : r ∈ P := hTP (by simp)
  have hs : s ∈ P := hTP (by simp)
  have left := foot_mem hv1 hp (p_pair ▸ hq : p + v ∈ P)
  have right := foot_mem hv1 hr (r_pair ▸ hs : r + v ∈ P)
  have hne : project v i p ≠ project v i r := by
    intro eq
    rcases project_collision eq with he|he
    · exact hpr he
    · exact hps (he.trans r_pair)
  have two := Finset.one_lt_card.mpr ⟨_,left,_,right,hne⟩
  have per := periodic_of_overlap hm v i (by omega)
  have heq := congrArg Finset.card per
  rw [shifted_card] at heq
  have ht := slice_card P i
  have he : 2 ∣ (low P i).card := slice_even hm i 0
  omega

/-- Complete small-support conclusion before global code classification. -/
theorem small_support_affine {P : Finset (Point γ)} (hm : Moments P) (hne : P.Nonempty)
    (hsmall : P.card ≤ 11) : P.card = 8 ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, r + (p + q) ∈ P := by
  have h8 := eight_le_card_of_moments hne hm
  have he := (ZMod.natCast_eq_zero_iff _ 2).mp hm.1
  have h10 := not_ten hm
  have eight : P.card = 8 := by omega
  exact ⟨eight,fun _ hp _ hq _ hr => octad_affine_closed hm eight hp hq hr⟩

/-- For an actual matrix and mask, every nonempty reduced check support of
physical size at most eleven consists of an affine octad. -/
theorem physical_reduced_octad {ι : Type*} (active : Finset ι) (row : γ → ι → F)
    (w : ∀ i, (active.filter fun j => row i j = 1).card ≤ 11)
    (deriv : ∀ i j k, ∑ a ∈ active, row i a * row j a * row k a = 0) (i : γ) :
    let P := (reducedColumns active (column row)).filter fun p => p i = 1
    P = ∅ ∨ (P.card = 8 ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, r + (p + q) ∈ P) := by
  classical
  let R := reducedColumns active (column row)
  let P := R.filter fun p => p i = 1
  have htest (a b c : γ) : ∑ p ∈ R, p a * p b * p c = 0 := by
    rw [← sum_reduced active (column row) (fun p => p a * p b * p c) (by simp)]
    exact deriv a b c
  by_cases h : P = ∅
  · exact Or.inl h
  · exact Or.inr (small_support_affine (moments_on_reduced_row R htest i)
      (Finset.nonempty_iff_ne_empty.mpr h) ((reduced_row_card_le active row i).trans (w i)))

end Aligned.Folding
