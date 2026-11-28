import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Two
import LeanProof.CSS

/-! Active-column reduction for binary CSS codes. All sums in this file take
values in the binary field. A short dual check is specified by its support. -/

namespace Aligned

abbrev F := ZMod 2

variable {ι γ : Type*}

/-- No short support separates the check rows from a normalizer word. This is
the support formulation of the CSS lower bound on the Z distance. -/
def DistanceGE (row : γ → ι → F) (V : Set (ι → F)) (d : ℕ) : Prop :=
  ∀ E : Finset ι, E.card < d → (∀ g, ∑ j ∈ E, row g j = 0) →
    ∀ x ∈ V, ∑ j ∈ E, x j = 0

def column (row : γ → ι → F) (j : ι) : γ → F := fun g => row g j

theorem zero_column {row : γ → ι → F} {V : Set (ι → F)} {d : ℕ}
    (hd : DistanceGE row V d) (hd₁ : 1 < d) {j : ι} (hj : column row j = 0)
    {x : ι → F} (hx : x ∈ V) : x j = 0 := by
  classical
  have hrow (g : γ) : row g j = 0 := congrFun hj g
  simpa using hd {j} (by simpa using hd₁) (fun g => by simp [hrow]) x hx

theorem equal_columns {row : γ → ι → F} {V : Set (ι → F)} {d : ℕ}
    (hd : DistanceGE row V d) (hd₂ : 2 < d) {i j : ι} (hij : column row i = column row j)
    {x : ι → F} (hx : x ∈ V) : x i = x j := by
  classical
  by_cases h : i = j
  · exact congrArg x h
  have hrow (g : γ) : row g i = row g j := congrFun hij g
  have self (a : F) : a + a = 0 := CharTwo.add_self_eq_zero a
  have hh := hd {i,j} (by simpa [h] using hd₂)
    (fun g => by simp [h, hrow, self]) x hx
  have hz : x i + x j = 0 := by simpa [h] using hh
  calc
    x i = x i + (x j + x j) := by rw [self, add_zero]
    _ = x i + x j + x j := (add_assoc _ _ _).symm
    _ = x j := by rw [hz, zero_add]

/-- Every normalizer word is the pullback of a label function that vanishes
at the zero column. This applies to arbitrary column multiplicities. -/
theorem factors_through_columns {row : γ → ι → F} {V : Set (ι → F)} {d : ℕ}
    (hd : DistanceGE row V d) (hd₂ : 2 < d) {x : ι → F} (hx : x ∈ V) :
    ∃ f : (γ → F) → F, f 0 = 0 ∧ ∀ j, f (column row j) = x j := by
  classical
  let f (c : γ → F) : F := if h : ∃ i, column row i = c then x h.choose else 0
  refine ⟨f, ?_, ?_⟩
  · unfold f
    split
    next h => exact zero_column hd (by omega) h.choose_spec hx
    next => rfl
  · intro j
    have h : ∃ i, column row i = column row j := ⟨j, rfl⟩
    dsimp [f]
    rw [dif_pos h]
    exact equal_columns hd hd₂ h.choose_spec hx

/-- The distinct nonzero columns that occur an odd number of times. -/
noncomputable def reducedColumns {C : Type*} [Zero C] (active : Finset ι) (col : ι → C) : Finset C := by
  classical
  exact (active.image col).filter (fun c => c ≠ 0 ∧ Odd ((active.filter fun j => col j = c).card))

theorem sum_reduced {C : Type*} [Zero C] (active : Finset ι) (col : ι → C)
    (f : C → F) (hzero : f 0 = 0) :
    ∑ j ∈ active, f (col j) = ∑ c ∈ reducedColumns active col, f c := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (fun j hj => Finset.mem_image_of_mem col hj) f]
  unfold reducedColumns
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_const, nsmul_eq_mul]
  by_cases hc : c = 0
  · simp [hc, hzero]
  by_cases hodd : Odd ((active.filter fun j => col j = c).card)
  · simp [hc, hodd, ZMod.natCast_eq_one_iff_odd.mpr hodd]
  · have he := not_ne_iff.mp (mt ZMod.natCast_ne_zero_iff_odd.mp hodd)
    simp [hc, hodd, he]

/-- Once the normalizer and a stabilizer have equal values on reduced
columns, the mixed derivative condition transfers to three normalizers. -/
theorem triple_pinning {C : Type*} [Zero C] (active : Finset ι) (col : ι → C)
    (x s y z : C → F) (hy : y 0 = 0)
    (hpin : ∀ c ∈ reducedColumns active col, x c = s c)
    (hderiv : ∑ j ∈ active, s (col j) * y (col j) * z (col j) = 0) :
    ∑ j ∈ active, x (col j) * y (col j) * z (col j) = 0 := by
  calc
    _ = ∑ c ∈ reducedColumns active col, x c * y c * z c :=
      sum_reduced active col (fun c => x c * y c * z c) (by simp [hy])
    _ = ∑ c ∈ reducedColumns active col, s c * y c * z c :=
      Finset.sum_congr rfl (fun c hc => by rw [hpin c hc])
    _ = ∑ j ∈ active, s (col j) * y (col j) * z (col j) :=
      (sum_reduced active col (fun c => s c * y c * z c) (by simp [hy])).symm
    _ = 0 := hderiv

theorem binary_cases (a : F) : a = 0 ∨ a = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h a

/-- Vanishing constant, linear and quadratic moments on a set of distinct
column vectors. Repeated indices in the quadratic test are allowed. -/
def Moments (P : Finset (γ → F)) : Prop :=
  (P.card : F) = 0 ∧ (∀ i, ∑ p ∈ P, p i = 0) ∧ (∀ i j, ∑ p ∈ P, p i * p j = 0)

theorem four_le_card {P : Finset (γ → F)} (hne : P.Nonempty)
    (even : (P.card : F) = 0) (linear : ∀ i, ∑ p ∈ P, p i = 0) : 4 ≤ P.card := by
  classical
  have hpos := Finset.card_pos.mpr hne
  have he := (ZMod.natCast_eq_zero_iff P.card 2).mp even
  by_contra! h
  have h2 : P.card = 2 := by omega
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h2
  apply hxy
  funext i
  have eq : x i + y i = 0 := by simpa [hxy] using linear i
  rcases binary_cases (x i) with hx|hx <;> rcases binary_cases (y i) with hy|hy <;>
    simp_all

theorem slice_sum (P : Finset (γ → F)) (i : γ) (b : F) (w : (γ → F) → F) :
    ∑ p ∈ P.filter (fun p => p i = b), w p =
    ∑ p ∈ P, (if b = 1 then p i else 1 + p i) * w p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rcases binary_cases b with hb|hb <;> rcases binary_cases (p i) with hp|hp <;>
    simp [hb, hp, CharTwo.add_self_eq_zero]

theorem slice_four {P : Finset (γ → F)} (hm : Moments P) (i : γ) {b : F}
    (hne : (P.filter fun p => p i = b).Nonempty) : 4 ≤ (P.filter fun p => p i = b).card := by
  obtain ⟨he, hl, hq⟩ := hm
  apply four_le_card hne
  · have h := slice_sum P i b (fun _ => 1)
    rcases binary_cases b with hb|hb <;> simpa [hb, Finset.sum_add_distrib, he, hl] using h
  · intro j
    have h := slice_sum P i b (fun p => p j)
    rcases binary_cases b with hb|hb <;> simpa [hb, add_mul, Finset.sum_add_distrib, hl, hq] using h

/-- The quadratic moment condition forces at least eight points in every
nonempty support, in arbitrary ambient dimension. -/
theorem eight_le_card_of_moments {P : Finset (γ → F)} (hne : P.Nonempty) (hm : Moments P) :
    8 ≤ P.card := by
  classical
  have h4 := four_le_card hne hm.1 hm.2.1
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  have ha := slice_four hm i (b := x i) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hb := slice_four hm i (b := y i) ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
  have hj : ∀ p : γ → F, (¬p i = x i) ↔ p i = y i := by
    intro p
    rcases binary_cases (x i) with hx|hx <;> rcases binary_cases (y i) with hy|hy <;>
      rcases binary_cases (p i) with hp|hp <;> simp_all
  have counts := Finset.card_filter_add_card_filter_not (s := P) (fun p => p i = x i)
  simp_rw [hj] at counts
  omega

private theorem bit_square (x : F) : x * x = x := by
  rcases binary_cases x with h|h <;> simp [h]

theorem moments_on_reduced_row (R : Finset (γ → F))
    (ht : ∀ i j k, ∑ p ∈ R, p i * p j * p k = 0) (i : γ) :
    Moments (R.filter fun p => p i = 1) := by
  constructor
  · have h := slice_sum R i 1 (fun _ => 1)
    simpa [bit_square] using h.trans (by simpa [bit_square] using ht i i i)
  · constructor
    · intro j
      have h := slice_sum R i 1 (fun p => p j)
      simpa using h.trans (by simpa [bit_square] using ht i i j)
    · intro j k
      have h := slice_sum R i 1 (fun p => p j * p k)
      exact h.trans (by simpa [mul_assoc] using ht i j k)

theorem reduced_row_card_le (active : Finset ι) (row : γ → ι → F) (i : γ) :
    ((reducedColumns active (column row)).filter fun p => p i = 1).card ≤
      (active.filter fun j => row i j = 1).card := by
  classical
  let physical := active.filter fun j => row i j = 1
  apply le_trans (b := (physical.image (column row)).card) _ Finset.card_image_le
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hr,hi⟩ := Finset.mem_filter.mp hp
  have hcol := (Finset.mem_filter.mp hr).1
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hcol
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj,hi⟩, rfl⟩

/-- At physical row weight at most seven all active column classes have even
multiplicity, apart from the zero column. Only stabilizer triple tests enter. -/
theorem reduced_empty_of_seven (active : Finset ι) (row : γ → ι → F)
    (w : ∀ i, (active.filter fun j => row i j = 1).card ≤ 7)
    (hd : ∀ i j k, ∑ a ∈ active, row i a * row j a * row k a = 0) :
    reducedColumns active (column row) = ∅ := by
  classical
  let R := reducedColumns active (column row)
  have reduced (i j k : γ) : ∑ p ∈ R, p i * p j * p k = 0 := by
    rw [← sum_reduced active (column row) (fun p => p i * p j * p k) (by simp)]
    exact hd i j k
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hn : p ≠ 0 := (Finset.mem_filter.mp hp).2.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h1 : p i = 1 := (binary_cases _).resolve_left hi
  have hne : (R.filter fun x => x i = 1).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp,h1⟩⟩
  have low := eight_le_card_of_moments hne (moments_on_reduced_row R reduced i)
  have high := (reduced_row_card_le active row i).trans (w i)
  change (R.filter fun p => p i = 1).card ≤ 7 at high
  omega

/-- Complete binary aligned-overlap obstruction at physical check weight
seven. The distance assumption is required only for single- and double-column
relations. The active set may be any physical mask. -/
theorem aligned_seven {active : Finset ι} {row : γ → ι → F} {V : Set (ι → F)}
    (distance : DistanceGE row V 3) (rows_mem : ∀ i, row i ∈ V)
    (w : ∀ i, (active.filter fun j => row i j = 1).card ≤ 7)
    (deriv : ∀ i, ∀ y ∈ V, ∀ z ∈ V, ∑ a ∈ active, row i a * y a * z a = 0)
    {x y z : ι → F} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    ∑ a ∈ active, x a * y a * z a = 0 := by
  obtain ⟨fx,hx0,hfx⟩ := factors_through_columns distance (by decide) hx
  obtain ⟨fy,_,hfy⟩ := factors_through_columns distance (by decide) hy
  obtain ⟨fz,_,hfz⟩ := factors_through_columns distance (by decide) hz
  have hempty := reduced_empty_of_seven active row w (fun i j k => deriv i _ (rows_mem j) _ (rows_mem k))
  calc
    _ = ∑ a ∈ active, fx (column row a) * fy (column row a) * fz (column row a) := by simp_rw [hfx,hfy,hfz]
    _ = ∑ p ∈ reducedColumns active (column row), fx p * fy p * fz p :=
      sum_reduced active _ (fun p => fx p * fy p * fz p) (by simp [hx0])
    _ = 0 := by rw [hempty, Finset.sum_empty]

/-- CSS version with the ordinary Z distance, a physical check matrix whose
rows span S, and the usual physical maximum row weight. -/
theorem css_aligned_seven {n : ℕ} (C : CSS.Code n) (row : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range row)) (active : Finset (Fin n))
    (distance : CSS.ZDistanceAtLeast C 3) (weight : ∀ i, CSS.weight (row i) ≤ 7)
    (derivative : ∀ i, ∀ y ∈ C.V, ∀ z ∈ C.V, ∑ a ∈ active, row i a * y a * z a = 0)
    (x y z : CSS.Word n) (hx : x ∈ C.V) (hy : y ∈ C.V) (hz : z ∈ C.V) :
    ∑ a ∈ active, x a * y a * z a = 0 := by
  apply aligned_seven (V := (C.V : Set _)) (row := row) _ _ _ derivative hx hy hz
  · exact CSS.short_check_column_relation distance row span
  · intro i
    apply C.stabilizers_le
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  · intro i
    apply le_trans _ (weight i)
    apply Finset.card_le_card
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; decide⟩

end Aligned
