import LeanProof.MomentChart
import LeanProof.ChartCube
import Mathlib.FieldTheory.Finiteness

namespace CSS.Chart

/-- For an eight-point moment support the original points, in their original
ambient coordinate space, are closed under ternary addition. -/
theorem octad_ternary_closed {γ : Type*} (P : Finset (γ → F)) (mom : Aligned.Moments P)
    (octad : P.card = 8) (x y z : γ → F) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
    x + y + z ∈ P := by
  classical
  let L := evaluations P
  letI : Finite L := Finite.of_injective (fun v : L => (v : P → F)) Subtype.val_injective
  letI : Finite (Module.Dual F L) := Finite.of_injective
    (fun f : Module.Dual F L => (f : L → F)) DFunLike.coe_injective
  letI : Fintype (Module.Dual F L) := Fintype.ofFinite _
  let col (i : P) : Module.Dual F L := (LinearMap.proj i).comp L.subtype
  let one : L := ⟨fun _ => 1, Submodule.subset_span (Set.mem_insert _ _)⟩
  have hc (i : P) : col i one = 1 := rfl
  have ci : Function.Injective col := by
    intro v w h
    apply Subtype.ext
    funext j
    exact LinearMap.congr_fun h ⟨(fun p => p.val j), Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j,rfl⟩)⟩
  let a : P := ⟨x, hx⟩
  let b : P := ⟨y, hy⟩
  let c : P := ⟨z, hz⟩
  let both : P ⊕ P → Module.Dual F L := Sum.elim col (fun i => col i + col a)
  have disjoint (v w : P) : col v ≠ col w + col a := by
    intro h
    have bad := LinearMap.congr_fun h one
    change (1 : F) = 1 + 1 at bad
    exact (by decide : (1 : F) ≠ 1 + 1) bad
  have inject : Function.Injective both := by
    intro i j h
    cases i with
    | inl i => cases j with
      | inl j => exact congrArg Sum.inl (ci h)
      | inr j => exact False.elim (disjoint i j h)
    | inr i => cases j with
      | inl j => exact False.elim (disjoint j i h.symm)
      | inr j => exact congrArg Sum.inr (ci (add_right_cancel h))
  have hcP : Fintype.card P = 8 := by simpa using octad
  have hr := eval_rank L (evaluations_orthogonal P mom)
  have le : Module.finrank F L ≤ 4 := by omega
  have upper : Fintype.card (Module.Dual F L) ≤ Fintype.card (P ⊕ P) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := Module.Dual F L), Subspace.dual_finrank_eq,
      ZMod.card, Fintype.card_sum, hcP]
    exact Nat.pow_le_pow_right (by decide) le
  have surj := ((Fintype.bijective_iff_injective_and_card both).mpr
    ⟨inject, le_antisymm (Fintype.card_le_of_injective both inject) upper⟩).2
  obtain ⟨s, hs⟩ := surj (col a + col b + col c)
  cases s with
  | inl v =>
    have eq : v.val = x + y + z := by
      funext j
      exact LinearMap.congr_fun hs ⟨(fun p => p.val j),
        Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)⟩
    exact eq ▸ v.property
  | inr v =>
    have bad := LinearMap.congr_fun hs one
    change (1 : F) + 1 = 1 + 1 + 1 at bad
    exact False.elim ((by decide : (1 : F) + 1 ≠ 1 + 1 + 1) bad)

/-- The binary affine three-flat criterion in the original ambient space:
eight elements and closure under `x + y + z`. -/
def IsThreeFlat {γ : Type*} (P : Finset (γ → F)) : Prop :=
  P.card = 8 ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x + y + z ∈ P

theorem small_moment_flat {γ : Type*} (P : Finset (γ → F)) (mom : Aligned.Moments P)
    (hne : P.Nonempty) (small : P.card ≤ 11) : IsThreeFlat P := by
  obtain ⟨chart, hi, hc⟩ := moment_chart P mom hne small
  have support := CSS.CubeChart.chart_support (evaluations P)
    (Submodule.subset_span (Set.mem_insert _ _)) chart hi hc (evaluations_orthogonal P mom)
    (by simpa using Finset.card_pos.mpr hne) (by simpa using small)
  have oct : P.card = 8 := by simpa using support.1
  exact ⟨oct, fun x hx y hy z hz => octad_ternary_closed P mom oct x y z hx hy hz⟩

theorem reduced_row_flat {ι γ : Type*} (active : Finset ι) (row : γ → ι → F) (i : γ)
    (w : (active.filter fun j => row i j = 1).card ≤ 11)
    (hd : ∀ a b c, ∑ j ∈ active, row a j * row b j * row c j = 0) :
    let P := (Aligned.reducedColumns active (Aligned.column row)).filter fun p => p i = 1
    P = ∅ ∨ IsThreeFlat P := by
  classical
  let R := Aligned.reducedColumns active (Aligned.column row)
  let P := R.filter fun p => p i = 1
  by_cases he : P = ∅
  · exact Or.inl he
  · apply Or.inr
    apply small_moment_flat P _ (Finset.nonempty_iff_ne_empty.mpr he) ((Aligned.reduced_row_card_le active row i).trans w)
    apply Aligned.moments_on_reduced_row
    intro a b c
    rw [← Aligned.sum_reduced active (Aligned.column row) (fun p => p a * p b * p c) (by simp)]
    exact hd a b c

/-- Each coordinate cuts an affine octad in 0, 4, or 8 points. -/
theorem coordinate_slice {γ : Type*} (P : Finset (γ → F)) (flat : IsThreeFlat P) (i : γ) :
    let n := (P.filter fun x => x i = 1).card
    n = 0 ∨ n = 4 ∨ n = 8 := by
  classical
  let A := P.filter fun x => x i = 1
  let B := P.filter fun x => ¬ x i = 1
  have tot : A.card + B.card = 8 := (Finset.card_filter_add_card_filter_not (s := P) _).trans flat.1
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨a, hA⟩ := ha
      obtain ⟨b, hB⟩ := hb
      obtain ⟨haP, hai⟩ := Finset.mem_filter.mp hA
      obtain ⟨hbP, hbi⟩ := Finset.mem_filter.mp hB
      have binary : ∀ v : F, v ≠ 1 → v = 0 := by decide
      have bi := binary _ hbi
      let flip (x : γ → F) := x + a + b
      have inv (x : γ → F) : flip (flip x) = x := by
        funext j
        change x j + a j + b j + a j + b j = x j
        exact (by decide : ∀ u v w : F, u + v + w + v + w = u) _ _ _
      have eq : A.card = B.card := by
        apply Finset.card_bij' (fun x _ => flip x) (fun x _ => flip x) _ _ (fun x _ => inv x) (fun x _ => inv x)
        · intro x hx
          obtain ⟨hP,hi⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨flat.2 x hP a haP b hbP, ?_⟩
          change x i + a i + b i ≠ 1
          rw [hi, hai, bi]; decide
        · intro x hx
          obtain ⟨hP,hi⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨flat.2 x hP a haP b hbP, ?_⟩
          change x i + a i + b i = 1
          rw [binary _ hi, hai, bi]; decide
      exact Or.inr (Or.inl (by change A.card = 4; omega))
    · have : B.card = 0 := by simp [Finset.not_nonempty_iff_eq_empty.mp hb]
      exact Or.inr (Or.inr (by change A.card = 8; omega))
  · exact Or.inl (by change A.card = 0; simp [Finset.not_nonempty_iff_eq_empty.mp ha])

end CSS.Chart
