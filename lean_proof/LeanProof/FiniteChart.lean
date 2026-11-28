module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace CSS.Chart

abbrev F := ZMod 2

theorem eval_rank {ι : Type*} [Fintype ι] (L : Submodule F (ι → F))
    (orth : ∀ f ∈ L, ∀ g ∈ L, ∑ i, f i * g i = 0) :
    2 * Module.finrank F L ≤ Fintype.card ι := by
  classical
  let e := dotProductEquiv F ι
  have incl : L.map e.toLinearMap ≤ L.dualAnnihilator := by
    rintro _ ⟨v, hv, rfl⟩
    exact (L.mem_dualAnnihilator _).mpr (fun w hw => orth v hv w hw)
  have hdim := Submodule.finrank_mono incl
  have hmap := (e.submoduleMap L).finrank_eq
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [Module.finrank_pi] at hdual
  omega

/-- A nonempty set of at most eleven distinct points with self-orthogonal
affine evaluations has at most four nonconstant coordinates. The chart
coordinates themselves belong to the evaluation code. -/
theorem four_coordinates {ι : Type*} [Fintype ι] (p : ι) (L : Submodule F (ι → F))
    (ones : (fun _ : ι => (1 : F)) ∈ L)
    (separates : ∀ i j : ι, (∀ f ∈ L, f i = f j) → i = j)
    (orth : ∀ f ∈ L, ∀ g ∈ L, ∑ i, f i * g i = 0) (small : Fintype.card ι ≤ 11) :
    ∃ chart : ι → Fin 4 → F, Function.Injective chart ∧ ∀ k, (fun i => chart i k) ∈ L := by
  classical
  have hdim := eval_rank L orth
  have rankL : Module.finrank F L ≤ 5 := by omega
  let ev : L →ₗ[F] F := (LinearMap.proj p).comp L.subtype
  let K := LinearMap.ker ev
  have proper : K ≠ ⊤ := by
    intro top
    have hone : (⟨_, ones⟩ : L) ∈ K := by rw [top]; trivial
    exact one_ne_zero (show (1 : F) = 0 from hone)
  have dimK := Submodule.finrank_lt proper
  have bound : Module.finrank F K ≤ 4 := by omega
  let b := Module.finBasis F K
  let coord (j : Fin 4) : ι → F :=
    if h : j.val < Module.finrank F K then ((b ⟨j.val, h⟩).val : ι → F) else 0
  refine ⟨fun i j => coord j i, ?_, ?_⟩
  · intro i j ij
    let ei : K →ₗ[F] F := ((LinearMap.proj i).comp L.subtype).comp K.subtype
    let ej : K →ₗ[F] F := ((LinearMap.proj j).comp L.subtype).comp K.subtype
    have eq : ei = ej := by
      apply b.ext
      intro a
      let a' : Fin 4 := ⟨a.val, lt_of_lt_of_le a.isLt bound⟩
      have h := congrFun ij a'
      simpa only [coord, a', dif_pos a.isLt, ei, ej, LinearMap.comp_apply,
        Submodule.subtype_apply, LinearMap.proj_apply] using h
    apply separates i j
    intro f hf
    let d : L := ⟨f - f p • (fun _ => (1 : F)), L.sub_mem hf (L.smul_mem _ ones)⟩
    have hd : d ∈ K := by
      change f p - f p * 1 = 0
      simp
    have hh := LinearMap.congr_fun eq (⟨d, hd⟩ : K)
    change f i - f p * 1 = f j - f p * 1 at hh
    exact sub_left_inj.mp hh
  · intro k
    change coord k ∈ L
    unfold coord
    split
    · exact (b _).val.property
    · exact L.zero_mem

end CSS.Chart
