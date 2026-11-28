import LeanProof.MatchingRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open LeanProof.MatchedRanks (F Word Cap column wt)

namespace LeanProof.MatchedCube

/-- A three-dimensional binary affine cube can be indexed by the dual of
any three-dimensional vector space. Its affine functions are a constant
plus evaluation at a fixed vector. This realizes the puncture-free RM(1,3)
row code with an explicit coordinate equivalence. -/
theorem cap_octad_is_RM13 (B : Submodule F (Word 8)) (cap : Cap B)
    (rankB : Module.finrank F B = 4) :
    ∃ K : Submodule F B, Module.finrank F K = 3 ∧
      ∃ e : Fin 8 ≃ Module.Dual F K, ∀ x : Word 8, x ∈ B ↔
        ∃ c : F, ∃ k : K, ∀ i, x i = c + (e i) k := by
  classical
  have self := LeanProof.MatchedRanks.cap_octad_self_orthogonal cap rankB
  have oneB : (1 : Word 8) ∈ B := by
    apply (LeanProof.Bilinear.orthogonal_iff_mem B (by rw [rankB]) self 1).mp
    intro w hw
    simp only [Pi.one_apply, one_mul]
    apply (LeanProof.MatchedRanks.parity_weight w).mpr
    have h : wt w = 0 ∨ wt w = 4 ∨ wt w = 8 :=
      LeanProof.MatchedRanks.cap_octad_weights cap rankB ⟨w,hw⟩
    rw [even_iff_two_dvd]
    omega
  let f : Module.Dual F B := column B 0
  let K := LinearMap.ker f
  have onto : Function.Surjective f := fun c =>
    ⟨⟨c • 1,B.smul_mem c oneB⟩,by change c*1 = c; exact mul_one _⟩
  have rk := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top,Module.finrank_self,rankB] at rk
  have rankK : Module.finrank F K = 3 := by dsimp [K]; omega
  let coords (i : Fin 8) : Module.Dual F K := (column B i).comp K.subtype
  let center (v : B) : K :=
    ⟨⟨v.val - v.val 0 • 1, B.sub_mem v.property (B.smul_mem _ oneB)⟩,by
      change v.val 0 - v.val 0 * 1 = 0
      simp⟩
  have decompose (v : B) (i : Fin 8) : v.val i = v.val 0 + coords i (center v) := by
    change v.val i = v.val 0 + (v.val i - v.val 0 * 1)
    simp
  have inj : Function.Injective coords := by
    intro i j eq
    apply cap.distinct
    ext v
    change v.val i = v.val j
    rw [decompose v i,eq,← decompose v j]
  letI : Finite (Module.Dual F K) :=
    Finite.of_injective (fun g : Module.Dual F K => (g : K → F)) DFunLike.coe_injective
  letI := Fintype.ofFinite (Module.Dual F K)
  let e := Equiv.ofBijective coords ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,by
    rw [Module.card_eq_pow_finrank (K := F) (V := Module.Dual F K),Subspace.dual_finrank_eq,
      rankK,ZMod.card]
    decide⟩)
  refine ⟨K,rankK,e,?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨x 0,center ⟨x,hx⟩,decompose ⟨x,hx⟩⟩
  · rintro ⟨c,k,agree⟩
    have eq : x = c • 1 + k.val.val := by
      funext i
      change x i = c*1 + k.val.val i
      simpa only [mul_one] using agree i
    exact eq ▸ B.add_mem (B.smul_mem _ oneB) k.val.property

end LeanProof.MatchedCube
