import LeanProof.Aligned
import LeanProof.CSS
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

namespace CSS.CubeChart

open LeanProof.Geometry

abbrev F := ZMod 2
abbrev C4 := Bool × Bool × Bool × Bool × Unit

def scalar (b : Bool) : F := if b then 1 else 0
def readBit (z : F) : Bool := decide (z = 1)
private theorem scalar_bit : ∀ z, scalar (readBit z) = z := by decide
private theorem scalar_xor (a b : Bool) : scalar (a ^^ b) = scalar a + scalar b := by cases a <;> cases b <;> decide
private theorem scalar_and (a b : Bool) : scalar (a && b) = scalar a * scalar b := by cases a <;> cases b <;> decide
private theorem scalar_false (a : Bool) : scalar a = 0 ↔ a = false := by cases a <;> decide

def pack (x : Fin 4 → F) : C4 := (readBit (x 0), readBit (x 1), readBit (x 2), readBit (x 3), ())

theorem pack_injective : Function.Injective pack := by
  intro u v eq
  funext k
  have h0 := congrArg (fun p : C4 => scalar p.1) eq
  have h1 := congrArg (fun p : C4 => scalar p.2.1) eq
  have h2 := congrArg (fun p : C4 => scalar p.2.2.1) eq
  have h3 := congrArg (fun p : C4 => scalar p.2.2.2.1) eq
  simp only [pack, scalar_bit] at h0 h1 h2 h3
  fin_cases k <;> assumption

private theorem weight_sum (f : C4 → Bool) : LeanProof.Geometry.weight (n := 4) f = ∑ p : C4, (f p).toNat := by
  simp only [LeanProof.Geometry.weight, half, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, default]
  ac_rfl

private theorem dot_sum (f g : C4 → Bool) :
    scalar (LeanProof.Geometry.dot (n := 4) f g) = ∑ p : C4, scalar (f p) * scalar (g p) := by
  simp only [LeanProof.Geometry.dot, half, scalar_xor, scalar_and, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_unique, default]
  ac_rfl

private theorem pullback_affine {ι : Type*} (L : Submodule F (ι → F))
    (ones : (fun _ : ι => (1 : F)) ∈ L) (chart : ι → Fin 4 → F)
    (coords : ∀ j, (fun i => chart i j) ∈ L) (u : LeanProof.Geometry.Word 4) (hu : RM 4 2 u) :
    (fun i => scalar (u (pack (chart i)))) ∈ L := by
  obtain ⟨b, ⟨b0,b1,b2,b3,⟨⟩⟩, rfl⟩ := affine_rep u hu
  have hc : (fun _ : ι => scalar b) ∈ L := by
    have h := L.smul_mem (scalar b) ones
    change (fun _ : ι => scalar b * 1) ∈ L at h
    simpa only [mul_one] using h
  have term (b : Bool) (j : Fin 4) : (fun i => scalar b * chart i j) ∈ L :=
    L.smul_mem (scalar b) (coords j)
  have hh := L.add_mem hc (L.add_mem (term b0 0) (L.add_mem (term b1 1)
    (L.add_mem (term b2 2) (term b3 3))))
  simpa only [affine, linear, pack, scalar_xor, scalar_and, scalar_bit,
    show scalar false = 0 by rfl, _root_.add_zero] using hh

set_option maxHeartbeats 1000000 in
/-- Pull the affine moment tests to the injective chart, then apply exact
duality on the whole 16-point cube. The image fills a nonconstant hyperplane. -/
theorem chart_support {ι : Type*} [Fintype ι] (L : Submodule F (ι → F))
    (ones : (fun _ : ι => (1 : F)) ∈ L) (chart : ι → Fin 4 → F) (inj : Function.Injective chart)
    (coords : ∀ k, (fun i => chart i k) ∈ L)
    (orth : ∀ f ∈ L, ∀ g ∈ L, ∑ i, f i * g i = 0)
    (pos : 0 < Fintype.card ι) (small : Fintype.card ι ≤ 11) :
    Fintype.card ι = 8 ∧ ∃ a : Cube 4, a ≠ origin 4 ∧ ∃ b : Bool,
      ∀ p, (∃ i, pack (chart i) = p) ↔ linear 4 a p = b := by
  classical
  let pt : ι → C4 := fun i => pack (chart i)
  have hpt : Function.Injective pt := pack_injective.comp inj
  let S := Finset.univ.image pt
  let f : C4 → Bool := fun p => decide (p ∈ S)
  have hw : LeanProof.Geometry.weight (n := 4) f = Fintype.card ι := by
    rw [weight_sum]
    have hb : ∀ p, (f p).toNat = if p ∈ S then 1 else 0 := by
      intro p; by_cases h : p ∈ S <;> simp [f, h]
    simp only [hb, Finset.sum_ite_mem_eq, Finset.sum_const, smul_eq_mul, mul_one,
      S, Finset.card_image_of_injective _ hpt, Finset.card_univ]
  have readSum (q : C4 → Bool) : scalar (LeanProof.Geometry.dot (n := 4) f q) = ∑ i, scalar (q (pt i)) := by
    rw [dot_sum]
    have hb (p : C4) : scalar (f p) * scalar (q p) = if p ∈ S then scalar (q p) else 0 := by
      by_cases h : p ∈ S <;> simp [f, h, scalar]
    simp only [hb, Finset.sum_ite_mem_eq, S, Finset.sum_image (fun _ _ _ _ h => hpt h)]
  have test (u v : LeanProof.Geometry.Word 4) (hu : RM 4 2 u) (hv : RM 4 2 v) :
      LeanProof.Geometry.dot (n := 4) f (LeanProof.Aligned.mul u v) = false := by
    apply (scalar_false _).mp
    rw [readSum]
    simp only [LeanProof.Aligned.mul, scalar_and]
    exact orth _ (pullback_affine L ones chart coords u hu) _ (pullback_affine L ones chart coords v hv)
  obtain ⟨height, a, ha, b, h⟩ := LeanProof.Aligned.small_support_is_hyperplane f test
    (by simpa only [hw] using pos) (by simpa only [hw] using small)
  refine ⟨hw.symm.trans height, a, ha, b, ?_⟩
  intro p
  simpa [f, S, pt] using h p

end CSS.CubeChart
