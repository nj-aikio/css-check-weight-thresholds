import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace LeanProof.MatchedSpaces

abbrev F := ZMod 2
abbrev Word (t : ℕ) := Fin t → F

def tri {t : ℕ} (x a b : Word t) : F := ∑ i, x i * a i * b i

def onSupport {t : ℕ} (row x y : Word t) : Prop := ∀ i, row i ≠ 0 → x i = y i

def localImage {t : ℕ} (row : Word t) (L : Submodule F (Word t)) (x : Word t) : Prop :=
  ∃ y ∈ L, onSupport row x y

private theorem tri_comm {t : ℕ} (x a b : Word t) : tri x a b = tri x b a := by
  simp only [tri, mul_right_comm]

private theorem tri_replace {t : ℕ} {row x y z : Word t} (eqOn : onSupport row y z) :
    tri x row y = tri x row z := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : row i = 0
  · simp [h]
  · rw [eqOn i h]

private theorem tri_span {t : ℕ} (K : Set (Word t)) (x a : Word t)
    (h : ∀ b ∈ K, tri x a b = 0) :
    ∀ b ∈ Submodule.span F K, tri x a b = 0 := by
  intro b hb
  induction hb using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp [tri]
  | add b c _ _ h₁ h₂ =>
    simp only [tri, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    change tri x a b + tri x a c = 0
    rw [h₁, h₂, zero_add]
  | smul s y _ hy =>
    change ∑ i, x i * a i * (s * y i) = 0
    calc
      _ = ∑ i, s * (x i * a i * y i) := Finset.sum_congr rfl fun _ _ => by ac_rfl
      _ = s * tri x a y := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hy, mul_zero]

/-- Transfer the mixed derivative from C restrictions to A restrictions on a
B row, then extend over the whole B span. -/
theorem transfer_on_B {t : ℕ} (Brows : Set (Word t)) (SA SB SC VA : Submodule F (Word t))
    (generatedB : Submodule.span F Brows = SB)
    (onB : ∀ b ∈ Brows, ∀ a ∈ SA, localImage b SC a)
    (deriv : ∀ x ∈ VA, ∀ b ∈ Brows, ∀ c ∈ SC, tri x b c = 0)
    (x : Word t) (hx : x ∈ VA) (a : Word t) (ha : a ∈ SA) :
    ∀ b ∈ SB, tri x a b = 0 := by
  rw [← generatedB]
  apply tri_span
  intro b hb
  obtain ⟨c, hc, agree⟩ := onB b hb a ha
  rw [tri_comm x a b, tri_replace agree]
  exact deriv x hx b hb c hc

/-- Global bounce for an actual matching. Matched supports are described by
their rows in the common coordinate order. The local inputs are row-space
containment on B supports and self-duality of the B image on A supports. -/
theorem self_dual_bounce {t : ℕ} (Arows Brows : Set (Word t))
    (SA SB SC VA : Submodule F (Word t)) (generatedA : Submodule.span F Arows = SA)
    (generatedB : Submodule.span F Brows = SB) (inc : SA ≤ VA)
    (onB : ∀ b ∈ Brows, ∀ a ∈ SA, localImage b SC a)
    (onA : ∀ a ∈ Arows, ∀ x, (∀ b ∈ SB, tri x a b = 0) → localImage a SB x)
    (deriv : ∀ x ∈ VA, ∀ b ∈ Brows, ∀ c ∈ SC, tri x b c = 0) :
    ∀ x ∈ VA, ∀ a ∈ SA, ∀ a' ∈ SA, tri x a a' = 0 := by
  have bounceB := transfer_on_B Brows SA SB SC VA generatedB onB deriv
  intro x hx a ha a' ha'
  rw [tri_comm x a a']
  rw [← generatedA] at ha
  apply tri_span Arows x a' _ a ha
  intro row hr
  have rowA : row ∈ SA := generatedA ▸ Submodule.subset_span hr
  obtain ⟨b, hb, eqOn⟩ := onA row hr a' (bounceB a' (inc ha') row rowA)
  rw [tri_comm x a' row, tri_replace eqOn]
  exact bounceB x hx row rowA b hb

end LeanProof.MatchedSpaces
