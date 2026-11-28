import LeanProof.CSS
import LeanProof.GeometrySeedSpace

namespace LeanProof.GeometryCSS

open Geometry GeometrySeedSpace

def bit (x : ZMod 2) : Bool := decide (x ≠ 0)

private theorem triple (a b c : ZMod 2) :
    a+b+c = 0 ↔ bit c = (bit a ^^ bit b) := by decide +revert

/-- Pinning on a physical simplex component. Every three distinct nonzero
points on a line give a weight-three relation on stabilizers. The Z-distance
bound transfers it to each normalizer, whose trace is therefore linear. -/
theorem simplex_normalizer {n : ℕ} (C : CSS.Code n) (hd : CSS.ZDistanceAtLeast C 4)
    (rep : Cube 4 → Fin n)
    (inj : ∀ p q, p ≠ origin 4 → q ≠ origin 4 → rep p = rep q → p = q)
    (rows : ∀ s ∈ C.S, ∃ u, ∀ p, p ≠ origin 4 → bit (s (rep p)) = linear 4 u p)
    {x : CSS.Word n} (hx : x ∈ C.V) :
    ∃ u, ∀ p, p ≠ origin 4 → bit (x (rep p)) = linear 4 u p := by
  apply simplex_pinning (fun p => bit (x (rep p)))
  intro p q hp hq hne
  let r := pointAdd 4 p q
  have hr : r ≠ origin 4 := fun e => hne (eq_of_pointAdd_zero p q e)
  have hpr : p ≠ r := fun e => hq (eq_zero_of_add_eq_left p q e.symm)
  have hqr : q ≠ r := by
    intro e; apply hp; apply eq_zero_of_add_eq_left q p
    rw [pointAdd_comm]; exact e.symm
  apply (triple _ _ _).mp
  apply CSS.three_columns hd (fun e => hne (inj _ _ hp hq e))
    (fun e => hpr (inj _ _ hp hr e)) (fun e => hqr (inj _ _ hq hr e)) _ x hx
  intro s hs
  obtain ⟨u,hu⟩ := rows s hs
  exact (triple _ _ _).mpr (by rw [hu p hp, hu q hq, hu r hr]; exact linear_pointAdd _ _ _)

end LeanProof.GeometryCSS
