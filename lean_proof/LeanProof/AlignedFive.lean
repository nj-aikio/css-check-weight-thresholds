import LeanProof.ReducedPair
import LeanProof.ReducedTwo
import LeanProof.TetradPinning

namespace Aligned

open LeanProof

/-- At Z distance at least four, X checks of weight at most five force a
vanishing pair moment whenever the mask annihilates each check--normalizer pair. -/
theorem css_aligned_five {γ : Type} {n : ℕ} (C : CSS.Code n) (row : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range row)) (active : Finset (Fin n))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (row i) ≤ 5)
    (derivative : ∀ i, ∀ y ∈ C.V, ∑ j ∈ active, row i j * y j = 0)
    (x y : CSS.Word n) (hx : x ∈ C.V) (hy : y ∈ C.V) :
    ∑ j ∈ active, x j * y j = 0 := by
  classical
  let R := ReducedBridge.labels row active
  let lines := ReducedBridge.nzRow R
  let xs := ReducedBridge.coords R
  have rowV (i : γ) : row i ∈ C.V := by
    apply C.stabilizers_le
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  have full := ReducedBridge.extend_pair C row span active derivative
  obtain ⟨tet,div⟩ := ReducedTwo.physical_checks row active weight
    (fun i j => derivative i (row j) (rowV j))
  apply ReducedBridge.physical_pair_of_pin C row span active distance hx hy full
  exact TetradPinning.pin_tetrad_space xs (ReducedBridge.coords_nodup R)
    (ReducedBridge.coords_cover R) lines div tet
    (fun i _ j _ h => ReducedBridge.separates R i j h) (ReducedBridge.hits row active)
    (ReducedBridge.trace row active x) (ReducedBridge.trace_relation C row span active distance hx)
    (ReducedBridge.trace_pair_mixed C row span active distance hx full)

end Aligned
