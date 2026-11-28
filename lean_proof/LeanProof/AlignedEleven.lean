import LeanProof.ComponentPinning
import LeanProof.ReducedBridge
import LeanProof.ReducedWeights

namespace Aligned

open LeanProof

/-- At Z distance at least four, physical X-check weight at most eleven and
vanishing of all mixed check--normalizer--normalizer overlaps force every
aligned triple of normalizers to have even overlap on the active mask. -/
theorem css_aligned_eleven {γ : Type} {n : ℕ} (C : CSS.Code n) (row : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range row)) (active : Finset (Fin n))
    (distance : CSS.ZDistanceAtLeast C 4) (weight : ∀ i, CSS.weight (row i) ≤ 11)
    (derivative : ∀ i, ∀ y ∈ C.V, ∀ z ∈ C.V, ∑ j ∈ active, row i j * y j * z j = 0)
    (x y z : CSS.Word n) (hx : x ∈ C.V) (hy : y ∈ C.V) (hz : z ∈ C.V) :
    ∑ j ∈ active, x j * y j * z j = 0 := by
  classical
  let R := ReducedBridge.labels row active
  let lines := ReducedBridge.nzRow R
  let xs := ReducedBridge.coords R
  have rowV (i : γ) : row i ∈ C.V := by
    apply C.stabilizers_le
    rw [span]
    exact Submodule.subset_span ⟨i,rfl⟩
  have full := ReducedBridge.extend_derivative C row span active derivative
  obtain ⟨oct,div⟩ := ReducedWeights.physical_checks row active weight
    (fun i j k => derivative i (row j) (rowV j) (row k) (rowV k))
  apply ReducedBridge.physical_vanishing_of_pin C row span active distance hx hy hz full
  exact ComponentPinning.pin_octad_space xs (ReducedBridge.coords_nodup R)
    (ReducedBridge.coords_cover R) lines div oct
    (fun i _ j _ h => ReducedBridge.separates R i j h) (ReducedBridge.hits row active)
    (ReducedBridge.trace row active x) (ReducedBridge.trace_relation C row span active distance hx)
    (ReducedBridge.trace_mixed C row span active distance hx full)

end Aligned
