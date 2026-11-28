import LeanProof.GeometryTransport
import LeanProof.SeedConstruction

namespace LeanProof.GeometrySeedTrace

open Geometry GeometryTransport

local instance (n : Nat) : DecidableEq (Cube n) := cubeDec n

/-- The nonzero cells in the seed construction are singleton label fibres. -/
theorem pattern_fibres (xs : List ι) (e a b c : Phase.Word ι)
    (cells : ∀ d i j k : Bool, (d = true ∨ i = true ∨ j = true ∨ k = true) →
      (xs.filter (SeedConstruction.pattern e a b c d i j k)).length = 1) :
    ∀ p, p ≠ origin 4 → (xs.filter (fun x => decide (label e a b c x = p))).length = 1 := by
  rintro ⟨d,i,j,k,⟨⟩⟩ hn
  have nonzero : d = true ∨ i = true ∨ j = true ∨ k = true := by
    cases d <;> cases i <;> cases j <;> cases k <;> simp_all [origin]
  have heq : (fun x => decide (label e a b c x = (d,i,j,k,()))) =
      SeedConstruction.pattern e a b c d i j k := by
    funext x
    apply Bool.eq_iff_iff.mpr
    change decide (((e x,a x,b x,c x,()) : Bool × Bool × Bool × Bool × Unit) = (d,i,j,k,())) = true ↔ _
    simp [SeedConstruction.pattern, and_assoc]
  rw [heq]; exact cells _ _ _ _ nonzero

/-- Every generator octad in a projective, octad-generated triply-even code
lies in a physical 15-point simplex seed on which every codeword is affine. -/
theorem seed_and_affine_traces (xs : List ι) (nodup : xs.Nodup) (S : Phase.BinarySpace ι)
    (te : GeometryOverlap.TriplyEven xs S) (row : κ → Phase.Word ι)
    (mem : ∀ i, S.mem (row i)) (oct : ∀ i, Phase.weight (row i) xs = 8)
    (separates : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, row i x ≠ row i y) (e : κ) :
    ∃ a b c, let lab := label (row e) (row a) (row b) (row c)
             (∀ p, p ≠ origin 4 → (xs.filter (fun x => decide (lab x = p))).length = 1) ∧
             ∀ f, S.mem f → ∃ g, RM 4 2 g ∧ ∀ x ∈ xs, lab x ≠ origin 4 → g (lab x) = f x := by
  obtain ⟨a,b,c,h⟩ := SeedConstruction.simplex_seed_exists xs nodup S te row mem oct separates e
  have hu := pattern_fibres xs _ _ _ _ h
  exact ⟨a,b,c,hu,fun _ hf => trace_affine xs S te (mem e) (mem a) (mem b) (mem c) hf hu⟩

end LeanProof.GeometrySeedTrace
