import LeanProof.PhysicalComponents
import LeanProof.GeometrySeedTrace
import LeanProof.Gluing

namespace LeanProof.PhysicalSeed

open Geometry PhysicalComponents

local instance (n : Nat) : DecidableEq (Cube n) := GeometryTransport.cubeDec n

/-- Starting at an arbitrary generating octad, find an isolated physical
component with either a punctured linear chart or an affine chart. -/
theorem seed_block {ι : Type} [DecidableEq ι] (xs : List ι) (nd : xs.Nodup)
    (S : Phase.BinarySpace ι) (te : GeometryOverlap.TriplyEven xs S)
    (gens : κ → Phase.Word ι) (mem : ∀ i, S.mem (gens i))
    (oct : ∀ i, Phase.weight (gens i) xs = 8)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, gens i x ≠ gens i y) (e : κ) :
    ∃ a b c, let lab := GeometryTransport.label (gens e) (gens a) (gens b) (gens c)
             (∀ p, p ≠ origin 4 → (xs.filter (fun x => decide (lab x = p))).length = 1) ∧
             Nonempty (PhysicalBlock xs gens lab) := by
  obtain ⟨a,b,c,hu,trace⟩ := GeometrySeedTrace.seed_and_affine_traces xs nd S te gens mem oct sep e
  let lab := GeometryTransport.label (gens e) (gens a) (gens b) (gens c)
  let g i := Classical.choose (trace _ (mem i))
  have spec i := Classical.choose_spec (trace _ (mem i))
  exact ⟨a,b,c,hu, physical_block xs nd lab hu gens g (fun i => (spec i).1)
    (fun i => (spec i).2) oct (fun i j => GeometryOverlap.pair_divisibility te (mem i) (mem j))⟩

/-- A word in the full physical row span has a local affine representative.
On a simplex component that representative is homogeneous. -/
theorem represent_on_block {ι : Type} {xs : List ι} {gens : κ → Phase.Word ι}
    {lab : ι → Cube 4} (B : PhysicalBlock xs gens lab) {s : Phase.Word ι}
    (hs : Gluing.Span (fun r => ∃ i, gens i = r) s) :
    ∃ g, RM 4 2 g ∧ (B.extra = none → g (origin 4) = false) ∧
      ∀ x ∈ xs, InBlock lab B.extra x → g (lab x) = s x := by
  induction hs with
  | zero => exact ⟨zero 4, rm_zero _ _, fun _ => rfl,fun _ _ _ => rfl⟩
  | generator h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨B.repr i,B.affine i,fun he => B.linearCase he i,B.agrees i⟩
  | add _ _ ha hb =>
    obtain ⟨g,hg,go,gx⟩ := ha
    obtain ⟨h,hh,ho,hx⟩ := hb
    refine ⟨add g h,rm_add _ _ hg hh, fun he => ?_,fun x xm loc => ?_⟩
    · simp [add,go he,ho he]
    · simp [add,Phase.add,gx x xm loc,hx x xm loc]

/-- Every local affine word is attained when the origin is present, and every
homogeneous linear word is attained when the origin is missing. The other
physical components may be set to zero using isolation. -/
theorem realize_on_block {ι : Type} {xs : List ι} {gens : κ → Phase.Word ι}
    {lab : ι → Cube 4} (B : PhysicalBlock xs gens lab) (S : Phase.BinarySpace ι)
    (mem : ∀ i, S.mem (gens i)) (linearMem : ∀ u, S.mem (fun x => linear 4 u (lab x)))
    {g : Word 4} (hg : RM 4 2 g) (originCond : B.extra = none → g (origin 4) = false) :
    ∃ s, S.mem s ∧ ∀ x ∈ xs, InBlock lab B.extra x → g (lab x) = s x := by
  obtain ⟨b,u,rfl⟩ := affine_rep _ hg
  cases b with
  | false => exact ⟨_,linearMem u,fun _ _ _ => by simp [affine]⟩
  | true =>
    cases he : B.extra with
    | none => simpa using (originCond he)
    | some p =>
      obtain ⟨_,_,i,hi⟩ := B.filledCase p he
      obtain ⟨d,v,hv⟩ := affine_rep _ (B.affine i)
      have h₁ : d = true := by simpa [hv] using hi
      subst d
      refine ⟨_,S.add_mem (S.add_mem (mem i) (linearMem v)) (linearMem u),?_⟩
      intro x hx loc
      have hr := B.agrees i x hx (he ▸ loc)
      rw [hv] at hr
      simp only [Phase.add, ← hr, affine]
      cases linear 4 v (lab x) <;> cases linear 4 u (lab x) <;> rfl

end LeanProof.PhysicalSeed
