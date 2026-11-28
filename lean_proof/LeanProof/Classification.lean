import LeanProof.GeometrySeedTrace
import LeanProof.GeometrySeedSpace
import LeanProof.PhysicalComponents
import LeanProof.Gluing
import LeanProof.PhysicalSeed

namespace LeanProof.Classification

open Geometry GeometryTransport GeometrySeedSpace PhysicalComponents

local instance (n : Nat) : DecidableEq (Cube n) := cubeDec n

/-- A nontrivial coordinate partition splits a binary code as a direct sum
exactly when coordinate projection to one part preserves the code. -/
def Indecomposable (S : Phase.BinarySpace ι) : Prop :=
  (∃ w, S.mem w ∧ w ≠ Phase.zero) ∧
    ∀ B : Phase.Word ι, (∀ w, S.mem w → S.mem (Gluing.cut B w)) →
      (∀ x, B x = false) ∨ (∀ x, B x = true)

def Generated (row : κ → Phase.Word ι) (S : Phase.BinarySpace ι) : Prop :=
  ∀ w, S.mem w ↔ Gluing.Span (fun r => ∃ i, row i = r) w

def SingleFibre (lab : ι → Cube 4) (p : Cube 4) : Prop :=
  ∃ i, lab i = p ∧ ∀ j, lab j = p → j = i

def simplexModel (S : Phase.BinarySpace ι) (lab : ι → Cube 4) : Prop :=
  (∀ p, p ≠ origin 4 → SingleFibre lab p) ∧ (∀ i, lab i ≠ origin 4) ∧
    ∀ w, S.mem w ↔ ∃ u, ∀ i, w i = linear 4 u (lab i)

def affineModel (S : Phase.BinarySpace ι) (lab : ι → Cube 4) : Prop :=
  (∀ p, SingleFibre lab p) ∧
    ∀ w, S.mem w ↔ ∃ b u, ∀ i, w i = affine 4 b u (lab i)

private theorem unique_fibre (xs : List ι) (all : ∀ x, x ∈ xs) (lab : ι → Cube 4)
    {p : Cube 4} (one : (xs.filter (fun x => decide (lab x = p))).length = 1) :
    SingleFibre lab p := by
  let l := xs.filter (fun x => decide (lab x = p))
  have hz : l.length = 1 := one
  have member (j : ι) : j ∈ l ↔ lab j = p := by simp [l,all]
  cases he : l with
  | nil => simp [he] at hz
  | cons i tail =>
    cases tail with
    | cons => simp [he] at hz
    | nil =>
      refine ⟨i,(member i).mp (by simp [he]),?_⟩
      intro j hj; simpa [he] using (member j).mpr hj

private theorem covered (xs : List ι) (all : ∀ x, x ∈ xs) (S : Phase.BinarySpace ι)
    (row : κ → Phase.Word ι) (spans : Generated row S) (indec : Indecomposable S)
    (lab : ι → Cube 4) (B : PhysicalBlock xs row lab)
    (unique : ∀ p, p ≠ origin 4 → (xs.filter fun x => decide (lab x = p)).length = 1) :
    ∀ x, InBlock lab B.extra x := by
  classical
  let mask := fun x => decide (InBlock lab B.extra x)
  have isolated : Gluing.Isolated (fun r => ∃ i, row i = r) mask := by
    rintro _ ⟨i,rfl⟩
    rcases B.isolated i with hi | hi
    · left; funext x
      by_cases hx : row i x = true
      · simp [Gluing.cut, mask, hx, hi x (all x) hx]
      · cases h : row i x <;> simp_all [Gluing.cut]
    · right; funext x
      by_cases hx : InBlock lab B.extra x
      · simp [Gluing.cut, mask, hx, hi x (all x) hx, Phase.zero]
      · simp [Gluing.cut, mask, hx, Phase.zero]
  have closed (w : Phase.Word ι) (hw : S.mem w) : S.mem (Gluing.cut mask w) :=
    (spans _).mpr (Gluing.cut_mem isolated ((spans _).mp hw))
  let t : Cube 4 := (true,false,false,false,())
  have hn : t ≠ origin 4 := by intro e; have h : true = false := congrArg Prod.fst e; cases h
  obtain ⟨j,hj,_⟩ := unique_fibre xs all lab (unique t hn)
  have loc : InBlock lab B.extra j := Or.inl (fun he => hn (hj.symm.trans he))
  rcases indec.2 mask closed with h | h
  · have hf := h j; simp [mask,loc] at hf
  · simpa [mask] using h

theorem classify_rows (xs : List ι) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (S : Phase.BinarySpace ι) (te : GeometryOverlap.TriplyEven xs S)
    (row : κ → Phase.Word ι) (mem : ∀ i, S.mem (row i)) (oct : ∀ i, Phase.weight (row i) xs = 8)
    (spans : Generated row S) (indec : Indecomposable S)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, row i x ≠ row i y) (e : κ) :
    ∃ lab, simplexModel S lab ∨ affineModel S lab := by
  classical
  obtain ⟨a,b,c,hu,⟨B⟩⟩ := PhysicalSeed.seed_block xs nd S te row mem oct sep e
  let lab := label (row e) (row a) (row b) (row c)
  have cover := covered xs all S row spans indec lab B hu
  have lin (u : Cube 4) : S.mem (fun x => linear 4 u (lab x)) :=
    seed_linear_mem S (mem e) (mem a) (mem b) (mem c) u
  have single (p : Cube 4) (hp : p ≠ origin 4) : SingleFibre lab p :=
    unique_fibre xs all lab (hu p hp)
  refine ⟨lab, ?_⟩
  cases he : B.extra with
  | none =>
    left
    refine ⟨single, fun i => (cover i).resolve_right (by simp [he]), ?_⟩
    intro w
    constructor
    · intro hw
      obtain ⟨g,hg,h0,matchg⟩ := PhysicalSeed.represent_on_block B ((spans w).mp hw)
      obtain ⟨d,u,hd⟩ := affine_rep g hg
      have hz : d = false := by simpa [hd] using h0 he
      subst d
      exact ⟨u,fun i => by simpa [hd,affine] using (matchg i (all i) (cover i)).symm⟩
    · rintro ⟨u,hw⟩; rw [show w = fun i => linear 4 u (lab i) from funext hw]; exact lin u
  | some o =>
    right
    obtain ⟨_,ho,_⟩ := B.filledCase o he
    constructor
    · intro p; by_cases hp : p = origin 4
      · subst p; refine ⟨o,ho,?_⟩
        intro j hj; have hit := (cover j).resolve_left (fun hjn => hjn hj)
        rw [he] at hit; exact (Option.some.inj hit).symm
      · exact single p hp
    · intro w; constructor
      · intro hw
        obtain ⟨g,hg,_,matchg⟩ := PhysicalSeed.represent_on_block B ((spans w).mp hw)
        obtain ⟨d,u,rfl⟩ := affine_rep g hg
        exact ⟨d,u,fun i => (matchg i (all i) (cover i)).symm⟩
      · rintro ⟨d,u,hw⟩
        obtain ⟨s,hs,matchs⟩ := PhysicalSeed.realize_on_block B S mem lin (rm_affine d u)
          (by simp [he])
        have eq : w = s := funext fun i => (hw i).trans (matchs i (all i) (cover i))
        rw [eq]; exact hs

/-- The columns of a binary generator matrix are nonzero and distinct,
expressed without choosing a basis for the code. -/
def Projective (S : Phase.BinarySpace ι) : Prop :=
  (∀ x, ∃ w, S.mem w ∧ w x = true) ∧
    (∀ x y, x ≠ y → ∃ w, S.mem w ∧ w x ≠ w y)

def OctadGenerated (xs : List ι) (S : Phase.BinarySpace ι) : Prop :=
  ∀ w, S.mem w ↔ Gluing.Span (fun r => S.mem r ∧ Phase.weight r xs = 8) w

private theorem span_property {R : Phase.Word ι → Prop} (P : Phase.Word ι → Prop)
    (hz : P Phase.zero) (hm : ∀ r, R r → P r)
    (ha : ∀ u v, P u → P v → P (Phase.add u v))
    {w : Phase.Word ι} (hw : Gluing.Span R w) : P w := by
  induction hw with
  | zero => exact hz
  | generator h => exact hm _ h
  | add _ _ ih jh => exact ha _ _ ih jh

/-- Classification of every nonzero, indecomposable projective binary
triply-even code generated by octads, at arbitrary finite length. Each
singleton-fibre condition gives a coordinate permutation onto the indicated
15 or 16 vectors, and the biconditional identifies the entire code. -/
theorem projective_octad_classification (xs : List ι) (nd : xs.Nodup) (all : ∀ x, x ∈ xs)
    (S : Phase.BinarySpace ι) (projective : Projective S) (indec : Indecomposable S)
    (te : GeometryOverlap.TriplyEven xs S) (generated : OctadGenerated xs S) :
    ∃ lab, simplexModel S lab ∨ affineModel S lab := by
  classical
  let G := fun r => S.mem r ∧ Phase.weight r xs = 8
  let κ := {r // G r}
  let row : κ → Phase.Word ι := fun i => i.val
  have hR : (fun r => ∃ i : κ, row i = r) = G := by
    funext r; apply propext; constructor
    · rintro ⟨i,rfl⟩; exact i.property
    · intro hr; exact ⟨⟨r,hr⟩,rfl⟩
  have hs : Generated row S := by intro w; rw [hR]; exact generated w
  have existsRow : ∃ r, G r := by
    apply Classical.byContradiction; intro hn
    obtain ⟨w,hw,hnz⟩ := indec.1
    apply hnz
    exact span_property (R := G) (fun w => w = Phase.zero) rfl (fun r hr => False.elim (hn ⟨r,hr⟩))
      (fun u v hu hv => by rw [hu,hv]; exact Phase.zero_add _) ((generated w).mp hw)
  obtain ⟨r,hr⟩ := existsRow
  apply classify_rows xs nd all S te row (fun i => i.property.1) (fun i => i.property.2) hs indec _ ⟨r,hr⟩
  intro x _ y _ hxy
  apply Classical.byContradiction; intro hn
  obtain ⟨w,hw,hd⟩ := projective.2 x y hxy
  apply hd
  exact span_property (R := G) (fun v => v x = v y) rfl
    (fun r hr => by apply Classical.byContradiction; intro h; exact hn ⟨⟨r,hr⟩,h⟩)
    (fun u v hu hv => by simp only [Phase.add,hu,hv]) ((generated w).mp hw)

end LeanProof.Classification
