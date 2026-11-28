import LeanProof.PhysicalComponents
import LeanProof.Gluing
import LeanProof.TetradSeed

namespace LeanProof.TetradComponents

open Geometry
open PhysicalComponents (outside partition_weight mem_outside)
open Components (meet)

local instance (n : Nat) : DecidableEq (Cube n) := GeometryTransport.cubeDec n

def InBlock (lab : ι → Cube 3) (extra : Option ι) (x : ι) : Prop :=
  lab x ≠ origin 3 ∨ extra = some x

structure PhysicalBlock (xs : List ι) (gens : κ → ι → Bool) (label : ι → Cube 3) where
  extra : Option ι
  repr : κ → Word 3
  affine : ∀ i, RM 3 2 (repr i)
  agrees : ∀ i x, x ∈ xs → InBlock label extra x → repr i (label x) = gens i x
  linearCase : extra = none → ∀ i, repr i (origin 3) = false
  filledCase : ∀ p, extra = some p → p ∈ xs ∧ label p = origin 3 ∧ ∃ i, repr i (origin 3) = true
  isolated : ∀ i,
    (∀ x ∈ xs, gens i x = true → InBlock label extra x) ∨
    (∀ x ∈ xs, InBlock label extra x → gens i x = false)

private theorem affine_facts (f : Word 3) (hf : RM 3 2 f) (small : punctWeight f ≤ 4) :
    (punctWeight f = 0 ∨ punctWeight f = 3 ∨ punctWeight f = 4) ∧
    (f (origin 3) = true ↔ punctWeight f = 3) ∧
    (punctWeight f = 0 → ∀ p, f p = false) := by
  obtain ⟨b,⟨i,j,k,⟨⟩⟩,rfl⟩ := affine_rep f hf
  clear hf
  constructor
  · revert b i j k; decide
  constructor
  · revert b i j k; decide
  · intro hw ⟨x,y,z,⟨⟩⟩
    revert b i j k x y z; decide

private theorem odd_meet (f h : Word 3) (hf : RM 3 2 f) (hh : RM 3 2 h)
    (wf : punctWeight f = 3) (wh : punctWeight h = 3) :
    punctWeight (meet f h) % 2 = 1 := by
  obtain ⟨b,⟨i,j,k,⟨⟩⟩,rfl⟩ := affine_rep f hf
  obtain ⟨c,⟨x,y,z,⟨⟩⟩,rfl⟩ := affine_rep h hh
  clear hf hh; revert b i j k c x y z; decide

private theorem one {l : List ι} (h : l.length = 1) : ∃ p, l = [p] := by
  cases l with
  | nil => simp at h
  | cons x xs => cases xs with
    | nil => exact ⟨x,rfl⟩
    | cons => simp at h

/-- On the seven nonzero points a crossing tetrad has three points inside
and one outside. Two crossing traces meet in an odd number of inside points.
Even pairwise intersection therefore forces the same outside point for all. -/
theorem physical_block [DecidableEq ι] [DecidableEq (Cube 3)] (xs : List ι)
    (lab : ι → Cube 3) (unique : ∀ p, p ≠ origin 3 → (xs.filter fun x => decide (lab x = p)).length = 1)
    (gens : κ → ι → Bool) (g : κ → Word 3) (aff : ∀ i, RM 3 2 (g i))
    (tr : ∀ i x, x ∈ xs → lab x ≠ origin 3 → g i (lab x) = gens i x)
    (four : ∀ i, (xs.filter (gens i)).length = 4)
    (even : ∀ i j, (xs.filter (fun x => gens i x && gens j x)).length % 2 = 0) :
    Nonempty (PhysicalBlock xs gens lab) := by
  let out i := outside xs lab (gens i)
  have sz i : punctWeight (g i) + (out i).length = 4 :=
    (partition_weight xs lab unique _ _ (tr i)).symm.trans (four i)
  have F i := affine_facts (g i) (aff i) (by have := sz i; omega)
  have pair i j : (punctWeight (meet (g i) (g j)) + ((out i).filter (· ∈ out j)).length) % 2 = 0 := by
    have pw := partition_weight xs lab unique (fun x => gens i x && gens j x) (meet (g i) (g j))
      (fun x hx hn => by simp only [meet,tr i x hx hn,tr j x hx hn])
    have he : (out i).filter (· ∈ out j) = outside xs lab (fun x => gens i x && gens j x) := by
      unfold out outside
      rw [List.filter_filter]
      apply List.filter_congr
      intro x hx
      apply Bool.eq_iff_iff.mpr
      simp [hx, and_assoc, and_left_comm, and_comm]
    rw [he,← pw]; exact even i j
  have hit i x (hx : x ∈ xs) (hz : lab x = origin 3) (hw : gens i x = true) : x ∈ out i :=
    mem_outside.mpr ⟨hx,hz,hw⟩
  have empty i (hw : punctWeight (g i) = 4) : out i = [] := by
    apply List.length_eq_zero_iff.mp; have := sz i; omega
  have inside i (hw : punctWeight (g i) = 4) x (hx : x ∈ xs) (hb : gens i x = true) :
      lab x ≠ origin 3 := by
    intro hz; have mem := hit i x hx hz hb; simp [empty i hw] at mem
  by_cases cross : ∃ i, punctWeight (g i) = 3
  · obtain ⟨i,hi⟩ := cross
    obtain ⟨p,hp⟩ := one (l := out i) (by have := sz i; omega)
    have hpin : p ∈ out i := by simp [hp]
    obtain ⟨px,po,_⟩ := mem_outside.mp hpin
    have same j (hj : punctWeight (g j) = 3) : out j = [p] := by
      obtain ⟨q,hq⟩ := one (l := out j) (by have := sz j; omega)
      have hd := pair i j
      by_cases pq : p = q
      · simpa [pq] using hq
      · simp [hp,hq,pq] at hd
        have := odd_meet _ _ (aff i) (aff j) hi hj; omega
    have miss j (hj : punctWeight (g j) = 0) : p ∉ out j := by
      intro mem
      have zeroMeet : meet (g i) (g j) = zero 3 := by
        funext x; simp [meet,zero,(F j).2.2 hj x]
      have hd := pair i j
      rw [zeroMeet] at hd
      have z : punctWeight (zero 3) = 0 := rfl
      simp [z,hp,mem] at hd
    have value j : p ∈ out j ↔ (g j) (origin 3) = true := by
      rw [(F j).2.1]
      rcases (F j).1 with hw | hw | hw
      · simp [miss j hw,hw]
      · simp [same j hw,hw]
      · simp [empty j hw,hw]
    refine ⟨⟨some p,g,aff,?_,by simp,?_,?_⟩⟩
    · intro j x hx loc
      rcases loc with hn | eq
      · exact tr j x hx hn
      · cases Option.some.inj eq
        apply Bool.eq_iff_iff.mpr; rw [po,← value]
        exact ⟨fun h => (mem_outside.mp h).2.2,hit j p px po⟩
    · intro q h; cases h; exact ⟨px,po,i,(value i).mp hpin⟩
    · intro j
      rcases (F j).1 with hw | hw | hw
      · right; intro x hx loc
        rcases loc with hn | eq
        · exact (tr j x hx hn).symm.trans ((F j).2.2 hw _)
        · cases Option.some.inj eq
          cases hj : gens j p
          · rfl
          · exact False.elim (miss j hw (hit j p px po hj))
      · left; intro x hx h
        by_cases hz : lab x = origin 3
        · have hm := hit j x hx hz h; rw [same j hw] at hm
          have eq : x = p := by simpa using hm
          exact Or.inr (congrArg some eq.symm)
        · exact Or.inl hz
      · left; intro x hx h; exact Or.inl (inside j hw x hx h)
  · have lin i : (g i) (origin 3) = false := by
      cases h : (g i) (origin 3)
      · rfl
      · exact False.elim (cross ⟨i,(F i).2.1.mp h⟩)
    refine ⟨⟨none,g,aff,?_,fun _ => lin,by simp,?_⟩⟩
    · intro i x hx loc; exact tr i x hx (loc.resolve_right (by simp))
    · intro i; rcases (F i).1 with hw | hw | hw
      · right; intro x hx loc
        exact (tr i x hx (loc.resolve_right (by simp))).symm.trans ((F i).2.2 hw _)
      · exact False.elim (cross ⟨i,hw⟩)
      · left; intro x hx h; exact Or.inl (inside i hw x hx h)

theorem represent_on_block {xs : List ι} {gens : κ → Phase.Word ι} {lab : ι → Cube 3}
    (B : PhysicalBlock xs gens lab) {s : Phase.Word ι}
    (hs : Gluing.Span (fun r => ∃ i, gens i = r) s) :
    ∃ g, RM 3 2 g ∧ (B.extra = none → g (origin 3) = false) ∧
      ∀ x ∈ xs, InBlock lab B.extra x → g (lab x) = s x := by
  induction hs with
  | zero => exact ⟨zero 3,rm_zero _ _,fun _ => rfl,fun _ _ _ => rfl⟩
  | generator h => obtain ⟨i,rfl⟩ := h; exact ⟨B.repr i,B.affine i,fun e => B.linearCase e i,B.agrees i⟩
  | add _ _ hu hv =>
    obtain ⟨u,hu,uo,ux⟩ := hu; obtain ⟨v,hv,vo,vx⟩ := hv
    exact ⟨add u v,rm_add _ _ hu hv,fun he => by simp [add,uo he,vo he],
      fun x hx loc => by simp [add,Phase.add,ux x hx loc,vx x hx loc]⟩

theorem realize_on_block {xs : List ι} {gens : κ → Phase.Word ι} {lab : ι → Cube 3}
    (B : PhysicalBlock xs gens lab) (S : Phase.BinarySpace ι) (mem : ∀ i, S.mem (gens i))
    (linearMem : ∀ u, S.mem (fun x => linear 3 u (lab x))) {g : Word 3}
    (hg : RM 3 2 g) (oc : B.extra = none → g (origin 3) = false) :
    ∃ s, S.mem s ∧ ∀ x ∈ xs, InBlock lab B.extra x → g (lab x) = s x := by
  obtain ⟨b,u,rfl⟩ := affine_rep _ hg
  cases b with
  | false => exact ⟨_,linearMem u,fun _ _ _ => by simp [affine]⟩
  | true =>
    cases he : B.extra with
    | none => simpa using oc he
    | some p =>
      obtain ⟨_,_,i,hi⟩ := B.filledCase p he
      obtain ⟨d,v,hv⟩ := affine_rep _ (B.affine i)
      have hd : d = true := by simpa [hv] using hi
      subst d
      refine ⟨_,S.add_mem (S.add_mem (mem i) (linearMem v)) (linearMem u),?_⟩
      intro x hx loc
      have hr := B.agrees i x hx (by simpa only [he] using loc)
      rw [hv] at hr
      simp only [Phase.add, ← hr, affine]
      cases linear 3 v (lab x) <;> cases linear 3 u (lab x) <;> rfl

/-- Start from any generating tetrad. Its simplex seed and, if present, one
physical point completing the cube give an isolated seven- or eight-point block. -/
theorem seed_block [DecidableEq ι] (xs : List ι) (nd : xs.Nodup) (S : Phase.BinarySpace ι)
    (de : ∀ w, S.mem w → Phase.weight w xs % 4 = 0) (gens : κ → Phase.Word ι)
    (mem : ∀ i, S.mem (gens i)) (four : ∀ i, Phase.weight (gens i) xs = 4)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, gens i x ≠ gens i y) (e : κ) :
    ∃ a b, let lab := TetradSeed.label (gens e) (gens a) (gens b)
           (∀ p, p ≠ origin 3 → (xs.filter fun x => decide (lab x = p)).length = 1) ∧
           Nonempty (PhysicalBlock xs gens lab) := by
  obtain ⟨a,b,hu,trace⟩ := TetradSeed.seed_and_affine_traces xs nd S de gens mem four sep e
  let g i := Classical.choose (trace _ (mem i))
  have hg i := Classical.choose_spec (trace _ (mem i))
  exact ⟨a,b,hu,physical_block xs _ hu gens g (fun i => (hg i).1) (fun i => (hg i).2)
    four (fun i j => TetradSeed.pair_even de (mem i) (mem j))⟩

end LeanProof.TetradComponents
