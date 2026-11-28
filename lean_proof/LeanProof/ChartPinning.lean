import LeanProof.GeometryTransport
import LeanProof.GeometrySeedSpace
import LeanProof.Gluing

/-! Coordinate restriction and pinning on punctured binary affine charts. -/
namespace LeanProof.ChartPinning
open Geometry GeometryTransport
open GeometrySeedSpace (pointAdd)
local instance (n : Nat) : DecidableEq (Cube n) := cubeDec n

def InBlock (lab : ι → Cube n) (extra : Option ι) (j : ι) : Prop :=
  lab j ≠ origin n ∨ extra = some j

structure Data (xs : List ι) (g : κ → Phase.Word ι) (lab : ι → Cube n) where
  extra : Option ι
  repr : κ → Word n
  affine : ∀ r, RM n 2 (repr r)
  agrees : ∀ r x, x ∈ xs → InBlock lab extra x → repr r (lab x) = g r x
  linearCase : extra = none → ∀ r, repr r (origin n) = false
  isolated : ∀ r, (∀ x ∈ xs, g r x = true → InBlock lab extra x) ∨
    (∀ x ∈ xs, InBlock lab extra x → g r x = false)

def member [DecidableEq ι] (lab : ι → Cube n) (e : Option ι) : ι → Bool :=
  fun x => decide (lab x ≠ origin n ∨ e = some x)

theorem member_iff [DecidableEq ι] {lab : ι → Cube n} {e : Option ι} {x : ι} :
    member lab e x = true ↔ InBlock lab e x := by simp [member, InBlock]

theorem isolated [DecidableEq ι] {xs : List ι} {g : κ → Phase.Word ι}
    {lab : ι → Cube n} (B : Data xs g lab) (all : ∀ x, x ∈ xs) :
    Gluing.Isolated (fun r => ∃ i, g i = r) (member lab B.extra) := by
  rintro _ ⟨i,rfl⟩
  rcases B.isolated i with h | h
  · left
    funext x
    cases eq : g i x
    · simp [Gluing.cut, eq]
    · simp [Gluing.cut, eq, member_iff.mpr (h x (all x) eq)]
  · right
    funext x
    cases eq : member lab B.extra x
    · simp [Gluing.cut, Phase.zero, eq]
    · simp [Gluing.cut, Phase.zero, eq, h x (all x) (member_iff.mp eq)]

private theorem singleton_nonzero [DecidableEq ι] {lab : ι → Cube n}
    (xs : List ι) (extra : Option ι) (p : Cube n) (hn : p ≠ origin n)
    (h : (xs.filter (fun x => decide (lab x = p))).length = 1) :
    ((xs.filter (member lab extra)).filter (fun x => decide (lab x = p))).length = 1 := by
  rw [List.filter_filter]
  apply Eq.trans _ h
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  by_cases eq : lab x = p <;> simp [eq, member, hn]

private theorem singleton_origin [DecidableEq ι] {lab : ι → Cube n} {xs : List ι}
    (nd : xs.Nodup) (p : ι) (hp : p ∈ xs) (base : lab p = origin n) :
    ((xs.filter (member lab (some p))).filter (fun x => decide (lab x = origin n))).length = 1 := by
  rw [List.filter_filter]
  have hf : xs.filter (fun x => decide (lab x = origin n) && member lab (some p) x) =
      xs.filter (fun x => decide (x = p)) := by
    apply List.filter_congr
    intro x _
    by_cases eq : x = p
    · subst x; simp [base,member]
    · by_cases h : lab x = origin n <;> simp [member,eq,Ne.symm eq,h]
  rw [hf, List.filter_eq, List.length_replicate, nd.count, if_pos hp]

theorem trace_on [DecidableEq ι] {xs : List ι} (nd : xs.Nodup) {g : κ → Phase.Word ι}
    {lab : ι → Cube n} (B : Data xs g lab)
    (unique : ∀ p, p ≠ origin n → (xs.filter (fun j => decide (lab j = p))).length = 1)
    (f : Phase.Word ι) (j : ι) (hj : j ∈ xs) (hjB : InBlock lab B.extra j) :
    push lab f (xs.filter (member lab B.extra)) (lab j) = f j := by
  apply push_unique _ _ _ _ (List.mem_filter.mpr ⟨hj,member_iff.mpr hjB⟩)
  by_cases h : lab j = origin n
  · have he := hjB.resolve_left (not_not_intro h)
    rw [he,h]
    exact singleton_origin nd j hj h
  · exact singleton_nonzero xs _ _ h (unique _ h)

theorem punctured_pin [DecidableEq ι] (xs : List ι) (nd : xs.Nodup)
    (g : κ → Phase.Word ι) (lab : ι → Cube n) (B : Data xs g lab)
    (unique : ∀ p, p ≠ origin n → (xs.filter (fun j => decide (lab j = p))).length = 1)
    (he : B.extra = none) (f : Phase.Word ι)
    (tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (∀ r, g r k = (g r i ^^ g r j)) → f k = (f i ^^ f j)) :
    ∃ u, ∀ x ∈ xs, InBlock lab B.extra x → linear n u (lab x) = f x := by
  let w := push lab f (xs.filter (member lab B.extra))
  have pre (p : Cube n) (hn : p ≠ origin n) : ∃ j, j ∈ xs ∧ lab j = p := by
    obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp (unique p hn)
    have hm : q ∈ xs.filter (fun j => decide (lab j = p)) := by simp [hq]
    exact ⟨q,(List.mem_filter.mp hm).1, of_decide_eq_true (List.mem_filter.mp hm).2⟩
  have vals (p : Cube n) (hn : p ≠ origin n) (j : ι) (hj : j ∈ xs) (hl : lab j = p) :
      w p = f j := hl ▸ trace_on nd B unique f j hj (Or.inl (hl.symm ▸ hn))
  have law (r : κ) : ∃ u, B.repr r = linear n u := by
    obtain ⟨c,u,hh⟩ := affine_rep _ (B.affine r)
    have hc : c = false := by simpa [hh] using B.linearCase he r
    subst c
    exact ⟨u,hh.trans (by funext x; simp [affine])⟩
  obtain ⟨u,hu⟩ := GeometrySeedSpace.simplex_pinning w (by
    intro p q hp hq hpq
    have hs : pointAdd n p q ≠ origin n :=
      fun h => hpq (GeometrySeedSpace.eq_of_pointAdd_zero _ _ h)
    have hps : p ≠ pointAdd n p q :=
      fun h => hq (GeometrySeedSpace.eq_zero_of_add_eq_left _ _ h.symm)
    have hqs : q ≠ pointAdd n p q := by
      rw [GeometrySeedSpace.pointAdd_comm]
      exact fun h => hp (GeometrySeedSpace.eq_zero_of_add_eq_left _ _ h.symm)
    obtain ⟨i,hi,pi⟩ := pre p hp
    obtain ⟨j,hj,pj⟩ := pre q hq
    obtain ⟨k,hk,pk⟩ := pre _ hs
    rw [vals _ hs k hk pk, vals _ hp i hi pi, vals _ hq j hj pj]
    apply tri i j k (fun h => hpq (pi.symm.trans ((congrArg lab h).trans pj)))
      (fun h => hps (pi.symm.trans ((congrArg lab h).trans pk)))
      (fun h => hqs (pj.symm.trans ((congrArg lab h).trans pk)))
    intro r
    rw [← B.agrees r k hk (Or.inl (pk.symm ▸ hs)), ← B.agrees r i hi (Or.inl (pi.symm ▸ hp)),
        ← B.agrees r j hj (Or.inl (pj.symm ▸ hq)), pi,pj,pk,(law r).choose_spec,
        GeometrySeedSpace.linear_pointAdd])
  refine ⟨u,fun x hx inB => ?_⟩
  have hn : lab x ≠ origin n := inB.resolve_right (by simp [he])
  exact (hu _ hn).symm.trans (trace_on nd B unique f x hx inB)


end LeanProof.ChartPinning
