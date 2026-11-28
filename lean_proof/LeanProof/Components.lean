import LeanProof.Geometry

namespace LeanProof.Components

open Geometry

def meet (u v : Word n) : Word n := fun x => u x && v x

private theorem weight_add_meet (u v : Word n) :
    weight (add u v) + 2 * weight (meet u v) = weight u + weight v := by
  induction n with
  | zero =>
    change ((u () ^^ v ()).toNat + 2 * (u () && v ()).toNat = _)
    cases hu : u () <;> cases hv : v () <;> simp [weight, hu, hv]
  | succ n ih =>
    have h₀ := ih (half u false) (half v false)
    have h₁ := ih (half u true) (half v true)
    change (weight (add (half u false) (half v false)) +
        weight (add (half u true) (half v true))) +
        2 * (weight (meet (half u false) (half v false)) +
          weight (meet (half u true) (half v true))) = _
    simp only [weight]
    omega

private theorem origin_le_weight (f : Word n) : (f (origin n)).toNat ≤ weight f := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (ih (half f false)) (Nat.le_add_right _ _)

private theorem affine_seven (u : Word 4) (hu : RM 4 2 u) (hw : punctWeight u = 7) :
    weight u = 8 ∧ u (origin 4) = true := by
  have hw' := affine4_weights u hu
  unfold punctWeight at hw
  cases h : u (origin 4)
  · simp [h] at hw
    omega
  · refine ⟨?_, rfl⟩
    simp [h] at hw
    omega

/-- On the punctured four-cube two affine seven-sets meet in three or seven points. -/
theorem seven_overlap {u v : Word 4} (hu : RM 4 2 u) (hv : RM 4 2 v)
    (h₁ : punctWeight u = 7) (h₂ : punctWeight v = 7) :
    punctWeight (meet u v) = 3 ∨ punctWeight (meet u v) = 7 := by
  obtain ⟨wa, oa⟩ := affine_seven u hu h₁
  obtain ⟨wb, ob⟩ := affine_seven v hv h₂
  have ws := affine4_weights (add u v) (rm_add u v hu hv)
  have hm := origin_le_weight (meet u v)
  have ow : meet u v (origin 4) = true := by simp [meet, oa, ob]
  simp [ow] at hm
  have wi := weight_add_meet u v
  simp [punctWeight, ow]
  omega

/-- The inside word is evaluated only at the 15 nonzero cube points.
The outside list enumerates its support once apiece. -/
structure Row (α : Type) where
  inside : Word 4
  outside : List α
  distinct : outside.Nodup

def Row.size (s : Row α) := punctWeight s.inside + s.outside.length

def overlap [DecidableEq α] (s t : Row α) : Nat :=
  punctWeight (meet s.inside t.inside) + (s.outside.filter (· ∈ t.outside)).length

private theorem length_one {l : List α} (h : l.length = 1) : ∃ p, l = [p] := by
  cases l with
  | nil => simp at h
  | cons p r => cases r with
    | nil => exact ⟨p,rfl⟩
    | cons => simp at h

private theorem seed_zero {f : Word 4} (hf : RM 4 2 f) (h : punctWeight f = 0) :
    weight f = 0 := by
  have hv := affine4_weights f hf
  unfold punctWeight at h
  cases hh : f (origin 4) <;> simp [hh] at h <;> omega

private theorem weight_meet_zero {u v : Word n} (h : weight v = 0) :
    weight (meet u v) = 0 := by
  induction n with
  | zero =>
    change (v ()).toNat = 0 at h
    change (u () && v ()).toNat = 0
    cases hv : v () <;> simp_all
  | succ n ih =>
    change weight (half v false) + weight (half v true) = 0 at h
    change weight (meet (half u false) (half v false)) +
      weight (meet (half u true) (half v true)) = 0
    have h₀ := ih (u := half u false) (v := half v false) (by omega)
    have h₁ := ih (u := half u true) (v := half v true) (by omega)
    omega

/-- A row crossing the simplex completes it by exactly one outside point.
Every octad meeting the seed stays inside the completed 16-point set, and
every row disjoint from the seed misses that extra point as well. -/
theorem close_around_crossing [DecidableEq α] (rows : ι → Row α)
    (aff : ∀ i, RM 4 2 (rows i).inside)
    (oct : ∀ i, (rows i).size = 8)
    (div : ∀ i j, overlap (rows i) (rows j) % 4 = 0)
    (i : ι) (cross : punctWeight (rows i).inside = 7) :
    ∃ p, (rows i).outside = [p] ∧ ∀ j,
      (punctWeight (rows j).inside = 0 ∧ p ∉ (rows j).outside) ∨
      (punctWeight (rows j).inside = 7 ∧ (rows j).outside = [p]) ∨
      (punctWeight (rows j).inside = 8 ∧ (rows j).outside = []) := by
  have hi := oct i
  unfold Row.size at hi
  obtain ⟨p,hp⟩ := length_one (l := (rows i).outside) (by omega)
  refine ⟨p, hp, ?_⟩
  intro j
  have hj := oct j
  unfold Row.size at hj
  have hd := div i j
  unfold overlap at hd
  rw [hp] at hd
  rcases punctured_affine4_weights _ (aff j) with h | h | h | h
  · refine Or.inl ⟨h, ?_⟩
    intro inc
    have hz := weight_meet_zero (u := (rows i).inside) (seed_zero (aff j) h)
    simp [punctWeight, hz, inc] at hd
  · obtain ⟨q,hq⟩ := length_one (l := (rows j).outside) (by omega)
    refine Or.inr (Or.inl ⟨h,?_⟩)
    have hm := seven_overlap (aff i) (aff j) cross h
    by_cases eq : p = q
    · simpa [eq] using hq
    · simp [hq, eq] at hd
      omega
  · exact Or.inr (Or.inr ⟨h, List.length_eq_zero_iff.mp (by omega)⟩)
  · omega

private theorem origin_iff_seven {f : Word 4} (hf : RM 4 2 f) (hb : punctWeight f ≤ 8) :
    f (origin 4) = true ↔ punctWeight f = 7 := by
  constructor
  · intro h
    have hw := affine4_weights f hf
    have hl := origin_le_weight f
    simp [h] at hl
    simp [punctWeight, h] at hb ⊢
    omega
  · intro h
    exact (affine_seven _ hf h).2

/-- Filling the missing origin with its physical outside coordinate recovers
the affine word of every row, including rows disjoint from the component. -/
theorem completed_origin [DecidableEq α] (rows : ι → Row α)
    (aff : ∀ i, RM 4 2 (rows i).inside) (oct : ∀ i, (rows i).size = 8)
    (div : ∀ i j, overlap (rows i) (rows j) % 4 = 0)
    (i : ι) (cross : punctWeight (rows i).inside = 7) :
    ∃ p, (rows i).outside = [p] ∧
      ∀ j, p ∈ (rows j).outside ↔ (rows j).inside (origin 4) = true := by
  obtain ⟨p,hi,all⟩ := close_around_crossing rows aff oct div i cross
  refine ⟨p,hi,?_⟩
  intro j
  have hb := oct j
  unfold Row.size at hb
  rw [origin_iff_seven (aff j) (by omega)]
  rcases all j with ⟨hw,hp⟩ | ⟨hw,hp⟩ | ⟨hw,hp⟩ <;> simp [hw,hp]

/-- Without a crossing every octad is disjoint from the punctured simplex
or supported inside it. Its affine extension vanishes at the origin. -/
theorem close_without_crossing (rows : ι → Row α)
    (aff : ∀ i, RM 4 2 (rows i).inside) (oct : ∀ i, (rows i).size = 8)
    (none : ∀ i, punctWeight (rows i).inside ≠ 7) (j : ι) :
    (rows j).inside (origin 4) = false ∧ (punctWeight (rows j).inside = 0 ∨
      (punctWeight (rows j).inside = 8 ∧ (rows j).outside = [])) := by
  have hb := oct j
  unfold Row.size at hb
  have h₇ := none j
  have ho := origin_iff_seven (aff j) (by omega)
  constructor
  · cases h : (rows j).inside (origin 4) with
    | false => rfl
    | true => exact False.elim (h₇ (ho.mp h))
  · rcases punctured_affine4_weights _ (aff j) with h | h | h | h
    · exact Or.inl h
    · contradiction
    · exact Or.inr ⟨h, List.length_eq_zero_iff.mp (by omega)⟩
    · omega

private theorem punct_succ (u : Word (n+1)) :
    punctWeight u = punctWeight (half u false) + weight (half u true) := by
  have h := origin_le_weight (half u false)
  change weight (half u false) + weight (half u true) - ((half u false) (origin n)).toNat =
    weight (half u false) - ((half u false) (origin n)).toNat + weight (half u true)
  omega

theorem punct_congr {u v : Word n} (h : ∀ x, x ≠ origin n → u x = v x) :
    punctWeight u = punctWeight v := by
  induction n with
  | zero => simp [punctWeight, weight, origin]
  | succ n ih =>
    rw [punct_succ, punct_succ]
    have h₀ : ∀ x, x ≠ origin n → half u false x = half v false x := by
      intro x hx
      exact h (false,x) (fun e => hx (congrArg Prod.snd e))
    have h₁ : half u true = half v true := by
      funext x
      exact h (true,x) (fun e => Bool.noConfusion (congrArg Prod.fst e))
    rw [ih h₀, h₁]

/-- Seed orthogonality on the physical fifteen coordinates supplies the affine
representatives needed by the closure argument. The conclusion records which
physical point, if any, fills the origin and how every octad meets the component. -/
theorem simplex_octad_gluing [DecidableEq α] (rows : ι → Row α)
    (seed : ∀ i u v, dot (rows i).inside (product (linear 4 u) (linear 4 v)) = false)
    (oct : ∀ i, (rows i).size = 8)
    (div : ∀ i j, overlap (rows i) (rows j) % 4 = 0) :
    ∃ g : ι → Word 4, (∀ i, RM 4 2 (g i)) ∧
      (∀ i x, x ≠ origin 4 → g i x = (rows i).inside x) ∧
      ((∀ j, g j (origin 4) = false ∧
        (punctWeight (rows j).inside = 0 ∨
          (punctWeight (rows j).inside = 8 ∧ (rows j).outside = []))) ∨
       (∃ p, (∃ i, punctWeight (rows i).inside = 7 ∧ (rows i).outside = [p]) ∧
         (∀ j, p ∈ (rows j).outside ↔ g j (origin 4) = true) ∧
         ∀ j, (punctWeight (rows j).inside = 0 ∧ p ∉ (rows j).outside) ∨
           (punctWeight (rows j).inside = 7 ∧ (rows j).outside = [p]) ∨
           (punctWeight (rows j).inside = 8 ∧ (rows j).outside = []))) := by
  classical
  let g i := Classical.choose (simplex_extension (rows i).inside (seed i))
  have gf i := Classical.choose_spec (simplex_extension (rows i).inside (seed i))
  have ga i : RM 4 2 (g i) := (gf i).1
  have ge i : ∀ x, x ≠ origin 4 → g i x = (rows i).inside x := (gf i).2
  let rs i : Row α := { rows i with inside := g i }
  have gw i : punctWeight (rs i).inside = punctWeight (rows i).inside := punct_congr (ge i)
  have go i : (rs i).size = 8 := by
    unfold Row.size
    rw [gw]
    exact oct i
  have gd i j : overlap (rs i) (rs j) % 4 = 0 := by
    have hm : punctWeight (meet (rs i).inside (rs j).inside) =
        punctWeight (meet (rows i).inside (rows j).inside) := punct_congr fun x hx => by
          simp [meet, rs, ge i x hx, ge j x hx]
    unfold overlap
    rw [hm]
    exact div i j
  refine ⟨g,ga,ge,?_⟩
  by_cases hc : ∃ i, punctWeight (rs i).inside = 7
  · obtain ⟨i,hi⟩ := hc
    obtain ⟨p,hp,hj⟩ := close_around_crossing rs ga go gd i hi
    obtain ⟨q,hq,hval⟩ := completed_origin rs ga go gd i hi
    have hsingle : [p] = [q] := hp.symm.trans hq
    have hpq : p = q := by simpa using hsingle
    subst q
    exact Or.inr ⟨p, ⟨i,gw i ▸ hi,hp⟩,hval,fun j => gw j ▸ hj j⟩
  · have hn : ∀ i, punctWeight (rs i).inside ≠ 7 := fun i hi => hc ⟨i,hi⟩
    exact Or.inl fun j => gw j ▸ close_without_crossing rs ga go hn j

end LeanProof.Components
