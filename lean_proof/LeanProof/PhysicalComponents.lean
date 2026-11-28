import LeanProof.Components

namespace LeanProof.PhysicalComponents

open Geometry Components

def cubeSum : {n : Nat} → (Cube n → Nat) → Nat
  | 0, f => f ()
  | _+1, f => cubeSum (fun x => f (false,x)) + cubeSum (fun x => f (true,x))

private theorem sum_add {n : Nat} (f g : Cube n → Nat) :
    cubeSum (fun x => f x + g x) = cubeSum f + cubeSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cubeSum (fun x => f (false,x) + g (false,x)) +
         cubeSum (fun x => f (true,x) + g (true,x)) = _
    rw [ih,ih]
    simp [cubeSum]
    omega

private theorem sum_const_zero : ∀ n, cubeSum (n:=n) (fun _ => 0) = 0
  | 0 => rfl
  | n+1 => by simp [cubeSum,sum_const_zero n]

private theorem sum_delta {n : Nat} (p : Cube n) (f : Cube n → Nat)
    (off : ∀ x, x ≠ p → f x = 0) : cubeSum f = f p := by
  induction n with
  | zero => cases p; rfl
  | succ n ih =>
    obtain ⟨b,p⟩ := p
    have near := ih p (fun x => f (b,x)) (fun x hx => off _ (fun e => hx (congrArg Prod.snd e)))
    have far : (fun x => f (!b,x)) = fun _ => 0 := by
      funext x; apply off; intro e
      have h := congrArg Prod.fst e
      cases b <;> contradiction
    cases b <;> simp only [Bool.not_false, Bool.not_true] at far <;>
      simp only [cubeSum,near,far,sum_const_zero,Nat.zero_add,Nat.add_zero]

def count [DecidableEq (Cube n)] (xs : List α) (label : α → Cube n)
    (w : α → Bool) (p : Cube n) : Nat :=
  (xs.filter fun x => decide (label x = p) && w x).length

private theorem sum_counts [DecidableEq (Cube n)] (xs : List α)
    (label : α → Cube n) (w : α → Bool) :
    cubeSum (count xs label w) = (xs.filter w).length := by
  induction xs with
  | nil => exact sum_const_zero n
  | cons a xs ih =>
    change cubeSum (count (a::xs) label w) = _
    have he : count (a::xs) label w = fun p =>
        (if p = label a then (w a).toNat else 0) + count xs label w p := by
      funext p
      by_cases hp : p = label a
      · subst p; cases ha : w a <;> simp [count, ha, Nat.add_comm]
      · have hq := Ne.symm hp
        cases ha : w a <;> simp [count, hp, hq, ha]
    rw [he, sum_add, ih]
    have hd := sum_delta (label a) (fun p => if p = label a then (w a).toNat else 0)
        (fun p hp => by simp [hp])
    rw [hd]
    cases ha : w a <;> simp [ha, Nat.add_comm]

private theorem sum_weight (g : Word n) : cubeSum (fun x => (g x).toNat) = weight g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change cubeSum (fun x => ((half g false) x).toNat) +
      cubeSum (fun x => ((half g true) x).toNat) = _
    rw [ih,ih]; rfl

private theorem punct_succ (g : Word (n+1)) :
    punctWeight g = punctWeight (half g false) + weight (half g true) := by
  have low {m : Nat} (v : Word m) : (v (origin m)).toNat ≤ weight v := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih => exact Nat.le_trans (ih (half v false)) (Nat.le_add_right _ _)
  have hl := low (half g false)
  change weight (half g false) + weight (half g true) - ((half g false) (origin n)).toNat =
    weight (half g false) - ((half g false) (origin n)).toNat + weight (half g true)
  omega

private theorem sum_puncture (F : Cube n → Nat) (g : Word n)
    (agree : ∀ x, x ≠ origin n → F x = (g x).toNat) :
    cubeSum F = punctWeight g + F (origin n) := by
  induction n with
  | zero => simp [cubeSum,punctWeight,weight,origin]
  | succ n ih =>
    have h₀ := ih (fun x => F (false,x)) (half g false) (fun x hx =>
      agree (false,x) (fun e => hx (congrArg Prod.snd e)))
    have h₁ : (fun x => F (true,x)) = fun x => ((half g true) x).toNat := by
      funext x
      exact agree (true,x) (fun e => Bool.noConfusion (congrArg Prod.fst e))
    change cubeSum (fun x => F (false,x)) + cubeSum (fun x => F (true,x)) = _
    rw [h₀,h₁,sum_weight,punct_succ]
    simp only [origin]; omega

private theorem fibre_constant [DecidableEq (Cube n)] (xs : List α) (label : α → Cube n)
    (w : α → Bool) (p : Cube n) (b : Bool)
    (ag : ∀ x ∈ xs, label x = p → w x = b) :
    count xs label w p = if b then (xs.filter fun x => decide (label x = p)).length else 0 := by
  induction xs with
  | nil => cases b <;> rfl
  | cons a xs ih =>
    have ha := ag a (by simp)
    have ht := ih (fun x hx => ag x (by simp [hx]))
    unfold count at ht ⊢
    by_cases hp : label a = p <;> cases b <;> simp_all

def outside [DecidableEq (Cube n)] (xs : List α) (label : α → Cube n)
    (w : α → Bool) := xs.filter (fun j => decide (label j = origin n) && w j)

/-- The exact Hamming weight on the physical list is the punctured-cube
weight plus the weight on the zero fibre, with arbitrary zero-fibre size. -/
theorem partition_weight [DecidableEq (Cube n)] (xs : List α) (label : α → Cube n)
    (unique : ∀ p, p ≠ origin n → (xs.filter fun x => decide (label x = p)).length = 1)
    (w : α → Bool) (g : Word n)
    (tr : ∀ x ∈ xs, label x ≠ origin n → g (label x) = w x) :
    (xs.filter w).length = punctWeight g + (outside xs label w).length := by
  rw [← sum_counts xs label]
  apply sum_puncture
  intro p hp
  have hc := fibre_constant xs label w p (g p) (fun x hx eq => by
    have h := tr x hx (eq ▸ hp); simpa [eq] using h.symm)
  rw [hc, unique p hp]
  cases g p <;> rfl

theorem mem_outside [DecidableEq (Cube n)] {xs : List α} {label : α → Cube n}
    {w : α → Bool} {j : α} :
    j ∈ outside xs label w ↔ j ∈ xs ∧ label j = origin n ∧ w j = true := by
  simp [outside]

private theorem external_meet [DecidableEq α] [DecidableEq (Cube n)]
    (xs : List α) (label : α → Cube n) (u v : α → Bool) :
    (outside xs label u).filter (· ∈ outside xs label v) =
      outside xs label (fun j => u j && v j) := by
  unfold outside
  rw [List.filter_filter]
  apply List.filter_congr
  intro x hx
  apply Bool.eq_iff_iff.mpr
  simp [hx, and_assoc, and_left_comm, and_comm]

def InBlock (label : α → Cube 4) (extra : Option α) (x : α) : Prop :=
  label x ≠ origin 4 ∨ extra = some x

/-- A physical block comes equipped with a chart and an isolation property
for every generator. Its possible extra coordinate is the missing origin. -/
structure PhysicalBlock (xs : List α) (gens : κ → α → Bool) (label : α → Cube 4) where
  extra : Option α
  repr : κ → Word 4
  affine : ∀ i, RM 4 2 (repr i)
  agrees : ∀ i x, x ∈ xs → InBlock label extra x → repr i (label x) = gens i x
  linearCase : extra = none → ∀ i, repr i (origin 4) = false
  filledCase : ∀ p, extra = some p → p ∈ xs ∧ label p = origin 4 ∧ ∃ i, repr i (origin 4) = true
  isolated : ∀ i,
    (∀ x ∈ xs, gens i x = true → InBlock label extra x) ∨
    (∀ x ∈ xs, InBlock label extra x → gens i x = false)

private theorem zero_word (g : Word n) (h : weight g = 0) (x : Cube n) : g x = false := by
  induction n with
  | zero => cases x; cases he : g () <;> simp_all [weight]
  | succ n ih =>
    change weight (half g false) + weight (half g true) = 0 at h
    obtain ⟨b,x⟩ := x
    cases b <;> apply ih (half g _) (by omega) x

private theorem zero_affine (g : Word 4) (hg : RM 4 2 g) (hw : punctWeight g = 0) :
    ∀ x, g x = false := by
  have ha := affine4_weights g hg
  unfold punctWeight at hw
  apply zero_word
  cases he : g (origin 4) <;> simp [he] at hw <;> omega

private theorem false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

/-- Build the isolated physical component from the singleton nonzero fibres
and the affine traces of its octads. Both total and intersection sizes are
computed directly from the physical rows. -/
theorem physical_block {α : Type} [DecidableEq α] [DecidableEq (Cube 4)] (xs : List α)
    (nodup : xs.Nodup) (label : α → Cube 4)
    (unique : ∀ p, p ≠ origin 4 → (xs.filter fun x => decide (label x = p)).length = 1)
    (gens : κ → α → Bool) (g : κ → Word 4) (aff : ∀ i, RM 4 2 (g i))
    (tr : ∀ i x, x ∈ xs → label x ≠ origin 4 → g i (label x) = gens i x)
    (oct : ∀ i, (xs.filter (gens i)).length = 8)
    (div : ∀ i j, (xs.filter (fun x => gens i x && gens j x)).length % 4 = 0) :
    Nonempty (PhysicalBlock xs gens label) := by
  classical
  let rows (i : κ) : Row α :=
    ⟨g i, outside xs label (gens i), List.Pairwise.filter _ nodup⟩
  have size i : (rows i).size = 8 :=
    (partition_weight xs label unique (gens i) (g i) (tr i)).symm.trans (oct i)
  have hd i j : overlap (rows i) (rows j) % 4 = 0 := by
    let u := gens i
    let v := gens j
    have pw := partition_weight xs label unique (fun x => u x && v x) (meet (g i) (g j))
      (fun x hx hn => by simp only [meet,tr i x hx hn,tr j x hx hn,u,v])
    unfold overlap
    change (punctWeight (meet (g i) (g j)) +
      ((outside xs label u).filter (· ∈ outside xs label v)).length) % 4 = 0
    rw [external_meet, ← pw]
    exact div i j
  have hit i {x} (hx : x ∈ xs) (hz : label x = origin 4) (hw : gens i x = true) :
      x ∈ (rows i).outside := mem_outside.mpr ⟨hx,hz,hw⟩
  by_cases hc : ∃ i, punctWeight (g i) = 7
  · obtain ⟨i,hi⟩ := hc
    obtain ⟨p,hp,cl⟩ := close_around_crossing rows aff size hd i hi
    obtain ⟨q,hq,val⟩ := completed_origin rows aff size hd i hi
    have pq : p = q := by simpa using hp.symm.trans hq
    subst q
    have pm : p ∈ (rows i).outside := by simp [hp]
    obtain ⟨pxs,pz,_⟩ := mem_outside.mp pm
    refine ⟨⟨some p,g,aff,?_,by simp,?_,?_⟩⟩
    · intro j x hx hloc
      rcases hloc with hn | he
      · exact tr j x hx hn
      · have eq : p = x := Option.some.inj he
        subst x
        apply Bool.eq_iff_iff.mpr
        rw [pz, ← val j]
        exact ⟨fun h => (mem_outside.mp h).2.2, fun h => hit j pxs pz h⟩
    · intro v eq; cases eq
      exact ⟨pxs,pz,i,(val i).mp pm⟩
    · intro j
      rcases cl j with ⟨hw,hm⟩ | ⟨_,h⟩ | ⟨_,h⟩
      · right; intro x hx loc
        rcases loc with nz | eq
        · exact (tr j x hx nz).symm.trans (zero_affine _ (aff j) hw _)
        · cases Option.some.inj eq
          exact false_of_ne_true (fun hg => hm (hit j pxs pz hg))
      · left; intro x hx hw
        by_cases nz : label x = origin 4
        · have hx' := hit j hx nz hw
          rw [h] at hx'
          have eq : x = p := by simpa using hx'
          exact Or.inr (congrArg some eq.symm)
        · exact Or.inl nz
      · left; intro x hx hw; left; intro hz
        have hx' := hit j hx hz hw
        simp [h] at hx'
  · have noCross : ∀ i, punctWeight (rows i).inside ≠ 7 := fun i h => hc ⟨i,h⟩
    have cl := close_without_crossing rows aff size noCross
    refine ⟨⟨none,g,aff,?_,fun _ j => (cl j).1,by simp,?_⟩⟩
    · intro j x hx loc; exact tr j x hx (loc.resolve_right (by simp))
    · intro j
      rcases (cl j).2 with h | ⟨_,h⟩
      · right; intro x hx loc
        exact (tr j x hx (loc.resolve_right (by simp))).symm.trans (zero_affine _ (aff j) h _)
      · left; intro x hx hw; left; intro hz
        have hh := hit j hx hz hw
        simp [h] at hh

end LeanProof.PhysicalComponents
