import Std

/-! Binary Reed–Muller codes in their truth-table representation.
The degree parameter is a strict bound, so `RM 4 3` means RM(2,4).
Splitting a polynomial in its first variable gives f(0,x) + t·Δf(x). -/

namespace LeanProof.Geometry

def Cube : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Cube n

abbrev Word (n : Nat) := Cube n → Bool
def zero (n : Nat) : Word n := fun _ => false
def add {n : Nat} (u v : Word n) : Word n := fun x => u x ^^ v x
def half {n : Nat} (f : Word (n+1)) (b : Bool) : Word n := fun x => f (b,x)
def join {n : Nat} (u v : Word n) : Word (n+1) := fun (b,x) => if b then v x else u x

@[simp] theorem half_join_false (u v : Word n) : half (join u v) false = u := rfl
@[simp] theorem half_join_true (u v : Word n) : half (join u v) true = v := rfl
@[simp] theorem add_zero (u : Word n) : add u (zero n) = u := by
  funext x; simp [add, zero]
@[simp] theorem zero_add (u : Word n) : add (zero n) u = u := by
  funext x; simp [add, zero]
@[simp] theorem add_self (u : Word n) : add u u = zero n := by
  funext x; change (u x ^^ u x) = false; cases u x <;> rfl

def RM : (n d : Nat) → Word n → Prop
  | n, 0, f => f = zero n
  | 0, _ + 1, _ => True
  | n + 1, d + 1, f =>
    (∀ b, RM n (d+1) (half f b)) ∧ RM n d (add (half f false) (half f true))

theorem rm_zero (n d : Nat) : RM n d (zero n) := by
  induction n generalizing d with
  | zero => cases d <;> first | rfl | trivial
  | succ n ih =>
    cases d with
    | zero => rfl
    | succ d => exact ⟨fun _ => ih _, ih _⟩

theorem rm_mono (f : Word n) (h : RM n d f) : RM n (d+1) f := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => change f = zero _ at h; subst f; exact rm_zero _ _
    | succ d => exact ⟨fun b => ih _ (h.1 b), ih _ h.2⟩

theorem rm_full (f : Word n) : RM n (n+1) f := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => rm_mono _ (ih _), ih _⟩

def dot : {n : Nat} → Word n → Word n → Bool
  | 0, f, g => f () && g ()
  | _+1, f, g => dot (half f false) (half g false) ^^ dot (half f true) (half g true)

@[simp] theorem dot_zero (u : Word n) : dot u (zero n) = false := by
  induction n with
  | zero => simp [dot, zero]
  | succ n ih =>
    change (dot (half u false) (zero n) ^^ dot (half u true) (zero n)) = false
    simp [ih]

private theorem xor_exchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem dot_add_left (u v w : Word n) : dot (add u v) w = (dot u w ^^ dot v w) := by
  induction n with
  | zero =>
    change ((u () ^^ v ()) && w ()) = ((u () && w ()) ^^ (v () && w ()))
    cases u () <;> cases v () <;> cases w () <;> rfl
  | succ n ih =>
    change (dot (add (half u false) (half v false)) (half w false) ^^
            dot (add (half u true) (half v true)) (half w true)) = _
    rw [ih, ih]; exact xor_exchange _ _ _ _

theorem dot_comm (u v : Word n) : dot u v = dot v u := by
  induction n with
  | zero => exact Bool.and_comm ..
  | succ n ih => simp only [dot]; rw [ih (half u false), ih (half u true)]

theorem dot_add_right (u v w : Word n) : dot u (add v w) = (dot u v ^^ dot u w) := by
  rw [dot_comm u, dot_add_left, dot_comm v u, dot_comm w u]

def Dual {n : Nat} (d : Nat) (f : Word n) : Prop :=
  ∀ g, RM n d g → dot f g = false

private theorem dual_step (f : Word (n+1)) :
    Dual (d+1) f ↔
      (∀ b, Dual d (half f b)) ∧ Dual (d+1) (add (half f false) (half f true)) := by
  constructor
  · intro h
    constructor
    · intro b g hg
      cases b with
      | false =>
        have ht : RM (n+1) (d+1) (join g (zero n)) := by
          constructor
          · intro b; cases b <;> first | exact rm_mono _ hg | exact rm_zero _ _
          · simpa using hg
        simpa [dot] using h _ ht
      | true =>
        have ht : RM (n+1) (d+1) (join (zero n) g) := by
          constructor
          · intro b; cases b <;> first | exact rm_zero _ _ | exact rm_mono _ hg
          · simpa using hg
        simpa [dot] using h _ ht
    · intro g hg
      have ht : RM (n+1) (d+1) (join g g) := by
        exact ⟨fun b => by cases b <;> exact hg, by simp [rm_zero]⟩
      simpa [dot, dot_add_left] using h _ ht
  · rintro ⟨hb, hs⟩ g hg
    have ha := hs _ (hg.1 false)
    have hc := hb true _ hg.2
    rw [dot_add_left] at ha
    rw [dot_add_right] at hc
    change (dot (half f false) (half g false) ^^ dot (half f true) (half g true)) = false
    have xor_trans (a b c : Bool) (h : (a ^^ b) = false) (k : (b ^^ c) = false) :
        (a ^^ c) = false := by cases a <;> cases b <;> cases c <;> simp_all
    exact xor_trans _ _ _ ha hc

private theorem dual_zero (f : Word n) : Dual 0 f := by
  intro g hg; simp [RM] at hg; subst g; exact dot_zero _

private theorem dual_full (f : Word n) : Dual (n+1) f ↔ f = zero n := by
  induction n with
  | zero =>
    constructor
    · intro h; funext p; cases p
      simpa [zero, dot] using h (fun _ => true) trivial
    · rintro rfl g _; rw [dot_comm, dot_zero]
  | succ n ih =>
    constructor
    · intro h
      have hb := ((dual_step f).mp h).1
      funext p; obtain ⟨b,x⟩ := p
      exact congrFun ((ih _).mp (hb b)) x
    · rintro rfl g _; rw [dot_comm, dot_zero]

/-- Duality for every binary Reed–Muller order in every dimension. -/
theorem rm_duality (f : Word n) (hd : d + e = n+1) :
    Dual d f ↔ RM n e f := by
  induction n generalizing d e with
  | zero =>
    cases d with
    | zero =>
      have he : e = 1 := by omega
      subst e; exact ⟨fun _ => trivial, fun _ => dual_zero _⟩
    | succ d =>
      have h0 : d = 0 := by omega
      have he : e = 0 := by omega
      subst d; subst e; exact dual_full _
  | succ n ih =>
    cases d with
    | zero =>
      have he : e = n+2 := by omega
      subst e
      exact ⟨fun _ => rm_full _, fun _ => dual_zero _⟩
    | succ d =>
      cases e with
      | zero =>
        have hd' : d = n+1 := by omega
        subst d
        exact dual_full _
      | succ e =>
        rw [dual_step]
        change _ ↔ (∀ b, RM n (e+1) (half f b)) ∧ RM n e (add (half f false) (half f true))
        refine and_congr (forall_congr' fun b => ih _ (by omega)) (ih _ (by omega))

theorem rm24_perp (f : Word 4) : Dual 3 f ↔ RM 4 2 f :=
  rm_duality f (by decide)

theorem rm13_self_dual (f : Word 3) : Dual 2 f ↔ RM 3 2 f :=
  rm_duality f (by decide)

def origin : (n : Nat) → Cube n
  | 0 => ()
  | n+1 => (false, origin n)

def constant (n : Nat) (b : Bool) : Word n := fun _ => b

def linear : (n : Nat) → Cube n → Word n
  | 0, _, _ => false
  | n+1, (a,u), (b,x) => (a && b) ^^ linear n u x

def affine (n : Nat) (b : Bool) (u : Cube n) : Word n :=
  fun x => b ^^ linear n u x

theorem constant_rep (f : Word n) (hf : RM n 1 f) : ∃ b, f = constant n b := by
  induction n with
  | zero => exact ⟨f (), by funext p; cases p; rfl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih (half f false) (hf.1 false)
    have hz : add (half f false) (half f true) = zero n := by simpa [RM] using hf.2
    refine ⟨b, ?_⟩
    funext ⟨c,x⟩
    have h0 : f (false,x) = b := congrFun hb x
    have h1 : (f (false,x) ^^ f (true,x)) = false := congrFun hz x
    cases c
    · exact h0
    · change f (true,x) = b
      cases b <;> cases h : f (true,x) <;> simp_all

theorem rm_constant (n : Nat) (b : Bool) : RM n 1 (constant n b) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun _ => ih, ?_⟩
    change RM n 0 (add (constant n b) (constant n b))
    rw [add_self]; exact rm_zero _ _

private theorem xor_from_difference (x a b d : Bool) (h : (a ^^ x) = d) (ha : a = b) :
    x = (d ^^ b) := by cases x <;> cases a <;> cases b <;> cases d <;> simp_all

/-- A degree-at-most-one polynomial is an affine linear form in the cube coordinates. -/
theorem affine_rep (f : Word n) (hf : RM n 2 f) : ∃ b u, f = affine n b u := by
  induction n with
  | zero => exact ⟨f (), (), by funext p; cases p; simp [affine, linear]⟩
  | succ n ih =>
    obtain ⟨b,u,hu⟩ := ih (half f false) (hf.1 false)
    obtain ⟨s,hs⟩ := constant_rep _ hf.2
    refine ⟨b,(s,u),?_⟩
    funext ⟨c,x⟩
    have ha : f (false,x) = (b ^^ linear n u x) := congrFun hu x
    have hd : (f (false,x) ^^ f (true,x)) = s := congrFun hs x
    cases c
    · simpa [affine, linear] using ha
    · have hx := xor_from_difference _ _ _ _ hd ha
      simpa [affine, linear, Bool.xor_left_comm] using hx

private theorem half_affine {n : Nat} (u : Cube n) (b s t : Bool) :
    half (affine (n+1) b (s,u)) t = affine n (b ^^ (s && t)) u := by
  funext x; simp [half, affine, linear]

theorem rm_affine (b : Bool) (u : Cube n) : RM n 2 (affine n b u) := by
  induction n generalizing b with
  | zero => trivial
  | succ n ih =>
    obtain ⟨s,u⟩ := u
    refine ⟨fun t => by rw [half_affine]; exact ih _ _, ?_⟩
    have h : add (half (affine (n+1) b (s,u)) false) (half (affine (n+1) b (s,u)) true) =
        constant n s := by
      funext x
      simp only [add, half, affine, linear, constant]
      cases b <;> cases s <;> cases linear n u x <;> rfl
    rw [h]; exact rm_constant _ _

@[simp] theorem linear_origin (u : Cube n) : linear n u (origin n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,u⟩ := u; simp [linear, origin, ih]

@[simp] theorem affine_origin (b : Bool) (u : Cube n) : affine n b u (origin n) = b := by
  simp [affine]

theorem rm_add (u v : Word n) (hu : RM n d u) (hv : RM n d v) : RM n d (add u v) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => rw [show u = zero 0 from hu, show v = zero 0 from hv, add_self]; exact rm_zero _ _
    | succ d => trivial
  | succ n ih =>
    cases d with
    | zero =>
      rw [show u = zero _ from hu, show v = zero _ from hv, add_self]; exact rm_zero _ _
    | succ d =>
      refine ⟨fun b => ih _ _ (hu.1 b) (hv.1 b), ?_⟩
      have h := ih _ _ hu.2 hv.2
      have hx : add (half (add u v) false) (half (add u v) true) =
          add (add (half u false) (half u true)) (add (half v false) (half v true)) := by
        funext x; exact xor_exchange _ _ _ _
      rw [hx]; exact h

def weight : {n : Nat} → Word n → Nat
  | 0, f => (f ()).toNat
  | _+1, f => weight (half f false) + weight (half f true)

def punctWeight (f : Word n) := weight f - (f (origin n)).toNat

theorem affine4_weights (f : Word 4) (hf : RM 4 2 f) :
    weight f = 0 ∨ weight f = 8 ∨ weight f = 16 := by
  obtain ⟨b,⟨i,j,k,l,⟨⟩⟩,rfl⟩ := affine_rep _ hf
  clear hf
  revert b i j k l
  decide

theorem punctured_affine4_weights (f : Word 4) (hf : RM 4 2 f) :
    punctWeight f = 0 ∨ punctWeight f = 7 ∨ punctWeight f = 8 ∨ punctWeight f = 15 := by
  obtain ⟨b,⟨i,j,k,l,⟨⟩⟩,rfl⟩ := affine_rep _ hf
  clear hf
  revert b i j k l
  decide

def atOrigin : (n : Nat) → Bool → Word n
  | 0, b => constant 0 b
  | n+1, b => join (atOrigin n b) (zero n)

theorem atOrigin_off (x : Cube n) (hx : x ≠ origin n) (b : Bool) :
    atOrigin n b x = false := by
  induction n with
  | zero => cases x; exact False.elim (hx rfl)
  | succ n ih =>
    obtain ⟨c,x⟩ := x; cases c
    · apply ih x; intro h; subst x; exact hx rfl
    · rfl

theorem dot_atOrigin (g : Word n) (b : Bool) :
    dot (atOrigin n b) g = (b && g (origin n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (dot (atOrigin n b) (half g false) ^^ dot (zero n) (half g true)) = _
    rw [ih, dot_comm (zero n), dot_zero]; simp [origin, half]

def product {n : Nat} (u v : Word n) : Word n := fun x => u x && v x

inductive SchurSpan (n : Nat) : Word n → Prop
  | zero : SchurSpan n (zero n)
  | pair (u v : Cube n) : SchurSpan n (product (linear n u) (linear n v))
  | add {u v} : SchurSpan n u → SchurSpan n v → SchurSpan n (add u v)

theorem schur_lift {f : Word n} (h : SchurSpan n f) : SchurSpan (n+1) (join f f) := by
  induction h with
  | zero =>
    have h : join (zero n) (zero n) = zero (n+1) := by
      funext ⟨b,x⟩; cases b <;> rfl
    rw [h]; exact .zero
  | pair u v =>
    have h : join (product (linear n u) (linear n v)) (product (linear n u) (linear n v)) =
        product (linear (n+1) (false,u)) (linear (n+1) (false,v)) := by
      funext ⟨b,x⟩; cases b <;> simp [join, product, linear]
    rw [h]; exact .pair _ _
  | @add u v _ _ hu hv =>
    have h : join (add u v) (add u v) = add (join u u) (join v v) := by
      funext ⟨b,x⟩; cases b <;> rfl
    rw [h]; exact .add hu hv

@[simp] theorem linear_zero (x : Cube n) : linear n (origin n) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [origin, linear, ih]

/-- Quadratics with zero constant term are spanned by products of two linear forms. -/
theorem quadratic_schur (f : Word n) (hf : RM n 3 f) (h0 : f (origin n) = false) :
    SchurSpan n f := by
  induction n with
  | zero =>
    have h : f = zero 0 := by funext p; cases p; exact h0
    rw [h]; exact .zero
  | succ n ih =>
    have hl := schur_lift (ih (half f false) (hf.1 false) h0)
    obtain ⟨s,u,hu⟩ := affine_rep _ hf.2
    have hr := SchurSpan.pair (n := n+1) (true, origin n) (s,u)
    have hx : f = add (join (half f false) (half f false))
        (product (linear (n+1) (true, origin n)) (linear (n+1) (s,u))) := by
      funext ⟨c,x⟩
      have h : (f (false,x) ^^ f (true,x)) = (s ^^ linear n u x) := congrFun hu x
      cases c
      · simp [add, join, half, product, linear]
      · simp [add, join, half, product, linear]
        cases a : f (false,x) <;> cases b : f (true,x) <;> simp_all
    rw [hx]; exact .add hl hr

theorem dot_schur (f : Word n)
    (h : ∀ u v, dot f (product (linear n u) (linear n v)) = false)
    {g : Word n} (hg : SchurSpan n g) : dot f g = false := by
  induction hg with
  | zero => exact dot_zero _
  | pair u v => exact h _ _
  | add _ _ hu hv => simp [dot_add_right, hu, hv]

/-- The values on the fifteen nonzero columns of a simplex seed extend to an
affine word whenever every pair of seed rows has even overlap with the given word. -/
theorem simplex_extension (f : Word 4)
    (h : ∀ u v, dot f (product (linear 4 u) (linear 4 v)) = false) :
    ∃ g, RM 4 2 g ∧ ∀ x, x ≠ origin 4 → g x = f x := by
  let one := constant 4 true
  let parity := dot f one
  let g := add f (atOrigin 4 parity)
  refine ⟨g, (rm24_perp g).mp ?_, ?_⟩
  · intro q hq
    change dot (add f (atOrigin 4 parity)) q = false
    rw [dot_add_left, dot_atOrigin]
    cases hq0 : q (origin 4) with
    | false => simp [dot_schur f h (quadratic_schur q hq hq0)]
    | true =>
      have h1 : RM 4 3 one := rm_mono _ (rm_mono _ (rm_constant 4 true))
      have hq1 : add q one (origin 4) = false := by simp [add, one, constant, hq0]
      have hz := dot_schur f h (quadratic_schur _ (rm_add _ _ hq h1) hq1)
      simpa [dot_add_right, parity] using hz
  · intro x hx; simp [g, add, atOrigin_off x hx]

end LeanProof.Geometry
