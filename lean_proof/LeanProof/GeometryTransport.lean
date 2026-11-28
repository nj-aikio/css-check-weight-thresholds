import LeanProof.Geometry
import LeanProof.GeometryOverlap

namespace LeanProof.GeometryTransport

open Geometry

def cubeDec : (n : Nat) → DecidableEq (Cube n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI := cubeDec n
    inferInstanceAs (DecidableEq (Bool × Cube n))

local instance (n : Nat) : DecidableEq (Cube n) := cubeDec n

def atPoint (p : Cube n) (b : Bool) : Word n := fun x => if x = p then b else false

theorem dot_atPoint (p : Cube n) (b : Bool) (g : Word n) :
    dot (atPoint p b) g = (b && g p) := by
  induction n with
  | zero => cases p; rfl
  | succ n ih =>
    obtain ⟨t,p⟩ := p
    have same : half (atPoint (t,p) b : Word (n+1)) t = atPoint p b := by
      funext x
      by_cases hx : x = p
      · subst x; simp [half, atPoint]
      · have hn : ((t,x) : Bool × Cube n) ≠ (t,p) := fun e => hx (congrArg Prod.snd e)
        simp [half, atPoint, hn, hx]
    have diff : half (atPoint (t,p) b : Word (n+1)) (!t) = zero n := by
      funext x
      have hn : ((!t,x) : Bool × Cube n) ≠ (t,p) := by
        intro e; have he := congrArg Prod.fst e
        cases t <;> contradiction
      simp [half, atPoint, zero, hn]
    cases t <;> simp only [dot] <;> simp only [same, Bool.not_false, Bool.not_true] at *
    · rw [diff, dot_comm (zero n), dot_zero, ih]; simp [half]
    · rw [diff, dot_comm (zero n), dot_zero, ih]; simp [half]

def parity (xs : List ι) (f : ι → Bool) : Bool :=
  xs.foldr (fun j b => f j ^^ b) false

theorem parity_false (xs : List ι) (f : ι → Bool) :
    parity xs f = false ↔ Phase.weight f xs % 2 = 0 := by
  induction xs with
  | nil => simp [parity, Phase.weight]
  | cons x xs ih =>
    change (f x ^^ parity xs f) = false ↔ _
    have hw : Phase.weight f (x::xs) = (f x).toNat + Phase.weight f xs := by
      cases h : f x <;> simp [Phase.weight, h, Nat.add_comm]
    rw [hw]
    cases hp : parity xs f <;> cases h : f x <;> simp_all <;> omega

def push (lab : ι → Cube n) (f : ι → Bool) : List ι → Word n
  | [] => zero n
  | x::xs => add (atPoint (lab x) (f x)) (push lab f xs)

theorem dot_push (lab : ι → Cube n) (f : ι → Bool) (xs : List ι) (g : Word n) :
    dot (push lab f xs) g = parity xs (fun x => f x && g (lab x)) := by
  induction xs with
  | nil => rw [push, dot_comm, dot_zero]; rfl
  | cons x xs ih => simp [push, dot_add_left, dot_atPoint, ih, parity]

theorem push_eval (lab : ι → Cube n) (f : ι → Bool) (xs : List ι) (p : Cube n) :
    push lab f xs p = parity (xs.filter fun i => decide (lab i = p)) f := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : lab i = p
    · simp [push, add, atPoint, ih, he, parity]
    · simp [push, add, atPoint, ih, he, Ne.symm he]

theorem push_unique (lab : ι → Cube n) (f : ι → Bool) (xs : List ι) (i : ι) (hi : i ∈ xs)
    (hu : (xs.filter fun j => decide (lab j = lab i)).length = 1) :
    push lab f xs (lab i) = f i := by
  rw [push_eval]
  have mem : i ∈ xs.filter (fun j => decide (lab j = lab i)) := by simp [hi]
  generalize xs.filter (fun j => decide (lab j = lab i)) = l at *
  cases l with
  | nil => simp at hu
  | cons a l => cases l with
    | nil => simp at mem; subst a; simp [parity]
    | cons => simp at hu

def label (e a b c : Phase.Word ι) (x : ι) : Cube 4 := (e x,a x,b x,c x,())

theorem seed_linear_mem (S : Phase.BinarySpace ι) {e a b c : Phase.Word ι}
    (he : S.mem e) (ha : S.mem a) (hb : S.mem b) (hc : S.mem c) (u : Cube 4) :
    S.mem (fun x => linear 4 u (label e a b c x)) := by
  have scalar (r : Phase.Word ι) (hr : S.mem r) (b : Bool) :
      S.mem (fun x => b && r x) := by cases b <;> first | exact S.zero_mem | exact hr
  obtain ⟨i,j,k,l,⟨⟩⟩ := u
  exact S.add_mem (scalar e he i) (S.add_mem (scalar a ha j)
    (S.add_mem (scalar b hb k) (S.add_mem (scalar c hc l) S.zero_mem)))

/-- For any physical codeword, count parity on each fibre of the four-row
chart. The 15 singleton nonzero fibres retain the original coordinate values.
Triply even divisibility supplies the two-linear-form orthogonality needed to
complete those 15 values to an affine word. -/
theorem trace_affine (xs : List ι) (S : Phase.BinarySpace ι) (te : GeometryOverlap.TriplyEven xs S)
    {e a b c f : Phase.Word ι} (he : S.mem e) (ha : S.mem a) (hb : S.mem b) (hc : S.mem c)
    (hf : S.mem f) (unique : ∀ p, p ≠ origin 4 →
      (xs.filter (fun j => decide (label e a b c j = p))).length = 1) :
    ∃ g, RM 4 2 g ∧ ∀ i ∈ xs, label e a b c i ≠ origin 4 → g (label e a b c i) = f i := by
  let lab := label e a b c
  let w := push lab f xs
  have h : ∀ u v, dot w (product (linear 4 u) (linear 4 v)) = false := by
    intro u v; rw [show w = push lab f xs from rfl, dot_push, parity_false]
    have hu := seed_linear_mem S he ha hb hc u
    have hv := seed_linear_mem S he ha hb hc v
    have tri := GeometryOverlap.triple_divisibility te hf hu hv
    change Phase.weight (fun x => (f x && linear 4 u (lab x)) && linear 4 v (lab x)) xs % 2 = 0 at tri
    simpa only [product, Bool.and_assoc] using tri
  obtain ⟨g,hg,hx⟩ := simplex_extension w h
  exact ⟨g,hg,fun i hi hn => (hx _ hn).trans (push_unique lab f xs i hi (unique _ hn))⟩

end LeanProof.GeometryTransport
