import LeanProof.Geometry
import LeanProof.Phase

namespace LeanProof.GeometrySeedSpace

open Geometry

def LinearWord (f : Word n) : Prop := ∃ u, f = linear n u

private theorem affine_false (u : Cube n) : affine n false u = linear n u := by
  funext x; simp [affine]

/-- An affine word taking value one at the completed origin, together with all
homogeneous linear words, generates the entire first-order Reed–Muller code. -/
theorem full_of_crossing (S : Phase.BinarySpace (Cube n))
    (contains : ∀ u, S.mem (linear n u)) (bounded : ∀ f, S.mem f → RM n 2 f)
    {g : Word n} (hg : S.mem g) (cross : g (origin n) = true) :
    ∀ f, S.mem f ↔ RM n 2 f := by
  obtain ⟨b,u,hu⟩ := affine_rep g (bounded g hg)
  have hb : b = true := by simpa [hu] using cross
  subst b
  have h1 := S.add_mem hg (contains u)
  have hi : Phase.add g (linear n u) = constant n true := by
    funext x; simp [hu, Phase.add, affine, constant]
  rw [hi] at h1
  intro f
  refine ⟨bounded f, ?_⟩
  intro hf
  obtain ⟨b,u,rfl⟩ := affine_rep f hf
  cases b
  · rw [affine_false]; exact contains u
  · exact S.add_mem h1 (contains u)

/-- Once seed coordinates are identified, no intermediate binary space is
possible between the homogeneous linear and affine evaluation codes. -/
theorem seed_space_dichotomy (S : Phase.BinarySpace (Cube n))
    (contains : ∀ u, S.mem (linear n u)) (bounded : ∀ f, S.mem f → RM n 2 f) :
    (∀ f, S.mem f ↔ LinearWord f) ∨ (∀ f, S.mem f ↔ RM n 2 f) := by
  by_cases h : ∃ g, S.mem g ∧ g (origin n) = true
  · obtain ⟨g,hg,h0⟩ := h; exact Or.inr (full_of_crossing S contains bounded hg h0)
  · left; intro f
    constructor
    · intro hf
      obtain ⟨b,u,hu⟩ := affine_rep f (bounded f hf)
      cases b with
      | false => exact ⟨u, hu.trans (affine_false u)⟩
      | true => exact False.elim (h ⟨f,hf, by simp [hu]⟩)
    · rintro ⟨u,rfl⟩; exact contains u

def pointAdd : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n+1, (b,x), (c,y) => (b ^^ c, pointAdd n x y)

@[simp] theorem pointAdd_zero_left (x : Cube n) : pointAdd n (origin n) x = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [origin, pointAdd, ih]

@[simp] theorem pointAdd_zero_right (x : Cube n) : pointAdd n x (origin n) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [origin, pointAdd, ih]

@[simp] theorem pointAdd_self (x : Cube n) : pointAdd n x x = origin n := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [origin, pointAdd, ih]

theorem eq_of_pointAdd_zero (x y : Cube n) (h : pointAdd n x y = origin n) : x = y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    have h₁ : (b ^^ c) = false := congrArg Prod.fst h
    have h₂ : pointAdd n x y = origin n := congrArg Prod.snd h
    have hxy := ih _ _ h₂
    cases b <;> cases c <;> simp_all

theorem eq_zero_of_add_eq_left (x y : Cube n) (h : pointAdd n x y = x) : y = origin n := by
  induction n with
  | zero => cases y; rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    have h₁ : (b ^^ c) = b := congrArg Prod.fst h
    have h₂ : pointAdd n x y = x := congrArg Prod.snd h
    have hy := ih _ _ h₂
    cases b <;> cases c <;> simp_all [origin]

theorem pointAdd_comm (x y : Cube n) : pointAdd n x y = pointAdd n y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    simp [pointAdd, ih x y, Bool.xor_comm]

theorem linear_pointAdd (u x y : Cube n) :
    linear n u (pointAdd n x y) = (linear n u x ^^ linear n u y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := u; obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    simp only [linear, pointAdd, ih]
    cases a <;> cases b <;> cases c <;> cases linear n u x <;> cases linear n u y <;> rfl

theorem linear_of_additive (f : Word n)
    (h : ∀ x y, f (pointAdd n x y) = (f x ^^ f y)) : LinearWord f := by
  induction n with
  | zero =>
    have hf := h () ()
    refine ⟨(),?_⟩; funext x; cases x
    simpa [pointAdd, linear] using hf
  | succ n ih =>
    have hb : ∀ x y, half f false (pointAdd n x y) = (half f false x ^^ half f false y) :=
      fun x y => h (false,x) (false,y)
    obtain ⟨u,hu⟩ := ih _ hb
    refine ⟨(f (true,origin n),u),?_⟩; funext ⟨b,x⟩
    have hx : f (false,x) = linear n u x := congrFun hu x
    cases b with
    | false => simpa [linear] using hx
    | true =>
      have hf := h (true,origin n) (false,x)
      simpa [pointAdd, hx, linear] using hf

/-- On the punctured simplex, the weight-three column relations force every
normalizer trace to be the restriction of a homogeneous linear word. -/
theorem simplex_pinning (f : Word n)
    (triangles : ∀ p q, p ≠ origin n → q ≠ origin n → p ≠ q →
      f (pointAdd n p q) = (f p ^^ f q)) :
    ∃ u, ∀ p, p ≠ origin n → f p = linear n u p := by
  classical
  let g : Word n := fun p => if p = origin n then false else f p
  have hg : ∀ p q, g (pointAdd n p q) = (g p ^^ g q) := by
    intro p q
    by_cases hp : p = origin n
    · subst p; simp [g]
    by_cases hq : q = origin n
    · subst q; simp [g]
    by_cases he : p = q
    · subst q; simp [g]
    have hs : pointAdd n p q ≠ origin n := fun h => he (eq_of_pointAdd_zero p q h)
    simpa [g, hp, hq, hs] using triangles p q hp hq he
  obtain ⟨u,hu⟩ := linear_of_additive g hg
  exact ⟨u, fun p hp => by simpa [g,hp] using congrFun hu p⟩

end LeanProof.GeometrySeedSpace
