import LeanProof.GeometrySeedSpace

namespace LeanProof.Twelve
open Geometry GeometrySeedSpace

private def isZero : {n : Nat} → Word n → Bool
  | 0, f => !(f ())
  | _+1, f => isZero (half f false) && isZero (half f true)

private theorem isZero_spec (f : Word n) : isZero f = true ↔ f = zero n := by
  induction n with
  | zero =>
    constructor
    · intro h; funext p; cases p; cases e : f () <;> simp_all [isZero, zero]
    · rintro rfl; rfl
  | succ n ih =>
    change (_ && _) = true ↔ _
    rw [Bool.and_eq_true, ih, ih]
    constructor
    · rintro ⟨a,b⟩
      funext ⟨i,x⟩
      cases i
      · exact congrFun a x
      · exact congrFun b x
    · rintro rfl; exact ⟨rfl,rfl⟩

private def check : (n d : Nat) → Word n → Bool
  | _, 0, f => isZero f
  | 0, _+1, _ => true
  | n+1, d+1, f => check n (d+1) (half f false) && check n (d+1) (half f true) &&
      check n d (add (half f false) (half f true))

private theorem check_spec (f : Word n) (d : Nat) : check n d f = true ↔ RM n d f := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => exact isZero_spec f
    | succ => exact iff_of_true rfl trivial
  | succ n ih =>
    cases d with
    | zero => exact isZero_spec f
    | succ d =>
      simp only [check, RM, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨u,v⟩,h⟩
        exact ⟨fun b => by cases b <;> assumption, h⟩
      · rintro ⟨h,k⟩
        exact ⟨⟨h false, h true⟩,k⟩

/-- A local obstruction to increasing the cutoff. -/
def indicator : Word 5 := fun (a,b,c,d,_,_) => (a && b) ^^ (c && d)

theorem twelve_point_support :
    weight indicator = 12 ∧ Dual 3 indicator ∧
      ∃ p q r : Cube 5, indicator p = true ∧ indicator q = true ∧ indicator r = true ∧
        indicator (pointAdd 5 (pointAdd 5 p q) r) = false := by
  refine ⟨rfl,(rm_duality indicator (d := 3) (e := 3) rfl).mpr
    ((check_spec indicator 3).mp rfl),?_⟩
  exact ⟨(true,true,false,false,false,()), (false,false,true,true,false,()),
    (true,true,true,false,false,()), rfl, rfl, rfl, rfl⟩

end LeanProof.Twelve
