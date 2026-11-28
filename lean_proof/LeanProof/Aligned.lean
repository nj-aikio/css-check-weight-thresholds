import LeanProof.Geometry

/-! Local quadratic moment tests and affine evaluation on the binary cube. -/

namespace LeanProof.Aligned

open LeanProof.Geometry

def mul {n : Nat} (u v : Word n) : Word n := fun x => u x && v x

def liftWord {n : Nat} (u : Word n) : Word (n+1) := fun p => u p.2

private theorem lift_rm {n d : Nat} {u : Word n} (hu : RM n d u) : RM (n+1) d (liftWord u) := by
  cases d with
  | zero =>
    have eq : u = zero n := by simpa only [RM] using hu
    subst u
    simp only [RM]
    rfl
  | succ d =>
    refine ⟨fun b => hu, ?_⟩
    change RM n d (add u u)
    rw [add_self]
    exact rm_zero n d

private theorem head_rm (n : Nat) : RM (n+1) 2 (fun p => p.1) := by
  constructor
  · intro b
    exact rm_mono _ (rm_constant n b)
  · change RM n 1 (fun _ => false ^^ true)
    exact rm_constant n true

/-- Binary span of products of two first-order Reed–Muller words. -/
inductive ProductSpan (n : Nat) : Word n → Prop where
  | product {u v} : RM n 2 u → RM n 2 v → ProductSpan n (mul u v)
  | sum {u v} : ProductSpan n u → ProductSpan n v → ProductSpan n (add u v)

private theorem lift_span {u : Word n} (h : ProductSpan n u) : ProductSpan (n+1) (liftWord u) := by
  induction h with
  | product ha hb => exact .product (lift_rm ha) (lift_rm hb)
  | sum _ _ ih₁ ih₂ => exact .sum ih₁ ih₂

/-- Every quadratic evaluation is a sum of products of affine evaluations.
In the induction, the first difference of a quadratic is affine. -/
theorem quadratic_product_span (q : Word n) (hq : RM n 3 q) : ProductSpan n q := by
  induction n with
  | zero =>
    have eq : q = mul q (fun _ => true) := by funext x; simp [mul]
    rw [eq]
    exact .product trivial trivial
  | succ n ih =>
    let d := add (half q false) (half q true)
    have hd : RM n 2 d := hq.2
    have eq : q = add (liftWord (half q false)) (mul (fun p => p.1) (liftWord d)) := by
      funext p
      obtain ⟨b,x⟩ := p
      cases b <;> cases e₀ : q (false,x) <;> cases e₁ : q (true,x) <;>
        simp [add, liftWord, half, mul, d, e₀, e₁]
    rw [eq]
    exact .sum (lift_span (ih _ (hq.1 false))) (.product (head_rm n) (lift_rm hd))

/-- The local self-orthogonality test against affine evaluations is enough
to test every quadratic polynomial. -/
theorem dual_of_affine_products (f : Word n)
    (h : ∀ u v : Word n, RM n 2 u → RM n 2 v → dot f (mul u v) = false) : Dual 3 f := by
  intro q hq
  have hs := quadratic_product_span q hq
  clear hq
  induction hs with
  | product hu hv => exact h _ _ hu hv
  | sum _ _ hu hv => rw [dot_add_right, hu, hv]; rfl

theorem affine_indicator_of_self_orthogonal (f : Word 4)
    (h : ∀ u v : Word 4, RM 4 2 u → RM 4 2 v → dot f (mul u v) = false) : RM 4 2 f :=
  (rm24_perp f).mp (dual_of_affine_products f h)

/-- In four affine coordinates a nonempty support of at most eleven points
passing the moment tests is precisely a nonconstant affine hyperplane. -/
theorem small_support_is_hyperplane (f : Word 4)
    (h : ∀ u v : Word 4, RM 4 2 u → RM 4 2 v → dot f (mul u v) = false)
    (hne : 0 < weight f) (hsmall : weight f ≤ 11) :
    weight f = 8 ∧ ∃ u : Cube 4, u ≠ origin 4 ∧ ∃ b : Bool,
      ∀ p, f p = true ↔ linear 4 u p = b := by
  have hAff := affine_indicator_of_self_orthogonal f h
  have hw := affine4_weights f hAff
  have eight : weight f = 8 := by omega
  refine ⟨eight, ?_⟩
  obtain ⟨b,u,hu⟩ := affine_rep f hAff
  have nonzero : u ≠ origin 4 := by
    rintro rfl
    rw [hu] at eight
    cases b <;> contradiction
  refine ⟨u, nonzero, !b, ?_⟩
  intro p
  rw [hu]
  change (b ^^ linear 4 u p) = true ↔ _
  cases b <;> cases linear 4 u p <;> decide

end LeanProof.Aligned
