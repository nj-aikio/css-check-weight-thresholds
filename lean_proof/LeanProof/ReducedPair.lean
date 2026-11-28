import LeanProof.ReducedBridge

namespace LeanProof.ReducedBridge

variable {n : ℕ} {γ : Type}

/-- The pair moment on a physical active mask is the overlap parity of the
two traces on its odd-multiplicity nonzero column classes. -/
theorem trace_pair (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (hd : CSS.ZDistanceAtLeast C 4) {x y : CSS.Word n} (hx : x ∈ C.V) (hy : y ∈ C.V) :
    (Phase.weight (fun p => trace gen A x p && trace gen A y p)
      (coords (labels gen A)) : F) = ∑ j ∈ A, x j * y j := by
  have square : ∀ u : F, u * u = u := by decide
  simpa only [Bool.and_self,mul_assoc,square] using trace_triple C gen span A hd hx hy hy

theorem extend_pair (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (rows : ∀ i, ∀ y ∈ C.V, ∑ j ∈ A, gen i j * y j = 0) :
    ∀ s ∈ C.S, ∀ y ∈ C.V, ∑ j ∈ A, s j * y j = 0 := by
  intro s hs y hy
  rw [span] at hs
  induction hs using Submodule.span_induction with
  | mem w hw => obtain ⟨i,rfl⟩ := hw; exact rows i y hy
  | zero => simp
  | add a b _ _ ia ib => simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ia,ib,add_zero]
  | smul r a _ ia => rcases _root_.Aligned.binary_cases r with rfl|rfl <;> simp [ia]

theorem trace_pair_mixed (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (hd : CSS.ZDistanceAtLeast C 4) {x : CSS.Word n} (hx : x ∈ C.V)
    (derivative : ∀ s ∈ C.S, ∀ y ∈ C.V, ∑ j ∈ A, s j * y j = 0)
    (s : Phase.Word (↥(labels gen A))) (hs : redSpan (labels gen A) s) :
    Phase.weight (fun p => trace gen A x p && s p) (coords (labels gen A)) % 2 = 0 := by
  obtain ⟨a,ha,rfl⟩ := lift_stabilizer C gen span A hs
  have eq := trace_pair C gen span A hd hx (C.stabilizers_le ha)
  have zero := derivative a ha x hx
  simp_rw [mul_comm (a _) (x _)] at zero
  rw [zero] at eq
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp eq)

theorem physical_pair_of_pin (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (hd : CSS.ZDistanceAtLeast C 4) {x y : CSS.Word n} (hx : x ∈ C.V) (hy : y ∈ C.V)
    (derivative : ∀ s ∈ C.S, ∀ b ∈ C.V, ∑ j ∈ A, s j * b j = 0)
    (pin : redSpan (labels gen A) (trace gen A x)) : ∑ j ∈ A, x j * y j = 0 := by
  obtain ⟨s,hs,agree⟩ := lift_stabilizer C gen span A pin
  rw [← trace_pair C gen span A hd hx hy, ← agree,
    trace_pair C gen span A hd (C.stabilizers_le hs) hy]
  exact derivative s hs y hy

end LeanProof.ReducedBridge
