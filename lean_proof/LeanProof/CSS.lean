module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

namespace CSS

abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The two binary subspaces in the CSS presentation. -/
structure Code (n : ℕ) where
  S : Submodule (ZMod 2) (Word n)
  V : Submodule (ZMod 2) (Word n)
  stabilizers_le : S ≤ V

def dot {n : ℕ} (z x : Word n) : ZMod 2 := ∑ j, z j * x j

def weight {n : ℕ} (z : Word n) : ℕ := (Finset.univ.filter (fun j => z j ≠ 0)).card

def Annihilates {n : ℕ} (z : Word n) (W : Submodule (ZMod 2) (Word n)) : Prop :=
  ∀ x ∈ W, dot z x = 0

/-- Every vector in `Sᗮ ∖ Vᗮ` has weight at least `d` (also defined when that set is empty). -/
def ZDistanceAtLeast {n : ℕ} (C : Code n) (d : ℕ) : Prop :=
  ∀ z : Word n, weight z < d → Annihilates z C.S → Annihilates z C.V

def incidence {n : ℕ} (T : Finset (Fin n)) : Word n := fun j => if j ∈ T then 1 else 0

theorem weight_incidence {n : ℕ} (T : Finset (Fin n)) : weight (incidence T) = T.card := by
  unfold weight
  congr 1
  ext j
  by_cases h : j ∈ T <;> simp [incidence, h]

theorem dot_incidence {n : ℕ} (T : Finset (Fin n)) (x : Word n) :
    dot (incidence T) x = ∑ j ∈ T, x j := by
  simp only [dot, incidence, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  simp

/-- Any short column relation for the stabilizer space is a relation for its normalizers. -/
theorem short_relation {n d : ℕ} {C : Code n} (hd : ZDistanceAtLeast C d)
    (T : Finset (Fin n)) (ht : T.card < d) (hs : ∀ s ∈ C.S, ∑ j ∈ T, s j = 0)
    (x : Word n) (hx : x ∈ C.V) : ∑ j ∈ T, x j = 0 := by
  rw [← dot_incidence]
  exact hd (incidence T) (by simpa only [weight_incidence] using ht)
    (fun s hs' => by simpa only [dot_incidence] using hs s hs') x hx

/-- A short relation among the actual columns of any spanning check matrix
is inherited by every normalizer. The rows may be redundant. -/
theorem short_check_column_relation {n d : ℕ} {C : Code n} (hd : ZDistanceAtLeast C d)
    {ι : Type*} (row : ι → Word n) (hspan : C.S = Submodule.span (ZMod 2) (Set.range row))
    (T : Finset (Fin n)) (ht : T.card < d) (hr : ∀ a, ∑ j ∈ T, row a j = 0)
    (x : Word n) (hx : x ∈ C.V) : ∑ j ∈ T, x j = 0 := by
  apply short_relation hd T ht _ x hx
  intro s hs
  rw [hspan] at hs
  induction hs using Submodule.span_induction with
  | mem s hs => obtain ⟨a, rfl⟩ := hs; exact hr a
  | zero => simp
  | add a b ha hb ia ib => simp only [Pi.add_apply, Finset.sum_add_distrib, ia, ib, add_zero]
  | smul r a ha ia => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ia, mul_zero]

theorem zero_column {n : ℕ} {C : Code n} (hd : ZDistanceAtLeast C 4)
    (i : Fin n) (hs : ∀ s ∈ C.S, s i = 0) (x : Word n) (hx : x ∈ C.V) : x i = 0 := by
  simpa using short_relation hd {i} (by simp) (by simpa using hs) x hx

theorem duplicate_columns {n : ℕ} {C : Code n} (hd : ZDistanceAtLeast C 4)
    (i j : Fin n) (hs : ∀ s ∈ C.S, s i = s j) (x : Word n) (hx : x ∈ C.V) : x i = x j := by
  by_cases hij : i = j
  · rw [hij]
  have hj : i ∉ ({j} : Finset (Fin n)) := by simpa using hij
  have sums (s : Word n) : ∑ k ∈ ({i, j} : Finset (Fin n)), s k = s i + s j := by
    simp [Finset.sum_insert hj]
  have hh : x i + x j = 0 := by
    rw [← sums]
    apply short_relation hd _ (by simp [hj]) _ x hx
    intro s hs'
    rw [sums, hs s hs']
    exact ZModModule.add_self _
  have eq := eq_neg_of_add_eq_zero_left hh
  simpa only [ZMod.neg_eq_self_mod_two] using eq

theorem three_columns {n : ℕ} {C : Code n} (hd : ZDistanceAtLeast C 4)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hs : ∀ s ∈ C.S, s i + s j + s k = 0) (x : Word n) (hx : x ∈ C.V) :
    x i + x j + x k = 0 := by
  let T : Finset (Fin n) := {i, j, k}
  have ht : T.card < 4 := by simp [T, hij, hik, hjk]
  have sums (s : Word n) : ∑ a ∈ T, s a = s i + s j + s k := by
    simp [T, hij, hik, hjk, add_assoc]
  rw [← sums]
  exact short_relation hd T ht (fun s hm => by rw [sums, hs s hm]) x hx

/-- Embed a binary symbol as the representative 0 or 1 modulo 8. -/
def bitValue (b : ZMod 2) : ZMod 8 := b.val

/-- The additive inclusion of binary phase parity into the two signs modulo 8. -/
def signExponent : ZMod 2 →+ ZMod 8 where
  toFun b := 4 * bitValue b
  map_zero' := rfl
  map_add' := by decide

theorem signExponent_injective : Function.Injective signExponent := by
  have h : ∀ a b : ZMod 2, signExponent a = signExponent b → a = b := by decide
  exact fun _ _ => h _ _

def delta {n : ℕ} (h : Word n) (f : Word n → ZMod 8) (x : Word n) := f (x + h) - f x

/-- The actual modulo-eight phase of a product of coordinatewise powers of T. -/
def phase {n : ℕ} (e : Fin n → ZMod 8) (x : Word n) : ZMod 8 := ∑ j, e j * bitValue (x j)

private theorem third_at_coordinate : ∀ e : ZMod 8, ∀ x a b c : ZMod 2,
    (((e * bitValue (((x + c) + b) + a) - e * bitValue ((x + c) + b)) -
       (e * bitValue ((x + c) + a) - e * bitValue (x + c))) -
     ((e * bitValue ((x + b) + a) - e * bitValue (x + b)) -
       (e * bitValue (x + a) - e * bitValue x))) =
      signExponent ((e.val : ZMod 2) * a * b * c) := by decide

/-- All mixed third differences of the actual masked and signed T phase, over
`ZMod 8`, are exactly the active triple parities over `ZMod 2`. -/
theorem phase_third {n : ℕ} (e : Fin n → ZMod 8) (x a b c : Word n) :
    delta c (delta b (delta a (phase e))) x =
      signExponent (∑ j, (e j).val * a j * b j * c j) := by
  unfold delta phase
  simp only [← Finset.sum_sub_distrib, map_sum, Pi.add_apply]
  exact Finset.sum_congr rfl (fun j _ => third_at_coordinate _ _ _ _ _)

theorem phase_third_zero_iff {n : ℕ} (e : Fin n → ZMod 8) (x a b c : Word n) :
    delta c (delta b (delta a (phase e))) x = 0 ↔
      (∑ j, (e j).val * a j * b j * c j : ZMod 2) = 0 := by
  rw [phase_third, ← signExponent.map_zero]
  exact signExponent_injective.eq_iff

theorem dot_add_right {n : ℕ} (z x y : Word n) : dot z (x + y) = dot z x + dot z y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

/-- A Pauli stabilizer amplitude equation for each X check implies the mixed
orthogonality of one stabilizer with two arbitrary X normalizers. -/
theorem mixed_moment_of_pauli_equations {n : ℕ} (C : Code n) (e : Fin n → ZMod 8)
    (heq : ∀ a ∈ C.S, ∃ k : ZMod 8, ∃ z : Word n,
      ∀ x ∈ C.V, delta a (phase e) x = k + signExponent (dot z x))
    {a b c : Word n} (ha : a ∈ C.S) (hb : b ∈ C.V) (hc : c ∈ C.V) :
    (∑ j, (e j).val * a j * b j * c j : ZMod 2) = 0 := by
  obtain ⟨k, z, h⟩ := heq a ha
  have second (x : Word n) (hx : x ∈ C.V) :
      delta b (delta a (phase e)) x = signExponent (dot z b) := by
    change delta a (phase e) (x + b) - delta a (phase e) x = _
    rw [h (x + b) (C.V.add_mem hx hb), h x hx, dot_add_right, map_add]
    simp [← add_assoc]
  apply (phase_third_zero_iff e 0 a b c).mp
  change delta b (delta a (phase e)) (0 + c) - delta b (delta a (phase e)) 0 = 0
  rw [zero_add, second c hc, second 0 C.V.zero_mem, sub_self]

end CSS
