import LeanProof.LowWeight
import LeanProof.ColumnReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # The local step at every level of the Clifford hierarchy, for CSS rows

`reduced_row_level` is the level-`m` analogue of `CSS.Chart.reduced_row_flat` (which is the
case `m = 3`, cutoff eleven).  Let `row : Fin R → ι → F` be a generating matrix and fix a row
`i`.  Suppose the order-`m` mixed-derivative identities hold for this row:
`∑_{j active} row i j · ∏_{a ∈ T} row a j = 0` for every set `T` of fewer than `m` rows.  If the
active weight of row `i` is below `3 · 2^(m-1)`, its reduced support `P` (the distinct active
columns of odd multiplicity with entry one in row `i`) is empty or an affine `m`-flat:
`2^m` points, closed under `x + y + z`.  No chart and no Kasami–Tokura theorem are used: the
points are transported to the Boolean cube and `LowWeight.dual_low_weight` applies. -/

namespace LeanProof.LevelBridge
open LeanProof.Geometry LeanProof.LowWeight

abbrev F := ZMod 2

def bit (z : F) : Bool := decide (z = 1)
def sc (b : Bool) : F := if b then 1 else 0

theorem binary (z : F) : z = 0 ∨ z = 1 := by fin_cases z <;> simp
@[simp] theorem sc_bit (z : F) : sc (bit z) = z := by
  rcases binary z with h | h <;> subst h <;> decide
@[simp] theorem bit_sc (b : Bool) : bit (sc b) = b := by cases b <;> decide
theorem sc_xor (a b : Bool) : sc (a ^^ b) = sc a + sc b := by cases a <;> cases b <;> decide
theorem sc_and (a b : Bool) : sc (a && b) = sc a * sc b := by cases a <;> cases b <;> decide

/-- Points of `F^n` as vertices of the Boolean cube, first coordinate outermost. -/
def enc : (n : Nat) → (Fin n → F) → Cube n
  | 0, _ => ()
  | n+1, x => (bit (x 0), enc n (Fin.tail x))

def dec : (n : Nat) → Cube n → (Fin n → F)
  | 0, _ => Fin.elim0
  | n+1, (b, c) => Fin.cons (sc b) (dec n c)

theorem dec_enc : ∀ (n : Nat) (x : Fin n → F), dec n (enc n x) = x
  | 0, x => funext (fun i => Fin.elim0 i)
  | n+1, x => by
    simp only [enc, dec, sc_bit, dec_enc n]
    exact Fin.cons_self_tail x

theorem dec_padd : ∀ (n : Nat) (c d : Cube n), dec n (padd n c d) = dec n c + dec n d
  | 0, _, _ => funext (fun i => Fin.elim0 i)
  | n+1, (b, c), (b', d) => by
    simp only [padd, dec, dec_padd n]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sc_xor]
    · simp

/-- The indicator word of a finite point set. -/
def word {n : Nat} (P : Finset (Fin n → F)) : Word n := fun c => decide (dec n c ∈ P)

/-- The two halves of a point set along the first coordinate, as point sets one dimension down. -/
def slice {n : Nat} (P : Finset (Fin (n+1) → F)) (b : Bool) : Finset (Fin n → F) :=
  (P.filter fun p => p 0 = sc b).image Fin.tail

theorem half_word {n : Nat} (P : Finset (Fin (n+1) → F)) (b : Bool) :
    half (word P) b = word (slice P b) := by
  funext c
  simp only [half, word, dec, slice, Finset.mem_image, Finset.mem_filter, decide_eq_decide]
  constructor
  · intro h; exact ⟨_, ⟨h, by simp⟩, by simp⟩
  · rintro ⟨p, ⟨hp, h0⟩, ht⟩
    have : Fin.cons (sc b) (dec n c) = p := by rw [← ht, ← h0]; exact Fin.cons_self_tail p
    rw [this]; exact hp

theorem tail_inj {n : Nat} (P : Finset (Fin (n+1) → F)) (b : Bool) :
    Set.InjOn Fin.tail (P.filter fun p => p 0 = sc b : Set (Fin (n+1) → F)) := by
  intro p hp q hq h
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hq
  rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail q, hp.2, hq.2, h]

theorem card_split {n : Nat} (P : Finset (Fin (n+1) → F)) :
    (P.filter fun p => p 0 = sc false).card + (P.filter fun p => p 0 = sc true).card = P.card := by
  have h := Finset.card_filter_add_card_filter_not (s := P) (fun p => p 0 = sc false)
  have e : (P.filter fun p => ¬ p 0 = sc false) = P.filter fun p => p 0 = sc true := by
    apply Finset.filter_congr; intro p _
    rcases binary (p 0) with h0 | h0 <;> simp [h0, sc]
  rw [e] at h; exact h

theorem weight_word : ∀ {n : Nat} (P : Finset (Fin n → F)), weight (word P) = P.card
  | 0, P => by
    change (decide (dec 0 () ∈ P)).toNat = P.card
    have hu : ∀ p : Fin 0 → F, p = dec 0 () := fun p => funext (fun i => Fin.elim0 i)
    by_cases h : dec 0 () ∈ P
    · have : P = {dec 0 ()} := by
        ext p; simp only [Finset.mem_singleton]; rw [hu p]; simp [h]
      simp [this]
    · have : P = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]; rw [hu p]; exact h
      simp [this]
  | n+1, P => by
    change weight (half (word P) false) + weight (half (word P) true) = P.card
    rw [half_word, half_word, weight_word, weight_word, slice, slice,
      Finset.card_image_of_injOn (tail_inj P false), Finset.card_image_of_injOn (tail_inj P true)]
    exact card_split P

theorem dot_word : ∀ {n : Nat} (P : Finset (Fin n → F)) (g : Word n),
    sc (dot (word P) g) = ∑ p ∈ P, sc (g (enc n p))
  | 0, P, g => by
    change sc (decide (dec 0 () ∈ P) && g ()) = _
    have hu : ∀ p : Fin 0 → F, p = dec 0 () := fun p => funext (fun i => Fin.elim0 i)
    by_cases h : dec 0 () ∈ P
    · have : P = {dec 0 ()} := by
        ext p; simp only [Finset.mem_singleton]; rw [hu p]; simp [h]
      simp [this, enc]
    · have : P = ∅ := by
        ext p; simp only [Finset.notMem_empty, iff_false]; rw [hu p]; exact h
      simp [this, sc]
  | n+1, P, g => by
    change sc (dot (half (word P) false) (half g false) ^^ dot (half (word P) true) (half g true)) = _
    rw [sc_xor, half_word, half_word, dot_word, dot_word, slice, slice,
      Finset.sum_image (fun p hp q hq h => tail_inj P false hp hq h),
      Finset.sum_image (fun p hp q hq h => tail_inj P true hp hq h),
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    have hq : enc (n+1) p = (bit (p 0), enc n (Fin.tail p)) := rfl
    rcases binary (p 0) with h0 | h0
    · simp [h0, sc, hq, bit, half]
    · simp [h0, sc, hq, bit, half]

/-- The set of variables of a monomial mask. -/
def maskSet : (n : Nat) → Cube n → Finset (Fin n)
  | 0, _ => ∅
  | n+1, (t, T) => (if t then {0} else ∅) ∪ (maskSet n T).map (Fin.succEmb n)

theorem card_maskSet : ∀ (n : Nat) (T : Cube n), (maskSet n T).card = deg n T
  | 0, _ => rfl
  | n+1, (t, T) => by
    simp only [maskSet, deg]
    rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_map, card_maskSet n T]
      cases t <;> simp
    · rw [Finset.disjoint_left]
      intro a ha hb
      cases t
      · simp at ha
      · simp only [ite_true, Finset.mem_singleton] at ha
        subst ha
        simp [Fin.succ_ne_zero] at hb

theorem mono_enc : ∀ (n : Nat) (T : Cube n) (p : Fin n → F),
    sc (mono n T (enc n p)) = ∏ a ∈ maskSet n T, p a
  | 0, _, _ => rfl
  | n+1, (t, T), p => by
    simp only [mono, enc, maskSet, sc_and]
    rw [Finset.prod_union]
    · rw [Finset.prod_map, mono_enc n T]
      congr 1
      · cases t
        · simp [sc]
        · rcases binary (p 0) with h | h <;> simp [h, sc, bit]
    · rw [Finset.disjoint_left]
      intro a ha hb
      cases t
      · simp at ha
      · simp only [ite_true, Finset.mem_singleton] at ha
        subst ha
        simp [Fin.succ_ne_zero] at hb

/-- **Moment criterion on the cube.**  A finite point set whose moments of order below `m`
vanish and whose size is below `3 · 2^(m-1)` is empty or an affine `m`-flat. -/
theorem moment_flat {n m : Nat} (hm : m ≤ n) (P : Finset (Fin n → F))
    (mom : ∀ T : Finset (Fin n), T.card < m → ∑ p ∈ P, ∏ a ∈ T, p a = 0)
    (small : 2 * P.card < 3 * 2 ^ m) :
    P = ∅ ∨ (P.card = 2 ^ m ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x + (y + z) ∈ P) := by
  by_cases he : P = ∅
  · exact Or.inl he
  · right
    obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hD : Dual m (word P) := by
      apply dual_of_monomials
      intro T hT
      have h := dot_word P (mono n T)
      simp only [mono_enc] at h
      rw [mom (maskSet n T) (by rw [card_maskSet]; exact hT)] at h
      cases hd : dot (word P) (mono n T)
      · rfl
      · rw [hd] at h; exact absurd h (by decide)
    have hne : word P ≠ zero n := by
      intro hz
      have := congrFun hz (enc n p0)
      simp [word, zero, dec_enc, hp0] at this
    have hw : 2 * weight (word P) < 3 * 2 ^ m := by rw [weight_word]; exact small
    obtain ⟨wc, cl⟩ := dual_low_weight (word P) hm hD hne hw
    refine ⟨by rw [← weight_word]; exact wc, ?_⟩
    intro x hx y hy z hz
    have mem : ∀ q ∈ P, word P (enc n q) = true := fun q hq => by simp [word, dec_enc, hq]
    have := cl _ _ _ (mem x hx) (mem y hy) (mem z hz)
    simpa [word, dec_padd, dec_enc] using this

/-- **Level-`m` reduced row theorem.**  The order-`m` derivative identities for one generating
row, together with active weight below `3 · 2^(m-1)`, force its reduced support to be empty or
an affine `m`-flat of `2^m` points. -/
theorem reduced_row_level {ι : Type*} {R : ℕ} (m : ℕ) (hm : m ≤ R) (active : Finset ι)
    (row : Fin R → ι → F) (i : Fin R)
    (w : 2 * (active.filter fun j => row i j = 1).card < 3 * 2 ^ m)
    (hd : ∀ T : Finset (Fin R), T.card < m → ∑ j ∈ active, row i j * ∏ a ∈ T, row a j = 0) :
    let P := (Aligned.reducedColumns active (Aligned.column row)).filter fun p => p i = 1
    P = ∅ ∨ (P.card = 2 ^ m ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x + (y + z) ∈ P) := by
  intro P
  apply moment_flat hm P _ ((Nat.mul_le_mul_left 2
    (Aligned.reduced_row_card_le active row i)).trans_lt w)
  intro T hT
  have hs := Aligned.sum_reduced active (Aligned.column row) (fun c => c i * ∏ a ∈ T, c a)
    (by simp)
  have hrow : ∑ j ∈ active, (fun c : Fin R → F => c i * ∏ a ∈ T, c a) (Aligned.column row j) = 0 :=
    hd T hT
  rw [hs] at hrow
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl ?_) hrow
  intro c _
  rcases binary (c i) with h | h <;> simp [h]

end LeanProof.LevelBridge
