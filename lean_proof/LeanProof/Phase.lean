import Std
import Lean.Elab.Tactic.Omega

/-! Phase exponents are integer representatives, compared modulo eight. A binary
word is a function on the coordinate type; the list of coordinates in a sum may
in particular be `List.finRange n`. -/
namespace LeanProof.Phase

abbrev Word (ι : Type) := ι → Bool

def add {ι : Type} (x y : Word ι) : Word ι := fun j => Bool.xor (x j) (y j)
def zero {ι : Type} : Word ι := fun _ => false

theorem zero_add {ι : Type} (h : Word ι) : add zero h = h := by
  funext j
  change Bool.xor false (h j) = h j
  cases h j <;> rfl

theorem add_cancel {ι : Type} (x h : Word ι) : add (add x h) h = x := by
  funext j
  change Bool.xor (Bool.xor (x j) (h j)) (h j) = x j
  cases x j <;> cases h j <;> rfl

def bit (x : Bool) : Int := if x then 1 else 0

def delta {ι : Type} (h : Word ι) (f : Word ι → Int) (x : Word ι) : Int :=
  f (add x h) - f x

theorem delta_sum {ι : Type} (a b c x : Word ι) (f g : Word ι → Int) :
    delta c (delta b (delta a (fun y => f y + g y))) x =
    delta c (delta b (delta a f)) x + delta c (delta b (delta a g)) x := by
  simp only [delta]
  omega

theorem coordinate_third {ι : Type} (a b c x : Word ι) (j : ι) (e : Int) :
    delta c (delta b (delta a (fun y => e * bit (y j)))) x % 8 =
    (4 * (e * bit (a j) * bit (b j) * bit (c j))) % 8 := by
  simp only [delta, add]
  cases x j <;> cases a j <;> cases b j <;> cases c j <;> simp [bit] <;> omega

def weightedPhase {ι : Type} (e : ι → Int) : List ι → Word ι → Int
  | [], _ => 0
  | j :: js, x => e j * bit (x j) + weightedPhase e js x

def weightedTriple {ι : Type} (e : ι → Int) (a b c : Word ι) : List ι → Int
  | [] => 0
  | j :: js => e j * bit (a j) * bit (b j) * bit (c j) + weightedTriple e a b c js

theorem weighted_third {ι : Type} (e : ι → Int) (coords : List ι) (a b c x : Word ι) :
    delta c (delta b (delta a (weightedPhase e coords))) x % 8 =
    (4 * weightedTriple e a b c coords) % 8 := by
  induction coords with
  | nil => simp [delta, weightedPhase, weightedTriple]
  | cons j js ih =>
    change delta c (delta b (delta a (fun y =>
      e j * bit (y j) + weightedPhase e js y))) x % 8 = _
    rw [delta_sum]
    simp only [weightedTriple]
    have hj := coordinate_third a b c x j (e j)
    omega

/-- Parity of the intersection on odd-power sites, as an integer count. -/
def activeTriple {ι : Type} (e : ι → Int) (a b c : Word ι) : List ι → Int
  | [] => 0
  | j :: js => (if e j % 2 = 1 ∧ a j ∧ b j ∧ c j then 1 else 0)
              + activeTriple e a b c js

theorem active_parity {ι : Type} (e : ι → Int) (a b c : Word ι) (coords : List ι) :
    weightedTriple e a b c coords % 2 = activeTriple e a b c coords % 2 := by
  induction coords with
  | nil => rfl
  | cons j js ih =>
    simp only [weightedTriple, activeTriple]
    cases a j <;> cases b j <;> cases c j <;>
      simp [bit] <;> first | exact ih | (split <;> omega)

structure BinarySpace (ι : Type) where
  mem : Word ι → Prop
  zero_mem : mem zero
  add_mem : ∀ {x y}, mem x → mem y → mem (add x y)

/-- A binary character evaluated in phase-exponent coordinates. -/
structure Character {ι : Type} (V : BinarySpace ι) where
  val : Word ι → Bool
  map_add : ∀ {x y}, V.mem x → V.mem y → val (add x y) = Bool.xor (val x) (val y)

/-- Amplitude equation for a stabilizing Pauli with X label `h` and
Z character `z`. The phase offset absorbs its central phase. -/
def PauliLift {ι : Type} (V : BinarySpace ι) (f : Word ι → Int) (h : Word ι) :=
  ∃ (z : Character V) (k : Int), ∀ x, V.mem x →
    delta h f x % 8 = (k + 4 * bit (z.val x)) % 8

theorem pauli_third_zero {ι : Type} (V : BinarySpace ι) (f : Word ι → Int)
    (h b c x : Word ι) (lift : PauliLift V f h) (hb : V.mem b) (hc : V.mem c)
    (hx : V.mem x) : delta c (delta b (delta h f)) x % 8 = 0 := by
  obtain ⟨z,k,eqn⟩ := lift
  have hxc := V.add_mem hx hc
  have e₁ := eqn (add (add x c) b) (V.add_mem hxc hb)
  have e₂ := eqn (add x c) hxc
  have e₃ := eqn (add x b) (V.add_mem hx hb)
  have e₄ := eqn x hx
  rw [z.map_add hxc hb, z.map_add hx hc] at e₁
  rw [z.map_add hx hc] at e₂
  rw [z.map_add hx hb] at e₃
  change ((delta h f (add (add x c) b) - delta h f (add x c)) -
    (delta h f (add x b) - delta h f x)) % 8 = 0
  cases ex : z.val x <;> cases eb : z.val b <;> cases ec : z.val c <;>
    simp [ex, eb, ec, bit] at e₁ e₂ e₃ e₄ <;> omega

theorem active_triple_even_of_pauli_lift {ι : Type} (V : BinarySpace ι)
    (e : ι → Int) (coords : List ι) (h b c : Word ι)
    (lift : PauliLift V (weightedPhase e coords) h) (hb : V.mem b) (hc : V.mem c) :
    activeTriple e h b c coords % 2 = 0 := by
  have p := pauli_third_zero V _ h b c zero lift hb hc V.zero_mem
  rw [weighted_third] at p
  have q := active_parity e h b c coords
  omega

abbrev Blocks (α β γ : Type) := Sum α (Sum β γ)

def shiftA {α β γ} (a : Word α) : Word (Blocks α β γ)
  | .inl j => a j
  | .inr _ => false

def shiftB {α β γ} (b : Word β) : Word (Blocks α β γ)
  | .inr (.inl j) => b j
  | _ => false

def shiftC {α β γ} (c : Word γ) : Word (Blocks α β γ)
  | .inr (.inr j) => c j
  | _ => false

def cczTerm {α β γ} (q : α × β × γ) (x : Word (Blocks α β γ)) : Int :=
  4 * bit (x (.inl q.1)) * bit (x (.inr (.inl q.2.1))) * bit (x (.inr (.inr q.2.2)))

def cczPhase {α β γ} : List (α × β × γ) → Word (Blocks α β γ) → Int
  | [], _ => 0
  | q :: qs, x => cczTerm q x + cczPhase qs x

def tripleCount {α β γ} (a : Word α) (b : Word β) (c : Word γ) : List (α × β × γ) → Int
  | [] => 0
  | q :: qs => bit (a q.1) * bit (b q.2.1) * bit (c q.2.2) + tripleCount a b c qs

private theorem ccz_coordinate_third {α β γ} (a : Word α) (b : Word β)
    (c : Word γ) (x : Word (Blocks α β γ)) (q : α × β × γ) :
    delta (shiftC c) (delta (shiftB b) (delta (shiftA a) (cczTerm q))) x % 8 =
    (4 * (bit (a q.1) * bit (b q.2.1) * bit (c q.2.2))) % 8 := by
  simp only [delta, add, cczTerm, shiftA, shiftB, shiftC, Bool.xor_false]
  generalize x (.inl q.1) = x₁
  generalize x (.inr (.inl q.2.1)) = x₂
  generalize x (.inr (.inr q.2.2)) = x₃
  generalize a q.1 = a₁
  generalize b q.2.1 = b₁
  generalize c q.2.2 = c₁
  revert x₁ x₂ x₃ a₁ b₁ c₁
  decide

theorem ccz_third {α β γ} (a : Word α) (b : Word β) (c : Word γ)
    (x : Word (Blocks α β γ)) (qs : List (α × β × γ)) :
    delta (shiftC c) (delta (shiftB b) (delta (shiftA a) (cczPhase qs))) x % 8 =
    (4 * tripleCount a b c qs) % 8 := by
  induction qs with
  | nil => simp [cczPhase, delta, tripleCount]
  | cons q qs ih =>
    change delta (shiftC c) (delta (shiftB b) (delta (shiftA a)
      (fun y => cczTerm q y + cczPhase qs y))) x % 8 = _
    rw [delta_sum]
    simp only [tripleCount]
    have ht := ccz_coordinate_third a b c x q
    omega

theorem matched_triple_even_of_pauli_lift {α β γ} (V : BinarySpace (Blocks α β γ))
    (qs : List (α × β × γ)) (a : Word α) (b : Word β) (c : Word γ)
    (lift : PauliLift V (cczPhase qs) (shiftA a))
    (hb : V.mem (shiftB b)) (hc : V.mem (shiftC c)) : tripleCount a b c qs % 2 = 0 := by
  have p := pauli_third_zero V _ (shiftA a) (shiftB b) (shiftC c) zero lift hb hc V.zero_mem
  rw [ccz_third] at p
  omega

def weight {ι : Type} (x : Word ι) (coords : List ι) : Nat :=
  (coords.filter x).length

/-- No amplitude or an eighth-root amplitude. The diagonal uniform T gate preserves
this alphabet. Coset constancy on this alphabet tests exact diagonal preservation. -/
abbrev Amplitude := Option (Fin 8)

def cosetCode {ι : Type} (S V : BinarySpace ι) (f : Word ι → Amplitude) : Prop :=
  (∀ x, ¬ V.mem x → f x = none) ∧ (∀ x h, S.mem h → f (add x h) = f x)

def uniformT {ι : Type} (coords : List ι) (f : Word ι → Amplitude) (x : Word ι) :
    Amplitude := (f x).map (fun k => k + Fin.ofNat 8 (weight x coords))

noncomputable def vacuum {ι : Type} (S : BinarySpace ι) (x : Word ι) : Amplitude := by
  classical
  exact if S.mem x then some 0 else none

theorem vacuum_in_code {ι : Type} (S V : BinarySpace ι) (hSV : ∀ x, S.mem x → V.mem x) :
    cosetCode S V (vacuum S) := by
  classical
  constructor
  · intro x hx
    have ns : ¬ S.mem x := fun hs => hx (hSV x hs)
    simp [vacuum, ns]
  · intro x h hh
    have iff' : S.mem (add x h) ↔ S.mem x := by
      constructor
      · intro hx
        simpa only [add_cancel] using S.add_mem hx hh
      · intro hx
        exact S.add_mem hx hh
    simp [vacuum, iff']

theorem uniform_divisibility {ι : Type} (S V : BinarySpace ι)
    (hSV : ∀ x, S.mem x → V.mem x) (coords : List ι)
    (preserves : ∀ f, cosetCode S V f → cosetCode S V (uniformT coords f))
    (h : Word ι) (hh : S.mem h) : weight h coords % 8 = 0 := by
  classical
  have p := (preserves _ (vacuum_in_code S V hSV)).2 zero h hh
  rw [zero_add] at p
  have wz : weight (zero : Word ι) coords = 0 := by simp [weight, zero]
  have p' : Fin.ofNat 8 (weight h coords) = 0 := by
    simpa [uniformT, vacuum, hh, S.zero_mem, wz] using p
  have q := congrArg Fin.val p'
  exact q

/-- The only additional input here is the exclusion of an all-at-most-eleven
generating family. This statement does not assert that exclusion. -/
theorem uniform_sixteen_of_eleven_exclusion {ι ρ : Type} (S V : BinarySpace ι)
    (hSV : ∀ x, S.mem x → V.mem x) (coords : List ι)
    (preserves : ∀ f, cosetCode S V f → cosetCode S V (uniformT coords f))
    (row : ρ → Word ι) (rows_in : ∀ i, S.mem (row i))
    (excluded : ¬ ∀ i, weight (row i) coords ≤ 11) :
    ∃ i, 16 ≤ weight (row i) coords := by
  classical
  apply Classical.byContradiction
  intro hn
  apply excluded
  intro i
  have hm := uniform_divisibility S V hSV coords preserves (row i) (rows_in i)
  have hi : ¬ 16 ≤ weight (row i) coords := fun h => hn ⟨i,h⟩
  omega

end LeanProof.Phase
