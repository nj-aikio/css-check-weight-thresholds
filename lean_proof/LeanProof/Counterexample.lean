import Std

/-!
# Empty physical matching with a logical Pauli correction

Little-endian four-bit masks label computational basis states. The three X
checks have supports {0,1}, {0,2}, {0,3}. All Z checks are absent. Coefficients
of the two unnormalised CSS basis vectors are zero or one. Their common
normalisation plays no role in the action of a permutation of basis states.
-/
namespace LeanProof.Counterexample

abbrev Word := BitVec 4

def weight (w : Word) : Nat :=
  (List.range 4).countP fun i => w.getLsbD i

def oddWeight (w : Word) : Bool := weight w % 2 == 1
def dot (x z : Word) : Bool := oddWeight (x &&& z)
def inS (x : Word) : Prop := oddWeight x = false
def inV (_ : Word) : Prop := True

def xRows : List Word := [3, 5, 9]
def zRows : List Word := []

def combination (a b c : Bool) : Word :=
  (if a then 3 else 0) ^^^ (if b then 5 else 0) ^^^
  (if c then 9 else 0)

theorem xSpace_eq_even :
    ∀ x : Word, inS x ↔ ∃ a b c : Bool, combination a b c = x := by
  unfold inS
  decide

theorem zChecks_kernel (x : Word) :
    inV x ↔ ∀ r ∈ zRows, dot x r = false := by simp [inV, zRows]

theorem checkWeights : xRows.map weight = [2, 2, 2] := by decide

def column (i : Nat) : BitVec 3 :=
  (if (3 : Word).getLsbD i then 1 else 0) |||
  (if (5 : Word).getLsbD i then 2 else 0) |||
  (if (9 : Word).getLsbD i then 4 else 0)

theorem columns : (List.range 4).map column = [7, 1, 2, 4] := by decide

def syndrome (w : Word) : BitVec 3 :=
  (List.range 4).foldl
    (fun acc i => if w.getLsbD i then acc ^^^ column i else acc) 0

/-- Every selection of one, two, or three distinct columns is independent. -/
theorem small_column_sets :
    ∀ w : Word, 0 < weight w → weight w ≤ 3 → syndrome w ≠ 0 := by decide

def zLogical (z : Word) : Prop :=
  (∀ r ∈ xRows, dot z r = false) ∧ ¬ (∀ x : Word, inV x → dot z x = false)

theorem zLogical_iff_all_ones : ∀ z : Word, zLogical z ↔ z = 15 := by
  unfold zLogical inV
  decide

theorem exact_z_distance : (∃ z, zLogical z ∧ weight z = 4) ∧
    (∀ z, zLogical z → 4 ≤ weight z) := by
  simp only [zLogical_iff_all_ones]
  decide

structure Blocks where
  a : Word
  b : Word
  c : Word
  deriving DecidableEq

def translate (u w : Blocks) : Blocks :=
  ⟨u.a ^^^ w.a, u.b ^^^ w.b, u.c ^^^ w.c⟩

def flip (w : Blocks) : Blocks := ⟨w.a ^^^ 1, w.b, w.c⟩

theorem flip_involution (w : Blocks) : flip (flip w) = w := by
  cases w
  simp [flip, BitVec.xor_assoc]

theorem coset_criterion (u v : Word) :
    oddWeight u = oddWeight v ↔ inS (u ^^^ v) := by
  unfold inS
  decide +revert

def sameCoset (u v : Blocks) : Prop :=
  oddWeight u.a = oddWeight v.a ∧ oddWeight u.b = oddWeight v.b ∧
    oddWeight u.c = oddWeight v.c

def Codespace {R : Type} (amplitude : Blocks → R) : Prop :=
  ∀ u v, sameCoset u v → amplitude u = amplitude v

theorem css_cosets (u v : Blocks) : sameCoset u v ↔
    inS (translate u v).a ∧ inS (translate u v).b ∧ inS (translate u v).c := by
  simp only [sameCoset, translate, coset_criterion]

theorem flip_odd (u : Word) : oddWeight (u ^^^ 1) = !oddWeight u := by
  decide +revert

theorem flip_preserves {R : Type} {amplitude : Blocks → R}
    (h : Codespace amplitude) : Codespace (fun w => amplitude (flip w)) := by
  intro u v huv
  apply h
  obtain ⟨ha, hb, hc⟩ := huv
  exact ⟨(flip_odd u.a).trans ((congrArg Bool.not ha).trans (flip_odd v.a).symm),
    hb, hc⟩

/-- A ket label represents i^phase times a computational basis vector. -/
structure Ket where
  phase : BitVec 2
  bits : Blocks

structure Pauli where
  phase : BitVec 2
  x : Blocks
  z : Blocks

def dotBlocks (u v : Blocks) : Bool := dot u.a v.a ^^ dot u.b v.b ^^ dot u.c v.c
def halfTurn (b : Bool) : BitVec 2 := if b then 2 else 0

def act (p : Pauli) (k : Ket) : Ket :=
  ⟨k.phase + p.phase + halfTurn (dotBlocks p.z k.bits), translate p.x k.bits⟩

def flipKet (k : Ket) : Ket := ⟨k.phase, flip k.bits⟩

private theorem dot_flip (x z : Word) :
    dot z (x ^^^ 1) = (dot z x ^^ z.getLsbD 0) := by decide +revert

private theorem xor_reorder (a b c d : Bool) :
    (a ^^ b ^^ c ^^ d) = ((a ^^ c ^^ d) ^^ b) := by decide +revert

private theorem phase_reorder (i p : BitVec 2) (a b : Bool) :
    i + p + halfTurn (a ^^ b) = i + (p + halfTurn b) + halfTurn a := by
  decide +revert

private theorem dotBlocks_flip (z w : Blocks) :
    dotBlocks z (flip w) = (dotBlocks z w ^^ z.a.getLsbD 0) := by
  unfold dotBlocks flip
  rw [dot_flip]
  exact xor_reorder _ _ _ _

private theorem translate_flip (u w : Blocks) :
    flip (translate u (flip w)) = translate u w := by
  simp [flip, translate, BitVec.xor_assoc]

/-- Conjugation by the physical X permutes all twelve-qubit Pauli operators.
The correcting permutation is its own inverse. -/
theorem flip_clifford (p : Pauli) :
    ∃ p' : Pauli, ∀ k : Ket, flipKet (act p (flipKet k)) = act p' k := by
  refine ⟨{ p with phase := p.phase + halfTurn (p.z.a.getLsbD 0) }, ?_⟩
  intro k
  change Ket.mk _ (flip (translate p.x (flip k.bits))) = Ket.mk _ _
  rw [translate_flip]
  exact congrArg (fun r => Ket.mk r (translate p.x k.bits))
    (by simpa only [act, flipKet, dotBlocks_flip] using
      phase_reorder k.phase p.phase (dotBlocks p.z k.bits) (p.z.a.getLsbD 0))

/-- One physical CCZ triple with a coordinate in each block, indexed 0..3. -/
abbrev Triple := Fin 4 × Fin 4 × Fin 4

def cczPhase (matching : List Triple) (w : Blocks) : Bool :=
  matching.foldl (fun phase t => phase ^^
    (w.a.getLsbD t.1.val && w.b.getLsbD t.2.1.val && w.c.getLsbD t.2.2.val)) false

theorem empty_partial_matching :
    (([] : List Triple).map Prod.fst).Nodup ∧
    (([] : List Triple).map (fun t => t.2.1)).Nodup ∧
    (([] : List Triple).map (fun t => t.2.2)).Nodup := by decide

theorem empty_phase (w : Blocks) : cczPhase [] w = false := rfl

def basisState (a b c : Bool) (w : Blocks) : Int :=
  if oddWeight w.a = a ∧ oddWeight w.b = b ∧ oddWeight w.c = c then 1 else 0

theorem basis_in_code (a b c : Bool) : Codespace (basisState a b c) := by
  intro u v huv
  obtain ⟨ha, hb, hc⟩ := huv
  simp only [basisState, ha, hb, hc]

def corrected (matching : List Triple) (amplitude : Blocks → Int) (w : Blocks) : Int :=
  if cczPhase matching (flip w) then -(amplitude (flip w)) else amplitude (flip w)

theorem corrected_preserves {amplitude : Blocks → Int} (h : Codespace amplitude) :
    Codespace (corrected [] amplitude) := flip_preserves h

theorem corrected_swaps (a b c : Bool) :
    corrected [] (basisState a b c) = basisState (!a) b c := by
  funext w
  have h : ∀ j k : Bool, ((!j) = k) ↔ j = !k := by decide
  change (if oddWeight (w.a ^^^ 1) = a ∧ oddWeight w.b = b ∧ oddWeight w.c = c
    then 1 else 0) = basisState (!a) b c w
  simp only [basisState, flip_odd w.a, h]

theorem corrected_nonidentity :
    ∃ ψ : Blocks → Int, Codespace ψ ∧ corrected [] ψ ≠ ψ := by
  refine ⟨basisState false false false, basis_in_code _ _ _, ?_⟩
  intro h
  have bad := congrFun h (Blocks.mk 0 0 0)
  exact (by decide : corrected [] (basisState false false false) ⟨0, 0, 0⟩ ≠
    basisState false false false ⟨0, 0, 0⟩) bad

end LeanProof.Counterexample
