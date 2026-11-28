import LeanProof.Phase

namespace LeanProof.Phase

theorem add_assoc_word {ι} (x y z : Word ι) : add (add x y) z = add x (add y z) := by
  funext j
  simp only [add]
  cases x j <;> cases y j <;> cases z j <;> rfl

theorem add_comm_word {ι} (x y : Word ι) : add x y = add y x := by
  funext j
  simp only [add]
  cases x j <;> cases y j <;> rfl

theorem bit_xor (a b : Bool) : (4 * bit (Bool.xor a b)) % 8 =
    (4 * bit a + 4 * bit b) % 8 := by cases a <;> cases b <;> decide

def Character.plus {ι} {V : BinarySpace ι} (u v : Character V) : Character V where
  val x := Bool.xor (u.val x) (v.val x)
  map_add := by
    intro x y hx hy
    rw [u.map_add hx hy, v.map_add hx hy]
    cases u.val x <;> cases u.val y <;> cases v.val x <;> cases v.val y <;> rfl

theorem pauliLift_zero {ι} (V : BinarySpace ι) (f : Word ι → Int) : PauliLift V f zero := by
  refine ⟨⟨fun _ => false, fun _ _ => rfl⟩, 0, ?_⟩
  intro x _
  simp [delta, add_comm_word x zero, zero_add, bit]

theorem pauliLift_add {ι} (V : BinarySpace ι) (f : Word ι → Int) (h g : Word ι)
    (hh : V.mem h) (lh : PauliLift V f h) (lg : PauliLift V f g) :
    PauliLift V f (add h g) := by
  obtain ⟨u,k,eu⟩ := lh
  obtain ⟨v,l,ev⟩ := lg
  refine ⟨u.plus v, k + l + 4 * bit (v.val h), ?_⟩
  intro x hx
  have p := eu x hx
  have q := ev (add x h) (V.add_mem hx hh)
  rw [v.map_add hx hh] at q
  have a := bit_xor (u.val x) (v.val x)
  have b := bit_xor (v.val x) (v.val h)
  simp only [delta] at *
  rw [← add_assoc_word]
  change _ = (_ + 4 * bit (Bool.xor (u.val x) (v.val x))) % 8
  omega

/-- A nonzero amplitude consists of a phase modulo eight and a phase-orbit
identifier. Arbitrarily many phase orbits are allowed. -/
abbrev State (ι A : Type) := Word ι → Option (Fin 8 × A)

def residue (k : Int) : Fin 8 :=
  ⟨(k % 8).toNat, by have h := Int.emod_lt_of_pos k (show (0:Int) < 8 by decide); omega⟩

def rotate {A} (k : Int) (a : Option (Fin 8 × A)) : Option (Fin 8 × A) :=
  a.map fun p => (residue (k + p.1.val), p.2)

noncomputable def packet {ι A} (m : A) (P : Word ι → Prop) (f : Word ι → Int) (x : Word ι) :
    Option (Fin 8 × A) := by
  classical
  exact if P x then some (residue (f x),m) else none

def imageCode {ι A} (S V : BinarySpace ι) (f : Word ι → Int) (ψ : State ι A) : Prop :=
  (∀ x, ¬V.mem x → ψ x = none) ∧
  (∀ x h, S.mem h → ψ (add x h) = rotate (delta h f x) (ψ x))

private theorem rotate_residue {A} (k l : Int) (m : A) :
    rotate k (some (residue l,m)) = some (residue (k+l),m) := by
  simp only [rotate, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  apply Fin.ext
  simp only [residue]
  omega

private theorem residue_eq_iff (x y : Int) : residue x = residue y ↔ x % 8 = y % 8 := by
  constructor
  · intro h
    have p := congrArg Fin.val h
    simp only [residue] at p
    omega
  · intro h
    apply Fin.ext
    simp only [residue,h]

theorem packet_in_image {ι A} (S V : BinarySpace ι)
    (m : A) (P : BinarySpace ι) (hSP : ∀ x, S.mem x → P.mem x)
    (hPV : ∀ x, P.mem x → V.mem x) (f : Word ι → Int) :
    imageCode S V f (packet m P.mem f) := by
  classical
  constructor
  · intro x hx
    have nh : ¬P.mem x := fun hp => hx (hPV x hp)
    simp [packet,nh]
  · intro x h hh
    have eqv : P.mem (add x h) ↔ P.mem x :=
      ⟨fun hp => add_cancel x h ▸ P.add_mem hp (hSP h hh), fun hp => P.add_mem hp (hSP h hh)⟩
    by_cases hp : P.mem x
    · simp [packet,eqv,hp,rotate_residue,delta]
    · simp [packet,eqv,hp,rotate]

/-- The Pauli fixes a state precisely when the amplitudes satisfy this translation
equation. Its binary character is defined on the full ambient space. -/
structure Pauli (ι : Type) where
  shift : Word ι
  char : Word ι → Bool
  linear : ∀ x y, char (add x y) = Bool.xor (char x) (char y)
  offset : Int

def Pauli.fixes {ι A} (p : Pauli ι) (ψ : State ι A) : Prop :=
  ∀ x, ψ (add x p.shift) = rotate (p.offset + 4 * bit (p.char x)) (ψ x)

/-- A stabilizer presentation of a codespace, with no independence assumption
on the chosen Pauli generators. -/
def Presented {ι A} (D : State ι A → Prop) : Prop :=
  ∃ G : Pauli ι → Prop, ∀ ψ, D ψ ↔ ∀ p, G p → p.fixes ψ

/-- Clifford transport of a Pauli presentation. A pullback of Pauli fixed spaces
is enough for the argument. In particular a Clifford with arbitrary cross-block
mixing satisfies this condition by conjugation. -/
theorem presented_pullback {ι A} (D : State ι A → Prop) (C : State ι A → State ι A)
    (normalizes : ∀ p : Pauli ι, ∃ q : Pauli ι, ∀ ψ, p.fixes (C ψ) ↔ q.fixes ψ)
    (frame : Presented D) : Presented (fun ψ => D (C ψ)) := by
  obtain ⟨G,hG⟩ := frame
  classical
  let q := fun p => Classical.choose (normalizes p)
  have hq := fun p => Classical.choose_spec (normalizes p)
  refine ⟨fun z => ∃ p, G p ∧ q p = z, ?_⟩
  intro ψ
  change D (C ψ) ↔ _
  rw [hG]
  constructor
  · intro hf z hz
    obtain ⟨p,hp,rfl⟩ := hz
    exact (hq p ψ).mp (hf p hp)
  · intro hf p hp
    exact (hq p ψ).mpr (hf (q p) ⟨p,hp,rfl⟩)

/-- Truncation of the phased vacuum to the subgroup of lifts. Stabilizing
Paulis preserve this subgroup, so completeness of the presentation forces the
whole vacuum coset to survive the truncation. -/
theorem lift_of_presented_image {ι A} (S V : BinarySpace ι) (hSV : ∀ x, S.mem x → V.mem x)
    (f : Word ι → Int) (m : A) (frame : Presented (imageCode (A := A) S V f))
    (h : Word ι) (hh : S.mem h) : PauliLift V f h := by
  classical
  obtain ⟨G,hG⟩ := frame
  have gen : ∀ p, G p → S.mem p.shift ∧ PauliLift V f p.shift := by
    intro p hp
    have a := (hG _).mp (packet_in_image S V m S (fun _ => id) hSV f) p hp zero
    rw [zero_add] at a
    have hs : S.mem p.shift := by
      apply Classical.byContradiction
      intro nh
      simp [packet, nh, S.zero_mem,rotate] at a
    refine ⟨hs, ⟨⟨p.char, fun {x y} _ _ => p.linear x y⟩,p.offset,?_⟩⟩
    intro x hx
    have b := (hG _).mp (packet_in_image S V m V hSV (fun _ => id) f) p hp x
    have hx' := V.add_mem hx (hSV _ hs)
    simp [packet,hx,hx',rotate_residue] at b
    have hb := (residue_eq_iff _ _).mp b
    simp only [delta]
    omega
  let L : Word ι → Prop := fun x => S.mem x ∧ PauliLift V f x
  have L0 : L zero := ⟨S.zero_mem,pauliLift_zero V f⟩
  have Ladd : ∀ {x y}, L x → L y → L (add x y) := by
    intro x y hx hy
    exact ⟨S.add_mem hx.1 hy.1, pauliLift_add V f x y (hSV _ hx.1) hx.2 hy.2⟩
  have fixed : ∀ p, G p → p.fixes (packet m L f) := by
    intro p hp x
    have hg : L p.shift := gen p hp
    have eqv : L (add x p.shift) ↔ L x :=
      ⟨fun hs => add_cancel x p.shift ▸ Ladd hs hg, fun hs => Ladd hs hg⟩
    by_cases hx : L x
    · have b := (hG _).mp (packet_in_image S V m V hSV (fun _ => id) f) p hp x
      have hv := hSV _ hx.1
      have hv' := V.add_mem hv (hSV _ hg.1)
      simpa [packet,hx,eqv,hv,hv'] using b
    · simp [packet,eqv,hx,rotate]
  have inc := (hG _).mpr fixed
  have e := inc.2 zero h hh
  rw [zero_add] at e
  by_cases hl : L h
  · exact hl.2
  · simp [packet,hl,L0,rotate] at e

theorem rotate_zero {A} (a : Option (Fin 8 × A)) : rotate 0 a = a := by
  cases a with
  | none => rfl
  | some p =>
    obtain ⟨i,m⟩ := p
    simp only [rotate, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    apply Fin.ext
    simp only [residue]
    have hi := i.isLt
    omega

theorem rotate_four_fixed {A} (a : Option (Fin 8 × A)) (eqn : a = rotate 4 a) : a = none := by
  cases a with
  | none => rfl
  | some p =>
    obtain ⟨i,m⟩ := p
    simp only [rotate, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at eqn
    have q := congrArg Fin.val eqn
    simp only [residue] at q
    have hi := i.isLt
    omega

def ambient (ι : Type) : BinarySpace ι := ⟨fun _ => True, trivial, fun _ _ => trivial⟩

def xPauli {ι} (h : Word ι) : Pauli ι := ⟨h,fun _ => false,fun _ _ => rfl,0⟩
def zPauli {ι} (z : Character (ambient ι)) : Pauli ι :=
  ⟨zero, z.val, fun _ _ => z.map_add trivial trivial, 0⟩

theorem css_presented {ι A} (S V : BinarySpace ι) (Hz : Character (ambient ι) → Prop)
    (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false) :
    Presented (imageCode (A := A) S V (fun _ => 0)) := by
  classical
  refine ⟨fun p => (∃ h, S.mem h ∧ xPauli h = p) ∨ (∃ z, Hz z ∧ zPauli z = p), ?_⟩
  intro ψ
  constructor
  · intro hin p g x
    cases g with
    | inl g =>
      obtain ⟨h,hh,rfl⟩ := g
      simpa [xPauli, bit, delta,rotate_zero] using hin.2 x h hh
    | inr g =>
      obtain ⟨z,hz,rfl⟩ := g
      by_cases hx : V.mem x
      · have eqn := (kerZ x).mp hx z hz
        simp [zPauli, add_comm_word x zero, zero_add, eqn, bit, rotate_zero]
      · simp [zPauli, add_comm_word x zero, zero_add, hin.1 x hx,rotate]
  · intro fixes
    constructor
    · intro x hx
      have he : ∃ z, Hz z ∧ z.val x = true := by
        apply Classical.byContradiction
        intro hn
        apply hx
        apply (kerZ x).mpr
        intro z hz
        cases e : z.val x with
        | false => rfl
        | true => exact False.elim (hn ⟨z,hz,e⟩)
      obtain ⟨z,hz,he⟩ := he
      have eqn := fixes (zPauli z) (.inr ⟨z,hz,rfl⟩) x
      apply rotate_four_fixed
      simpa [zPauli,add_comm_word x zero,zero_add, he,bit] using eqn
    · intro x h hh
      have e := fixes (xPauli h) (.inl ⟨h,hh,rfl⟩) x
      simpa [xPauli,delta,bit,rotate_zero] using e

theorem lift_of_clifford_correction {ι A} (S V : BinarySpace ι) (hSV : ∀ x, S.mem x → V.mem x)
    (Hz : Character (ambient ι) → Prop) (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false)
    (f : Word ι → Int) (m : A) (C : State ι A → State ι A)
    (normalizes : ∀ p : Pauli ι, ∃ q : Pauli ι, ∀ ψ, p.fixes (C ψ) ↔ q.fixes ψ)
    (returns : ∀ ψ, imageCode S V f ψ ↔ imageCode S V (fun _ => 0) (C ψ))
    (h : Word ι) (hh : S.mem h) : PauliLift V f h := by
  have frame := presented_pullback _ C normalizes (css_presented S V Hz kerZ)
  obtain ⟨G,hG⟩ := frame
  apply lift_of_presented_image S V hSV f m _ h hh
  exact ⟨G,fun ψ => (returns ψ).trans (hG ψ)⟩

/-- A Pauli sends the amplitude at `y` to location `y + shift`. -/
def Pauli.act {ι A} (p : Pauli ι) (ψ : State ι A) (x : Word ι) : Option (Fin 8 × A) :=
  rotate (p.offset + 4 * bit (p.char (add x p.shift))) (ψ (add x p.shift))

theorem pauli_fix_iff {ι A} (p : Pauli ι) (ψ : State ι A) : p.fixes ψ ↔ p.act ψ = ψ := by
  constructor
  · intro h
    funext x
    simpa [Pauli.act,add_cancel] using (h (add x p.shift)).symm
  · intro h x
    simpa [Pauli.act,add_cancel] using (congrFun h (add x p.shift)).symm

/-- The part of physical Clifford conjugation used below. Any invertible state
map with this Pauli intertwining law qualifies, even without linearity or
unitarity. Multi-block maps may mix coordinates. -/
structure CliffordAction (ι A : Type) where
  apply : State ι A → State ι A
  inverse : State ι A → State ι A
  left_inverse : ∀ ψ, inverse (apply ψ) = ψ
  right_inverse : ∀ ψ, apply (inverse ψ) = ψ
  conjugate : ∀ p : Pauli ι, ∃ q : Pauli ι, ∀ ψ, apply (q.act ψ) = p.act (apply ψ)

theorem CliffordAction.normalizes {ι A} (C : CliffordAction ι A) (p : Pauli ι) :
    ∃ q : Pauli ι, ∀ ψ, p.fixes (C.apply ψ) ↔ q.fixes ψ := by
  obtain ⟨q,hq⟩ := C.conjugate p
  refine ⟨q,?_⟩
  intro ψ
  rw [pauli_fix_iff, pauli_fix_iff, ← hq]
  constructor
  · intro eqn
    simpa [C.left_inverse] using congrArg C.inverse eqn
  · exact congrArg C.apply

theorem corrected_T_triple_even {ι A} (S V : BinarySpace ι) (hSV : ∀ x, S.mem x → V.mem x)
    (Hz : Character (ambient ι) → Prop) (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false)
    (e : ι → Int) (qs : List ι) (m : A) (C : CliffordAction ι A)
    (returns : ∀ ψ, imageCode S V (weightedPhase e qs) ψ ↔ imageCode S V (fun _ => 0) (C.apply ψ))
    (h b c : Word ι) (hh : S.mem h) (hb : V.mem b) (hc : V.mem c) :
    activeTriple e h b c qs % 2 = 0 :=
  active_triple_even_of_pauli_lift V e qs h b c
    (lift_of_clifford_correction S V hSV Hz kerZ _ m C.apply C.normalizes returns h hh) hb hc

theorem corrected_CCZ_triple_even {α β γ A} (S V : BinarySpace (Blocks α β γ))
    (hSV : ∀ x, S.mem x → V.mem x) (Hz : Character (ambient (Blocks α β γ)) → Prop)
    (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false) (qs : List (α × β × γ))
    (m : A) (C : CliffordAction (Blocks α β γ) A)
    (returns : ∀ ψ, imageCode S V (cczPhase qs) ψ ↔ imageCode S V (fun _ => 0) (C.apply ψ))
    (a : Word α) (b : Word β) (c : Word γ) (ha : S.mem (shiftA a))
    (hb : V.mem (shiftB b)) (hc : V.mem (shiftC c)) : tripleCount a b c qs % 2 = 0 :=
  matched_triple_even_of_pauli_lift V qs a b c
    (lift_of_clifford_correction S V hSV Hz kerZ _ m C.apply C.normalizes returns _ ha) hb hc

end LeanProof.Phase
