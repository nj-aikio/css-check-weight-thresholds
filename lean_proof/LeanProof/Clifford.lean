import LeanProof.CSS
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

namespace CSS.Clifford
open CSS

private theorem twice_zero {n} (x : Word n) : x + x = 0 := by
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (x i)

private def signBit (a : ZMod 8) : ZMod 2 := if a = 0 then 0 else 1
private theorem signBit_spec : ∀ a : ZMod 8, a+a=0 → signExponent (signBit a) = a := by decide
private theorem central_even : ∀ (k : ZMod 8) (b : ZMod 2),
    signExponent b = -(k+k) → ∃ t : ZMod 8, k=t+t := by decide

/-- Vanishing third differences force each first difference to be the sum of
an even phase offset and the sign of a binary character. -/
theorem pauli_character_of_third_zero {n} (f : Word n → ZMod 8)
    (hz : ∀ h a b, delta a (delta b (delta h f)) 0 = 0) (h : Word n) :
    ∃ (k : ZMod 8) (z : Word n →+ ZMod 2),
      (∃ t : ZMod 8, k=t+t) ∧ ∀ x, delta h f x = k + signExponent (z x) := by
  let g := delta h f
  let l : Word n →+ ZMod 8 := {
    toFun := fun x => g x - g 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      have eq := sub_eq_zero.mp (hz h x y)
      change g ((0+x)+y) - g (0+x) = g (0+y) - g 0 at eq
      simp only [zero_add] at eq
      calc
        g (x+y) - g 0 = (g (x+y) - g x) + (g x - g 0) := by abel
        _ = (g x - g 0) + (g y - g 0) := by rw [eq, add_comm]
  }
  have recover (x : Word n) : signExponent (signBit (l x)) = l x :=
    signBit_spec _ (by rw [← l.map_add, twice_zero, l.map_zero])
  let z : Word n →+ ZMod 2 := {
    toFun := fun x => signBit (l x)
    map_zero' := by rw [l.map_zero]; rfl
    map_add' := by
      intro x y
      apply signExponent_injective
      rw [recover (x+y), signExponent.map_add, recover x, recover y, l.map_add]
  }
  have hchar (x : Word n) : signExponent (z x) = g x - g 0 := recover x
  refine ⟨g 0, z, central_even _ (z h) ?_, ?_⟩
  · rw [hchar]
    simp only [g, delta, twice_zero, zero_add]
    abel
  · intro x
    rw [hchar]
    change g x = _
    abel

/-- A basis ket together with its exponent of exp(i*pi/4). A Pauli acts
monomially, so equality on these labelled basis kets determines its operator. -/
abbrev Ket (n : ℕ) := Word n × ZMod 8

structure Pauli (n : ℕ) where
  shift : Word n
  character : Word n →+ ZMod 2
  central : ZMod 8
  even : ∃ t : ZMod 8, central = t+t

def Pauli.act {n} (p : Pauli n) (v : Ket n) : Ket n :=
  (v.1 + p.shift, v.2 + p.central + signExponent (p.character v.1))

def actDiag {n} (f : Word n → ZMod 8) (v : Ket n) : Ket n := (v.1, v.2 + f v.1)

def TransportsPaulis {n} (f : Word n → ZMod 8) : Prop :=
  ∀ p : Pauli n, ∃ q : Pauli n, ∀ v, actDiag f (p.act v) = q.act (actDiag f v)

theorem transports_of_third_zero {n} (f : Word n → ZMod 8)
    (hz : ∀ h a b, delta a (delta b (delta h f)) 0 = 0) : TransportsPaulis f := by
  intro p
  obtain ⟨k,z,⟨t,ht⟩,hc⟩ := pauli_character_of_third_zero f hz p.shift
  obtain ⟨s,hs⟩ := p.even
  refine ⟨⟨p.shift, p.character + z, p.central + k, ⟨s+t, by rw [hs,ht]; abel⟩⟩, ?_⟩
  rintro ⟨x,j⟩
  apply Prod.ext
  · rfl
  have eq := (sub_eq_iff_eq_add.mp (hc x))
  change _ + f (x + p.shift) = _ + signExponent (p.character x + z x)
  rw [eq, map_add]
  dsimp [Pauli.act, actDiag]
  abel

/-- An even triple form on a binary subspace gives an ambient physical
diagonal Clifford agreeing with the specified product of T powers there.
The inverse diagonal also transports every Pauli. -/
theorem physical_extension {n : ℕ} (V : Submodule (ZMod 2) (Word n))
    (e : Fin n → ZMod 8)
    (even : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      (∑ j, (e j).val * x j * y j * z j : ZMod 2) = 0) :
    ∃ f : Word n → ZMod 8, (∀ x ∈ V, f x = phase e x) ∧
      TransportsPaulis f ∧ TransportsPaulis (fun x => -f x) := by
  obtain ⟨g,hg⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let p := V.subtype.comp g
  have fix (x : V) : p x.val = x.val := by
    exact congrArg Subtype.val (DFunLike.congr_fun hg x)
  let f (x : Word n) := phase e (p x)
  have hzero (h a b : Word n) : delta a (delta b (delta h f)) 0 = 0 := by
    simp only [f, delta, map_add, map_zero, zero_add]
    have eq := (phase_third_zero_iff e 0 (p h) (p b) (p a)).mpr
      (even _ (g h).property _ (g b).property _ (g a).property)
    simpa only [delta, zero_add] using eq
  refine ⟨f, fun x hx => congrArg (phase e) (fix ⟨x,hx⟩), transports_of_third_zero f hzero, ?_⟩
  apply transports_of_third_zero
  intro h a b
  have negDelta (u : Word n → ZMod 8) (t : Word n) :
      delta t (fun x => -u x) = (fun x => -delta t u x) := by
    funext x
    simp only [delta, neg_sub_neg, neg_sub]
  rw [negDelta, negDelta, negDelta]
  change -(delta a (delta b (delta h f)) 0) = 0
  rw [hzero, neg_zero]

end CSS.Clifford
