import LeanProof.PhaseComplex
import LeanProof.ColumnReduction
import LeanProof.Clifford
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace LeanProof.Phase.CSSBridge
open ComplexModel

def symbol (b : Bool) : ZMod 2 := if b then 1 else 0
def asBit (s : ZMod 2) : Bool := decide (s ≠ 0)
def decode {n} (x : Word (Fin n)) : CSS.Word n := fun j => symbol (x j)
def encode {n} (x : CSS.Word n) : Word (Fin n) := fun j => asBit (x j)

theorem decode_encode {n} (x : CSS.Word n) : decode (encode x) = x := by
  funext j
  exact (by decide : ∀ s : ZMod 2, symbol (asBit s) = s) _

theorem decode_zero {n} : decode (zero : Word (Fin n)) = 0 := rfl

theorem decode_add {n} (x y : Word (Fin n)) : decode (add x y) = decode x + decode y := by
  funext j
  exact (by decide : ∀ a b, symbol (Bool.xor a b) = symbol a + symbol b) _ _

def space {n} (W : Submodule (ZMod 2) (CSS.Word n)) : BinarySpace (Fin n) where
  mem x := decode x ∈ W
  zero_mem := W.zero_mem
  add_mem := by intro x y hx hy; rw [decode_add]; exact W.add_mem hx hy

def vanishes {n} (W : Submodule (ZMod 2) (CSS.Word n))
    (z : Character (ambient (Fin n))) := ∀ x, (space W).mem x → z.val x = false

theorem zchecks {n} (W : Submodule (ZMod 2) (CSS.Word n)) (x : Word (Fin n)) :
    (space W).mem x ↔ ∀ z, vanishes W z → z.val x = false := by
  constructor
  · exact fun hx z hz => hz x hx
  · intro H
    by_contra hx
    change decode x ∉ W at hx
    obtain ⟨l,hl,hw⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    let z : Character (ambient (Fin n)) :=
      ⟨fun y => asBit (l (decode y)), by
        intro u v _ _
        change asBit (l (decode (add u v))) = _
        rw [decode_add,map_add]
        exact (by decide : ∀ a b : ZMod 2, asBit (a+b) = Bool.xor (asBit a) (asBit b)) _ _⟩
    have ann : vanishes W z := by
      intro y hy
      have hy' : l (decode y) ∈ W.map l := ⟨_,hy,rfl⟩
      rw [hw] at hy'
      change l (decode y) = 0 at hy'
      simp [z,hy',asBit]
    have he := H z ann
    simp [z,hl,asBit] at he

def exponent {n} (e : Fin n → ZMod 8) (x : Word (Fin n)) : Int := (CSS.phase e (decode x)).val

def corrected {n} (C : CSS.Code n) (e : Fin n → ZMod 8) : Prop :=
  ∃ K : Ket (Fin n) ≃ₗ[ℂ] Ket (Fin n),
    (∀ p, ∃ q, ∀ ψ, K (pauli q ψ) = pauli p (K ψ)) ∧
    (∀ ψ, css (space C.S) (space C.V) ψ ↔
          css (space C.S) (space C.V) (K (diagonal (exponent e) ψ)))

theorem mixed_moment {n} (C : CSS.Code n) (e : Fin n → ZMod 8) (gate : corrected C e)
    (x y z : CSS.Word n) (hx : x ∈ C.S) (hy : y ∈ C.V) (hz : z ∈ C.V) :
    (∑ j, (e j).val * x j * y j * z j : ZMod 2) = 0 := by
  obtain ⟨K, hK, hr⟩ := gate
  have hS : (space C.S).mem (encode x) := by simpa [space,decode_encode] using hx
  have hB : (space C.V).mem (encode y) := by simpa [space,decode_encode] using hy
  have hC : (space C.V).mem (encode z) := by simpa [space,decode_encode] using hz
  have lift := ComplexModel.corrected_lift (space C.S) (space C.V)
    (fun _ h => C.stabilizers_le h) _ (zchecks C.V) (exponent e) K hK hr _ hS
  have hi := pauli_third_zero (space C.V) (exponent e) (encode x) (encode y) (encode z)
    zero lift hB hC (space C.V).zero_mem
  let v := delta (encode z) (delta (encode y) (delta (encode x) (exponent e))) zero
  have hv : (v : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd v 8).mpr (Int.dvd_of_emod_eq_zero hi)
  apply (CSS.phase_third_zero_iff e 0 x y z).mp
  simpa only [v,delta,CSS.delta,exponent,Int.cast_sub,Int.cast_natCast,
    ZMod.natCast_zmod_val,decode_add,decode_zero,decode_encode] using hv

def active {n} (e : Fin n → ZMod 8) : Finset (Fin n) :=
  Finset.univ.filter (fun j => ((e j).val : ZMod 2) ≠ 0)

theorem sum_active {n} (e : Fin n → ZMod 8) (x y z : CSS.Word n) :
    (∑ j, (e j).val * x j * y j * z j : ZMod 2) = ∑ j ∈ active e, x j * y j * z j := by
  rw [active,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  exact (by decide : ∀ a b c d : ZMod 2, a*b*c*d = if a ≠ 0 then b*c*d else 0) _ _ _ _

theorem corrected_T_seven {n} (C : CSS.Code n) (e : Fin n → ZMod 8)
    (gate : corrected C e) {γ : Type*} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows))
    (distance : CSS.ZDistanceAtLeast C 3) (weight : ∀ i, CSS.weight (rows i) ≤ 7) :
    ∃ f : CSS.Word n → ZMod 8, (∀ x ∈ C.V, f x = CSS.phase e x) ∧
    CSS.Clifford.TransportsPaulis f ∧ CSS.Clifford.TransportsPaulis (fun x => -f x) := by
  apply CSS.Clifford.physical_extension
  intro x hx y hy z hz
  rw [sum_active]
  apply Aligned.css_aligned_seven C rows span (active e) distance weight _ x y z hx hy hz
  intro i a ha b hb
  rw [← sum_active]
  apply mixed_moment C e gate _ _ _ _ ha hb
  rw [span]
  exact Submodule.subset_span ⟨i,rfl⟩

end LeanProof.Phase.CSSBridge
