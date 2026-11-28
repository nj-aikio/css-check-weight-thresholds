import LeanProof.PhaseCSS

noncomputable section
namespace LeanProof.Phase.CSSBridge
open ComplexModel

def rootPhase (a : ZMod 8) : ℂ := phase a.val

theorem rootPhase_zero : rootPhase 0 = 1 := phase_zero

theorem rootPhase_add (a b : ZMod 8) : rootPhase (a+b) = rootPhase a * rootPhase b := by
  have e : (residue ((a.val:Int)+b.val)).val = (a+b).val := by
    rw [ZMod.val_add]
    simp only [residue]
    omega
  unfold rootPhase
  rw [← e,phase_residue,phase_add]

def physicalDiagonal {n} (f : CSS.Word n → ZMod 8) (ψ : Ket (Fin n)) : Ket (Fin n) :=
  diagonal (fun x => (f (decode x)).val) ψ

theorem physicalDiagonal_neg {n} (f : CSS.Word n → ZMod 8) (ψ : Ket (Fin n)) :
    physicalDiagonal (fun x => -f x) (physicalDiagonal f ψ) = ψ := by
  funext x
  change rootPhase (-f (decode x)) * (rootPhase (f (decode x)) * ψ x) = ψ x
  rw [← mul_assoc,← rootPhase_add,neg_add_cancel,rootPhase_zero,one_mul]

theorem physicalDiagonal_neg' {n} (f : CSS.Word n → ZMod 8) (ψ : Ket (Fin n)) :
    physicalDiagonal f (physicalDiagonal (fun x => -f x) ψ) = ψ := by
  simpa using physicalDiagonal_neg (fun x => -f x) ψ

def physicalDiagonalEquiv {n} (f : CSS.Word n → ZMod 8) : Ket (Fin n) ≃ₗ[ℂ] Ket (Fin n) where
  toFun := physicalDiagonal f
  invFun := physicalDiagonal (fun x => -f x)
  left_inv := physicalDiagonal_neg f
  right_inv := physicalDiagonal_neg' f
  map_add' u v := by funext x; exact mul_add _ (u x) (v x)
  map_smul' t v := by funext x; exact mul_left_comm _ t (v x)

theorem encode_decode {n} (x : Word (Fin n)) : encode (decode x) = x := by
  funext i
  exact (by decide : ∀ b : Bool, asBit (symbol b) = b) _

theorem encode_add {n} (x y : CSS.Word n) : encode (x+y) = add (encode x) (encode y) := by
  funext i
  exact (by decide : ∀ a b : ZMod 2, asBit (a+b) = Bool.xor (asBit a) (asBit b)) _ _

private def charZ {n} (p : Pauli (Fin n)) : CSS.Word n →+ ZMod 2 where
  toFun x := symbol (p.char (encode x))
  map_zero' := by
    have e := p.linear zero zero
    rw [zero_add] at e
    have he : p.char zero = false := by cases h : p.char zero <;> simp_all
    change symbol (p.char zero) = 0
    rw [he]; rfl
  map_add' x y := by
    rw [encode_add,p.linear]
    exact (by decide : ∀ a b, symbol (Bool.xor a b) = symbol a + symbol b) _ _

private def baseLabel {n} (p : Pauli (Fin n)) : CSS.Clifford.Pauli n :=
  ⟨decode p.shift,charZ p,0,⟨0,rfl⟩⟩

private def liftLabel {n} (p : Pauli (Fin n)) (q : CSS.Clifford.Pauli n) : Pauli (Fin n) where
  shift := p.shift
  char x := asBit (q.character (decode x))
  linear x y := by
    rw [decode_add,map_add]
    exact (by decide : ∀ a b : ZMod 2, asBit (a+b) = Bool.xor (asBit a) (asBit b)) _ _
  offset := p.offset + q.central.val

private theorem phase_sign (s : ZMod 2) :
    phase (4 * bit (asBit s)) = rootPhase (CSS.signExponent s) := by
  unfold rootPhase
  congr 1
  exact (by decide : ∀ t : ZMod 2, 4 * bit (asBit t) = ((CSS.signExponent t).val : Int)) s

private theorem phase_sign_bool (b : Bool) :
    phase (4 * bit b) = rootPhase (CSS.signExponent (symbol b)) := by
  have e := phase_sign (symbol b)
  have h : asBit (symbol b) = b := (by decide : ∀ t, asBit (symbol t) = t) b
  rwa [h] at e

theorem complex_forward {n} (f : CSS.Word n → ZMod 8) (h : CSS.Clifford.TransportsPaulis f)
    (p : Pauli (Fin n)) : ∃ q : Pauli (Fin n), ∀ ψ : Ket (Fin n),
    physicalDiagonal f (pauli p ψ) = pauli q (physicalDiagonal f ψ) := by
  obtain ⟨q,hq⟩ := h (baseLabel p)
  refine ⟨liftLabel p q,?_⟩
  intro ψ
  funext x
  let y := add x p.shift
  have e := congrArg Prod.snd (hq (decode y,0))
  change (0 + 0 + CSS.signExponent (symbol (p.char (encode (decode y))))) +
      f (decode y + decode p.shift) = (0 + f (decode y)) + q.central +
      CSS.signExponent (q.character (decode y)) at e
  rw [encode_decode,← decode_add] at e
  have cy : add y p.shift = x := add_cancel x p.shift
  rw [cy] at e
  simp only [_root_.zero_add] at e
  have holo := congrArg rootPhase e
  simp only [rootPhase_add] at holo
  change rootPhase (f (decode x)) * (phase (p.offset + 4 * bit (p.char y)) * ψ y) =
    phase ((p.offset + q.central.val) + 4 * bit (asBit (q.character (decode y)))) *
      (rootPhase (f (decode y)) * ψ y)
  rw [phase_add,phase_add,phase_add,phase_sign,phase_sign_bool]
  change _ = (phase p.offset * rootPhase q.central * rootPhase (CSS.signExponent (q.character (decode y)))) * _
  calc
    _ = phase p.offset * (rootPhase (CSS.signExponent (symbol (p.char y))) * rootPhase (f (decode x))) * ψ y := by ac_rfl
    _ = _ := by rw [holo]; ac_rfl

theorem complex_pullback {n} (f : CSS.Word n → ZMod 8)
    (h : CSS.Clifford.TransportsPaulis (fun x => -f x)) (p : Pauli (Fin n)) :
    ∃ q : Pauli (Fin n), ∀ ψ : Ket (Fin n),
    physicalDiagonal f (pauli q ψ) = pauli p (physicalDiagonal f ψ) := by
  obtain ⟨q,hq⟩ := complex_forward _ h p
  refine ⟨q,?_⟩
  intro ψ
  have he := congrArg (physicalDiagonal f) (hq (physicalDiagonal f ψ))
  simpa only [physicalDiagonal_neg',physicalDiagonal_neg] using he.symm

theorem diagonal_agrees {n} (C : CSS.Code n) (e : Fin n → ZMod 8) (f : CSS.Word n → ZMod 8)
    (h : ∀ x ∈ C.V, f x = CSS.phase e x) (ψ : Ket (Fin n)) (hψ : css (space C.S) (space C.V) ψ) :
    physicalDiagonal f ψ = diagonal (exponent e) ψ := by
  funext x
  by_cases hx : (space C.V).mem x
  · simp [physicalDiagonal,diagonal,exponent,h _ hx]
  · simp [physicalDiagonal,diagonal,hψ.1 x hx]

end LeanProof.Phase.CSSBridge
