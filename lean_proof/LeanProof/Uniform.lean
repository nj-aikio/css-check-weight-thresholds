import LeanProof.PhaseCSS
import LeanProof.LogicalClifford

/-! Uniform T on the complex CSS codespace, with no postcorrection. -/

namespace LeanProof.Phase.CSSBridge

open ComplexModel

variable {n : ℕ}

def exactPhase (C : CSS.Code n) (e : Fin n → ZMod 8) : Prop :=
  ∀ ψ, css (space C.S) (space C.V) ψ ↔ css (space C.S) (space C.V) (diagonal (exponent e) ψ)

theorem corrected_of_exact {C : CSS.Code n} {e : Fin n → ZMod 8} (h : exactPhase C e) :
    corrected C e := ⟨LinearEquiv.refl ℂ _, fun p => ⟨p,fun _ => rfl⟩, h⟩

/-- Compare amplitudes of the uniform state on V. Code preservation forces
the exponent to be constant on every stabilizer coset. -/
theorem exact_coset_constant (C : CSS.Code n) (e : Fin n → ZMod 8) (gate : exactPhase C e) :
    CSS.Logical.cosetConstant C (CSS.phase e) := by
  classical
  let state : Ket (Fin n) := fun b => if (space C.V).mem b then 1 else 0
  have sv {b} (hb : (space C.S).mem b) : (space C.V).mem b := C.stabilizers_le hb
  have ok : css (space C.S) (space C.V) state := by
    constructor
    · intro x hx; simp [state,hx]
    · intro x s hs
      have eq : (space C.V).mem (add x s) ↔ (space C.V).mem x :=
        ⟨fun ha => add_cancel x s ▸ (space C.V).add_mem ha (sv hs), fun ha => (space C.V).add_mem ha (sv hs)⟩
      simp [state,eq]
  intro x hx s hs
  have hS : (space C.S).mem (encode s) := by simpa [space,decode_encode] using hs
  have hV : (space C.V).mem (encode x) := by simpa [space,decode_encode] using hx
  have hsum := (space C.V).add_mem hV (sv hS)
  have eq := ((gate state).mp ok).2 (encode x) (encode s) hS
  apply phase_val_injective
  simpa [diagonal,state,hV,hsum,exponent,decode_add,decode_encode] using eq

/-- The unnormalized computational-basis coset state. -/
noncomputable def cosetKet (C : CSS.Code n) (x : CSS.Word n) : Ket (Fin n) := by
  classical
  exact fun b => if decode b - x ∈ C.S then 1 else 0

theorem cosetKet_mem (C : CSS.Code n) (x : CSS.Word n) (hx : x ∈ C.V) :
    css (space C.S) (space C.V) (cosetKet C x) := by
  classical
  constructor
  · intro b hb
    have h : decode b - x ∉ C.S := by
      intro hs
      apply hb
      change decode b ∈ C.V
      simpa using C.V.add_mem (C.stabilizers_le hs) hx
    simp [cosetKet,h]
  · intro b s hs
    change decode s ∈ C.S at hs
    have h : decode (add b s) - x ∈ C.S ↔ decode b - x ∈ C.S := by
      rw [decode_add, show decode b + decode s - x = (decode b - x) + decode s by abel]
      exact C.S.add_mem_iff_left hs
    simp [cosetKet,h]

/-- The induced diagonal on the encoded coset basis has exactly the phase
used in the signed label calculation. -/
theorem diagonal_on_encoded_basis (C : CSS.Code n) (e : Fin n → ZMod 8) (gate : exactPhase C e)
    (x : CSS.Word n) (hx : x ∈ C.V) :
    diagonal (exponent e) (cosetKet C x) = ComplexModel.phase (CSS.phase e x).val • cosetKet C x := by
  classical
  funext b
  by_cases hb : decode b - x ∈ C.S
  · have eq := exact_coset_constant C e gate x hx _ hb
    rw [show x + (decode b - x) = decode b by abel] at eq
    simp [diagonal,exponent,cosetKet,hb,eq]
  · simp [diagonal,cosetKet,hb]

theorem uniform_phase_is_weight (x : CSS.Word n) :
    CSS.phase (fun _ => 1) x = (CSS.weight x : ZMod 8) := by
  have count : (CSS.weight x : ZMod 8) = ∑ j, if x j ≠ 0 then 1 else 0 := by
    calc
      _ = ∑ _j ∈ Finset.univ.filter (fun j => x j ≠ 0), (1 : ZMod 8) := by simp [CSS.weight]
      _ = _ := by rw [Finset.sum_filter]
  rw [count,CSS.phase]
  apply Finset.sum_congr rfl
  intro j _
  exact (by decide : ∀ a : ZMod 2, (1 : ZMod 8) * CSS.bitValue a = if a ≠ 0 then 1 else 0) _

/-- Every physical X stabilizer has weight divisible by eight. -/
theorem uniform_stabilizer_divisibility (C : CSS.Code n) (gate : exactPhase C (fun _ => 1))
    (s : CSS.Word n) (hs : s ∈ C.S) : 8 ∣ CSS.weight s := by
  have eq := exact_coset_constant C _ gate 0 C.V.zero_mem s hs
  rw [_root_.zero_add,uniform_phase_is_weight] at eq
  apply (ZMod.natCast_eq_zero_iff _ 8).mp
  simpa [CSS.phase,CSS.bitValue] using eq

end LeanProof.Phase.CSSBridge
