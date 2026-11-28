import Mathlib.RingTheory.RootsOfUnity.Complex
import LeanProof.PhasePauli

noncomputable section
namespace LeanProof.Phase.ComplexModel
open LeanProof.Phase

private def zeta : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 8 (by decide)).isUnit (by decide)).unit

private theorem primitive : IsPrimitiveRoot zeta 8 :=
  (Complex.isPrimitiveRoot_exp 8 (by decide)).isUnit_unit (by decide)

/-- Multiplication by this scalar realizes the exponent `k` in Hilbert space. -/
def phase (k : Int) : ℂ := ((zeta ^ k : ℂˣ) : ℂ)

theorem phase_one : phase 1 = Complex.exp (2 * Real.pi * Complex.I / 8) := by
  simp [phase,zeta]

theorem phase_residue (k : Int) : phase (residue k).val = phase k := by
  have eqn := zpow_mod_orderOf zeta k
  rw [← primitive.eq_orderOf] at eqn
  have e : ((residue k).val : Int) = k % 8 := by simp only [residue]; omega
  unfold phase
  rw [e]
  exact congrArg Units.val eqn

def realize : Option (Fin 8 × Unit) → ℂ
  | none => 0
  | some (a,_) => phase a.val

private theorem realize_injective : Function.Injective realize := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some p =>
      obtain ⟨j,⟨⟩⟩ := p
      exact False.elim ((zeta ^ (j.val : Int)).ne_zero h.symm)
  | some p =>
    obtain ⟨i,⟨⟩⟩ := p
    cases b with
    | none => exact False.elim ((zeta ^ (i.val : Int)).ne_zero h)
    | some q =>
      obtain ⟨j,⟨⟩⟩ := q
      have e : zeta ^ i.val = zeta ^ j.val := by
        apply Units.ext
        simpa [realize,phase] using h
      have hij : i = j := Fin.ext (primitive.pow_inj i.isLt j.isLt e)
      rw [hij]

theorem phase_val_injective (a b : ZMod 8) :
    phase (a.val : Int) = phase (b.val : Int) → a = b := by
  intro h
  let i : Fin 8 := ⟨a.val,a.val_lt⟩
  let j : Fin 8 := ⟨b.val,b.val_lt⟩
  have e : some (i,()) = some (j,()) := realize_injective h
  have he := congrArg (fun t : Fin 8 × Unit => t.1.val) (Option.some.inj e)
  exact ZMod.val_injective 8 he

theorem realize_rotate (k : Int) (a : Option (Fin 8 × Unit)) :
    realize (rotate k a) = phase k * realize a := by
  cases a with
  | none => simp [rotate,realize]
  | some p =>
    obtain ⟨i,⟨⟩⟩ := p
    change phase (residue (k+i.val)).val = phase k * phase i.val
    rw [phase_residue]
    simp [phase,zpow_add]

abbrev Ket (ι : Type) := Word ι → ℂ

def diagonal {ι} (f : Word ι → Int) (ψ : Ket ι) (x : Word ι) : ℂ :=
  phase (f x) * ψ x

def pauli {ι} (p : Pauli ι) (ψ : Ket ι) (x : Word ι) : ℂ :=
  phase (p.offset + 4 * bit (p.char (add x p.shift))) * ψ (add x p.shift)

private theorem realize_act {ι} (p : Pauli ι) (ψ : State ι Unit) :
    pauli p (realize ∘ ψ) = realize ∘ p.act ψ := by
  funext x
  exact (realize_rotate _ _).symm

private theorem realize_fixed_iff {ι} (p : Pauli ι) (ψ : State ι Unit) :
    pauli p (realize ∘ ψ) = realize ∘ ψ ↔ p.fixes ψ := by
  rw [realize_act, pauli_fix_iff]
  exact ⟨fun h => funext (fun x => realize_injective (congrFun h x)),
         fun h => congrArg (realize ∘ ·) h⟩

def css {ι} (S V : BinarySpace ι) (ψ : Ket ι) : Prop :=
  (∀ x, ¬ V.mem x → ψ x = 0) ∧
  (∀ x h, S.mem h → ψ (add x h) = ψ x)

theorem phase_add (k l : Int) : phase (k+l) = phase k * phase l := by
  simp [phase,zpow_add]

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_of_mod_zero (k : Int) (hk : k % 8 = 0) : phase k = 1 := by
  rw [← phase_residue]
  have h : (residue k).val = 0 := by simp [residue,hk]
  simpa only [h, Nat.cast_zero] using phase_zero

private theorem four_ne_one : phase 4 ≠ 1 := by
  intro e
  have h : zeta ^ (4:ℕ) = zeta ^ (0:ℕ) := by
    apply Units.ext
    simpa [phase] using e
  exact (by decide : (4:ℕ) ≠ 0) (primitive.pow_inj (by decide) (by decide) h)

theorem phase_four : phase 4 = -1 := by
  have square : phase 4 ^ 2 = 1 := by
    rw [pow_two,← phase_add]
    change phase 8 = 1
    rw [← phase_residue]
    exact phase_zero
  exact (sq_eq_one_iff.mp square).resolve_left four_ne_one

private theorem base_fixed {ι} (S V : BinarySpace ι) (Hz : Character (ambient ι) → Prop)
    (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false) (ψ : Ket ι) :
    css S V ψ ↔ ∀ p : Pauli ι, ((∃ h, S.mem h ∧ xPauli h = p) ∨
          (∃ z, Hz z ∧ zPauli z = p)) → pauli p ψ = ψ := by
  have xfix (h : Word ι) : pauli (xPauli h) ψ = ψ ↔ ∀ x, ψ (add x h) = ψ x := by
    simp [funext_iff,pauli,xPauli,bit,phase_zero]
  have zfix (z : Character (ambient ι)) :
      pauli (zPauli z) ψ = ψ ↔ ∀ x, z.val x = true → ψ x = 0 := by
    simp only [funext_iff,pauli,zPauli,add_comm_word _ zero,zero_add]
    constructor
    · intro he x hx
      specialize he x
      simp [hx,bit] at he
      by_contra hn
      exact four_ne_one ((mul_eq_right₀ hn).mp he)
    · intro he x
      cases h : z.val x with
      | true => simp [he x h]
      | false => simp [bit,phase_zero]
  constructor
  · rintro ⟨hv,hs⟩ p (⟨h,hh,rfl⟩ | ⟨z,hz,rfl⟩)
    · exact (xfix h).mpr (fun x => hs x h hh)
    · exact (zfix z).mpr (fun x hx => hv x (fun h => by simpa [hx] using (kerZ x).mp h z hz))
  · intro hf
    constructor
    · intro x hx
      by_contra hn
      apply hx
      refine (kerZ x).mpr (fun z hz => ?_)
      cases e : z.val x with
      | false => rfl
      | true => exact False.elim (hn ((zfix z).mp (hf _ (.inr ⟨z,hz,rfl⟩)) x e))
    · intro x h hh
      exact (xfix h).mp (hf _ (.inl ⟨h,hh,rfl⟩)) x

private theorem embedded_image {ι} (S V : BinarySpace ι) (f : Word ι → Int) (ψ : State ι Unit) :
    imageCode S V f ψ ↔ css S V (diagonal (-f) (realize ∘ ψ)) := by
  have p (x h : Word ι) : ψ (add x h) = rotate (delta h f x) (ψ x) ↔
      diagonal (-f) (realize ∘ ψ) (add x h) = diagonal (-f) (realize ∘ ψ) x := by
    rw [← realize_injective.eq_iff,realize_rotate]
    simp only [diagonal,Function.comp_apply,Pi.neg_apply]
    have iden : phase (-f (add x h)) * phase (delta h f x) = phase (-f x) := by
      rw [← phase_add]
      congr 1
      simp only [delta]
      omega
    rw [← iden,mul_assoc]
    exact (mul_right_inj' (zeta ^ (-f (add x h))).ne_zero).symm
  have v (x : Word ι) : ψ x = none ↔ diagonal (-f) (realize ∘ ψ) x = 0 := by
    rw [← realize_injective.eq_iff]
    change realize (ψ x) = 0 ↔ phase (-f x) * realize (ψ x) = 0
    simp only [mul_eq_zero]
    have nz : phase (-f x) ≠ 0 := (zeta ^ (-f x)).ne_zero
    simp [nz]
  constructor
  · exact fun h => ⟨fun x hx => (v x).mp (h.1 x hx), fun x a ha => (p x a).mp (h.2 x a ha)⟩
  · exact fun h => ⟨fun x hx => (v x).mpr (h.1 x hx), fun x a ha => (p x a).mpr (h.2 x a ha)⟩

/-- An arbitrary complex linear change of basis normalizing the physical Paulis.
In particular unitary physical Cliffords satisfy the conjugation hypothesis. -/
theorem corrected_lift {ι} (S V : BinarySpace ι) (hSV : ∀ x, S.mem x → V.mem x)
    (Hz : Character (ambient ι) → Prop) (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false)
    (f : Word ι → Int) (C : Ket ι ≃ₗ[ℂ] Ket ι)
    (clifford : ∀ p, ∃ q, ∀ ψ, C (pauli q ψ) = pauli p (C ψ))
    (returns : ∀ ψ, css S V ψ ↔ css S V (C (diagonal f ψ))) (h : Word ι) (hh : S.mem h) :
    PauliLift V f h := by
  classical
  apply lift_of_presented_image S V hSV f () _ h hh
  let G (p : Pauli ι) := (∃ h, S.mem h ∧ xPauli h = p) ∨ (∃ z, Hz z ∧ zPauli z = p)
  let q := fun p => Classical.choose (clifford p)
  have hq := fun p => Classical.choose_spec (clifford p)
  refine ⟨fun t => ∃ p, G p ∧ q p = t, ?_⟩
  intro ψ
  have cp := returns (diagonal (-f) (realize ∘ ψ))
  have inv : diagonal f (diagonal (-f) (realize ∘ ψ)) = realize ∘ ψ := by
    funext x
    simp [diagonal,← mul_assoc,← phase_add,phase_zero]
  rw [inv] at cp
  rw [embedded_image,cp,base_fixed S V Hz kerZ]
  constructor
  · rintro H t ⟨p,hp,rfl⟩
    apply (realize_fixed_iff _ _).mp
    apply C.injective
    exact (hq p _).trans (H p hp)
  · intro H p hp
    rw [← hq]
    exact congrArg C ((realize_fixed_iff _ _).mpr (H _ ⟨p,hp,rfl⟩))

theorem corrected_T_triple_even {ι} (S V : BinarySpace ι) (hSV : ∀ x, S.mem x → V.mem x)
    (Hz : Character (ambient ι) → Prop) (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false)
    (e : ι → Int) (qs : List ι) (C : Ket ι ≃ₗ[ℂ] Ket ι)
    (clifford : ∀ p, ∃ q, ∀ ψ, C (pauli q ψ) = pauli p (C ψ))
    (returns : ∀ ψ, css S V ψ ↔ css S V (C (diagonal (weightedPhase e qs) ψ)))
    (h b c : Word ι) (hh : S.mem h) (hb : V.mem b) (hc : V.mem c) :
    activeTriple e h b c qs % 2 = 0 :=
  active_triple_even_of_pauli_lift V e qs h b c
    (corrected_lift S V hSV Hz kerZ _ C clifford returns h hh) hb hc

theorem corrected_CCZ_triple_even {α β γ} (S V : BinarySpace (Blocks α β γ))
    (hSV : ∀ x, S.mem x → V.mem x) (Hz : Character (ambient (Blocks α β γ)) → Prop)
    (kerZ : ∀ x, V.mem x ↔ ∀ z, Hz z → z.val x = false) (qs : List (α × β × γ))
    (C : Ket (Blocks α β γ) ≃ₗ[ℂ] Ket (Blocks α β γ))
    (clifford : ∀ p, ∃ q, ∀ ψ, C (pauli q ψ) = pauli p (C ψ))
    (returns : ∀ ψ, css S V ψ ↔ css S V (C (diagonal (cczPhase qs) ψ)))
    (a : Word α) (b : Word β) (c : Word γ) (ha : S.mem (shiftA a))
    (hb : V.mem (shiftB b)) (hc : V.mem (shiftC c)) : tripleCount a b c qs % 2 = 0 :=
  matched_triple_even_of_pauli_lift V qs a b c
    (corrected_lift S V hSV Hz kerZ _ C clifford returns _ ha) hb hc

theorem uniform_divisibility {ι} (S V : BinarySpace ι) (hSV : ∀ x, S.mem x → V.mem x)
    (coords : List ι) (preserves : ∀ ψ, css S V ψ →
      css S V (diagonal (fun x => weight x coords) ψ))
    (h : Word ι) (hh : S.mem h) : 8 ∣ weight h coords := by
  classical
  let vac : Ket ι := fun x => if S.mem x then 1 else 0
  have ok : css S V vac := by
    constructor
    · intro x hx
      have hs : ¬S.mem x := fun h => hx (hSV _ h)
      simp [vac,hs]
    · intro x a ha
      have iff' : S.mem (add x a) ↔ S.mem x :=
        ⟨fun p => add_cancel x a ▸ S.add_mem p ha, fun p => S.add_mem p ha⟩
      simp [vac,iff']
  have eqn := (preserves vac ok).2 zero h hh
  have wz : weight (zero : Word ι) coords = 0 := by simp [weight,zero]
  have e : phase (weight h coords) = 1 := by
    simpa [diagonal,vac,zero_add,wz,phase_zero,hh,S.zero_mem] using eqn
  apply (primitive.pow_eq_one_iff_dvd _).mp
  apply Units.ext
  simpa [phase] using e

theorem uniform_sixteen_of_eleven_exclusion {ι ρ} (S V : BinarySpace ι)
    (hSV : ∀ x, S.mem x → V.mem x) (coords : List ι) (preserves : ∀ ψ, css S V ψ →
      css S V (diagonal (fun x => weight x coords) ψ)) (row : ρ → Word ι)
    (rows_in : ∀ i, S.mem (row i)) (excluded : ¬ ∀ i, weight (row i) coords ≤ 11) :
    ∃ i, 16 ≤ weight (row i) coords := by
  by_contra! H
  apply excluded
  intro i
  have d := uniform_divisibility S V hSV coords preserves (row i) (rows_in i)
  have u := H i
  omega

end LeanProof.Phase.ComplexModel
