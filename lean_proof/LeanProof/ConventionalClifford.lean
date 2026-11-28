import LeanProof.PhaseComplex

namespace LeanProof.Phase.ComplexModel

/-- The usual Pauli group has central scalars powers of i, i.e. even
exponents when measured in units of an eighth root of unity. -/
def NormalizesConventional {ι} (C : Ket ι ≃ₗ[ℂ] Ket ι) : Prop :=
  ∀ p : Pauli ι, Even p.offset → ∃ q : Pauli ι, Even q.offset ∧
    ∀ ψ, C (pauli q ψ) = pauli p (C ψ)

theorem pauli_with_scalar {ι} (p : Pauli ι) (k : Int) (ψ : Ket ι) :
    pauli { p with offset := k + p.offset } ψ = phase k • pauli p ψ := by
  funext x
  change phase ((k+p.offset) + 4 * bit _) * _ = phase k * (phase _ * _)
  rw [add_assoc,phase_add,mul_assoc]

/-- Pulling every conventional Pauli back to a conventional Pauli entails the
same conjugation law for every eighth-root global scalar. -/
theorem normalizes_extended {ι} (C : Ket ι ≃ₗ[ℂ] Ket ι) (hC : NormalizesConventional C) :
    ∀ p : Pauli ι, ∃ q : Pauli ι, ∀ ψ, C (pauli q ψ) = pauli p (C ψ) := by
  intro p
  let p₀ := { p with offset := 0 }
  obtain ⟨q,_,hq⟩ := hC p₀ ⟨0,rfl⟩
  refine ⟨{ q with offset := p.offset + q.offset }, ?_⟩
  intro ψ
  have e := pauli_with_scalar p₀ p.offset (C ψ)
  have eqp : { p₀ with offset := p.offset + p₀.offset } = p := by cases p; simp [p₀]
  rw [eqp] at e
  rw [pauli_with_scalar,map_smul,hq,e]

private theorem phase_periodic (x y : Int) (h : x % 8 = y % 8) : phase x = phase y := by
  rw [← phase_residue x,← phase_residue y]
  simp only [residue,h]

/-- Fourth powers detect the conventional Pauli phases inside the enlarged
group: every computational label returns to itself, leaving the scalar
given by four times the central exponent. -/
theorem pauli_fourth {ι} (p : Pauli ι) (ψ : Ket ι) :
    pauli p (pauli p (pauli p (pauli p ψ))) = phase (4*p.offset) • ψ := by
  funext x
  simp only [pauli, add_cancel, Pi.smul_apply, smul_eq_mul]
  simp only [← mul_assoc,← phase_add]
  congr 1
  apply phase_periodic
  omega

theorem normalizes_conventional {ι} (C : Ket ι ≃ₗ[ℂ] Ket ι)
    (hC : ∀ p : Pauli ι, ∃ q : Pauli ι, ∀ ψ, C (pauli q ψ) = pauli p (C ψ)) :
    NormalizesConventional C := by
  intro p ep
  obtain ⟨q,hq⟩ := hC p
  refine ⟨q,?_,hq⟩
  have hp : phase (4*p.offset) = 1 := by
    obtain ⟨t,ht⟩ := ep
    apply phase_of_mod_zero
    omega
  have eqq (ψ : Ket ι) : pauli q (pauli q (pauli q (pauli q ψ))) = ψ := by
    apply C.injective
    rw [hq,hq,hq,hq,pauli_fourth,hp,one_smul]
  have scalar := congrFun (eqq (fun _ => 1)) (zero : Word ι)
  rw [pauli_fourth] at scalar
  change phase (4*q.offset) * 1 = 1 at scalar
  rw [mul_one] at scalar
  by_contra hn
  have odd : q.offset % 2 = 1 := by
    by_contra h
    exact hn ⟨q.offset / 2,by omega⟩
  have he := phase_periodic (4*q.offset) 4 (by omega)
  rw [he,phase_four] at scalar
  norm_num at scalar

theorem normalizes_iff {ι} (C : Ket ι ≃ₗ[ℂ] Ket ι) :
    NormalizesConventional C ↔
      ∀ p : Pauli ι, ∃ q : Pauli ι, ∀ ψ, C (pauli q ψ) = pauli p (C ψ) :=
  ⟨normalizes_extended C,normalizes_conventional C⟩

end LeanProof.Phase.ComplexModel
