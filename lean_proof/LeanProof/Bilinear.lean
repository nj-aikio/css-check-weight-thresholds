import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

open scoped BigOperators

namespace LeanProof.Bilinear

/-- The two row spaces of orthogonal binary evaluation matrices have
total dimension at most their common number of columns. -/
theorem orthogonal_rank_bound {t : Nat}
    (L M : Submodule (ZMod 2) (Fin t → ZMod 2))
    (orth : ∀ v ∈ L, ∀ w ∈ M, ∑ j, v j * w j = 0) :
    Module.finrank (ZMod 2) L + Module.finrank (ZMod 2) M ≤ t := by
  let e := dotProductEquiv (ZMod 2) (Fin t)
  have incl : L.map e.toLinearMap ≤ M.dualAnnihilator := by
    rintro _ ⟨v, hv, rfl⟩
    apply (M.mem_dualAnnihilator _).mpr
    intro w hw
    exact orth v hv w hw
  have hle := Submodule.finrank_mono incl
  have hrank := (e.submoduleMap L).finrank_eq
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq M
  simp only [Module.finrank_pi, Fintype.card_fin] at hdual
  omega

/-- A self-orthogonal code of half the ambient dimension contains exactly
the vectors orthogonal to it. -/
theorem orthogonal_iff_mem {t : Nat} (L : Submodule (ZMod 2) (Fin t → ZMod 2))
    (half : 2 * Module.finrank (ZMod 2) L = t)
    (self : ∀ v ∈ L, ∀ w ∈ L, ∑ j, v j * w j = 0) (x : Fin t → ZMod 2) :
    (∀ w ∈ L, ∑ j, x j * w j = 0) ↔ x ∈ L := by
  let e := dotProductEquiv (ZMod 2) (Fin t)
  have incl : L.map e.toLinearMap ≤ L.dualAnnihilator := by
    rintro _ ⟨v, hv, rfl⟩
    exact (L.mem_dualAnnihilator _).mpr (self v hv)
  have hrank := (e.submoduleMap L).finrank_eq
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  simp only [Module.finrank_pi, Fintype.card_fin] at hdual
  have equal : L.map e.toLinearMap = L.dualAnnihilator :=
    Submodule.eq_of_le_of_finrank_le incl (by omega)
  constructor
  · intro h
    have ex : e x ∈ L.dualAnnihilator := (L.mem_dualAnnihilator _).mpr h
    rw [← equal] at ex
    obtain ⟨v, hv, eq⟩ := ex
    exact e.injective eq ▸ hv
  · exact self x

theorem complementary_rows_equal {t : Nat} (B C : Submodule (ZMod 2) (Fin t → ZMod 2))
    (half : 2 * Module.finrank (ZMod 2) B = t)
    (same : Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) B)
    (self : ∀ v ∈ B, ∀ w ∈ B, ∑ j, v j * w j = 0)
    (orth : ∀ v ∈ C, ∀ w ∈ B, ∑ j, v j * w j = 0) : C = B :=
  Submodule.eq_of_le_of_finrank_eq (fun _ hv => (orthogonal_iff_mem B half self _).mp (orth _ hv)) same

end LeanProof.Bilinear
