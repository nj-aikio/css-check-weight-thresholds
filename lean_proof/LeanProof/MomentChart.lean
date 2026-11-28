import LeanProof.FiniteChart
import LeanProof.ColumnReduction

namespace CSS.Chart

variable {γ : Type*} (P : Finset (γ → F))

def affineGenerators : Set (P → F) :=
  Set.insert (fun _ => 1) (Set.range (fun j (p : P) => p.val j))

def evaluations := Submodule.span F (affineGenerators P)

private theorem generators_orthogonal (mom : Aligned.Moments P)
    {f g : P → F} (hf : f ∈ affineGenerators P) (hg : g ∈ affineGenerators P) :
    ∑ p, f p * g p = 0 := by
  rcases (Set.mem_insert_iff.mp hf) with rfl | ⟨i,rfl⟩ <;>
    rcases (Set.mem_insert_iff.mp hg) with rfl | ⟨j,rfl⟩
  · simpa using mom.1
  · simpa only [one_mul] using (Finset.sum_coe_sort P (fun x => x j)).trans (mom.2.1 j)
  · simpa only [mul_one] using (Finset.sum_coe_sort P (fun x => x i)).trans (mom.2.1 i)
  · exact (Finset.sum_coe_sort P (fun x => x i * x j)).trans (mom.2.2 i j)

private theorem span_orthogonal_right {f : P → F}
    (h : ∀ g ∈ affineGenerators P, ∑ p, f p * g p = 0)
    (g : P → F) (hg : g ∈ evaluations P) : ∑ p, f p * g p = 0 := by
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => simp
  | add a b ha hb ia ib => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ia, ib, add_zero]
  | smul r a ha ia => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (f _) r, ← Finset.mul_sum, ia, mul_zero]

theorem evaluations_orthogonal (mom : Aligned.Moments P) :
    ∀ f ∈ evaluations P, ∀ g ∈ evaluations P, ∑ p, f p * g p = 0 := by
  intro f hf g hg
  apply span_orthogonal_right P _ g hg
  intro a ha
  simpa only [mul_comm] using span_orthogonal_right P
    (fun _ h => generators_orthogonal P mom ha h) f hf

/-- The local moment equations give an injective chart in four binary
coordinates even when the original ambient rank is unbounded. -/
theorem moment_chart (mom : Aligned.Moments P) (hne : P.Nonempty) (hlt : P.card ≤ 11) :
    ∃ chart : P → Fin 4 → F, Function.Injective chart ∧
      ∀ k, (fun p => chart p k) ∈ evaluations P := by
  classical
  let p : P := ⟨hne.choose, hne.choose_spec⟩
  apply four_coordinates p (evaluations P) (Submodule.subset_span (Set.mem_insert _ _))
    _ (evaluations_orthogonal P mom) (by simpa using hlt)
  intro a b h
  apply Subtype.ext
  funext j
  exact h (fun q => q.val j) (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

end CSS.Chart
