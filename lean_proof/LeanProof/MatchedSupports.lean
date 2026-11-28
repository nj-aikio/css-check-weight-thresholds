import LeanProof.MatchingRank
import LeanProof.MatchingBounce

namespace LeanProof.MatchedSupports

open LeanProof.MatchedRanks (F Word Cap column)
open LeanProof.MatchedSpaces (tri onSupport localImage)

def project {n t : ℕ} (coords : Fin t → Fin n) : Word n →ₗ[F] Word t where
  toFun x := fun j => x (coords j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Enumeration of exactly the matched positions of one X-check. -/
structure Support {n : ℕ} (row : Word n) where
  size : ℕ
  coords : Fin size ↪ Fin n
  cover : ∀ i, row i ≠ 0 ↔ ∃ j, coords j = i

theorem restrict_cap {n t : ℕ} (B : Submodule F (Word n)) (h : Cap B) (e : Fin t ↪ Fin n) :
    Cap (B.map (project e)) := by
  let f (v : B) : B.map (project e) := ⟨project e v.val, Submodule.mem_map_of_mem v.property⟩
  constructor
  · intro i j eq
    apply e.injective
    apply h.distinct
    ext v
    exact congrArg (fun g : Module.Dual F (B.map (project e)) => g (f v)) eq
  · intro i j k eq
    apply h.sumFree (e i) (e j) (e k)
    ext v
    exact congrArg (fun g : Module.Dual F (B.map (project e)) => g (f v)) eq

theorem dot_restriction {n : ℕ} (r : Word n) (E : Support r) (x y : Word n) :
    tri x r y = ∑ j, x (E.coords j) * y (E.coords j) := by
  classical
  let range := Finset.univ.image E.coords
  have sumCut : tri x r y = ∑ i ∈ range, x i * r i * y i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ outside
    have zero : r i = 0 := by
      by_contra ne
      obtain ⟨j, ej⟩ := (E.cover i).mp ne
      exact outside (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,ej⟩)
    simp [zero]
  rw [sumCut, Finset.sum_image (fun i _ j _ eq => E.coords.injective eq)]
  apply Finset.sum_congr rfl
  intro j _
  have ne := (E.cover _).mpr ⟨j,rfl⟩
  have casesF : ∀ u : F, u = 0 ∨ u = 1 := by decide
  simp [(casesF _).resolve_left ne]

theorem localImage_iff {n : ℕ} (r : Word n) (E : Support r) (L : Submodule F (Word n)) (x : Word n) :
    localImage r L x ↔ project E.coords x ∈ L.map (project E.coords) := by
  constructor
  · rintro ⟨y,hy,agree⟩
    refine ⟨y,hy,?_⟩
    funext j
    exact (agree _ ((E.cover _).mpr ⟨j,rfl⟩)).symm
  · rintro ⟨y,hy,agree⟩
    refine ⟨y,hy,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := (E.cover _).mp hi
    exact (congrFun agree j).symm

/-- Each matched support with size at most nine gives identical projected
spaces. Orthogonality to either projected row space implies membership. -/
theorem local_spaces {n : ℕ} (r : Word n) (E : Support r) (B C : Submodule F (Word n))
    (hB : Cap B) (hC : Cap C) (small : E.size ≤ 9) (orth : ∀ b ∈ B, ∀ c ∈ C, tri b r c = 0) :
    (∀ b ∈ B, localImage r C b) ∧
    (∀ x, (∀ b ∈ B, tri x r b = 0) → localImage r B x) := by
  by_cases empty : E.size = 0
  · have allLocal (L : Submodule F (Word n)) (x : Word n) : localImage r L x := by
      refine ⟨0,L.zero_mem,?_⟩
      intro i hi
      obtain ⟨j,_⟩ := (E.cover _).mp hi
      exact False.elim (by have := j.isLt; omega)
    exact ⟨fun _ _ => allLocal _ _, fun _ _ => allLocal _ _⟩
  · let f := project E.coords
    have locOrth : ∀ b ∈ B.map f, ∀ c ∈ C.map f, ∑ j, b j * c j = 0 := by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
      exact (dot_restriction r E b c).symm.trans (orth b hb c hc)
    obtain ⟨eq, dual⟩ := LeanProof.MatchedRanks.matched_local_equal _ _ (restrict_cap B hB _)
      (restrict_cap C hC _) locOrth small empty
    constructor
    · intro b hb
      apply (localImage_iff r E C b).mpr
      rw [← eq]
      exact Submodule.mem_map_of_mem hb
    · intro x hx
      apply (localImage_iff r E B x).mpr
      apply (dual _).mp
      rintro _ ⟨b,hb,rfl⟩
      exact (dot_restriction r E x b).symm.trans (hx b hb)

/-- As soon as the three-block derivative identity holds on matched
coordinates, the hypotheses on the columns and on the row support sizes
give all of the normalizer--two-A-row overlaps without assuming local
code equivalences. -/
theorem matched_bounce {n : ℕ} (AR BR : Set (Word n))
    (A B C V : Submodule F (Word n))
    (genA : Submodule.span F AR = A) (genB : Submodule.span F BR = B) (inc : A ≤ V)
    (capA : Cap A) (capB : Cap B) (capC : Cap C)
    (rowsA : ∀ a ∈ AR, ∃ E : Support a, E.size ≤ 9)
    (rowsB : ∀ b ∈ BR, ∃ E : Support b, E.size ≤ 9)
    (derivA : ∀ a ∈ AR, ∀ b ∈ B, ∀ c ∈ C, tri b a c = 0)
    (derivB : ∀ v ∈ V, ∀ b ∈ BR, ∀ c ∈ C, tri v b c = 0) :
    ∀ v ∈ V, ∀ a ∈ A, ∀ a' ∈ A, tri v a a' = 0 := by
  apply LeanProof.MatchedSpaces.self_dual_bounce AR BR A B C V genA genB inc _ _ derivB
  · intro b hb
    obtain ⟨E,small⟩ := rowsB b hb
    exact (local_spaces b E A C capA capC small (fun v hv c hc => derivB v (inc hv) b hb c hc)).1
  · intro a ha
    obtain ⟨E,small⟩ := rowsA a ha
    exact (local_spaces a E B C capB capC small (derivA a ha)).2

/-- Data after restriction of the blocks to matching order. -/
structure Data (n : ℕ) where
  AR : Set (Word n)
  BR : Set (Word n)
  A : Submodule F (Word n)
  B : Submodule F (Word n)
  C : Submodule F (Word n)
  V : Submodule F (Word n)
  genA : Submodule.span F AR = A
  genB : Submodule.span F BR = B
  inc : A ≤ V
  capA : Cap A
  capB : Cap B
  capC : Cap C
  rowsA : ∀ a ∈ AR, ∃ E : Support a, E.size ≤ 9
  rowsB : ∀ b ∈ BR, ∃ E : Support b, E.size ≤ 9
  derivA : ∀ a ∈ AR, ∀ b ∈ B, ∀ c ∈ C, tri b a c = 0
  derivB : ∀ v ∈ V, ∀ b ∈ BR, ∀ c ∈ C, tri v b c = 0

theorem Data.triples {n : ℕ} (D : Data n) :
    ∀ v ∈ D.V, ∀ a ∈ D.A, ∀ a' ∈ D.A, tri v a a' = 0 :=
  matched_bounce D.AR D.BR D.A D.B D.C D.V D.genA D.genB D.inc D.capA D.capB D.capC
    D.rowsA D.rowsB D.derivA D.derivB

open LeanProof.MatchedRanks (wt)

private theorem wt_restrict {n : ℕ} (r : Word n) (E : Support r) (x : Word n) :
    wt (r*x) = wt (project E.coords x) := by
  classical
  let range := Finset.univ.image E.coords
  have cut : wt (r*x) = ∑ i ∈ range, (r i * x i).val := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ outside
    have zero : r i = 0 := by
      by_contra ne
      obtain ⟨j,ej⟩ := (E.cover i).mp ne
      exact outside (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,ej⟩)
    simp [zero]
  rw [cut, Finset.sum_image (fun i _ j _ eq => E.coords.injective eq)]
  apply Finset.sum_congr rfl
  intro j _
  have ne := (E.cover _).mpr ⟨j,rfl⟩
  have casesF : ∀ u : F, u = 0 ∨ u = 1 := by decide
  simp [project,(casesF _).resolve_left ne]

theorem Support.weight {n : ℕ} {r : Word n} (E : Support r) : wt r = E.size := by
  have h := wt_restrict r E 1
  simpa [project, wt, show (1:F).val=1 by decide] using h

private theorem Data.local_ranks {n : ℕ} (D : Data n) (a : Word n) (ha : a ∈ D.AR)
    (E : Support a) (small : E.size ≤ 9) :
    E.size = 0 ∨ E.size = 8 ∧ Module.finrank F (D.B.map (project E.coords)) = 4 ∧
                              Module.finrank F (D.C.map (project E.coords)) = 4 := by
  apply LeanProof.MatchedRanks.matched_rank_eight _ _ (restrict_cap D.B D.capB _)
    (restrict_cap D.C D.capC _) _ small
  rintro _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
  exact (dot_restriction a E b c).symm.trans (D.derivA a ha b hb c hc)

theorem Data.row_weights {n : ℕ} (D : Data n) {a : Word n} (ha : a ∈ D.AR) :
    wt a = 0 ∨ wt a = 8 := by
  obtain ⟨E, small⟩ := D.rowsA a ha
  rw [E.weight]
  exact (D.local_ranks a ha E small).imp_right And.left

private theorem projected_four {t : ℕ} (B : Submodule F (Word t)) (h : Cap B) (rt : t = 8)
    (rb : Module.finrank F B = 4) (x : Word t) (hx : x ∈ B) : 4 ∣ wt x := by
  subst t
  have weights : wt x = 0 ∨ wt x = 4 ∨ wt x = 8 :=
    LeanProof.MatchedRanks.cap_octad_weights h rb ⟨x,hx⟩
  omega

theorem Data.pair_weights {n : ℕ} (D : Data n) {a : Word n} (ha : a ∈ D.AR)
    {x : Word n} (hx : x ∈ D.V) : 4 ∣ wt (a*x) := by
  obtain ⟨E, small⟩ := D.rowsA a ha
  rw [wt_restrict a E x]
  have onB (b : Word n) (hb : b ∈ D.BR) : ∀ aa ∈ D.A, localImage b D.C aa := by
    obtain ⟨T, sm⟩ := D.rowsB b hb
    exact (local_spaces b T D.A D.C D.capA D.capC sm
      (fun v hv c hc => D.derivB v (D.inc hv) b hb c hc)).1
  have ha' : a ∈ D.A := D.genA ▸ Submodule.subset_span ha
  have zero := LeanProof.MatchedSpaces.transfer_on_B D.BR D.A D.B D.C D.V D.genB onB D.derivB x hx a ha'
  have lift := (local_spaces a E D.B D.C D.capB D.capC small (D.derivA a ha)).2 x zero
  rcases D.local_ranks a ha E small with empty | ⟨oct,rb,_⟩
  · haveI : IsEmpty (Fin E.size) := ⟨fun j => by have := j.isLt; omega⟩
    simp [wt]
  · exact projected_four _ (restrict_cap D.B D.capB _) oct rb _ ((localImage_iff a E D.B x).mp lift)

theorem Data.triply_even {n : ℕ} (D : Data n) (x : Word n) (hx : x ∈ D.A) :
    8 ∣ wt x := by
  have strong (z : Word n) (hz : z ∈ Submodule.span F D.AR) :
      8 ∣ wt z ∧ ∀ y ∈ D.A, 4 ∣ wt (z*y) := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have base := D.row_weights hz
      exact ⟨by omega, fun y hy => D.pair_weights hz (D.inc hy)⟩
    | zero => simp [wt]
    | add z w hz hw iz iw =>
      have hz' : z ∈ D.A := D.genA ▸ hz
      have hw' : w ∈ D.A := D.genA ▸ hw
      constructor
      · have hp := iz.2 w hw'
        have eq := LeanProof.MatchedRanks.weight_add_overlap z w
        have h₁ := iz.1
        have h₂ := iw.1
        omega
      · intro y hy
        have parity : Even (wt (z*y*(w*y))) := by
          apply (LeanProof.MatchedRanks.parity_weight _).mp
          have eq : z*y*(w*y) = z*w*y := by
            funext j
            have casesF : ∀ u : F, u = 0 ∨ u = 1 := by decide
            rcases casesF (y j) with h|h <;> simp [Pi.mul_apply,h]
          rw [eq]
          exact D.triples z (D.inc hz') w hw' y hy
        have eq := LeanProof.MatchedRanks.weight_add_overlap (z*y) (w*y)
        have h₁ := iz.2 y hy
        have h₂ := iw.2 y hy
        rw [even_iff_two_dvd] at parity
        rw [add_mul]
        omega
    | smul s z _ ih =>
      have casesF : ∀ u : F, u = 0 ∨ u = 1 := by decide
      rcases casesF s with h | h <;> subst s <;> simp_all [wt]
  exact (strong x (D.genA.symm ▸ hx)).1

end LeanProof.MatchedSupports
