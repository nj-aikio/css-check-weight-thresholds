import LeanProof.MatchedSupports
import LeanProof.ComponentPinning
import LeanProof.Divisibility

namespace LeanProof.MatchingConclusion

open MatchedRanks (F Word Cap column wt)
open MatchedSpaces (tri)

private def bit (v : F) : Bool := decide (v = 1)
private def bits {n : ℕ} (w : Word n) : Phase.Word (Fin n) := fun i => bit (w i)
private theorem bit_inj : Function.Injective bit := by decide
private theorem badd (a b : F) : bit (a + b) = (bit a ^^ bit b) := by decide +revert
private theorem bmul (a b : F) : bit (a * b) = (bit a && bit b) := by decide +revert
private noncomputable def coords (n : ℕ) := (Finset.univ : Finset (Fin n)).toList

private theorem weight_bits {n : ℕ} (w : Word n) : Phase.weight (bits w) (coords n) = wt w := by
  classical
  have cnt : Phase.weight (bits w) (coords n) = (Finset.univ.filter (fun j => bit (w j) = true)).card := by
    unfold Phase.weight coords
    rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
    congr 1
    ext j
    simp [bits]
  rw [cnt]
  calc
    _ = ∑ j : Fin n, (if bit (w j) then 1 else 0 : ℕ) := by rw [← Finset.sum_filter]; simp
    _ = wt w := Finset.sum_congr rfl (fun j _ => (by decide : ∀ a : F, (if bit a then 1 else 0 : ℕ) = a.val) _)

private theorem match_parity {n : ℕ} (x y z : Word n) (h : tri x y z = 0) :
    Phase.weight (fun j => bits x j && (bits y j && bits z j)) (coords n) % 2 = 0 := by
  let w : Word n := fun j => x j * y j * z j
  have wr : (fun j => bits x j && (bits y j && bits z j)) = bits w := by
    funext j; simp [bits,w,bmul,Bool.and_assoc]
  have cast : (wt w : F) = tri x y z := by simp [wt,tri,w]
  rw [wr, weight_bits]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp (cast.trans h))

private theorem eval_span {n : ℕ} {R : Set (Word n)} {A : Submodule F (Word n)}
    (gen : Submodule.span F R = A) (f g : Word n →ₗ[F] F) (s : ∀ r ∈ R, f r = g r) :
    ∀ w ∈ A, f w = g w := by
  intro w hw
  rw [← gen] at hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact s x hx
  | zero => simp
  | add x y _ _ ix iy => simp [ix,iy]
  | smul r x _ ix => simp [ix]

private theorem lift_bits {n : ℕ} (R : Set (Word n)) (A : Submodule F (Word n))
    (gen : Submodule.span F R = A) (s : Phase.Word (Fin n))
    (hs : (ComponentPinning.spanSpace (fun a : R => bits a.val)).mem s) :
    ∃ y ∈ A, bits y = s := by
  induction hs with
  | zero => exact ⟨0,A.zero_mem,rfl⟩
  | generator h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨i.val,gen ▸ Submodule.subset_span i.property,rfl⟩
  | add _ _ ih jh =>
    obtain ⟨v,hv,rfl⟩ := ih; obtain ⟨w,hw,rfl⟩ := jh
    exact ⟨v+w,A.add_mem hv hw, funext fun j => badd (v j) (w j)⟩

/-- The bounce and the weight tests pin each matched A-normalizer to the
actual projected A-stabilizer space. A projective cap has no triangle, so
the distance hypothesis needed by the aligned proof drops out. -/
theorem pin_matched {n : ℕ} (R : Set (Word n)) (A V : Submodule F (Word n))
    (gen : Submodule.span F R = A) (inc : A ≤ V) (cap : Cap A)
    (sizes : ∀ r ∈ R, wt r = 0 ∨ wt r = 8)
    (pairs : ∀ r ∈ R, ∀ s ∈ R, wt (fun i => r i * s i) % 4 = 0)
    (bounce : ∀ x ∈ V, ∀ s ∈ A, ∀ t ∈ A, tri x s t = 0) : V ≤ A := by
  classical
  let g := fun r : R => bits r.val
  let ev (i : Fin n) : Word n →ₗ[F] F := LinearMap.proj i
  have sz (r : R) : Phase.weight (g r) (coords n) = 0 ∨ Phase.weight (g r) (coords n) = 8 := by
    rw [show Phase.weight (g r) (coords n) = wt r.val from weight_bits _]
    exact sizes _ r.property
  have mixed (v : Word n) (hv : v ∈ V) (s t : Phase.Word (Fin n))
      (hs : (ComponentPinning.spanSpace g).mem s) (ht : (ComponentPinning.spanSpace g).mem t) :
      Phase.weight (fun j => bits v j && (s j && t j)) (coords n) % 2 = 0 := by
    obtain ⟨y,hy,rfl⟩ := lift_bits R A gen s hs
    obtain ⟨z,hz,rfl⟩ := lift_bits R A gen t ht
    exact match_parity _ _ _ (bounce v hv y hy z hz)
  have triply : GeometryOverlap.TriplyEven (coords n) (ComponentPinning.spanSpace g) := by
    apply Divisibility.triply_even_of_overlap_tests (coords n) (fun w => ∃ i, g i = w)
    · rintro _ ⟨i,rfl⟩; rcases sz i with h|h <;> simp [h]
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      have eq : GeometryOverlap.meet (g i) (g j) = bits (fun x => i.val x * j.val x) := by
        funext x; simp [GeometryOverlap.meet,g,bits,bmul]
      rw [eq,weight_bits]; exact pairs _ i.property _ j.property
    · intro x y z hx hy hz
      obtain ⟨v,hv,rfl⟩ := lift_bits R A gen x hx
      change Phase.weight (fun j => (bits v j && y j) && z j) (coords n) % 2 = 0
      simp_rw [Bool.and_assoc]
      exact mixed v (inc hv) y z hy hz
  intro x hx
  have hp : (ComponentPinning.spanSpace g).mem (bits x) := by
    apply ComponentPinning.pin_zero_or_octad_space (coords n) (Finset.nodup_toList _)
      (fun j => by simp [coords]) g triply sz _ _ (bits x) _ (mixed x hx)
    · intro i _ j _ ne
      by_contra! bad
      apply ne
      apply cap.distinct
      ext v
      apply eval_span gen (ev i) (ev j) _ v.val v.property
      intro r hr
      exact bit_inj (bad ⟨r,hr⟩)
    · intro j
      by_contra! bad
      apply cap.sumFree j j j
      ext v
      have all0 := eval_span gen (ev j) 0 (fun r hr => by
        apply bit_inj
        have h := bad (⟨r,hr⟩ : R)
        change bit (r j) ≠ true at h
        change bit (r j) = false
        cases hh : bit (r j) <;> simp_all) v.val v.property
      change v.val j + v.val j = v.val j
      change v.val j = 0 at all0
      simp [all0]
    · intro i j k _ _ _ dep
      exfalso
      apply cap.sumFree i j k
      ext v
      apply eval_span gen (ev i + ev j) (ev k) _ v.val v.property
      intro r hr
      apply bit_inj
      exact (badd (r i) (r j)).trans (dep ⟨r,hr⟩).symm
  obtain ⟨s,hs,h⟩ := lift_bits R A gen (bits x) hp
  exact (show s = x from funext fun j => bit_inj (congrFun h j)) ▸ hs

/-- With all three blocks in the order of the partial matching, pinning
removes the physical CCZ sign for every triple of normalizer strings. -/
theorem phase_zero {n : ℕ} (R : Set (Word n)) (A VA VB VC : Submodule F (Word n))
    (gen : Submodule.span F R = A) (inc : A ≤ VA) (cap : Cap A)
    (sizes : ∀ r ∈ R, wt r = 0 ∨ wt r = 8)
    (pairs : ∀ r ∈ R, ∀ s ∈ R, wt (fun i => r i * s i) % 4 = 0)
    (bounce : ∀ x ∈ VA, ∀ s ∈ A, ∀ t ∈ A, tri x s t = 0)
    (deriv : ∀ s ∈ A, ∀ y ∈ VB, ∀ z ∈ VC, tri s y z = 0) :
    ∀ x ∈ VA, ∀ y ∈ VB, ∀ z ∈ VC, tri x y z = 0 :=
  fun x hx => deriv x (pin_matched R A VA gen inc cap sizes pairs bounce hx)

/-- Width nine, the three column-cap hypotheses, and the mixed derivatives
force zero matched CCZ phase. The local rank and bounce conclusions are
derived from those hypotheses inside the proof. -/
theorem matched_no_go {n : ℕ} (D : MatchedSupports.Data n)
    (VB VC : Submodule F (Word n))
    (deriv : ∀ s ∈ D.A, ∀ y ∈ VB, ∀ z ∈ VC, tri s y z = 0) :
    ∀ x ∈ D.V, ∀ y ∈ VB, ∀ z ∈ VC, tri x y z = 0 := by
  apply phase_zero D.AR D.A D.V VB VC D.genA D.inc D.capA
    (fun _ h => D.row_weights h) _ D.triples deriv
  intro r hr s hs
  exact Nat.mod_eq_zero_of_dvd (D.pair_weights hr (D.inc (D.genA ▸ Submodule.subset_span hs)))

end LeanProof.MatchingConclusion
