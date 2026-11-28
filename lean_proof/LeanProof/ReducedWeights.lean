import LeanProof.Folding
import LeanProof.MomentWeights
import LeanProof.Divisibility
import LeanProof.ReducedBridge

namespace LeanProof.ReducedWeights
open ReducedBridge
variable {γ : Type} {n : ℕ}

theorem weight_mask (R : Finset (γ → F)) (mask : (γ → F) → Bool) :
    Phase.weight (fun p : ↥R => mask p.val) (coords R) =
      (R.filter fun p => mask p = true).card := by
  classical
  rw [weight_count]
  apply Finset.card_bij (fun p _ => p.val)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨p.property, (Finset.mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro q hq
    obtain ⟨hin,h⟩ := Finset.mem_filter.mp hq
    exact ⟨⟨q,hin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem physical_checks (gen : γ → CSS.Word n) (active : Finset (Fin n))
    (w : ∀ i, CSS.weight (gen i) ≤ 11)
    (ht : ∀ i j k, ∑ a ∈ active, gen i a * gen j a * gen k a = 0) :
    (∀ g, Phase.weight (nzRow (labels gen active) g) (coords (labels gen active)) = 8) ∧
      GeometryOverlap.TriplyEven (coords (labels gen active))
        (Divisibility.rowSpace (Set.range (nzRow (labels gen active)))) := by
  classical
  let R := labels gen active
  let P (i : γ) := R.filter fun p => p i = 1
  have tests (i j k : γ) : ∑ p ∈ R, p i * p j * p k = 0 := by
    rw [← _root_.Aligned.sum_reduced active (_root_.Aligned.column gen)
      (fun p => p i * p j * p k) (by simp)]
    exact ht i j k
  have hm (i : γ) : _root_.Aligned.Moments (P i) :=
    _root_.Aligned.moments_on_reduced_row R tests i
  have high (i : γ) : (P i).card ≤ 11 := by
    apply (_root_.Aligned.reduced_row_card_le active gen i).trans
    apply le_trans _ (w i)
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(Finset.mem_filter.mp ha).2]; decide⟩
  have size (i : NonzeroRow R) : (P i.val).card = 8 := by
    obtain ⟨p,hp⟩ := i.property
    have eq : p.val i.val = 1 := of_decide_eq_true hp
    exact (_root_.Aligned.Folding.small_support_affine (hm i.val)
      ⟨p.val, Finset.mem_filter.mpr ⟨p.property, eq⟩⟩ (high _)).1
  have oct (i : NonzeroRow R) : Phase.weight (nzRow R i) (coords R) = 8 := by
    change Phase.weight (fun p : ↥R => ReducedBridge.bit (p.val i.val)) _ = 8
    rw [weight_mask R (fun p => ReducedBridge.bit (p i.val))]
    simpa [ReducedBridge.bit,P] using size i
  refine ⟨oct, Divisibility.ward_test _ _ ?_ ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [oct]
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    change Phase.weight (fun p : ↥R => ReducedBridge.bit (p.val i.val) &&
      ReducedBridge.bit (p.val j.val)) (coords R) % 4 = 0
    rw [weight_mask R (fun p => ReducedBridge.bit (p i.val) && ReducedBridge.bit (p j.val))]
    have h := _root_.Aligned.octad_slice (hm i.val) (size i) j.val
    have dv : (((P i.val).filter fun p => p j.val = 1).card) % 4 = 0 := by
      rcases h with h | h | h <;> rw [h]
    have eq : (R.filter fun p => (bit (p i.val) && bit (p j.val)) = true) =
        ((P i.val).filter fun p => p j.val = 1) := by
      ext p
      simp [P, ReducedBridge.bit, and_assoc]
    exact (congrArg (fun Q : Finset (γ → F) => Q.card % 4) eq).trans dv
  · rintro _ _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨k,rfl⟩
    have parity := weight_parity R (fun p => p i.val * p j.val * p k.val)
    rw [tests] at parity
    simp only [bit_mul] at parity
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp parity)

end LeanProof.ReducedWeights
