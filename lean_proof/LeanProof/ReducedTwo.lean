import LeanProof.ReducedWeights

namespace LeanProof.ReducedTwo
open ReducedBridge GeometryOverlap
variable {γ : Type} {n : ℕ}

private theorem double_test (xs : List ι) (rows : Phase.Word ι → Prop)
    (weights : ∀ r, rows r → Phase.weight r xs % 4 = 0)
    (pairs : ∀ r s, rows r → rows s → Phase.weight (meet r s) xs % 2 = 0) :
    ∀ x, Gluing.Span rows x → Phase.weight x xs % 4 = 0 := by
  have comm (x y : Phase.Word ι) : meet x y = meet y x := by
    funext i; exact Bool.and_comm _ _
  have p (x y) (hx : Gluing.Span rows x) (hy : Gluing.Span rows y) :
      Phase.weight (meet x y) xs % 2 = 0 := by
    apply Divisibility.even_on_span xs rows _ _ hy
    intro r hr
    rw [comm]
    exact Divisibility.even_on_span xs rows _ (fun s hs => pairs r s hr hs) hx
  intro x hx
  induction hx with
  | zero =>
    have hz : xs.filter (Phase.zero : Phase.Word ι) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by change false ≠ true; decide
    simp only [Phase.weight, hz, List.length_nil, Nat.zero_mod]
  | generator hr => exact weights _ hr
  | @add x y hx hy ih jh =>
    have hw := weight_xor xs x y
    have hp := p x y hx hy
    omega

/-- Height-two reduction: the retained nonzero generating rows are tetrads
and their full binary span is doubly even. -/
theorem physical_checks (gen : γ → CSS.Word n) (active : Finset (Fin n))
    (w : ∀ i, CSS.weight (gen i) ≤ 5)
    (ht : ∀ i j, ∑ a ∈ active, gen i a * gen j a = 0) :
    (∀ g, Phase.weight (nzRow (labels gen active) g) (coords (labels gen active)) = 4) ∧
    ∀ x, redSpan (labels gen active) x → Phase.weight x (coords (labels gen active)) % 4 = 0 := by
  classical
  let R := labels gen active
  let P (i : γ) := R.filter fun p => p i = 1
  have tests (i j : γ) : ∑ p ∈ R, p i * p j = 0 := by
    rw [← _root_.Aligned.sum_reduced active (_root_.Aligned.column gen)
      (fun p => p i * p j) (by simp)]
    exact ht i j
  have square (x : F) : x*x=x := by decide +revert
  have linear (i : γ) : ∑ p ∈ R, p i = 0 := by simpa only [square] using tests i i
  have high (i : γ) : (P i).card ≤ 5 := by
    apply (_root_.Aligned.reduced_row_card_le active gen i).trans
    apply le_trans _ (w i)
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(Finset.mem_filter.mp ha).2]; decide⟩
  have oct (i : NonzeroRow R) : Phase.weight (nzRow R i) (coords R) = 4 := by
    obtain ⟨p,hp⟩ := i.property
    have eq : p.val i.val = 1 := of_decide_eq_true hp
    have ne : (P i.val).Nonempty := ⟨p.val, Finset.mem_filter.mpr ⟨p.property,eq⟩⟩
    have he : ((P i.val).card : F) = 0 := by
      have s := _root_.Aligned.slice_sum R i.val 1 (fun _ => 1)
      simpa [P,linear] using s
    have hl (j : γ) : ∑ p ∈ P i.val, p j = 0 := by
      simpa [P,tests] using _root_.Aligned.slice_sum R i.val 1 (fun p => p j)
    have low := _root_.Aligned.four_le_card ne he hl
    have h := high i.val
    have even := (ZMod.natCast_eq_zero_iff _ 2).mp he
    have size : (P i.val).card = 4 := by omega
    change Phase.weight (fun p : ↥R => bit (p.val i.val)) _ = 4
    rw [ReducedWeights.weight_mask R (fun p => bit (p i.val))]
    simpa [ReducedBridge.bit,P] using size
  refine ⟨oct, double_test _ _ ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [oct]
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    have h := weight_parity R (fun p => p i.val * p j.val)
    rw [tests] at h
    simp only [bit_mul] at h
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp h)

end LeanProof.ReducedTwo
