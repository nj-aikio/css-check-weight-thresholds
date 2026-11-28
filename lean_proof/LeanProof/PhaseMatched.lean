import LeanProof.PhaseCCZ

namespace LeanProof.Phase.CSSBridge
open ComplexModel

def widths (a b c : Nat) : Side → Nat
  | .first => a
  | .second => b
  | .third => c

abbrev MatchedSites (a b c : Nat) := Blocks (Fin a) (Fin b) (Fin c)

def address {a b c} : (s : Side) → Fin (widths a b c s) → MatchedSites a b c
  | .first => .inl
  | .second => fun j => .inr (.inl j)
  | .third => fun j => .inr (.inr j)

def codes {a b c} (A : CSS.Code a) (B : CSS.Code b) (C : CSS.Code c) :
    (s : Side) → CSS.Code (widths a b c s)
  | .first => A
  | .second => B
  | .third => C

def blockSpace {a b c} (W : (s : Side) → Submodule (ZMod 2) (CSS.Word (widths a b c s))) :
    BinarySpace (MatchedSites a b c) where
  mem x := ∀ s, (space (W s)).mem (x ∘ address s)
  zero_mem := fun s => (W s).zero_mem
  add_mem := fun hx hy s => (space (W s)).add_mem (hx s) (hy s)

abbrev matchedS {a b c} (A : CSS.Code a) (B : CSS.Code b) (C : CSS.Code c) :=
  blockSpace (a:=a) (b:=b) (c:=c) fun s => (codes A B C s).S
abbrev matchedV {a b c} (A : CSS.Code a) (B : CSS.Code b) (C : CSS.Code c) :=
  blockSpace (a:=a) (b:=b) (c:=c) fun s => (codes A B C s).V

private def atAddress {a b c} (s : Side) (z : Character (ambient (Fin (widths a b c s)))) :
    Character (ambient (MatchedSites a b c)) where
  val x := z.val (x ∘ address s)
  map_add := fun _ _ => z.map_add trivial trivial

private def checks {a b c} (W : (s : Side) → Submodule (ZMod 2) (CSS.Word (widths a b c s)))
    (p : Character (ambient (MatchedSites a b c))) :=
  ∃ s z, vanishes (W s) z ∧ atAddress s z = p

private theorem checks_spec {a b c}
    (W : (s : Side) → Submodule (ZMod 2) (CSS.Word (widths a b c s))) (x : Word (MatchedSites a b c)) :
    (blockSpace W).mem x ↔ ∀ z, checks W z → z.val x = false := by
  constructor
  · rintro hx _ ⟨s,z,hz,rfl⟩
    exact hz _ (hx s)
  · intro H s
    apply (zchecks (W s) _).mpr
    intro z hz
    exact H (atAddress s z) ⟨s,z,hz,rfl⟩

noncomputable def matchedTriples {a b c} {I : Type} [Fintype I]
    (u : I → Fin a) (v : I → Fin b) (w : I → Fin c) :=
  (Finset.univ : Finset I).toList.map fun i => (u i,v i,w i)

def correctedMatch {a b c} (A : CSS.Code a) (B : CSS.Code b) (C : CSS.Code c)
    {I : Type} [Fintype I] (u : I → Fin a) (v : I → Fin b) (w : I → Fin c) : Prop :=
  ∃ K : Ket (MatchedSites a b c) ≃ₗ[ℂ] Ket (MatchedSites a b c),
    (∀ p, ∃ q, ∀ ψ, K (pauli q ψ) = pauli p (K ψ)) ∧
    (∀ ψ, css (matchedS A B C) (matchedV A B C) ψ ↔ css (matchedS A B C) (matchedV A B C)
      (K (diagonal (cczPhase (matchedTriples u v w)) ψ)))

private theorem count_matched {a b c} {I : Type} [Fintype I]
    (u : I → Fin a) (v : I → Fin b) (w : I → Fin c)
    (x : Word (Fin a)) (y : Word (Fin b)) (z : Word (Fin c)) :
    (tripleCount x y z (matchedTriples u v w) : ZMod 2) =
    ∑ i, decode x (u i) * decode y (v i) * decode z (w i) := by
  rw [← Finset.sum_map_toList]
  unfold matchedTriples
  generalize (Finset.univ : Finset I).toList = l
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,tripleCount,Int.cast_add,Int.cast_mul,List.sum_cons,ih]
    have hb (t : Bool) : (bit t : ZMod 2) = symbol t := by cases t <;> decide
    simp [hb,decode]

private theorem delta_exchange {ι} (a b : Word ι) (f : Word ι → Int) :
    delta a (delta b f) = delta b (delta a f) := by
  funext x
  simp only [delta,add_assoc_word]
  rw [add_comm_word a b]
  omega

theorem matched_mixed {na nb nc} (A : CSS.Code na) (B : CSS.Code nb) (C : CSS.Code nc)
    {I : Type} [Fintype I] (u : I → Fin na) (v : I → Fin nb) (w : I → Fin nc)
    (gate : correctedMatch A B C u v w) (x : CSS.Word na) (y : CSS.Word nb) (z : CSS.Word nc)
    (hx : x ∈ A.V) (hy : y ∈ B.V) (hz : z ∈ C.V) (stable : x ∈ A.S ∨ y ∈ B.S ∨ z ∈ C.S) :
    ∑ i, x (u i) * y (v i) * z (w i) = 0 := by
  obtain ⟨K,hK,hr⟩ := gate
  let S := matchedS A B C
  let V := matchedV A B C
  let qs := matchedTriples u v w
  let a : Word (MatchedSites na nb nc) := shiftA (encode x)
  let b : Word (MatchedSites na nb nc) := shiftB (encode y)
  let c : Word (MatchedSites na nb nc) := shiftC (encode z)
  have lift := ComplexModel.corrected_lift S V (fun _ h s => (codes A B C s).stabilizers_le (h s))
    _ (checks_spec (fun s => (codes A B C s).V)) (cczPhase qs) K hK hr
  have memA (W : (s : Side) → Submodule (ZMod 2) (CSS.Word (widths na nb nc s))) (hm : x ∈ W .first) :
      (blockSpace W).mem a := by
    intro s; cases s with
    | first => change decode (encode x) ∈ W .first; simpa only [decode_encode] using hm
    | second | third => exact (W _).zero_mem
  have memB (W : (s : Side) → Submodule (ZMod 2) (CSS.Word (widths na nb nc s))) (hm : y ∈ W .second) :
      (blockSpace W).mem b := by
    intro s; cases s with
    | second => change decode (encode y) ∈ W .second; simpa only [decode_encode] using hm
    | first | third => exact (W _).zero_mem
  have memC (W : (s : Side) → Submodule (ZMod 2) (CSS.Word (widths na nb nc s))) (hm : z ∈ W .third) :
      (blockSpace W).mem c := by
    intro s; cases s with
    | third => change decode (encode z) ∈ W .third; simpa only [decode_encode] using hm
    | first | second => exact (W _).zero_mem
  have he : delta c (delta b (delta a (cczPhase qs))) zero % 8 = 0 := by
    rcases stable with hs | hs | hs
    · exact pauli_third_zero V _ a b c _ (lift a (memA _ hs)) (memB _ hy) (memC _ hz) V.zero_mem
    · rw [delta_exchange b a]
      exact pauli_third_zero V _ b a c _ (lift b (memB _ hs)) (memA _ hx) (memC _ hz) V.zero_mem
    · rw [delta_exchange c b,delta_exchange c a]
      exact pauli_third_zero V _ c a b _ (lift c (memC _ hs)) (memA _ hx) (memB _ hy) V.zero_mem
  change delta (shiftC (encode z)) (delta (shiftB (encode y)) (delta (shiftA (encode x)) _)) _ % 8 = 0 at he
  rw [ccz_third] at he
  have mod2 : tripleCount (encode x) (encode y) (encode z) qs % 2 = 0 := by omega
  have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero mod2)
  simpa only [qs,count_matched,decode_encode] using eqn

theorem matched_identity_of_moment {na nb nc} (A : CSS.Code na) (B : CSS.Code nb) (C : CSS.Code nc)
    {I : Type} [Fintype I] (u : I → Fin na) (v : I → Fin nb) (w : I → Fin nc)
    (moment : ∀ x ∈ A.V, ∀ y ∈ B.V, ∀ z ∈ C.V, ∑ i, x (u i) * y (v i) * z (w i) = 0)
    (ψ : Ket (MatchedSites na nb nc)) (hψ : css (matchedS A B C) (matchedV A B C) ψ) :
    diagonal (cczPhase (matchedTriples u v w)) ψ = ψ := by
  funext x
  by_cases hx : (matchedV A B C).mem x
  · have eqn := moment _ (hx .first) _ (hx .second) _ (hx .third)
    have hp := count_matched u v w (x ∘ address .first) (x ∘ address .second) (x ∘ address .third)
    rw [eqn] at hp
    have even := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hp
    unfold diagonal
    rw [phase_of_mod_zero]
    · simp
    · rw [ccz_sum]
      change 4 * tripleCount (x ∘ address .first) (x ∘ address .second) (x ∘ address .third)
        (matchedTriples u v w) % 8 = 0
      omega
  · simp [diagonal,hψ.1 x hx]

end LeanProof.Phase.CSSBridge
