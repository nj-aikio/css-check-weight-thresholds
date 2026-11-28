import LeanProof.PhaseCSS

namespace LeanProof.Phase.CSSBridge
open ComplexModel

inductive Side | first | second | third

abbrev Sites (n : Nat) := Blocks (Fin n) (Fin n) (Fin n)

def site {n} : Side → Fin n → Sites n
  | .first, j => .inl j
  | .second, j => .inr (.inl j)
  | .third, j => .inr (.inr j)

def threeSpace {n} (W : Submodule (ZMod 2) (CSS.Word n)) : BinarySpace (Sites n) where
  mem x := ∀ b, (space W).mem (x ∘ site b)
  zero_mem := fun _ => W.zero_mem
  add_mem := fun hx hy b => (space W).add_mem (hx b) (hy b)

private def onSide {n} (b : Side) (z : Character (ambient (Fin n))) : Character (ambient (Sites n)) where
  val x := z.val (x ∘ site b)
  map_add := fun _ _ => z.map_add trivial trivial

private def checks3 {n} (W : Submodule (ZMod 2) (CSS.Word n)) (p : Character (ambient (Sites n))) :=
  ∃ b z, vanishes W z ∧ onSide b z = p

private theorem checks3_spec {n} (W : Submodule (ZMod 2) (CSS.Word n)) (x : Word (Sites n)) :
    (threeSpace W).mem x ↔ ∀ z, checks3 W z → z.val x = false := by
  constructor
  · rintro hx _ ⟨b,z,hz,rfl⟩
    exact hz _ (hx b)
  · intro H b
    apply (zchecks W _).mpr
    intro z hz
    exact H (onSide b z) ⟨b,z,hz,rfl⟩

private theorem shA {n} (W : Submodule (ZMod 2) (CSS.Word n)) {x : CSS.Word n} (hx : x ∈ W) :
    (threeSpace W).mem (shiftA (encode x)) := by
  intro b
  cases b with
  | first => change decode (encode x) ∈ W; simpa only [decode_encode] using hx
  | second | third => exact W.zero_mem

private theorem shB {n} (W : Submodule (ZMod 2) (CSS.Word n)) {x : CSS.Word n} (hx : x ∈ W) :
    (threeSpace W).mem (shiftB (encode x)) := by
  intro b
  cases b with
  | second => change decode (encode x) ∈ W; simpa only [decode_encode] using hx
  | first | third => exact W.zero_mem

private theorem shC {n} (W : Submodule (ZMod 2) (CSS.Word n)) {x : CSS.Word n} (hx : x ∈ W) :
    (threeSpace W).mem (shiftC (encode x)) := by
  intro b
  cases b with
  | third => change decode (encode x) ∈ W; simpa only [decode_encode] using hx
  | first | second => exact W.zero_mem

noncomputable def alignedTriples {n} (J : Finset (Fin n)) := J.toList.map (fun j => (j,j,j))

private theorem countSum {n} (J : Finset (Fin n)) (a b c : Word (Fin n)) :
    (tripleCount a b c (alignedTriples J) : ZMod 2) = ∑ i ∈ J, decode a i * decode b i * decode c i := by
  rw [← Finset.sum_map_toList]
  unfold alignedTriples
  generalize J.toList = l
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,tripleCount,Int.cast_add,Int.cast_mul,List.sum_cons,ih]
    have hb (t : Bool) : (bit t : ZMod 2) = symbol t := by cases t <;> decide
    simp [hb,decode]

def correctedCCZ {n} (C : CSS.Code n) (J : Finset (Fin n)) : Prop :=
  ∃ K : Ket (Sites n) ≃ₗ[ℂ] Ket (Sites n),
    (∀ p, ∃ q, ∀ ψ, K (pauli q ψ) = pauli p (K ψ)) ∧
    (∀ ψ, css (threeSpace C.S) (threeSpace C.V) ψ ↔
      css (threeSpace C.S) (threeSpace C.V) (K (diagonal (cczPhase (alignedTriples J)) ψ)))

theorem mixed_ccz {n} (C : CSS.Code n) (J : Finset (Fin n)) (gate : correctedCCZ C J)
    (a b c : CSS.Word n) (ha : a ∈ C.S) (hb : b ∈ C.V) (hc : c ∈ C.V) :
    ∑ j ∈ J, a j * b j * c j = 0 := by
  obtain ⟨K,hK,hr⟩ := gate
  have h := ComplexModel.corrected_CCZ_triple_even (threeSpace C.S) (threeSpace C.V)
    (fun _ hx i => C.stabilizers_le (hx i)) (checks3 C.V) (checks3_spec C.V)
    (alignedTriples J) K hK hr (encode a) (encode b) (encode c) (shA _ ha) (shB _ hb) (shC _ hc)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (Int.dvd_of_emod_eq_zero h)
  simpa [countSum,decode_encode] using hz

theorem ccz_sum {α β γ} (qs : List (α × β × γ)) (x : Word (Blocks α β γ)) :
    cczPhase qs x = 4 * tripleCount (fun i => x (.inl i)) (fun i => x (.inr (.inl i)))
      (fun i => x (.inr (.inr i))) qs := by
  induction qs with
  | nil => simp [cczPhase,tripleCount]
  | cons q qs ih => simp only [cczPhase,cczTerm,tripleCount,ih,mul_add,mul_assoc]

theorem identity_of_full_moment {n} (C : CSS.Code n) (J : Finset (Fin n))
    (moment : ∀ a ∈ C.V, ∀ b ∈ C.V, ∀ c ∈ C.V, ∑ j ∈ J, a j * b j * c j = 0)
    (ψ : Ket (Sites n)) (hψ : css (threeSpace C.S) (threeSpace C.V) ψ) :
    diagonal (cczPhase (alignedTriples J)) ψ = ψ := by
  funext x
  by_cases hx : (threeSpace C.V).mem x
  · have eqn := moment _ (hx .first) _ (hx .second) _ (hx .third)
    have hp := countSum J (x ∘ site .first) (x ∘ site .second) (x ∘ site .third)
    rw [eqn] at hp
    have even := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hp
    unfold diagonal
    rw [phase_of_mod_zero]
    · simp
    · rw [ccz_sum]
      change 4 * tripleCount (x ∘ site .first) (x ∘ site .second) (x ∘ site .third)
        (alignedTriples J) % 8 = 0
      omega
  · simp [diagonal,hψ.1 x hx]

theorem corrected_CCZ_seven {n} (C : CSS.Code n) (J : Finset (Fin n))
    (gate : correctedCCZ C J) {γ : Type*} (rows : γ → CSS.Word n)
    (span : C.S = Submodule.span (ZMod 2) (Set.range rows))
    (distance : CSS.ZDistanceAtLeast C 3) (weight : ∀ i, CSS.weight (rows i) ≤ 7)
    (ψ : Ket (Sites n)) (hψ : css (threeSpace C.S) (threeSpace C.V) ψ) :
    diagonal (cczPhase (alignedTriples J)) ψ = ψ := by
  apply identity_of_full_moment C J _ ψ hψ
  intro x hx y hy z hz
  apply Aligned.css_aligned_seven C rows span J distance weight _ x y z hx hy hz
  intro i a ha b hb
  apply mixed_ccz C J gate _ _ _ _ ha hb
  rw [span]
  exact Submodule.subset_span ⟨i,rfl⟩

end LeanProof.Phase.CSSBridge
