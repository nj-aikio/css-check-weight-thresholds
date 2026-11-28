import LeanProof.ComplexDiagonal

noncomputable section

namespace LeanProof.Phase.LevelTwo

open CSSBridge ComplexModel

/-- A power of S has twice the exponent of the corresponding power of T. -/
def powers {n} (e : Fin n → ZMod 4) : Fin n → ZMod 8 := fun j => 2 * (e j).val

def active {n} (e : Fin n → ZMod 4) := Finset.univ.filter (fun j => (e j).val % 2 = 1)

def pair {n} (J : Finset (Fin n)) (a b : CSS.Word n) : ZMod 2 := ∑ j ∈ J, a j * b j

private theorem coord_polar : ∀ e : ZMod 4, ∀ a b : ZMod 2,
    (2 * e.val : ZMod 8) * CSS.bitValue (a+b) =
    2 * e.val * CSS.bitValue a + 2 * e.val * CSS.bitValue b +
      CSS.signExponent (if e.val % 2 = 1 then a*b else 0) := by decide

theorem polarization {n} (e : Fin n → ZMod 4) (a b : CSS.Word n) :
    CSS.phase (powers e) (a+b) = CSS.phase (powers e) a + CSS.phase (powers e) b +
      CSS.signExponent (pair (active e) a b) := by
  simp only [CSS.phase, powers, Pi.add_apply, coord_polar, Finset.sum_add_distrib,
    pair, active, Finset.sum_filter, map_sum]

theorem phase_at_zero {n} (e : Fin n → ZMod 8) : CSS.phase e 0 = 0 := by
  simp [CSS.phase, CSS.bitValue]

/-- For a diagnostic CSS vector, take amplitude one on the entire normalizer
space and zero outside. Exact return implies constant phase on every S-coset. -/
theorem exact_cosets {ι} (S V : BinarySpace ι) (incl : ∀ h, S.mem h → V.mem h)
    (f : Word ι → ZMod 8)
    (preserve : ∀ ψ : Ket ι, css S V ψ → css S V (diagonal (fun x => (f x).val) ψ))
    (x h : Word ι) (hx : V.mem x) (hh : S.mem h) : f (add x h) = f x := by
  classical
  let ψ : Ket ι := fun y => if V.mem y then 1 else 0
  have hψ : css S V ψ := by
    refine ⟨fun y hy => by simp [ψ,hy], ?_⟩
    intro y s hs
    have iff : V.mem (add y s) ↔ V.mem y :=
      ⟨fun hy => by simpa only [add_cancel] using V.add_mem hy (incl _ hs), fun hy => V.add_mem hy (incl _ hs)⟩
    simp [ψ, iff]
  have eq := (preserve ψ hψ).2 x h hh
  apply phase_val_injective
  simpa only [diagonal, ψ, if_pos hx, if_pos (V.add_mem hx (incl h hh)), mul_one] using eq

def ExactPowers {n} (C : CSS.Code n) (e : Fin n → ZMod 4) :=
  ∀ ψ : Ket (Fin n), css (space C.S) (space C.V) ψ →
    css (space C.S) (space C.V) (diagonal (exponent (powers e)) ψ)

theorem exact_mixed_pair {n} (C : CSS.Code n) (e : Fin n → ZMod 4) (gate : ExactPowers C e)
    (s x : CSS.Word n) (hs : s ∈ C.S) (hx : x ∈ C.V) : pair (active e) s x = 0 := by
  have eq (y : CSS.Word n) (hy : y ∈ C.V) : CSS.phase (powers e) (y+s) = CSS.phase (powers e) y := by
    have h := exact_cosets (space C.S) (space C.V) (fun _ h => C.stabilizers_le h)
      (fun b => CSS.phase (powers e) (decode b)) gate (encode y) (encode s)
      (by simpa [space,decode_encode] using hy) (by simpa [space,decode_encode] using hs)
    simpa only [decode_add,decode_encode] using h
  have h0 := eq 0 C.V.zero_mem
  rw [_root_.zero_add, phase_at_zero] at h0
  have h := eq x hx
  rw [add_comm x s, polarization, h0, _root_.zero_add] at h
  apply CSS.signExponent_injective
  rw [map_zero]
  exact add_left_cancel (h.trans (add_zero _).symm)

/-- The all-normalizer parity test makes the phase an ambient binary character
on the CSS support, hence a physical Z Pauli. -/
theorem character_of_pairs {n} (V : Submodule (ZMod 2) (CSS.Word n)) (e : Fin n → ZMod 4)
    (pairs : ∀ a ∈ V, ∀ b ∈ V, pair (active e) a b = 0) :
    ∃ χ : CSS.Word n →+ ZMod 2, ∀ x ∈ V, CSS.signExponent (χ x) = CSS.phase (powers e) x := by
  let f := CSS.phase (powers e)
  have additive (x y : V) : f (x+y) = f x + f y := by
    change CSS.phase (powers e) (x.val+y.val) = _
    rw [polarization, pairs _ x.property _ y.property, map_zero, add_zero]
  let bitOf (v : ZMod 8) : ZMod 2 := if v = 4 then 1 else 0
  have right (x : V) : CSS.signExponent (bitOf (f x)) = f x := by
    have h := additive x x
    have hz : x.val + x.val = 0 := ZModModule.add_self x.val
    rw [hz] at h
    change CSS.phase (powers e) 0 = _ at h
    rw [phase_at_zero] at h
    exact (by decide : ∀ u : ZMod 8, u+u = 0 → CSS.signExponent (if u = 4 then 1 else 0) = u) _ h.symm
  let χ : V →+ ZMod 2 := {
    toFun x := bitOf (f x)
    map_zero' := by change bitOf (CSS.phase (powers e) 0) = 0; rw [phase_at_zero]; decide
    map_add' := by intro x y; apply CSS.signExponent_injective; rw [map_add, right, right, right]; exact additive x y }
  obtain ⟨g,hg⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  refine ⟨χ.comp g.toAddMonoidHom, ?_⟩
  intro x hx
  have back : g x = ⟨x,hx⟩ := DFunLike.congr_fun hg (⟨x,hx⟩ : V)
  change CSS.signExponent (bitOf (f (g x))) = f x
  rw [back]; exact right ⟨x,hx⟩

theorem physical_pauli_of_pairs {n} (C : CSS.Code n) (e : Fin n → ZMod 4)
    (pairs : ∀ a ∈ C.V, ∀ b ∈ C.V, pair (active e) a b = 0) :
    ∃ p : Pauli (Fin n), p.shift = zero ∧ ∀ ψ : Ket (Fin n), css (space C.S) (space C.V) ψ →
      diagonal (exponent (powers e)) ψ = pauli p ψ := by
  obtain ⟨χ,hχ⟩ := character_of_pairs C.V e pairs
  let p : Pauli (Fin n) := {
    shift := zero
    char x := asBit (χ (decode x))
    linear x y := by rw [decode_add,map_add]; exact (by decide : ∀ a b : ZMod 2, asBit (a+b) = (asBit a ^^ asBit b)) _ _
    offset := 0 }
  refine ⟨p,rfl,?_⟩
  intro ψ hψ
  funext x
  have eq : add x zero = x := by rw [add_comm_word, zero_add]
  simp only [diagonal,pauli,p,eq,Int.zero_add,exponent]
  by_cases hx : decode x ∈ C.V
  · rw [← hχ _ hx]
    have hs : ∀ u : ZMod 2, ((CSS.signExponent u).val : Int) = 4 * bit (asBit u) := by decide
    rw [hs]
  · rw [hψ.1 x hx]; simp

abbrev TwoSites (n : Nat) := Fin n ⊕ Fin n

def twoSpace {n} (W : Submodule (ZMod 2) (CSS.Word n)) : BinarySpace (TwoSites n) where
  mem x := (space W).mem (x ∘ Sum.inl) ∧ (space W).mem (x ∘ Sum.inr)
  zero_mem := ⟨W.zero_mem, W.zero_mem⟩
  add_mem := fun hx hy => ⟨(space W).add_mem hx.1 hy.1, (space W).add_mem hx.2 hy.2⟩

def cz {n} (J : Finset (Fin n)) (x : Word (TwoSites n)) : ZMod 8 :=
  CSS.signExponent (pair J (decode (x ∘ Sum.inl)) (decode (x ∘ Sum.inr)))

def ExactCZ {n} (C : CSS.Code n) (J : Finset (Fin n)) :=
  ∀ ψ : Ket (TwoSites n), css (twoSpace C.S) (twoSpace C.V) ψ →
    css (twoSpace C.S) (twoSpace C.V) (diagonal (fun x => (cz J x).val) ψ)

theorem exact_CZ_mixed_pair {n} (C : CSS.Code n) (J : Finset (Fin n)) (gate : ExactCZ C J)
    (s x : CSS.Word n) (hs : s ∈ C.S) (hx : x ∈ C.V) : pair J s x = 0 := by
  let h : Word (TwoSites n) := Sum.elim (encode s) zero
  let v : Word (TwoSites n) := Sum.elim zero (encode x)
  have hh : (twoSpace C.S).mem h := by
    change decode (encode s) ∈ C.S ∧ (0 : CSS.Word n) ∈ C.S
    simpa only [decode_encode] using And.intro hs C.S.zero_mem
  have hv : (twoSpace C.V).mem v := by
    change (0 : CSS.Word n) ∈ C.V ∧ decode (encode x) ∈ C.V
    simpa only [decode_encode] using And.intro C.V.zero_mem hx
  have eq := exact_cosets (twoSpace C.S) (twoSpace C.V)
    (fun _ z => ⟨C.stabilizers_le z.1, C.stabilizers_le z.2⟩) (cz J) gate v h hv hh
  have zl : decode ((add v h) ∘ Sum.inl) = s := by
    change decode (add zero (encode s)) = _
    rw [zero_add, decode_encode]
  have zr : decode ((add v h) ∘ Sum.inr) = x := by
    change decode (add (encode x) zero) = _
    rw [add_comm_word,zero_add,decode_encode]
  have zz : decode (v ∘ Sum.inl) = 0 := rfl
  have ht : pair J (0 : CSS.Word n) (decode (v ∘ Sum.inr)) = 0 := by simp [pair]
  unfold cz at eq
  rw [zl,zr,zz,ht] at eq
  exact CSS.signExponent_injective eq

theorem CZ_identity_of_pairs {n} (C : CSS.Code n) (J : Finset (Fin n))
    (pairs : ∀ a ∈ C.V, ∀ b ∈ C.V, pair J a b = 0)
    (ψ : Ket (TwoSites n)) (hψ : css (twoSpace C.S) (twoSpace C.V) ψ) :
    diagonal (fun x => (cz J x).val) ψ = ψ := by
  funext x
  by_cases hx : (twoSpace C.V).mem x
  · have h := pairs _ hx.1 _ hx.2
    simp only [diagonal,cz,h,map_zero,ZMod.val_zero,Nat.cast_zero,phase_zero,one_mul]
  · simp [diagonal,hψ.1 x hx]

end LeanProof.Phase.LevelTwo
