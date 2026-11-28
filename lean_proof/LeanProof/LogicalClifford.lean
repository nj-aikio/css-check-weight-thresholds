import LeanProof.Clifford
import Mathlib.LinearAlgebra.Quotient.Defs

/-! Logical Pauli conjugation on the signed CSS coset basis. A basis vector
has an X-normalizer label in V modulo S and a phase in Z/8. An ambient Pauli
descends to those labels when its shift belongs to V and its character is
trivial on S. -/

namespace CSS.Logical

open Clifford

variable {n : ℕ}

def label (C : Code n) (k : Ket n) : (Word n ⧸ C.S) × ZMod 8 :=
  (Submodule.Quotient.mk k.1, k.2)

def normalizesCode (C : Code n) (p : Pauli n) : Prop :=
  p.shift ∈ C.V ∧ ∀ s ∈ C.S, p.character s = 0

def cosetConstant (C : Code n) (f : Word n → ZMod 8) : Prop :=
  ∀ x ∈ C.V, ∀ s ∈ C.S, f (x+s) = f x

/-- The logical X-label space is the image of V in the quotient by S. -/
def labelSpace (C : Code n) : Submodule (ZMod 2) (Word n ⧸ C.S) := C.V.map C.S.mkQ

/-- Any shift in V/S and any linear binary character of V/S are realized by
a physical normalizer. This verifies that quantifying over normalizer Paulis
includes the entire logical Pauli group. -/
theorem all_logical_paulis (C : Code n) (a : labelSpace C) (z : labelSpace C →ₗ[ZMod 2] ZMod 2)
    (j : ZMod 8) (hj : ∃ t : ZMod 8, j = t+t) :
    ∃ p : Pauli n, normalizesCode C p ∧ C.S.mkQ p.shift = a.val ∧ p.central = j ∧
      ∀ x (hx : x ∈ C.V), p.character x = z ⟨C.S.mkQ x, ⟨x,hx,rfl⟩⟩ := by
  obtain ⟨v,hV,hv⟩ := a.property
  obtain ⟨g,hg⟩ := (labelSpace C).subtype.exists_leftInverse_of_injective (labelSpace C).ker_subtype
  let ch := z.comp (g.comp C.S.mkQ)
  refine ⟨⟨v,ch.toAddMonoidHom,j,hj⟩,⟨hV,?_⟩,hv,rfl,?_⟩
  · intro s hs
    have eq : C.S.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero C.S).mpr hs
    change z (g (C.S.mkQ s)) = 0
    rw [eq,map_zero,map_zero]
  · intro x hx
    let y : labelSpace C := ⟨C.S.mkQ x, ⟨x,hx,rfl⟩⟩
    exact congrArg z (DFunLike.congr_fun hg y)

theorem diagonal_on_cosets {C : Code n} {f : Word n → ZMod 8} (hf : cosetConstant C f)
    {x y : Word n} (hy : y ∈ C.V) {k l : ZMod 8} (eq : label C (x,k) = label C (y,l)) :
    label C (actDiag f (x,k)) = label C (actDiag f (y,l)) := by
  obtain ⟨ex,ek⟩ := Prod.mk.inj eq
  have hxy : x-y ∈ C.S := (Submodule.Quotient.eq C.S).mp ex
  have h := hf _ hy _ hxy
  rw [show y+(x-y) = x by abel] at h
  change k = l at ek
  exact Prod.ext ex (by simp [label,actDiag,ek,h])

/-- Equality of signed coset labels is respected by each normalizer Pauli. -/
theorem pauli_on_cosets {C : Code n} {p : Pauli n} (hp : normalizesCode C p)
    {a b : Ket n} (eq : label C a = label C b) : label C (p.act a) = label C (p.act b) := by
  obtain ⟨x,k⟩ := a
  obtain ⟨y,l⟩ := b
  obtain ⟨eqxy,eqkl⟩ := Prod.mk.inj eq
  have hxy : x - y ∈ C.S := (Submodule.Quotient.eq C.S).mp eqxy
  have hc := hp.2 _ hxy
  rw [map_sub, sub_eq_zero] at hc
  change k = l at eqkl
  apply Prod.ext
  · apply (Submodule.Quotient.eq C.S).mpr
    simpa [Pauli.act] using hxy
  · simp [label,Pauli.act,hc,eqkl]

def transportsLogical (C : Code n) (f : Word n → ZMod 8) : Prop :=
  ∀ p, normalizesCode C p → ∃ q, normalizesCode C q ∧
    ∀ x ∈ C.V, ∀ k, label C (actDiag f (p.act (x,k))) = label C (q.act (actDiag f (x,k)))

/-- A code-preserving diagonal and its inverse normalize the encoded Pauli
action on signed coset labels. -/
def isLogicalClifford (C : Code n) (f : Word n → ZMod 8) : Prop :=
  cosetConstant C f ∧ transportsLogical C f ∧ transportsLogical C (fun x => -f x)

private theorem transports_restriction (C : Code n) (f g : Word n → ZMod 8)
    (exactPhase : cosetConstant C f) (agrees : ∀ x ∈ C.V, g x = f x)
    (physical : TransportsPaulis g) : transportsLogical C f := by
  intro p hp
  obtain ⟨q,hq⟩ := physical p
  have hs : p.shift = q.shift := by simpa [actDiag,Pauli.act] using congrArg Prod.fst (hq (0,0))
  have stable (x : Word n) (hx : x ∈ C.V) (s : Word n) (hs : s ∈ C.S) : g (x+s) = g x := by
    rw [agrees _ (C.V.add_mem hx (C.stabilizers_le hs)), exactPhase _ hx _ hs, agrees _ hx]
  have qnorm : normalizesCode C q := by
    refine ⟨hs ▸ hp.1, ?_⟩
    intro s hmem
    have at0 := congrArg Prod.snd (hq (0,0))
    have atS := congrArg Prod.snd (hq (s,0))
    have c0 : g s = g 0 := by simpa using stable 0 C.V.zero_mem s hmem
    have c1 : g (s+p.shift) = g p.shift := by simpa [add_comm] using stable _ hp.1 s hmem
    simp [actDiag,Pauli.act] at at0
    simp [actDiag,Pauli.act,hp.2 _ hmem,c0,c1] at atS
    apply signExponent_injective
    rw [map_zero]
    rw [at0] at atS
    exact (add_eq_left.mp atS.symm)
  refine ⟨q,qnorm,?_⟩
  intro x hx k
  have h := congrArg (label C) (hq (x,k))
  simpa only [actDiag,Pauli.act,agrees _ (C.V.add_mem hx hp.1),agrees _ hx] using h

theorem logical_of_physical_extension (C : Code n) (f g : Word n → ZMod 8)
    (exactPhase : cosetConstant C f) (agrees : ∀ x ∈ C.V, g x = f x)
    (forward : TransportsPaulis g) (backward : TransportsPaulis (fun x => -g x)) :
    isLogicalClifford C f :=
  ⟨exactPhase,transports_restriction C f g exactPhase agrees forward,
    transports_restriction C (fun x => -f x) (fun x => -g x)
      (fun _ hx _ hs => congrArg Neg.neg (exactPhase _ hx _ hs))
      (fun _ hx => congrArg Neg.neg (agrees _ hx)) backward⟩

end CSS.Logical
