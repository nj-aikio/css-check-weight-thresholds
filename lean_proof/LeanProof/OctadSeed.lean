import Std

/-!
Four octad generators can exhibit a simplex subcode. Coordinate multiplicities
are natural numbers, so the argument applies to any ambient code length. In the
following order of bits the first bit is the most significant one. Coordinates
with all four bits zero are allowed.
-/

namespace LeanProof.OctadSeed

/-- Histogram of the three indicated binary rows on a set of coordinates. -/
structure Counts where
  n000 : Nat
  n001 : Nat
  n010 : Nat
  n011 : Nat
  n100 : Nat
  n101 : Nat
  n110 : Nat
  n111 : Nat
  deriving DecidableEq, Repr

namespace Counts

def total (h : Counts) := h.n000+h.n001+h.n010+h.n011+h.n100+h.n101+h.n110+h.n111
def a (h : Counts) := h.n100+h.n101+h.n110+h.n111
def b (h : Counts) := h.n010+h.n011+h.n110+h.n111
def c (h : Counts) := h.n001+h.n011+h.n101+h.n111
def ab (h : Counts) := h.n110+h.n111
def ac (h : Counts) := h.n101+h.n111
def bc (h : Counts) := h.n011+h.n111

/-- The third row separates two coordinates having the same first two bits. -/
def splitsPair (h : Counts) : Prop :=
  (0 < h.n000 ∧ 0 < h.n001) ∨ (0 < h.n010 ∧ 0 < h.n011) ∨
  (0 < h.n100 ∧ 0 < h.n101) ∨ (0 < h.n110 ∧ 0 < h.n111)

def simplexTail (zeroMultiplicity : Nat) : Counts :=
  ⟨zeroMultiplicity,1,1,1,1,1,1,1⟩

end Counts
open Counts

/-- Three balanced rows with pairwise intersections two either repeat patterns
or distinguish the eight positions. Splitting one of the four two-bit fibres
selects the latter case. -/
theorem octad_chart (h : Counts) (size : h.total = 8)
    (ha : h.a = 4) (hb : h.b = 4) (hc : h.c = 4)
    (hab : h.ab = 2) (hac : h.ac = 2) (hbc : h.bc = 2) (hs : h.splitsPair) :
    h = simplexTail 1 := by
  cases h
  simp_all only [total, a, b, c, ab, ac, bc, splitsPair, simplexTail, Counts.mk.injEq]
  omega

/-- Global divisibility fixes the seven nonzero column multiplicities outside
the chosen octad. Inside it, the three other rows already give an affine chart.
The last congruence is the even triple intersection of the three rows. -/
theorem simplex_seed (inside outside : Counts) (chart : inside = simplexTail 1)
    (wa : inside.a + outside.a = 8) (wb : inside.b + outside.b = 8)
    (wc : inside.c + outside.c = 8)
    (pab : (inside.ab + outside.ab) % 4 = 0)
    (pac : (inside.ac + outside.ac) % 4 = 0)
    (pbc : (inside.bc + outside.bc) % 4 = 0)
    (triple : (inside.n111 + outside.n111) % 2 = 0) :
    outside = simplexTail outside.n000 := by
  subst inside
  have boundAB : outside.ab ≤ 4 := by
    simp only [a, ab, simplexTail] at wa ⊢
    omega
  have boundAC : outside.ac ≤ 4 := by
    simp only [a, ac, simplexTail] at wa ⊢
    omega
  have boundBC : outside.bc ≤ 4 := by
    simp only [b, bc, simplexTail] at wb ⊢
    omega
  have smallPair (k : Nat) (bound : k ≤ 4) (div : (2+k)%4 = 0) : k = 2 := by omega
  have pairAB := smallPair _ boundAB pab
  have pairAC := smallPair _ boundAC pac
  have pairBC := smallPair _ boundBC pbc
  have one : outside.n111 = 1 := by
    simp only [ab] at pairAB
    change (1 + outside.n111) % 2 = 0 at triple
    omega
  clear pab pac pbc triple boundAB boundAC boundBC smallPair
  rcases outside with ⟨z,s1,s2,s3,s4,s5,s6,s7⟩
  change 4 + (s4+s5+s6+s7) = 8 at wa
  change 4 + (s2+s3+s6+s7) = 8 at wb
  change 4 + (s1+s3+s5+s7) = 8 at wc
  change s6 + s7 = 2 at pairAB
  change s5 + s7 = 2 at pairAC
  change s3 + s7 = 2 at pairBC
  change s7 = 1 at one
  have h1 : s1 = 1 := by omega
  have h2 : s2 = 1 := by omega
  have h3 : s3 = 1 := by omega
  have h4 : s4 = 1 := by omega
  have h5 : s5 = 1 := by omega
  have h6 : s6 = 1 := by omega
  subst_vars
  rfl

end LeanProof.OctadSeed
