import LeanProof.MatchedSupports
import LeanProof.CSS
import Mathlib.Data.Finset.Sort

namespace LeanProof.MatchedPhysical

open MatchedRanks (F Word Cap column)
open MatchedSupports (project Support)
open MatchedSpaces (tri)

def matrixColumn (rows : Fin r → Word n) (j : Fin n) : Fin r → F := fun i => rows i j

/-- A physical X-check matrix, together with its injection of matching indices
into physical qubit indices. The last three conditions are directly stated on
the columns of the supplied matrix. Different blocks can have different sizes. -/
structure Block (n r t : ℕ) where
  code : CSS.Code n
  matrix : Fin r → Word n
  generates : Submodule.span F (Set.range matrix) = code.S
  width : ∀ i, CSS.weight (matrix i) ≤ 9
  pick : Fin t ↪ Fin n
  nonzero : ∀ j, matrixColumn matrix j ≠ 0
  distinct : Function.Injective (matrixColumn matrix)
  noTriple : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    matrixColumn matrix i + matrixColumn matrix j ≠ matrixColumn matrix k

namespace Block

def stabilizers (X : Block n r t) := X.code.S.map (project X.pick)
def normalizers (X : Block n r t) := X.code.V.map (project X.pick)
def rows (X : Block n r t) : Set (Word t) := project X.pick '' Set.range X.matrix

theorem generated (X : Block n r t) : Submodule.span F X.rows = X.stabilizers := by
  rw [rows, ← Submodule.map_span, X.generates]; rfl

theorem inclusion (X : Block n r t) : X.stabilizers ≤ X.normalizers :=
  Submodule.map_mono X.code.stabilizers_le

theorem mem_matrix (X : Block n r t) (i : Fin r) : X.matrix i ∈ X.code.S := by
  rw [← X.generates]; exact Submodule.subset_span ⟨i,rfl⟩

theorem cap (X : Block n r t) : Cap X.stabilizers := by
  apply MatchedSupports.restrict_cap _ _ X.pick
  have evaluate (i j : Fin n) (h : column X.code.S i = column X.code.S j) :
      matrixColumn X.matrix i = matrixColumn X.matrix j := by
    funext k; exact congrArg (fun f : Module.Dual F X.code.S => f ⟨X.matrix k, X.mem_matrix k⟩) h
  constructor
  · intro i j eq; exact X.distinct (evaluate i j eq)
  · intro i j k eq
    have bad : matrixColumn X.matrix i + matrixColumn X.matrix j = matrixColumn X.matrix k := by
      funext l; exact congrArg (fun f : Module.Dual F X.code.S => f ⟨X.matrix l, X.mem_matrix l⟩) eq
    by_cases hij : i = j
    · subst j; apply X.nonzero k
      funext l
      have h := congrFun bad l
      change X.matrix l i + X.matrix l i = X.matrix l k at h
      exact (by decide : ∀ a b : F, a+a=b → b=0) _ _ h
    by_cases hjk : j = k
    · subst k; exact X.nonzero i (add_eq_right.mp bad)
    by_cases hik : i = k
    · subst k; exact X.nonzero j (add_eq_left.mp bad)
    exact X.noTriple i j k hij hjk hik bad

private theorem restricted_weight (X : Block n r t) (m : Word n) :
    CSS.weight (project X.pick m) ≤ CSS.weight m := by
  classical
  let src := Finset.univ.filter (fun i => (project X.pick m) i ≠ 0)
  let dst := Finset.univ.filter (fun i => m i ≠ 0)
  have sub : src.map X.pick ⊆ dst := by
    intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simpa [src,dst,project] using hj
  simpa [CSS.weight,src,dst] using Finset.card_le_card sub

theorem support_size (X : Block n r t) (w : Word t) (hw : w ∈ X.rows) :
    ∃ E : Support w, E.size ≤ 9 := by
  classical
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hw
  let w := project X.pick (X.matrix i)
  let s := Finset.univ.filter (fun j => w j ≠ 0)
  let embedding := s.orderEmbOfFin rfl
  refine ⟨⟨s.card,embedding.toEmbedding,?_⟩, (X.restricted_weight (X.matrix i)).trans (X.width i)⟩
  intro j
  change w j ≠ 0 ↔ j ∈ Set.range embedding
  rw [show Set.range embedding = (s : Set (Fin t)) from Finset.range_orderEmbOfFin s rfl]
  simp [s]

end Block

def form (A : Block na ra t) (B : Block nb rb t) (C : Block nc rc t)
    (x : Word na) (y : Word nb) (z : Word nc) : F := ∑ i, x (A.pick i) * y (B.pick i) * z (C.pick i)

structure Moments (A : Block na ra t) (B : Block nb rb t) (C : Block nc rc t) : Prop where
  atA : ∀ x ∈ A.code.S, ∀ y ∈ B.code.V, ∀ z ∈ C.code.V, form A B C x y z = 0
  atB : ∀ x ∈ A.code.V, ∀ y ∈ B.code.S, ∀ z ∈ C.code.V, form A B C x y z = 0

theorem projected_A (A : Block na ra t) (B : Block nb rb t) (C : Block nc rc t)
    (h : Moments A B C) :
    ∀ a ∈ A.rows, ∀ b ∈ B.stabilizers, ∀ c ∈ C.stabilizers, tri b a c = 0 := by
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
  have eq := h.atA _ (A.mem_matrix i) y (B.code.stabilizers_le hy) z (C.code.stabilizers_le hz)
  calc
    _ = form A B C (A.matrix i) y z := Finset.sum_congr rfl (fun _ _ => by
      simp only [project,LinearMap.coe_mk,AddHom.coe_mk]; ac_rfl)
    _ = 0 := eq

theorem projected_B (A : Block na ra t) (B : Block nb rb t) (C : Block nc rc t)
    (h : Moments A B C) :
    ∀ x ∈ A.normalizers, ∀ b ∈ B.rows, ∀ c ∈ C.stabilizers, tri x b c = 0 := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨z,hz,rfl⟩
  exact h.atB x hx _ (B.mem_matrix i) z (C.code.stabilizers_le hz)

def asData (A : Block na ra t) (B : Block nb rb t) (C : Block nc rc t)
    (h : Moments A B C) : MatchedSupports.Data t :=
  ⟨A.rows,B.rows,A.stabilizers,B.stabilizers,C.stabilizers,A.normalizers,
    A.generated,B.generated,A.inclusion,A.cap,B.cap,C.cap,A.support_size,B.support_size,
    projected_A A B C h,projected_B A B C h⟩

end LeanProof.MatchedPhysical
