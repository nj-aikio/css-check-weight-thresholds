import LeanProof.GeometryTransport

namespace LeanProof.TetradSeed

open Geometry
open GeometryTransport (cubeDec parity_false dot_push push push_unique)

local instance (n : Nat) : DecidableEq (Cube n) := cubeDec n

def label (e a b : Phase.Word ι) (x : ι) : Cube 3 := (e x,a x,b x,())

theorem seed_linear_mem (S : Phase.BinarySpace ι) {e a b : Phase.Word ι}
    (he : S.mem e) (ha : S.mem a) (hb : S.mem b) (u : Cube 3) :
    S.mem (fun x => linear 3 u (label e a b x)) := by
  have scalar (r : Phase.Word ι) (hr : S.mem r) (t : Bool) :
      S.mem (fun x => t && r x) := by cases t <;> first | exact S.zero_mem | exact hr
  obtain ⟨i,j,k,⟨⟩⟩ := u
  exact S.add_mem (scalar e he i) (S.add_mem (scalar a ha j) (S.add_mem (scalar b hb k) S.zero_mem))

theorem pair_even {xs : List ι} {S : Phase.BinarySpace ι}
    (div : ∀ w, S.mem w → Phase.weight w xs % 4 = 0) {v w : Phase.Word ι}
    (hv : S.mem v) (hw : S.mem w) : Phase.weight (GeometryOverlap.meet v w) xs % 2 = 0 := by
  have eq := GeometryOverlap.weight_xor xs v w
  have ha := div v hv
  have hb := div w hw
  have hs := div _ (S.add_mem hv hw)
  omega

private def cut (r s : ι → Bool) (i j : Bool) (x : ι) : Bool :=
  (r x == i) && (s x == j)

private theorem margins (xs : List ι) (r s : ι → Bool) :
    xs.countP r = xs.countP (cut r s true false) + xs.countP (cut r s true true) ∧
    xs.countP s = xs.countP (cut r s false true) + xs.countP (cut r s true true) ∧
    xs.length = xs.countP (cut r s false false) + xs.countP (cut r s false true) +
      xs.countP (cut r s true false) + xs.countP (cut r s true true) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases ih with ⟨hr,hs,hl⟩
    cases h : r x <;> cases k : s x <;> simp [cut, h,k] at * <;> omega

private theorem row_split (xs ys : List ι) (hys : ys.Nodup) (large : 2 ≤ ys.length)
    (all : ∀ j ∈ ys, j ∈ xs) (r : κ → ι → Bool)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, r i x ≠ r i y) :
    ∃ i, 0 < ys.countP (r i) ∧ ys.countP (r i) < ys.length := by
  cases ys with
  | nil => simp at large
  | cons x ys =>
    cases ys with
    | nil => simp at large
    | cons y ys =>
      have ne : x ≠ y := by intro eq; apply (List.nodup_cons.mp hys).1; simp [eq]
      obtain ⟨i,h⟩ := sep x (all x (by simp)) y (all y (by simp)) ne
      have bound := List.countP_le_length (p := r i) (l := ys)
      refine ⟨i,?_⟩
      cases h₁ : r i x <;> cases h₂ : r i y <;> simp [h₁,h₂] at * <;> omega

private theorem simplex_fibres (xs : List ι) (nd : xs.Nodup) (S : Phase.BinarySpace ι)
    (div : ∀ w, S.mem w → Phase.weight w xs % 4 = 0) (r : κ → Phase.Word ι)
    (mem : ∀ i, S.mem (r i)) (four : ∀ i, Phase.weight (r i) xs = 4)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, r i x ≠ r i y) (e : κ) :
    ∃ a b, ∀ p, p ≠ origin 3 → (xs.filter (fun x => decide (label (r e) (r a) (r b) x = p))).length = 1 := by
  let ys := xs.filter (r e)
  let zs := xs.filter (fun x => !r e x)
  have ylen : ys.length = 4 := four e
  have member (j : ι) (h : j ∈ ys) := (List.mem_filter.mp h).1
  have restrictEven (i : κ) : ys.countP (r i) % 2 = 0 := by
    have h := pair_even div (mem e) (mem i)
    simpa only [ys,List.countP_filter, Phase.weight,← List.countP_eq_length_filter,
      GeometryOverlap.meet, Bool.and_comm] using h
  obtain ⟨a,pa,qa⟩ := row_split xs ys (nd.filter _) (by omega) member r sep
  have ra : ys.countP (r a) = 2 := by have := restrictEven a; omega
  let high := ys.filter (r a)
  have hl : high.length = 2 := by simpa [high,List.countP_eq_length_filter] using ra
  obtain ⟨b,pb,qb⟩ := row_split xs high ((nd.filter _).filter _) (by omega)
    (fun j hj => member j (List.mem_filter.mp hj).1) r sep
  have cc : ys.countP (cut (r a) (r b) true true) = 1 := by
    have one : high.countP (r b) = 1 := by omega
    have eq : cut (r a) (r b) true true = fun x => r a x && r b x := by
      funext x; simp [cut]
    rw [eq]
    simpa [high,List.countP_filter,Bool.and_comm] using one
  obtain ⟨ya,yb,yt⟩ := margins ys (r a) (r b)
  have rb := restrictEven b
  have inner (i j : Bool) : ys.countP (cut (r a) (r b) i j) = 1 := by
    cases i <;> cases j <;> omega
  have split (g : Phase.Word ι) : ys.countP g + zs.countP g = Phase.weight g xs := by
    simpa only [Phase.weight,← List.countP_eq_length_filter] using
      (List.countP_eq_countP_filter_add xs g (r e)).symm
  have asplit := (split (r a)).trans (four a)
  have bsplit := (split (r b)).trans (four b)
  have even := pair_even div (mem a) (mem b)
  have splitAB := split (GeometryOverlap.meet (r a) (r b))
  have intersection : GeometryOverlap.meet (r a) (r b) = cut (r a) (r b) true true := by
    funext x; simp [GeometryOverlap.meet,cut]
  rw [intersection] at splitAB even
  obtain ⟨za,zb,_⟩ := margins zs (r a) (r b)
  have outer (i j : Bool) (h : i = true ∨ j = true) :
      zs.countP (cut (r a) (r b) i j) = 1 := by
    have := inner false true
    cases i <;> cases j <;> simp only [Bool.false_eq_true, or_self] at * <;> omega
  refine ⟨a,b,?_⟩
  rintro ⟨d,i,j,⟨⟩⟩ nonzero
  have eq : (xs.filter fun x => decide (label (r e) (r a) (r b) x = (d,i,j,()))).length =
      (xs.filter (fun x => r e x == d)).countP (cut (r a) (r b) i j) := by
    simp only [← List.countP_eq_length_filter,List.countP_filter]
    apply congrArg (fun g => xs.countP g)
    funext x
    apply Bool.eq_iff_iff.mpr
    change decide (((r e x,r a x,r b x,()) : Bool × Bool × Bool × Unit) = (d,i,j,())) = true ↔ _
    simp [cut,and_comm]
  rw [eq]
  cases d with
  | true => simpa [ys] using inner i j
  | false =>
    have nz : i = true ∨ j = true := by cases i <;> cases j <;> simp_all [origin]
    have neg : ∀ v : Bool, (v == false) = !v := by decide
    simpa only [neg,zs] using outer i j nz

/-- Puncturing the affine three-cube at its origin gives the Hamming
code on seven positions. -/
theorem simplex_extension (f : Word 3) (h : ∀ u, dot f (linear 3 u) = false) :
    ∃ g, RM 3 2 g ∧ ∀ x, x ≠ origin 3 → g x = f x := by
  let p := dot f (constant 3 true)
  let g := add f (atOrigin 3 p)
  refine ⟨g, (rm13_self_dual g).mp ?_, ?_⟩
  · intro q hq
    obtain ⟨b,u,rfl⟩ := affine_rep _ hq
    change dot (add f (atOrigin 3 p)) (affine 3 b u) = false
    rw [dot_add_left,dot_atOrigin,affine_origin]
    cases b with
    | false =>
      have eq : affine 3 false u = linear 3 u := by funext j; simp [affine]
      simp [eq,h]
    | true =>
      have eq : affine 3 true u = add (constant 3 true) (linear 3 u) := rfl
      simp [eq, dot_add_right, h, p]
  · intro x hx; simp [g,add,atOrigin_off x hx]

theorem seed_and_affine_traces (xs : List ι) (nd : xs.Nodup) (S : Phase.BinarySpace ι)
    (de : ∀ w, S.mem w → Phase.weight w xs % 4 = 0) (r : κ → Phase.Word ι)
    (mem : ∀ i, S.mem (r i)) (four : ∀ i, Phase.weight (r i) xs = 4)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, r i x ≠ r i y) (e : κ) :
    ∃ a b, let lab := label (r e) (r a) (r b)
           (∀ p, p ≠ origin 3 → (xs.filter (fun x => decide (lab x = p))).length = 1) ∧
           ∀ f, S.mem f → ∃ g, RM 3 2 g ∧ ∀ x ∈ xs, lab x ≠ origin 3 → g (lab x) = f x := by
  obtain ⟨a,b,hu⟩ := simplex_fibres xs nd S de r mem four sep e
  refine ⟨a,b,hu,?_⟩
  intro f hf
  let lab := label (r e) (r a) (r b)
  have ort (u : Cube 3) : dot (push lab f xs) (linear 3 u) = false := by
    rw [dot_push,parity_false]
    exact pair_even de hf (seed_linear_mem S (mem e) (mem a) (mem b) u)
  obtain ⟨g,hg,agree⟩ := simplex_extension _ ort
  exact ⟨g,hg,fun x hx hn => (agree _ hn).trans (push_unique lab f xs x hx (hu _ hn))⟩

end LeanProof.TetradSeed
