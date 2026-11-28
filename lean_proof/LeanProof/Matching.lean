import Std

/-! Binary words are packed in `BitVec` in this module. Addition of words is
XOR, intersection is bitwise AND, and the inner product is parity of the
intersection. The number of bit positions may vary between results. -/

namespace LeanProof.Matching

private theorem nodup_length_le {α : Type} [DecidableEq α] {xs ys : List α}
    (unique : xs.Nodup) (included : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have present := included x (by simp)
    have smaller := ih (ys := ys.erase x) tail (by
      intro y hy
      have ne : y ≠ x := by intro eq; exact fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (included y (by simp [hy])))
    have len := List.length_erase_of_mem present
    have pos : 0 < ys.length := by
      cases ys with
      | nil => simp at present
      | cons y ys => simp
    simp only [List.length_cons]
    omega

private theorem nodup_map_inj {α β : Type} (f : α → β)
    (inj : ∀ {x y}, f x = f y → x = y) {xs : List α} (h : xs.Nodup) :
    (xs.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun ne eq => ne (inj eq))

private theorem disjointTranslate {r : Nat} (points : List (BitVec r))
    (unique : points.Nodup) (p : BitVec r) (member : p ∈ points)
    (sumFree : ∀ x ∈ points, ∀ y ∈ points, x ^^^ y ∉ points) :
    (points ++ points.map (fun x => x ^^^ p)).Nodup := by
  let shifted := points.map (fun x => x ^^^ p)
  have distinct : shifted.Nodup :=
    nodup_map_inj _ (fun eq => (BitVec.xor_left_inj p).mp eq) unique
  refine List.nodup_append.mpr ⟨unique, distinct, ?_⟩
  intro x hx y hy eq
  obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy
  exact sumFree z hz p member (hzy ▸ eq ▸ hx)

private theorem binary_cube_bound {r : Nat} (xs : List (BitVec r)) (h : xs.Nodup) :
    xs.length ≤ 2 ^ r := by
  let allWords := (List.finRange (2 ^ r)).map BitVec.ofFin
  have bound := nodup_length_le (ys := allWords) h (by
    intro x _
    exact List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, BitVec.ofFin_toFin x⟩)
  simpa [allWords] using bound

/-- A nonempty sum-free column set fits disjointly beside any of its translates. -/
theorem sumFree_card_le {r : Nat} (points : List (BitVec r))
    (unique : points.Nodup) (p : BitVec r) (member : p ∈ points)
    (sumFree : ∀ x ∈ points, ∀ y ∈ points, x ^^^ y ∉ points) :
    2 * points.length ≤ 2 ^ r := by
  have bound := binary_cube_bound _ (disjointTranslate points unique p member sumFree)
  simp only [List.length_append, List.length_map] at bound
  omega

/-- For a sum-free set of half the ambient size, translation by any member
exchanges the set and its complement. -/
theorem sumFree_half_translation {r : Nat} (points : List (BitVec r))
    (unique : points.Nodup) (sumFree : ∀ x ∈ points, ∀ y ∈ points, x ^^^ y ∉ points)
    (half : 2 * points.length = 2 ^ r) (p : BitVec r) (hp : p ∈ points)
    (w : BitVec r) : w ^^^ p ∈ points ↔ w ∉ points := by
  constructor
  · intro member hw
    exact sumFree w hw p hp member
  · intro outside
    have both := disjointTranslate points unique p hp sumFree
    have cover : w ∈ points ++ points.map (fun x => x ^^^ p) := by
      apply Classical.byContradiction
      intro absent
      have bound := binary_cube_bound _ (List.nodup_cons.mpr ⟨absent, both⟩)
      simp only [List.length_cons, List.length_append, List.length_map] at bound
      omega
    have shifted := (List.mem_append.mp cover).resolve_left outside
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp shifted
    simpa [← eq, BitVec.xor_assoc] using hy

/-- The indicator of a maximal sum-free set is additive, so the set is the
one-fiber of a linear form. Nonemptiness makes that form nonzero. -/
theorem maximal_sumFree_hyperplane {r : Nat} (points : List (BitVec r))
    (unique : points.Nodup) (sumFree : ∀ x ∈ points, ∀ y ∈ points, x ^^^ y ∉ points)
    (half : 2 * points.length = 2 ^ r) (p : BitVec r) (hp : p ∈ points) :
    ∃ f : BitVec r → Bool, f p = true ∧
      (∀ u v, f (u ^^^ v) = (f u ^^ f v)) ∧ (∀ u, u ∈ points ↔ f u = true) := by
  let f (u : BitVec r) : Bool := decide (u ∈ points)
  have flip (v : BitVec r) (hv : v ∈ points) (u : BitVec r) :
      f (u ^^^ v) = !f u := by
    have iff := sumFree_half_translation points unique sumFree half v hv u
    by_cases hu : u ∈ points
    · have neg : u ^^^ v ∉ points := sumFree u hu v hv
      simp [f, hu, neg]
    · simp [f, hu, iff.mpr hu]
  refine ⟨f, by simp [f, hp], ?_, by simp [f]⟩
  intro u v
  by_cases hv : v ∈ points
  · rw [flip v hv]
    simp [f, hv]
  · have translated := (sumFree_half_translation points unique sumFree half p hp v).mpr hv
    have two := flip (v ^^^ p) translated u
    have one := flip p hp (u ^^^ v)
    rw [← BitVec.xor_assoc, one] at two
    have unchanged : f (u ^^^ v) = f u := by
      cases h₁ : f (u ^^^ v) <;> cases h₂ : f u <;> simp_all
    simp [unchanged, f, hv] at *

/-- Exact integer consequence of the two sum-free bounds and the orthogonality
rank inequality. The zero case requires no hypotheses on nonempty translates. -/
theorem local_rank_squeeze {t b c : Nat} (weight : t ≤ 9) (rankSum : b + c ≤ t)
    (boundB : 2 * t ≤ 2 ^ b) (boundC : 2 * t ≤ 2 ^ c) :
    t = 0 ∨ (t = 8 ∧ b = 4 ∧ c = 4) := by
  have small (r : Nat) (bound : 2 * t ≤ 2 ^ r) (j : Nat) :
      r ≤ j → 2 * t ≤ 2 ^ j := fun le => Nat.le_trans bound (Nat.pow_le_pow_right (by decide) le)
  have b0 := small b boundB 0; have b1 := small b boundB 1
  have b2 := small b boundB 2; have b3 := small b boundB 3; have b4 := small b boundB 4
  have c0 := small c boundC 0; have c1 := small c boundC 1
  have c2 := small c boundC 2; have c3 := small c boundC 3; have c4 := small c boundC 4
  simp only [Nat.reducePow] at b0 b1 b2 b3 b4 c0 c1 c2 c3 c4
  omega

/-- Projective columns have no zero and no repeats. The last clause excludes
the characteristic-two dependence on three distinct columns. -/
structure NoShortRelations {r : Nat} (cols : List (BitVec r)) : Prop where
  unique : cols.Nodup
  nonzero : ∀ v ∈ cols, v ≠ 0
  noTriple : ∀ x ∈ cols, ∀ y ∈ cols, ∀ z ∈ cols,
    x ≠ y → y ≠ z → x ≠ z → x ^^^ y ≠ z

theorem NoShortRelations.sumFree {r : Nat} {cols : List (BitVec r)}
    (h : NoShortRelations cols) : ∀ x ∈ cols, ∀ y ∈ cols, x ^^^ y ∉ cols := by
  intro x hx y hy hab
  by_cases equal : x = y
  · subst y
    exact h.nonzero _ hab (by simp)
  · apply h.noTriple x hx y hy _ hab equal _ _ rfl
    · intro bad
      have := (BitVec.xor_left_inj y).mp (show 0 ^^^ y = x ^^^ y by simpa using bad)
      exact h.nonzero x hx this.symm
    · intro bad
      have := (BitVec.xor_left_inj x).mp (show 0 ^^^ x = y ^^^ x by simpa [BitVec.xor_comm y x] using bad)
      exact h.nonzero y hy this.symm

def Hyperplane {r : Nat} (points : List (BitVec r)) : Prop :=
  ∃ f : BitVec r → Bool, (∃ p, f p = true) ∧
    (∀ u v, f (u ^^^ v) = (f u ^^ f v)) ∧ (∀ u, u ∈ points ↔ f u = true)

/-- With coordinates in bases of their respective column spans, a nonempty
matched support of size at most nine consists of eight points on each side.
Both projected column sets are affine hyperplanes in dimension four. -/
theorem local_hyperplanes {t b c : Nat} (B : List (BitVec b)) (C : List (BitVec c))
    (hB : NoShortRelations B) (hC : NoShortRelations C)
    (nB : B.length = t) (nC : C.length = t) (nonempty : t ≠ 0)
    (small : t ≤ 9) (rankSum : b + c ≤ t) :
    t = 8 ∧ b = 4 ∧ c = 4 ∧ Hyperplane B ∧ Hyperplane C := by
  have first {α : Type} (ps : List α) (n : ps.length = t) : ∃ p, p ∈ ps := by
    cases ps with
    | nil => simp at n; omega
    | cons p ps => exact ⟨p, by simp⟩
  obtain ⟨p, hp⟩ := first B nB
  obtain ⟨q, hq⟩ := first C nC
  have boundB := sumFree_card_le B hB.unique p hp hB.sumFree
  have boundC := sumFree_card_le C hC.unique q hq hC.sumFree
  rw [nB] at boundB
  rw [nC] at boundC
  obtain ⟨ht, hb, hc⟩ := (local_rank_squeeze small rankSum boundB boundC).resolve_left nonempty
  obtain ⟨f, fp, fadd, fmem⟩ := maximal_sumFree_hyperplane B hB.unique hB.sumFree
    (by rw [nB, ht, hb]) p hp
  obtain ⟨g, gq, gadd, gmem⟩ := maximal_sumFree_hyperplane C hC.unique hC.sumFree
    (by rw [nC, ht, hc]) q hq
  exact ⟨ht, hb, hc, ⟨f, ⟨p, fp⟩, fadd, fmem⟩, ⟨g, ⟨q, gq⟩, gadd, gmem⟩⟩

def Orth {width : Nat} (u v : BitVec width) : Prop :=
  (u &&& v).cpop.toNat % 2 = 0

instance {width : Nat} (u v : BitVec width) : Decidable (Orth u v) :=
  inferInstanceAs (Decidable (_ % 2 = 0))

/-- Truth table of a constant plus three coordinate functions on the cube
ordered by the integer represented by its three coordinates. -/
def affineCubeWord (coeff : BitVec 4) : BitVec 8 :=
  (if coeff.getLsbD 0 then 255 else 0) ^^^
  (if coeff.getLsbD 1 then 170 else 0) ^^^
  (if coeff.getLsbD 2 then 204 else 0) ^^^
  (if coeff.getLsbD 3 then 240 else 0)

def RM13 (word : BitVec 8) : Prop := ∃ a : BitVec 4, word = affineCubeWord a

private theorem affineCubeWord_pairwise :
    ∀ a b : BitVec 4, Orth (affineCubeWord a) (affineCubeWord b) := by decide

private theorem orth_four {x : BitVec 8} (h₀ : Orth x 255) (h₁ : Orth x 170)
    (h₂ : Orth x 204) (h₃ : Orth x 240) : RM13 x := by
  have check : ∀ w : BitVec 8, Orth w 255 → Orth w 170 → Orth w 204 → Orth w 240 →
      ∃ a : BitVec 4, w = affineCubeWord a := by decide
  exact check x h₀ h₁ h₂ h₃

theorem rm13_self_dual (x : BitVec 8) : RM13 x ↔ ∀ y, RM13 y → Orth x y := by
  constructor
  · rintro ⟨a, rfl⟩ y ⟨b, rfl⟩
    exact affineCubeWord_pairwise a b
  · intro h
    exact orth_four (h 255 ⟨1, rfl⟩) (h 170 ⟨2, rfl⟩) (h 204 ⟨4, rfl⟩) (h 240 ⟨8, rfl⟩)

theorem rm13_weights {x : BitVec 8} (hx : RM13 x) :
    x.cpop.toNat = 0 ∨ x.cpop.toNat = 4 ∨ x.cpop.toNat = 8 := by
  obtain ⟨a, rfl⟩ := hx
  have check : ∀ a : BitVec 4, (affineCubeWord a).cpop.toNat = 0 ∨
      (affineCubeWord a).cpop.toNat = 4 ∨ (affineCubeWord a).cpop.toNat = 8 := by decide
  exact check a

/-- Local argument on a B octad. Orthogonality of x to all C restrictions
places x in the common self-dual space. Its inner product with every A
stabilizer restriction vanishes. -/
theorem bounce_on_octad {L : BitVec 8 → Prop} {x a : BitVec 8}
    (dual : ∀ w, L w ↔ ∀ v, L v → Orth w v)
    (derivative : ∀ c, L c → Orth x c) (a_mem : L a) :
    L x ∧ Orth x a :=
  ⟨(dual x).mpr derivative, derivative a a_mem⟩

/-- A row formula for an inter-block orthogonality matrix. The derivative
identity for normalizers specializes to every pair of stabilizer rows. -/
theorem interblock_matrix_zero {t rowsB rowsC : Nat}
    {B : Fin rowsB → BitVec t} {C : Fin rowsC → BitVec t}
    {VB VC : BitVec t → Prop} (rowB : ∀ i, VB (B i)) (rowC : ∀ j, VC (C j))
    (derivative : ∀ v, VB v → ∀ w, VC w → Orth v w) :
    ∀ i j, Orth (B i) (C j) :=
  fun i j => derivative _ (rowB i) _ (rowC j)

/-- If the matched restriction of an A normalizer has a stabilizer lift,
the trilinear derivative annihilates its CCZ phase. The three words here
are in matching order, after restricting all three blocks. -/
theorem matched_phase_of_lift {t : Nat} {x v w : BitVec t} {SA : BitVec t → Prop}
    (lift : ∃ s, SA s ∧ x = s)
    (derivative : ∀ s, SA s → Orth (s &&& v) w) : Orth (x &&& v) w := by
  obtain ⟨s, hs, eq⟩ := lift
  exact eq ▸ derivative s hs

end LeanProof.Matching
