import Std

/-! Selecting three generator rows that coordinatize a fixed octad. -/
namespace LeanProof.SelectRows

abbrev Row := BitVec 8
abbrev Coord := Fin 8
def bit (r : Row) (i : Coord) : Bool := r.getLsbD i.val
def coords : List Coord := List.ofFn id
def weight (r : Row) : Nat := coords.countP (bit r)
def side (r : Row) (k : Bool) : Row := if k then r else ~~~r
def cell (a b c : Row) (i j k : Bool) : Row := (side a i &&& side b j) &&& side c k

private theorem bit_and (a b : Row) (i : Coord) :
    bit (a &&& b) i = (bit a i && bit b i) := by simp [bit]

private theorem bit_compl (a : Row) (i : Coord) :
    bit (~~~a) i = !bit a i := by decide +revert

private theorem count_partition (p q : Row) :
    weight p = weight (p &&& q) + weight (p &&& ~~~q) := by
  unfold weight
  generalize coords = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.countP_cons, bit_and, bit_compl]
    cases bit p i <;> cases bit q i <;> simp_all <;> omega

private theorem complement_weight (r : Row) : weight r + weight (~~~r) = 8 := by
  decide +revert

private theorem same_bit_on_side (r : Row) (i : Coord) :
    bit (side r (bit r i)) i = true := by
  cases h : bit r i <;> simp [side, bit_compl, h]

private theorem unique_of_one (r : Row) (hr : weight r = 1) (i j : Coord)
    (hi : bit r i = true) (hj : bit r j = true) : i = j := by
  decide +revert

private theorem two_coords (r : Row) (hr : 2 ≤ weight r) :
    ∃ i j : Coord, bit r i = true ∧ bit r j = true ∧ i ≠ j := by
  decide +revert

private theorem positive_of_bit (r : Row) (i : Coord) (h : bit r i = true) :
    0 < weight r := by decide +revert

private theorem select_split (rows : Row → Prop)
    (sep : ∀ i j : Coord, i ≠ j → ∃ r, rows r ∧ bit r i ≠ bit r j)
    (p : Row) (hp : 2 ≤ weight p) :
    ∃ r, rows r ∧ 0 < weight (p &&& r) ∧ 0 < weight (p &&& ~~~r) := by
  obtain ⟨i, j, hi, hj, hne⟩ := two_coords p hp
  obtain ⟨r, hr, hdiff⟩ := sep i j hne
  refine ⟨r, hr, ?_⟩
  cases h : bit r i <;> cases h' : bit r j <;> simp_all
  · exact ⟨positive_of_bit _ j (by simp [bit_and, hj, h']),
      positive_of_bit _ i (by simp [bit_and, bit_compl, hi, h])⟩
  · exact ⟨positive_of_bit _ i (by simp [bit_and, hi, h]),
      positive_of_bit _ j (by simp [bit_and, bit_compl, hj, h'])⟩

private theorem partition_with (p q c : Row) :
    weight (p &&& c) = weight ((p &&& q) &&& c) + weight ((p &&& ~~~q) &&& c) := by
  have swap (x y z : Row) : ((x &&& y) &&& z) = ((x &&& z) &&& y) := by
    rw [BitVec.and_assoc, BitVec.and_comm y z, ← BitVec.and_assoc]
  rw [count_partition (p &&& c) q, swap p c q, swap p c (~~~q)]

private theorem tally (a b c : Row)
    (ha : weight a = 4) (hb : weight b = 4) (hc : weight c = 4)
    (hab : weight (a &&& b) = 2)
    (hac : weight (a &&& c) % 2 = 0) (hbc : weight (b &&& c) % 2 = 0)
    (hs : 0 < weight ((a &&& b) &&& c))
    (ht : 0 < weight ((a &&& b) &&& ~~~c)) :
    ∀ i j k, weight (cell a b c i j k) = 1 := by
  have p1 := count_partition a b
  have p2 := count_partition b a
  have p3 := count_partition (~~~a) b
  have p4 := complement_weight a
  have q1 := partition_with a b c
  have q2 := partition_with b a c
  have q3 := partition_with (~~~a) b c
  have q4 := count_partition c a
  have t1 := count_partition (a &&& b) c
  have t2 := count_partition (a &&& ~~~b) c
  have t3 := count_partition (~~~a &&& b) c
  have t4 := count_partition (~~~a &&& ~~~b) c
  rw [BitVec.and_comm b a, BitVec.and_comm b (~~~a)] at p2 q2
  rw [BitVec.and_comm c a, BitVec.and_comm c (~~~a)] at q4
  intro i j k
  cases i <;> cases j <;> cases k <;> simp only [cell, side, Bool.false_eq_true,
    ↓reduceIte] <;> omega

/-- An arbitrary collection of restricted generator rows suffices. The rows
have weights 0, 4, or 8, their pair intersections are even, and every pair of
distinct coordinates is separated by a row. -/
theorem select_chart_cells (rows : Row → Prop)
    (weights : ∀ r, rows r → weight r = 0 ∨ weight r = 4 ∨ weight r = 8)
    (even : ∀ r s, rows r → rows s → weight (r &&& s) % 2 = 0)
    (sep : ∀ i j : Coord, i ≠ j → ∃ r, rows r ∧ bit r i ≠ bit r j) :
    ∃ a b c, rows a ∧ rows b ∧ rows c ∧
      ∀ i j k, weight (cell a b c i j k) = 1 := by
  obtain ⟨a, hA, h1, h0⟩ := select_split rows sep 255 (by decide)
  have all_and : ∀ x : Row, (255 &&& x) = x := by decide
  rw [all_and] at h1 h0
  have wa := weights a hA
  have ca := complement_weight a
  have ha : weight a = 4 := by omega
  obtain ⟨b, hB, Hb1, Hb0⟩ := select_split rows sep a (by omega)
  have wb := weights b hB
  have ab := even a b hA hB
  have pa := count_partition a b
  have pb := count_partition b a
  have pnb := count_partition (~~~b) a
  have cb := complement_weight b
  rw [BitVec.and_comm b a] at pb
  rw [BitVec.and_comm (~~~b) a] at pnb
  have hb : weight b = 4 := by omega
  have hab : weight (a &&& b) = 2 := by omega
  obtain ⟨c, hC, Hc1, Hc0⟩ := select_split rows sep (a &&& b) (by omega)
  have wc := weights c hC
  have cc := complement_weight c
  have pc := count_partition c (a &&& b)
  have pnc := count_partition (~~~c) (a &&& b)
  rw [BitVec.and_comm c (a &&& b)] at pc
  rw [BitVec.and_comm (~~~c) (a &&& b)] at pnc
  have hc : weight c = 4 := by omega
  exact ⟨a, b, c, hA, hB, hC,
    tally a b c ha hb hc hab (even a c hA hC) (even b c hB hC) Hc1 Hc0⟩

theorem select_chart (rows : Row → Prop)
    (weights : ∀ r, rows r → weight r = 0 ∨ weight r = 4 ∨ weight r = 8)
    (even : ∀ r s, rows r → rows s → weight (r &&& s) % 2 = 0)
    (sep : ∀ i j : Coord, i ≠ j → ∃ r, rows r ∧ bit r i ≠ bit r j) :
    ∃ a b c, rows a ∧ rows b ∧ rows c ∧
      ∀ i j : Coord, bit a i = bit a j → bit b i = bit b j → bit c i = bit c j → i = j := by
  obtain ⟨a,b,c,hA,hB,hC,each⟩ := select_chart_cells rows weights even sep
  refine ⟨a, b, c, hA, hB, hC, ?_⟩
  intro i j ea eb ec
  apply unique_of_one _ (each (bit a i) (bit b i) (bit c i)) i j
  · simp only [cell, bit_and, same_bit_on_side, Bool.and_self]
  · rw [ea, eb, ec]
    simp only [cell, bit_and, same_bit_on_side, Bool.and_self]

end LeanProof.SelectRows
