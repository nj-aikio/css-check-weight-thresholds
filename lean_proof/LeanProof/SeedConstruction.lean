import LeanProof.SelectRows
import LeanProof.GeometryOverlap
import LeanProof.OctadSeed

namespace LeanProof.SeedConstruction

open Phase (Word BinarySpace)
open GeometryOverlap (meet)
open OctadSeed (Counts)

def pattern (e a b c : Word ι) (d i j k : Bool) (x : ι) : Bool :=
  (e x == d) && (a x == i) && (b x == j) && (c x == k)

private def triple (a b c : Word ι) (i j k : Bool) (x : ι) : Bool :=
  (a x == i) && (b x == j) && (c x == k)

private def hist (xs : List ι) (a b c : Word ι) : Counts :=
  let h := fun i j k => xs.countP (triple a b c i j k)
  ⟨h false false false, h false false true, h false true false, h false true true,
   h true false false, h true false true, h true true false, h true true true⟩

private theorem margins (xs : List ι) (a b c : Word ι) :
    let h := hist xs a b c
    h.a = xs.countP a ∧ h.b = xs.countP b ∧ h.c = xs.countP c ∧
    h.ab = xs.countP (meet a b) ∧ h.ac = xs.countP (meet a c) ∧
    h.bc = xs.countP (meet b c) ∧ h.n111 = xs.countP (meet (meet a b) c) := by
  induction xs with
  | nil => simp [hist, Counts.a, Counts.b, Counts.c, Counts.ab, Counts.ac, Counts.bc]
  | cons x xs ih =>
    simp only [hist, Counts.a, Counts.b, Counts.c, Counts.ab, Counts.ac, Counts.bc,
      List.countP_cons, triple, meet] at *
    rcases Bool.eq_false_or_eq_true (a x) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b x) with hb | hb <;>
      rcases Bool.eq_false_or_eq_true (c x) with hc | hc <;> simp [ha,hb,hc] <;> omega

private def pack (f : Fin 8 → Bool) : BitVec 8 :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

private theorem bit_pack (f : Fin 8 → Bool) (i : Fin 8) : SelectRows.bit (pack f) i = f i := by
  simp only [SelectRows.bit, pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]

private theorem bit_cell (a b c : SelectRows.Row) (i j k : Bool) (x : Fin 8) :
    SelectRows.bit (SelectRows.cell a b c i j k) x =
    triple (SelectRows.bit a) (SelectRows.bit b) (SelectRows.bit c) i j k x := by
  have side (r : SelectRows.Row) (u : Bool) :
      SelectRows.bit (SelectRows.side r u) x = (SelectRows.bit r x == u) := by
    cases u <;> simp [SelectRows.side, SelectRows.bit, x.isLt]
  have band (u v : SelectRows.Row) : SelectRows.bit (u &&& v) x =
      (SelectRows.bit u x && SelectRows.bit v x) := by simp [SelectRows.bit]
  simp only [SelectRows.cell, band, side, triple]

private def pick (ys : List ι) (h : ys.length = 8) (i : Fin 8) : ι :=
  ys[i.val]'(by omega)

private theorem map_pick (ys : List ι) (h : ys.length = 8) :
    SelectRows.coords.map (pick ys h) = ys := by
  apply List.ext_getElem
  · simp [SelectRows.coords, h]
  · intro i h₁ h₂
    simp only [List.getElem_map, SelectRows.coords, List.getElem_ofFn, id_eq, pick]

private theorem pick_inj (ys : List ι) (h : ys.length = 8) (hn : ys.Nodup)
    (i j : Fin 8) (hij : i ≠ j) : pick ys h i ≠ pick ys h j := by
  have hi := i.isLt
  have hj := j.isLt
  have he : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
  by_cases lt : i.val < j.val
  · exact List.pairwise_iff_getElem.mp hn _ _ (by omega) (by omega) lt
  · exact Ne.symm (List.pairwise_iff_getElem.mp hn _ _ (by omega) (by omega) (by omega : j.val < i.val))

private theorem restrict_weight (ys : List ι) (h : ys.length = 8)
    (r : BitVec 8) (f : Word ι) (agree : ∀ i, SelectRows.bit r i = f (pick ys h i)) :
    SelectRows.weight r = ys.countP f := by
  calc
    _ = SelectRows.coords.countP (f ∘ pick ys h) :=
      congrArg (fun g => SelectRows.coords.countP g) (funext agree)
    _ = (SelectRows.coords.map (pick ys h)).countP f := List.countP_map.symm
    _ = _ := by rw [map_pick ys h]

private theorem on_octad (xs : List ι) (nodup : xs.Nodup) (S : BinarySpace ι)
    (div : GeometryOverlap.TriplyEven xs S) (g : κ → Word ι)
    (mem : ∀ i, S.mem (g i)) (oct : ∀ i, Phase.weight (g i) xs = 8)
    (separates : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, g i x ≠ g i y) (e : κ) :
    ∃ a b c : κ, ∀ i j k, (xs.filter (g e)).countP (triple (g a) (g b) (g c) i j k) = 1 := by
  let ys := xs.filter (g e)
  have hy : ys.length = 8 := oct e
  let read := pick ys hy
  let row := fun t => pack (g t ∘ read)
  let rows := fun r => ∃ t, row t = r
  have on (f : Word ι) : ys.countP f = Phase.weight (meet (g e) f) xs := by
    simp only [ys, List.countP_filter, Phase.weight, ← List.countP_eq_length_filter]
    apply congrArg (fun f => xs.countP f)
    funext x
    exact Bool.and_comm _ _
  have rb (t : κ) (i : Fin 8) : SelectRows.bit (row t) i = g t (read i) := bit_pack _ _
  have wt (t : κ) : SelectRows.weight (row t) = Phase.weight (meet (g e) (g t)) xs :=
    (restrict_weight ys hy _ _ (rb t)).trans (on _)
  have ww : ∀ r, rows r → SelectRows.weight r = 0 ∨ SelectRows.weight r = 4 ∨
      SelectRows.weight r = 8 := by
    rintro _ ⟨t,rfl⟩
    rw [wt]
    exact GeometryOverlap.octad_overlap div (mem e) (mem t) (oct e)
  have even : ∀ r s, rows r → rows s → SelectRows.weight (r &&& s) % 2 = 0 := by
    rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩
    have hh : SelectRows.weight (row t &&& row u) = ys.countP (meet (g t) (g u)) :=
      restrict_weight ys hy _ _ (fun i => by
        have hbits : SelectRows.bit (row t &&& row u) i =
            (SelectRows.bit (row t) i && SelectRows.bit (row u) i) := by simp [SelectRows.bit]
        rw [hbits, rb, rb]
        rfl)
    rw [hh, on]
    rw [show meet (g e) (meet (g t) (g u)) = meet (meet (g e) (g t)) (g u)
      from funext (fun x => (Bool.and_assoc _ _ _).symm)]
    exact GeometryOverlap.triple_divisibility div (mem e) (mem t) (mem u)
  have sep : ∀ i j : Fin 8, i ≠ j → ∃ r, rows r ∧ SelectRows.bit r i ≠ SelectRows.bit r j := by
    intro i j hij
    have belongs (k : Fin 8) : read k ∈ xs := (List.mem_filter.mp
      (show read k ∈ ys from List.getElem_mem ..)).1
    obtain ⟨t,ht⟩ := separates _ (belongs i) _ (belongs j)
      (pick_inj ys hy (nodup.filter _) i j hij)
    exact ⟨row t, ⟨t,rfl⟩, by simpa only [rb] using ht⟩
  obtain ⟨_,_,_,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,ch⟩ := SelectRows.select_chart_cells rows ww even sep
  refine ⟨a,b,c,?_⟩
  intro i j k
  exact (restrict_weight ys hy _ _ (fun x => by
    rw [bit_cell (row a) (row b) (row c) i j k]
    simp only [triple, rb]
    rfl) ).symm.trans (ch i j k)

private def entry (h : Counts) : Bool → Bool → Bool → Nat
  | false, false, false => h.n000
  | false, false, true  => h.n001
  | false, true, false  => h.n010
  | false, true, true   => h.n011
  | true, false, false  => h.n100
  | true, false, true   => h.n101
  | true, true, false   => h.n110
  | true, true, true    => h.n111

private theorem entry_hist (xs : List ι) (a b c : Word ι) (i j k : Bool) :
    entry (hist xs a b c) i j k = xs.countP (triple a b c i j k) := by
  cases i <;> cases j <;> cases k <;> rfl

/-- Four actual generator octads have each nonzero four-bit column exactly
once. Their restrictions to those fifteen coordinates are the four standard
simplex rows. Zero-pattern coordinates can occur outside the seed. -/
theorem simplex_seed_exists (xs : List ι) (nodup : xs.Nodup) (S : BinarySpace ι)
    (div : GeometryOverlap.TriplyEven xs S) (g : κ → Word ι)
    (mem : ∀ i, S.mem (g i)) (oct : ∀ i, Phase.weight (g i) xs = 8)
    (separates : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∃ i, g i x ≠ g i y) (e : κ) :
    ∃ a b c : κ, ∀ d i j k : Bool, (d = true ∨ i = true ∨ j = true ∨ k = true) →
      (xs.filter (pattern (g e) (g a) (g b) (g c) d i j k)).length = 1 := by
  obtain ⟨a,b,c,inside_chart⟩ := on_octad xs nodup S div g mem oct separates e
  let ys := xs.filter (g e)
  let zs := xs.filter (fun x => !g e x)
  let inside := hist ys (g a) (g b) (g c)
  let outside := hist zs (g a) (g b) (g c)
  have hi : inside = Counts.simplexTail 1 := by
    simp only [inside, hist, ys, inside_chart, Counts.simplexTail]
  have split (f : Word ι) : ys.countP f + zs.countP f = Phase.weight f xs := by
    simpa only [Phase.weight, ← List.countP_eq_length_filter] using
      (List.countP_eq_countP_filter_add xs f (g e)).symm
  obtain ⟨ia,ib,ic,iab,iac,ibc,it⟩ := margins ys (g a) (g b) (g c)
  obtain ⟨oa,ob,oc,oab,oac,obc,ot⟩ := margins zs (g a) (g b) (g c)
  have combine {x y X Y : Nat} (h : x = X) (h' : y = Y) : x + y = X + Y := by omega
  have ho : outside = Counts.simplexTail outside.n000 := by
    apply OctadSeed.simplex_seed inside outside hi
    · exact (combine ia oa).trans ((split _).trans (oct a))
    · exact (combine ib ob).trans ((split _).trans (oct b))
    · exact (combine ic oc).trans ((split _).trans (oct c))
    · rw [(combine iab oab).trans (split _)]
      exact GeometryOverlap.pair_divisibility div (mem a) (mem b)
    · rw [(combine iac oac).trans (split _)]
      exact GeometryOverlap.pair_divisibility div (mem a) (mem c)
    · rw [(combine ibc obc).trans (split _)]
      exact GeometryOverlap.pair_divisibility div (mem b) (mem c)
    · rw [(combine it ot).trans (split _)]
      exact GeometryOverlap.triple_divisibility div (mem a) (mem b) (mem c)
  refine ⟨a,b,c,?_⟩
  intro d i j k nz
  have cnt : (xs.filter (pattern (g e) (g a) (g b) (g c) d i j k)).length =
      (xs.filter (fun x => g e x == d)).countP (triple (g a) (g b) (g c) i j k) := by
    simp only [← List.countP_eq_length_filter, List.countP_filter]
    apply congrArg (fun f => xs.countP f)
    funext x
    simp [pattern, triple, Bool.and_left_comm, Bool.and_comm]
  rw [cnt]
  cases d with
  | true =>
    simpa using inside_chart i j k
  | false =>
    have eq : (xs.filter (fun x => g e x == false)).countP (triple (g a) (g b) (g c) i j k) =
        entry outside i j k := by
      have neg : ∀ b : Bool, (b == false) = !b := by decide
      simpa only [outside, zs, neg] using (entry_hist zs (g a) (g b) (g c) i j k).symm
    rw [eq, ho]
    cases i <;> cases j <;> cases k <;> first | rfl | simp at nz

abbrev Label := Bool × Bool × Bool × Bool
abbrev NonzeroLabel := {p : Label // p ≠ (false, false, false, false)}

def label (e a b c : Word ι) (x : ι) : Label := (e x, a x, b x, c x)

/-- The inverse coordinate map from the fifteen nonzero labels. Its two inverse
laws are given on the union of the four row supports in the supplied list. -/
theorem seed_coordinates (xs : List ι) (e a b c : Word ι)
    (unitCounts : ∀ d i j k : Bool, (d = true ∨ i = true ∨ j = true ∨ k = true) →
      (xs.filter (pattern e a b c d i j k)).length = 1) :
    ∃ point : NonzeroLabel → ι, ∀ p,
      point p ∈ xs ∧ label e a b c (point p) = p.val ∧
      ∀ x ∈ xs, label e a b c x = p.val → x = point p := by
  have unique (p : NonzeroLabel) : ∃ v, v ∈ xs ∧ label e a b c v = p.val ∧
      ∀ x ∈ xs, label e a b c x = p.val → x = v := by
    rcases p with ⟨⟨d, i, j, k⟩, hn⟩
    have nz : d = true ∨ i = true ∨ j = true ∨ k = true := by
      cases d <;> cases i <;> cases j <;> cases k <;> simp_all
    obtain ⟨v,hv⟩ := List.length_eq_one_iff.mp (unitCounts d i j k nz)
    have test (x : ι) : pattern e a b c d i j k x = true ↔
        label e a b c x = (d, i, j, k) := by
      simp [pattern, label, and_assoc]
    have member : v ∈ xs.filter (pattern e a b c d i j k) := by simp [hv]
    obtain ⟨vin, lab⟩ := List.mem_filter.mp member
    refine ⟨v, vin, (test v).mp lab, ?_⟩
    intro x xin hx
    have found : x ∈ xs.filter (pattern e a b c d i j k) :=
      List.mem_filter.mpr ⟨xin, (test x).mpr hx⟩
    simpa [hv] using found
  exact ⟨fun p => Classical.choose (unique p), fun p => Classical.choose_spec (unique p)⟩

end LeanProof.SeedConstruction
