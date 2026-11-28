import Std

/-! Kernel checks on the signed-S certificate for the 3-by-3 toric honeycomb.
Bit i of a mask is physical site i in the replay's A,B interleaving. Bits
0 through 6 of the coefficient vector specify stabilizers, and bits 7
through 10 specify logical X representatives. -/
namespace LeanProof.Honeycomb

abbrev Mask := BitVec 18
abbrev Coeff := BitVec 11

def faces : List Mask := [3171,462,1848,202944,29568,118272,143409,57351,229404]
def generators : List Mask :=
  [3171,462,1782,201301,29262,110637,37449,165889,17666,85252,49416]
def checkBasis := generators.take 7

def combine (rows : List Mask) (c : Coeff) : Mask :=
  (rows.zipIdx).foldl (fun a (r,i) => if c.getLsbD i then a ^^^ r else a) 0
def encode := combine generators

def overlap (a b : Mask) := (a &&& b).cpop.toNat % 2
def sign (i : Fin 18) : Int := if i.val % 2 = 0 then 1 else -1
def score (sg : Fin 18 → Int) (x : Mask) : List (Fin 18) → Int
  | [] => 0
  | i :: is => (if x.getLsbD i.val then sg i else 0) + score sg x is
def sites := List.finRange 18
def signedPhase (x : Mask) := score sign x sites
def Normal (x : Mask) := ∀ i : Fin 9, score (fun _ => 1) (x &&& faces[i.val]!) sites % 2 = 0

def column (i : Fin 18) : BitVec 9 :=
  faces.zipIdx.foldl (fun a (r,k) => if r.getLsbD i.val then a ^^^ (1 <<< k) else a) 0
def syndrome (errorSites : List (Fin 18)) : BitVec 9 :=
  errorSites.foldr (fun i s => column i ^^^ s) 0
def colorParity (s : BitVec 9) :=
  s.getLsbD 0 ^^ s.getLsbD 4 ^^ s.getLsbD 8

theorem column_separation :
    (∀ i : Fin 18, colorParity (column i) = true) ∧
    (∀ i j : Fin 18, column i = column j → i = j) := by decide

private theorem color_xor (a b : BitVec 9) :
    colorParity (a ^^^ b) = (colorParity a ^^ colorParity b) := by
  simp only [colorParity,BitVec.getLsbD_xor]
  simp only [Bool.xor_assoc, Bool.xor_left_comm]

/-- Every nonempty error on at most three distinct sites has nonzero X-check
syndrome. The Z-check syndrome is identical because the two matrices agree. -/
theorem detects_short_errors (sites : List (Fin 18)) (distinct : sites.Nodup)
    (nonempty : sites ≠ []) (small : sites.length ≤ 3) : syndrome sites ≠ 0 := by
  cases sites with
  | nil => contradiction
  | cons i sites =>
    cases sites with
    | nil =>
      intro h
      have eq := congrArg colorParity h
      simp [syndrome,column_separation.1] at eq
      exact Bool.noConfusion eq
    | cons j sites =>
      cases sites with
      | nil =>
        have ne : i ≠ j := by simpa using distinct
        intro h
        simp only [syndrome,List.foldr_cons,List.foldr_nil] at h
        have eq := (BitVec.xor_left_inj (column j)).mp
          (show column i ^^^ column j = column j ^^^ column j by simpa using h)
        exact ne (column_separation.2 i j eq)
      | cons k sites =>
        cases sites with
        | nil =>
          intro h
          have eq := congrArg colorParity h
          simp [syndrome,color_xor,column_separation.1] at eq
          exact Bool.noConfusion eq
        | cons x xs => simp at small

theorem face_weights_and_commutation :
    (∀ i : Fin 9, (faces[i.val]!).cpop.toNat = 6) ∧
    (∀ i j : Fin 9, overlap (faces[i.val]!) (faces[j.val]!) = 0) := by decide

theorem faces_generate_stabilizers :
    (∀ i : Fin 9, ∃ c : Fin 128, combine checkBasis (BitVec.ofNat 11 c.val) = faces[i.val]!) ∧
    (∀ i : Fin 7, ∃ c : Fin 512, combine faces (BitVec.ofNat 11 c.val) = checkBasis[i.val]!) := by
  constructor
  · intro i
    refine ⟨([1,2,6,13,18,49,104,80,72] : List (Fin 128))[i.val]!, ?_⟩
    decide +revert
  · intro i
    refine ⟨([1,2,6,15,18,51,124] : List (Fin 512))[i.val]!, ?_⟩
    decide +revert

/-- A right inverse on seven independent rows certifies the check rank.
Both check matrices are the same nine faces. -/
theorem rank_seven_certificate (i j : Fin 7) :
    overlap (checkBasis[i.val]!) (([654,206,78,69,524,717,7] : List Mask)[j.val]!) =
      (if i = j then 1 else 0) := by decide +revert

/-- No nonempty binary combination of the seven spanning checks is zero. -/
theorem check_basis_independent (coeff : Fin 128) :
    combine checkBasis (BitVec.ofNat 11 coeff.val) = 0 ↔ coeff.val = 0 := by decide +revert

private theorem polarization (sg : Fin 18 → Int) (x y : Mask) (is : List (Fin 18)) :
    score sg (x ^^^ y) is = score sg x is + score sg y is - 2 * score sg (x &&& y) is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [score,BitVec.getLsbD_xor,BitVec.getLsbD_and,ih]
    cases x.getLsbD i.val <;> cases y.getLsbD i.val <;> simp <;> omega

private theorem sign_parity (x : Mask) (is : List (Fin 18)) :
    score sign x is % 2 = score (fun _ => 1) x is % 2 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [score,sign]
    cases x.getLsbD i.val <;> split <;> simp_all <;> omega

private theorem and_distrib (x y z : Mask) : (x ^^^ y) &&& z = (x &&& z) ^^^ (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

private theorem face_data (i : Fin 9) : Normal (faces[i.val]!) ∧ signedPhase (faces[i.val]!) = 0 := by
  unfold Normal; decide +revert

theorem normal_add {x y : Mask} (hx : Normal x) (hy : Normal y) : Normal (x ^^^ y) := by
  intro i
  rw [and_distrib, polarization]
  have ha := hx i; have hb := hy i
  omega

/-- The true encoded computational support is the simultaneous zero-check
syndrome space. Uniform signed S is constant on each X-stabilizer coset. -/
theorem phase_on_cosets (x : Mask) (hx : Normal x) (toggles : List (Fin 9)) :
    signedPhase (toggles.foldl (fun y i => y ^^^ faces[i.val]!) x) % 4 = signedPhase x % 4 := by
  induction toggles generalizing x with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons, ih _ (normal_add hx (face_data i).1)]
    unfold signedPhase
    rw [polarization]
    have hz : score sign (faces[i.val]!) sites = 0 := (face_data i).2
    have hp := sign_parity (x &&& faces[i.val]!) sites
    have h := hx i
    omega

theorem signed_phase_nonadditive :
    (signedPhase (encode 0x80) + signedPhase (encode 0x400)) % 4 ≠
      signedPhase (encode 0x80 ^^^ encode 0x400) % 4 := by decide

theorem distance_attained :
    (encode 0x80).cpop.toNat = 4 ∧ (encode 0x400).cpop.toNat = 4 ∧
    overlap (encode 0x80) (encode 0x400) = 1 ∧
    Normal (encode 0x80) ∧ Normal (encode 0x400) := by
  unfold Normal; decide

def supportSites (x : Mask) := sites.filter (fun i => x.getLsbD i.val)

private theorem col_bit (i : Fin 18) (r : Fin 9) :
    (column i).getLsbD r.val = (faces[r.val]!).getLsbD i.val := by decide +revert

private theorem add_bit (b c : Bool) (t : Int) (ht : (b.toNat : Int) = t % 2) :
    ((c ^^ b).toNat : Int) = ((if c then 1 else 0) + t) % 2 := by
  cases b <;> cases c <;> simp at ht ⊢ <;> omega

private theorem syndrome_bit (is : List (Fin 18)) (x : Mask) (r : Fin 9) :
    (((syndrome (is.filter (fun i => x.getLsbD i.val))).getLsbD r.val).toNat : Int) =
      score (fun _ => 1) (x &&& faces[r.val]!) is % 2 := by
  induction is with
  | nil => simp [syndrome,score]
  | cons i is ih =>
    have step (a : Fin 18) (l : List (Fin 18)) : syndrome (a::l) = column a ^^^ syndrome l := rfl
    simp only [score,BitVec.getLsbD_and,List.filter_cons]
    cases h : x.getLsbD i.val <;> simp only [Bool.false_eq_true,↓reduceIte,
      Bool.false_and,Bool.true_and,Int.zero_add,step,BitVec.getLsbD_xor,col_bit]
    · exact ih
    · exact add_bit _ _ _ ih

/-- No nonzero mask of weight below four commutes with all nine faces. -/
theorem distance_lower (x : Mask) (hx : Normal x) (small : (supportSites x).length < 4) : x = 0 := by
  have zeroSyn : syndrome (supportSites x) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have eq := syndrome_bit sites x ⟨i,hi⟩
    rw [hx] at eq
    change (((syndrome (supportSites x)).getLsbD i).toNat : Int) = 0 at eq
    cases h : (syndrome (supportSites x)).getLsbD i <;> simp_all
  have he : supportSites x = [] := by
    apply Classical.byContradiction; intro ne
    have nd : (supportSites x).Nodup := List.Pairwise.filter _ (by decide : sites.Nodup)
    exact detects_short_errors (supportSites x) nd ne (by omega) zeroSyn
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hh := List.filter_eq_nil_iff.mp he ⟨i,hi⟩ (List.mem_finRange _)
  cases hb : x.getLsbD i <;> simp_all

def generate (x : Mask) (toggles : List (Fin 9)) := toggles.foldl (fun y i => y ^^^ faces[i.val]!) x

private theorem generated_orth (w : Mask) (hw : Normal w) (x : Mask)
    (hx : score (fun _ => 1) (x &&& w) sites % 2 = 0) (toggles : List (Fin 9)) :
    score (fun _ => 1) (generate x toggles &&& w) sites % 2 = 0 := by
  induction toggles generalizing x with
  | nil => exact hx
  | cons i is ih =>
    apply ih
    rw [and_distrib,polarization]
    have h := hw i
    rw [BitVec.and_comm w] at h
    omega

/-- A weight-four normalizer anticommutes with another normalizer and therefore
cannot be a stabilizer. Both X- and Z-check families consist of the same faces. -/
theorem distance_upper :
    ∃ x, (supportSites x).length = 4 ∧ Normal x ∧ ∀ t, generate 0 t ≠ x := by
  refine ⟨encode 0x80, by decide, distance_attained.2.2.2.1, ?_⟩
  intro t eq
  have ort := generated_orth (encode 0x400) distance_attained.2.2.2.2 0 (by decide) t
  rw [eq] at ort
  exact (by decide : score (fun _ => 1) (encode 0x80 &&& encode 0x400) sites % 2 ≠ 0) ort

/-- A logical Pauli phase would add modulo four on the normalizer quotient.
The two explicit normalizer strings violate this equality. -/
theorem phase_not_additive_on_normalizers :
    ¬ (∀ x y, Normal x → Normal y → signedPhase (x ^^^ y) % 4 =
        (signedPhase x + signedPhase y) % 4) := by
  intro add
  exact signed_phase_nonadditive (add _ _ distance_attained.2.2.2.1 distance_attained.2.2.2.2).symm

end LeanProof.Honeycomb
