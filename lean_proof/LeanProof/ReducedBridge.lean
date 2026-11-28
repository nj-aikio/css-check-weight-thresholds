import LeanProof.ColumnReduction
import LeanProof.Gluing

namespace LeanProof.ReducedBridge

open Phase
abbrev F := ZMod 2
variable {γ : Type} {n : ℕ}

def bit (a : F) : Bool := decide (a = 1)

theorem bit_injective : Function.Injective bit := by decide
theorem bit_add (a b : F) : bit (a + b) = (bit a ^^ bit b) := by decide +revert
theorem bit_mul (a b : F) : bit (a * b) = (bit a && bit b) := by decide +revert

def row (R : Finset (γ → F)) (i : γ) (p : ↥R) : Bool := bit (p.val i)
def Rows (R : Finset (γ → F)) := Set.range (row R)
def NonzeroRow (R : Finset (γ → F)) := {i : γ // ∃ p : ↥R, row R i p = true}
def nzRow (R : Finset (γ → F)) (g : NonzeroRow R) := row R g.val
def redSpan (R : Finset (γ → F)) := Gluing.Span (Set.range (nzRow R))
noncomputable def coords (R : Finset (γ → F)) : List (↥R) := (Finset.univ : Finset (↥R)).toList

theorem coords_nodup (R : Finset (γ → F)) : (coords R).Nodup := Finset.nodup_toList _
theorem coords_cover (R : Finset (γ → F)) (p : ↥R) : p ∈ coords R := by simp [coords]

theorem weight_count (R : Finset (γ → F)) (w : Phase.Word (↥R)) :
    Phase.weight w (coords R) = (Finset.univ.filter (fun p => w p = true)).card := by
  classical
  unfold Phase.weight
  rw [← List.toFinset_card_of_nodup ((coords_nodup R).filter _)]
  congr 1
  ext p
  simp [coords_cover]

theorem weight_parity (R : Finset (γ → F)) (f : (γ → F) → F) :
    (Phase.weight (fun p : ↥R => bit (f p.val)) (coords R) : F) = ∑ p ∈ R, f p := by
  classical
  rw [weight_count, ← Finset.sum_coe_sort]
  have eq : (∑ p : ↥R, f p.val) = ∑ p : ↥R, (if bit (f p.val) then 1 else 0 : F) := by
    apply Finset.sum_congr rfl
    intro p _
    rcases _root_.Aligned.binary_cases (f p.val) with h|h <;> simp [h,bit]
  rw [eq, ← Finset.sum_filter]
  simp

noncomputable abbrev labels (gen : γ → CSS.Word n) (A : Finset (Fin n)) :=
  _root_.Aligned.reducedColumns A (_root_.Aligned.column gen)

theorem hits (gen : γ → CSS.Word n) (A : Finset (Fin n)) (p : ↥(labels gen A)) :
    ∃ g, nzRow (labels gen A) g p = true := by
  classical
  have hn : p.val ≠ 0 := (Finset.mem_filter.mp p.property).2.1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hb : p.val i = 1 := (_root_.Aligned.binary_cases _).resolve_left hi
  have h : row (labels gen A) i p = true := by simp [row,bit,hb]
  exact ⟨⟨i,p,h⟩,h⟩

theorem separates (R : Finset (γ → F)) (p q : ↥R) (hpq : p ≠ q) :
    ∃ g, nzRow R g p ≠ nzRow R g q := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h => hpq (Subtype.ext h))
  have ne : row R i p ≠ row R i q := fun h => hi (bit_injective h)
  cases h : row R i p with
  | true => exact ⟨⟨i,p,h⟩,ne⟩
  | false =>
    have hq : row R i q = true := by cases h' : row R i q <;> simp_all
    exact ⟨⟨i,q,hq⟩,ne⟩

private theorem has_rep (gen : γ → CSS.Word n) (A : Finset (Fin n)) (p : ↥(labels gen A)) :
    ∃ j ∈ A, _root_.Aligned.column gen j = p.val := by
  classical
  exact Finset.mem_image.mp (Finset.mem_filter.mp p.property).1

noncomputable def rep (gen : γ → CSS.Word n) (A : Finset (Fin n)) (p : ↥(labels gen A)) :=
  (has_rep gen A p).choose

theorem rep_spec (gen : γ → CSS.Word n) (A : Finset (Fin n)) (p : ↥(labels gen A)) :
    _root_.Aligned.column gen (rep gen A p) = p.val := (has_rep gen A p).choose_spec.2

noncomputable def trace (gen : γ → CSS.Word n) (A : Finset (Fin n)) (x : CSS.Word n)
    (p : ↥(labels gen A)) := bit (x (rep gen A p))

theorem trace_row (gen : γ → CSS.Word n) (A : Finset (Fin n)) (i : γ) :
    trace gen A (gen i) = row (labels gen A) i := by
  funext p
  exact congrArg bit (congrFun (rep_spec gen A p) i)

theorem lift_stabilizer (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    {s : Phase.Word (↥(labels gen A))} (hs : redSpan (labels gen A) s) :
    ∃ w ∈ C.S, trace gen A w = s := by
  induction hs with
  | zero => exact ⟨0, C.S.zero_mem, rfl⟩
  | generator h =>
    obtain ⟨g,rfl⟩ := h
    exact ⟨gen g.val, span ▸ Submodule.subset_span ⟨g.val,rfl⟩, trace_row gen A _⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := jh
    exact ⟨a+b,C.S.add_mem ha hb,funext (fun p => bit_add _ _)⟩

theorem trace_relation (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (hd : CSS.ZDistanceAtLeast C 4) {x : CSS.Word n} (hx : x ∈ C.V)
    (p q r : ↥(labels gen A)) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (rel : ∀ g, nzRow (labels gen A) g r =
      (nzRow (labels gen A) g p ^^ nzRow (labels gen A) g q)) :
    trace gen A x r = (trace gen A x p ^^ trace gen A x q) := by
  classical
  let R := labels gen A
  have allRows (i : γ) : row R i r = (row R i p ^^ row R i q) := by
    by_cases h : ∃ u, row R i u = true
    · exact rel ⟨i,h⟩
    · have zero (u : ↥R) : row R i u = false := by
        cases hh : row R i u
        · rfl
        · exact False.elim (h ⟨u,hh⟩)
      rw [zero,zero,zero]
      rfl
  let j := rep gen A
  have inj : Function.Injective j := by
    intro a b eq
    apply Subtype.ext
    exact (rep_spec gen A a).symm.trans ((congrArg (_root_.Aligned.column gen) eq).trans (rep_spec gen A b))
  have jpq := inj.ne hpq
  have jpr := inj.ne hpr
  have jqr := inj.ne hqr
  let T : Finset (Fin n) := {j p,j q,j r}
  have sumT (v : CSS.Word n) : ∑ a ∈ T, v a = v (j p) + v (j q) + v (j r) := by
    simp [T,jpq,jpr,jqr,add_assoc]
  have test (g : γ) : ∑ a ∈ T, gen g a = 0 := by
    rw [sumT]
    have eq := allRows g
    change bit (r.val g) = (bit (p.val g) ^^ bit (q.val g)) at eq
    rw [← bit_add] at eq
    have phys (u : ↥R) : gen g (j u) = u.val g := congrFun (rep_spec gen A u) g
    rw [phys,phys,phys,bit_injective eq,CharTwo.add_self_eq_zero]
  have h := CSS.short_check_column_relation hd gen span T
    (by simp [T,jpq,jpr,jqr]) test x hx
  rw [sumT] at h
  have eq : x (j r) = x (j p) + x (j q) := by
    simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_right h
  change bit (x (j r)) = (bit (x (j p)) ^^ bit (x (j q)))
  rw [eq,bit_add]

/-- Equality of the actual physical triple moment with the parity of the three
    Boolean normalizer traces on the odd nonzero column classes. -/
theorem trace_triple (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (hd : CSS.ZDistanceAtLeast C 4) {x y z : CSS.Word n}
    (hx : x ∈ C.V) (hy : y ∈ C.V) (hz : z ∈ C.V) :
    (Phase.weight (fun p => trace gen A x p && (trace gen A y p && trace gen A z p))
      (coords (labels gen A)) : F) = ∑ j ∈ A, x j * y j * z j := by
  let d : _root_.Aligned.DistanceGE gen (C.V : Set _) 4 := CSS.short_check_column_relation hd gen span
  obtain ⟨f,hf0,hf⟩ := _root_.Aligned.factors_through_columns d (by decide) hx
  obtain ⟨g,_,hg⟩ := _root_.Aligned.factors_through_columns d (by decide) hy
  obtain ⟨h,_,hh⟩ := _root_.Aligned.factors_through_columns d (by decide) hz
  let v := fun p => f p * (g p * h p)
  have pull (p : ↥(labels gen A)) : (trace gen A x p && (trace gen A y p && trace gen A z p)) = bit (v p.val) := by
    unfold trace
    rw [← hf (rep gen A p), ← hg (rep gen A p), ← hh (rep gen A p), rep_spec]
    simp only [v,bit_mul]
  simp_rw [pull]
  rw [weight_parity, ← _root_.Aligned.sum_reduced A (_root_.Aligned.column gen) v (by simp [v,hf0])]
  exact Finset.sum_congr rfl (fun j _ => by simp [v,hf,hg,hh,mul_assoc])

theorem trace_mixed (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (hd : CSS.ZDistanceAtLeast C 4) {x : CSS.Word n} (hx : x ∈ C.V)
    (derivative : ∀ s ∈ C.S, ∀ y ∈ C.V, ∀ z ∈ C.V, ∑ j ∈ A, s j * y j * z j = 0)
    (s t : Phase.Word (↥(labels gen A))) (hs : redSpan (labels gen A) s)
    (ht : redSpan (labels gen A) t) :
    Phase.weight (fun p => trace gen A x p && (s p && t p)) (coords (labels gen A)) % 2 = 0 := by
  obtain ⟨a,ha,rfl⟩ := lift_stabilizer C gen span A hs
  obtain ⟨b,hb,rfl⟩ := lift_stabilizer C gen span A ht
  have eq := trace_triple C gen span A hd hx (C.stabilizers_le ha) (C.stabilizers_le hb)
  have zero := derivative a ha x hx b (C.stabilizers_le hb)
  simp_rw [mul_comm (a _) (x _)] at zero
  rw [zero] at eq
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp eq)

theorem extend_derivative (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (rows : ∀ i, ∀ y ∈ C.V, ∀ z ∈ C.V, ∑ j ∈ A, gen i j * y j * z j = 0) :
    ∀ s ∈ C.S, ∀ y ∈ C.V, ∀ z ∈ C.V, ∑ j ∈ A, s j * y j * z j = 0 := by
  intro s hs y hy z hz
  rw [span] at hs
  induction hs using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    exact rows i y hy z hz
  | zero => simp
  | add a b _ _ ia ib => simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ia,ib,add_zero]
  | smul r a _ ia =>
    rcases _root_.Aligned.binary_cases r with rfl|rfl <;> simp [ia]

/-- Once one normalizer has a stabilizer trace, the physical mixed derivative
    for that stabilizer gives vanishing on the original active coordinates. -/
theorem physical_vanishing_of_pin (C : CSS.Code n) (gen : γ → CSS.Word n)
    (span : C.S = Submodule.span F (Set.range gen)) (A : Finset (Fin n))
    (hd : CSS.ZDistanceAtLeast C 4) {x y z : CSS.Word n}
    (hx : x ∈ C.V) (hy : y ∈ C.V) (hz : z ∈ C.V)
    (derivative : ∀ s ∈ C.S, ∀ b ∈ C.V, ∀ c ∈ C.V, ∑ j ∈ A, s j * b j * c j = 0)
    (pin : redSpan (labels gen A) (trace gen A x)) : ∑ j ∈ A, x j * y j * z j = 0 := by
  obtain ⟨s,hs,agree⟩ := lift_stabilizer C gen span A pin
  rw [← trace_triple C gen span A hd hx hy hz, ← agree,
    trace_triple C gen span A hd (C.stabilizers_le hs) hy hz]
  exact derivative s hs y hy z hz

end LeanProof.ReducedBridge
