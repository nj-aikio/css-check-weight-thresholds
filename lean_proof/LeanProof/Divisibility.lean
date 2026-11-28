import LeanProof.GeometryOverlap
import LeanProof.Gluing

namespace LeanProof.Divisibility
open Phase GeometryOverlap Gluing
variable {ι : Type}

def rowSpace (rows : Word ι → Prop) : BinarySpace ι where
  mem := Span rows
  zero_mem := .zero
  add_mem := .add

private theorem meet_add (a x y : Word ι) :
    meet a (add x y) = add (meet a x) (meet a y) := by
  funext j
  cases h : a j <;> simp [meet, add, h]

private theorem reorder (a x y : Word ι) :
    meet (meet a x) (meet a y) = meet (meet a x) y := by
  funext j
  simp [meet, Bool.and_left_comm, Bool.and_comm]

private theorem wt_zero (coords : List ι) : weight zero coords = 0 := by
  simp [weight, zero]

private theorem pair_zero_left (a : Word ι) : meet a zero = zero := by
  funext j
  simp [meet, zero]

private theorem extend_pairs (coords : List ι) (rows : Word ι → Prop) (a : Word ι)
    (init : ∀ r, rows r → weight (meet a r) coords % 4 = 0)
    (triples : ∀ x y, Span rows x → Span rows y → weight (meet (meet a x) y) coords % 2 = 0)
    {s : Word ι} (hs : Span rows s) : weight (meet a s) coords % 4 = 0 := by
  induction hs with
  | zero => simp [pair_zero_left, wt_zero]
  | generator hr => exact init _ hr
  | @add x y hx hy ih jh =>
    have hw := weight_xor coords (meet a x) (meet a y)
    rw [← meet_add, reorder] at hw
    have ht := triples x y hx hy
    omega

/-- The level-three divisibility test for a binary row span. General triples
are available from the derivative identity in the application. -/
theorem triply_even_of_overlap_tests (coords : List ι) (rows : Word ι → Prop)
    (oct : ∀ r, rows r → weight r coords % 8 = 0)
    (pairs : ∀ r s, rows r → rows s → weight (meet r s) coords % 4 = 0)
    (triples : ∀ x y z, Span rows x → Span rows y → Span rows z →
      weight (meet (meet x y) z) coords % 2 = 0) :
    TriplyEven coords (rowSpace rows) := by
  have gc (r) (hr : rows r) (x) (hx : Span rows x) :
      weight (meet r x) coords % 4 = 0 :=
    extend_pairs coords rows r (fun s hs => pairs r s hr hs)
      (fun s t hs ht => triples r s t (.generator hr) hs ht) hx
  have cc (x y) (hx : Span rows x) (hy : Span rows y) :
      weight (meet x y) coords % 4 = 0 := by
    apply extend_pairs coords rows x _ (fun s t hs ht => triples x s t hx hs ht) hy
    intro r hr
    have eq : meet x r = meet r x := by funext j; exact Bool.and_comm ..
    simpa only [eq] using gc r hr x hx
  intro x hx
  change Span rows x at hx
  induction hx with
  | zero => simp [wt_zero]
  | generator hr => exact oct _ hr
  | @add x y hx hy ih jh =>
    have hw := weight_xor coords x y
    have hp := cc x y hx hy
    omega

/-- Testing inner products with the generators suffices for the whole span. -/
theorem even_on_span (coords : List ι) (rows : Word ι → Prop) (a : Word ι)
    (init : ∀ r, rows r → weight (meet a r) coords % 2 = 0)
    {s : Word ι} (hs : Span rows s) : weight (meet a s) coords % 2 = 0 := by
  induction hs with
  | zero => simp [pair_zero_left, wt_zero]
  | generator hr => exact init _ hr
  | @add x y hx hy ih jh =>
    have hw := weight_xor coords (meet a x) (meet a y)
    rw [← meet_add] at hw
    omega

theorem meet_swap (a b c : Word ι) : meet (meet a b) c = meet (meet a c) b := by
  funext j
  simp [meet, Bool.and_left_comm, Bool.and_comm]

theorem meet_cycle (a b c : Word ι) : meet (meet a b) c = meet (meet b c) a := by
  funext j
  simp [meet, Bool.and_left_comm, Bool.and_comm]

theorem triple_on_span (coords : List ι) (rows : Word ι → Prop)
    (basic : ∀ x y z, rows x → rows y → rows z →
      weight (meet (meet x y) z) coords % 2 = 0)
    (a b c : Word ι) (ha : Span rows a) (hb : Span rows b) (hc : Span rows c) :
    weight (meet (meet a b) c) coords % 2 = 0 := by
  apply even_on_span coords rows _ _ hc
  intro z hz
  rw [meet_swap]
  apply even_on_span coords rows _ _ hb
  intro y hy
  rw [meet_cycle]
  apply even_on_span coords rows _ _ ha
  intro x hx
  exact basic z y x hz hy hx

theorem ward_test (coords : List ι) (rows : Word ι → Prop)
    (oct : ∀ r, rows r → weight r coords % 8 = 0)
    (pairs : ∀ r s, rows r → rows s → weight (meet r s) coords % 4 = 0)
    (triples : ∀ r s t, rows r → rows s → rows t → weight (meet (meet r s) t) coords % 2 = 0) :
    TriplyEven coords (rowSpace rows) :=
  triply_even_of_overlap_tests coords rows oct pairs (triple_on_span coords rows triples)

end LeanProof.Divisibility
