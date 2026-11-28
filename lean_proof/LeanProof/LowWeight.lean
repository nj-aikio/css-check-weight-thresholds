import LeanProof.Geometry

/-! # Low-weight Reed–Muller words are affine flats, at every order

For every dimension `n` and every `k ≤ n`, a nonzero word of `RM(n-k, n)` (in the strict
degree convention of `LeanProof.Geometry`, `RM n (d+1)` with `d + k = n`) whose weight is
below `3 · 2^(k-1)` has weight exactly `2^k`, and its support is closed under the ternary
affine sum `x + y + z`, i.e. it is a `k`-dimensional affine flat.  Through `rm_duality` this
is the local statement needed at every level `m` of the Clifford hierarchy: a nonzero point
set orthogonal to all polynomials of degree at most `m-1` and of size below `3 · 2^(m-1)` is
an `m`-flat (`dual_low_weight`).  The bound is attained by a non-flat for every `m ≥ 2`
(`sharp_threshold`).

The proof is an elementary induction on the Plotkin decomposition `f = (f₀ | f₁)`; it uses
only that the intersection of two flats is a flat, whose size is a power of two.  No appeal
is made to the Kasami–Tokura weight theorem. -/

namespace LeanProof.LowWeight
open LeanProof.Geometry

/-! ## Points of the cube -/

def padd : (n : Nat) → Cube n → Cube n → Cube n
  | 0, _, _ => ()
  | n+1, (b,x), (c,y) => (b ^^ c, padd n x y)

/-- Closure of a support under the ternary affine sum. -/
def TernaryClosed {n : Nat} (f : Word n) : Prop :=
  ∀ x y z, f x = true → f y = true → f z = true → f (padd n x (padd n y z)) = true

theorem padd_cancel : ∀ {n : Nat} (x y : Cube n), padd n x (padd n x y) = y
  | 0, _, _ => rfl
  | n+1, (b,x), (c,y) => by
    simp only [padd]; rw [padd_cancel x y]; cases b <;> cases c <;> rfl

/-- `z` is recovered from `x`, `y` and `x + y + z`. -/
theorem recover_right : ∀ {n : Nat} (x y z : Cube n),
    padd n x (padd n y (padd n x (padd n y z))) = z
  | 0, _, _, _ => rfl
  | n+1, (b,x), (c,y), (d,z) => by
    simp only [padd]; rw [recover_right x y z]; cases b <;> cases c <;> cases d <;> rfl

/-- `y` is recovered from `x`, `z` and `x + y + z`. -/
theorem recover_mid : ∀ {n : Nat} (x y z : Cube n),
    padd n x (padd n (padd n x (padd n y z)) z) = y
  | 0, _, _, _ => rfl
  | n+1, (b,x), (c,y), (d,z) => by
    simp only [padd]; rw [recover_mid x y z]; cases b <;> cases c <;> cases d <;> rfl

/-- `x` is recovered from `y`, `z` and `x + y + z`. -/
theorem recover_left : ∀ {n : Nat} (x y z : Cube n),
    padd n (padd n x (padd n y z)) (padd n y z) = x
  | 0, _, _, _ => rfl
  | n+1, (b,x), (c,y), (d,z) => by
    simp only [padd]; rw [recover_left x y z]; cases b <;> cases c <;> cases d <;> rfl

theorem padd_assoc : ∀ {n : Nat} (x y z : Cube n),
    padd n (padd n x y) z = padd n x (padd n y z)
  | 0, _, _, _ => rfl
  | n+1, (a,x), (b,y), (c,z) => by
    simp only [padd]; rw [padd_assoc x y z]; cases a <;> cases b <;> cases c <;> rfl

theorem padd_swap : ∀ {n : Nat} (a b y : Cube n),
    padd n b (padd n a (padd n a (padd n b y))) = y
  | 0, _, _, _ => rfl
  | n+1, (a,x), (b,y), (c,z) => by
    simp only [padd]; rw [padd_swap x y z]; cases a <;> cases b <;> cases c <;> rfl

/-! ## Weights -/

theorem weight_zero_iff : ∀ {n : Nat} (f : Word n), weight f = 0 ↔ f = zero n
  | 0, f => by
    constructor
    · intro h; funext p; cases p
      change (f ()).toNat = 0 at h
      cases hf : f () <;> simp_all [zero]
    · rintro rfl; rfl
  | n+1, f => by
    change weight (half f false) + weight (half f true) = 0 ↔ _
    rw [Nat.add_eq_zero_iff, weight_zero_iff, weight_zero_iff]
    constructor
    · rintro ⟨h0, h1⟩; funext ⟨b,x⟩
      cases b
      · exact congrFun h0 x
      · exact congrFun h1 x
    · rintro rfl; exact ⟨rfl, rfl⟩

theorem weight_pos {f : Word n} (h : f ≠ zero n) : 1 ≤ weight f := by
  rcases Nat.eq_zero_or_pos (weight f) with h0 | h0
  · exact absurd ((weight_zero_iff f).mp h0) h
  · exact h0

theorem ne_zero_of_true {f : Word n} {x : Cube n} (h : f x = true) : f ≠ zero n := by
  rintro rfl; simp [zero] at h

/-- Weight of a sum: `|u + v| + 2 |u ∩ v| = |u| + |v|`. -/
theorem weight_add : ∀ {n : Nat} (u v : Word n),
    weight (add u v) + 2 * weight (product u v) = weight u + weight v
  | 0, u, v => by
    change (u () ^^ v ()).toNat + 2 * (u () && v ()).toNat = (u ()).toNat + (v ()).toNat
    cases u () <;> cases v () <;> rfl
  | n+1, u, v => by
    have h0 := weight_add (half u false) (half v false)
    have h1 := weight_add (half u true) (half v true)
    change weight (add (half u false) (half v false)) + weight (add (half u true) (half v true))
      + 2 * (weight (product (half u false) (half v false)) +
             weight (product (half u true) (half v true))) =
      (weight (half u false) + weight (half u true)) + (weight (half v false) + weight (half v true))
    omega

theorem weight_constant_true : ∀ (n : Nat), weight (constant n true) = 2 ^ n
  | 0 => rfl
  | n+1 => by
    change weight (constant n true) + weight (constant n true) = _
    rw [weight_constant_true n, Nat.pow_succ]; omega

/-- Translation preserves weight. -/
theorem weight_translate : ∀ {n : Nat} (g : Word n) (v : Cube n),
    weight (fun y => g (padd n v y)) = weight g
  | 0, g, v => rfl
  | n+1, g, (c,v) => by
    change weight (fun y => g (c ^^ false, padd n v y)) + weight (fun y => g (c ^^ true, padd n v y))
      = weight (half g false) + weight (half g true)
    have e0 := weight_translate (half g c) v
    have e1 := weight_translate (half g (!c)) v
    cases c
    · have e0' : weight (fun y => g (false, padd n v y)) = weight (half g false) := e0
      have e1' : weight (fun y => g (true, padd n v y)) = weight (half g true) := e1
      show weight (fun y => g (false, padd n v y)) + weight (fun y => g (true, padd n v y)) = _
      rw [e0', e1']
    · have e0' : weight (fun y => g (true, padd n v y)) = weight (half g true) := e0
      have e1' : weight (fun y => g (false, padd n v y)) = weight (half g false) := e1
      show weight (fun y => g (true, padd n v y)) + weight (fun y => g (false, padd n v y)) = _
      rw [e0', e1']; omega

theorem eq_of_add_eq_zero {u v : Word n} (h : add u v = zero n) : u = v := by
  funext x
  have hx := congrFun h x
  simp only [add, zero] at hx
  cases hu : u x <;> cases hv : v x <;> simp_all

theorem eq_zero_of_halves {f : Word (n+1)} (h0 : half f false = zero n)
    (h1 : half f true = zero n) : f = zero (n+1) := by
  funext ⟨b,x⟩
  cases b
  · exact congrFun h0 x
  · exact congrFun h1 x

/-- A word of weight one has a single point in its support. -/
theorem single_point : ∀ {n : Nat} (f : Word n), weight f = 1 →
    ∀ x y, f x = true → f y = true → x = y
  | 0, _, _, (), (), _, _ => rfl
  | n+1, f, hw, (b,x), (c,y), hx, hy => by
    change weight (half f false) + weight (half f true) = 1 at hw
    have px : half f b x = true := hx
    have py : half f c y = true := hy
    have wb := weight_pos (ne_zero_of_true px)
    have wc := weight_pos (ne_zero_of_true py)
    have hbc : b = c := by
      cases b <;> cases c <;> first | rfl | omega
    subst hbc
    have hone : weight (half f b) = 1 := by cases b <;> omega
    rw [single_point _ hone x y px py]

/-! ## Ternary closure -/

theorem closed_half {f : Word (n+1)} (h : TernaryClosed f) (b : Bool) :
    TernaryClosed (half f b) := by
  intro x y z hx hy hz
  have := h (b,x) (b,y) (b,z) hx hy hz
  simp only [padd] at this
  cases b <;> exact this

theorem closed_product {u v : Word n} (hu : TernaryClosed u) (hv : TernaryClosed v) :
    TernaryClosed (product u v) := by
  intro x y z hx hy hz
  simp only [product, Bool.and_eq_true] at hx hy hz ⊢
  exact ⟨hu _ _ _ hx.1 hy.1 hz.1, hv _ _ _ hx.2 hy.2 hz.2⟩

theorem closed_of_single {f : Word n} (h : weight f = 1) : TernaryClosed f := by
  intro x y z hx hy hz
  rw [single_point f h y x hy hx, single_point f h z x hz hx, padd_cancel]; exact hx

theorem closed_constant (n : Nat) : TernaryClosed (constant n true) := by
  intro _ _ _ _ _ _; rfl

theorem closed_double {g : Word n} (hg : TernaryClosed g) : TernaryClosed (join g g) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ hx hy hz
  have hx' : g x = true := by cases a <;> exact hx
  have hy' : g y = true := by cases b <;> exact hy
  have hz' : g z = true := by cases c <;> exact hz
  have := hg x y z hx' hy' hz'
  simp only [padd, join]; split <;> exact this

theorem closed_join_left {g : Word n} (hg : TernaryClosed g) : TernaryClosed (join g (zero n)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ hx hy hz
  cases a <;> cases b <;> cases c <;> simp_all [join, zero, padd]
  exact hg _ _ _ hx hy hz

theorem closed_join_right {g : Word n} (hg : TernaryClosed g) : TernaryClosed (join (zero n) g) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ hx hy hz
  cases a <;> cases b <;> cases c <;> simp_all [join, zero, padd]
  exact hg _ _ _ hx hy hz

/-- Two disjoint flats whose union is a flat form a flat one dimension up. -/
theorem closed_join_disjoint {u v : Word n} (hu : TernaryClosed u) (hv : TernaryClosed v)
    (hh : TernaryClosed (add u v)) (disj : ∀ x, u x = true → v x = false) :
    TernaryClosed (join u v) := by
  have inh : ∀ x, u x = true → add u v x = true := fun x h => by simp [add, h, disj x h]
  have inh' : ∀ x, v x = true → add u v x = true := fun x h => by
    cases hux : u x
    · simp [add, hux, h]
    · simp [disj x hux] at h
  have split1 : ∀ s, add u v s = true → u s = false → v s = true := fun s h h0 => by
    simpa [add, h0] using h
  have split0 : ∀ s, add u v s = true → v s = false → u s = true := fun s h h1 => by
    cases hs : u s
    · simp [add, hs, h1] at h
    · rfl
  have notu : ∀ s, v s = true → u s = false := fun s h => by
    cases hs : u s
    · rfl
    · simp [disj s hs] at h
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ hx hy hz
  cases a <;> cases b <;> cases c <;> simp only [join, padd] at hx hy hz ⊢ <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true]
  · exact hu _ _ _ hx hy hz
  · -- x, y ∈ u, z ∈ v
    apply split1 _ (hh _ _ _ (inh _ hx) (inh _ hy) (inh' _ hz))
    cases hs : u (padd n x (padd n y z))
    · rfl
    · have := hu _ _ _ hx hy hs; rw [recover_right] at this; simp [disj z this] at hz
  · -- x, z ∈ u, y ∈ v
    apply split1 _ (hh _ _ _ (inh _ hx) (inh' _ hy) (inh _ hz))
    cases hs : u (padd n x (padd n y z))
    · rfl
    · have := hu _ _ _ hx hs hz; rw [recover_mid] at this; simp [disj y this] at hy
  · -- x ∈ u, y, z ∈ v
    apply split0 _ (hh _ _ _ (inh _ hx) (inh' _ hy) (inh' _ hz))
    cases hs : v (padd n x (padd n y z))
    · rfl
    · have := hv _ _ _ hs hy hz; rw [recover_left] at this; simp [disj x hx] at this
  · -- y, z ∈ u, x ∈ v
    apply split1 _ (hh _ _ _ (inh' _ hx) (inh _ hy) (inh _ hz))
    cases hs : u (padd n x (padd n y z))
    · rfl
    · have := hu _ _ _ hs hy hz; rw [recover_left] at this; simp [disj x this] at hx
  · -- y ∈ u, x, z ∈ v
    apply split0 _ (hh _ _ _ (inh' _ hx) (inh _ hy) (inh' _ hz))
    cases hs : v (padd n x (padd n y z))
    · rfl
    · have := hv _ _ _ hx hs hz; rw [recover_mid] at this; simp [disj y hy] at this
  · -- z ∈ u, x, y ∈ v
    apply split0 _ (hh _ _ _ (inh' _ hx) (inh' _ hy) (inh _ hz))
    cases hs : v (padd n x (padd n y z))
    · rfl
    · have := hv _ _ _ hx hy hs; rw [recover_right] at this; simp [disj z hz] at this
  · exact hv _ _ _ hx hy hz

/-- A nonempty ternary-closed support has power-of-two size. -/
theorem closed_weight_pow : ∀ {n : Nat} (f : Word n), TernaryClosed f → f ≠ zero n →
    ∃ j, weight f = 2 ^ j
  | 0, f, _, hne => ⟨0, by
      have := weight_pos hne
      have : weight f ≤ 1 := by change (f ()).toNat ≤ 1; cases f () <;> decide
      omega⟩
  | n+1, f, hc, hne => by
    change ∃ j, weight (half f false) + weight (half f true) = 2 ^ j
    by_cases h0 : half f false = zero n
    · have h1 : half f true ≠ zero n := fun h1 => hne (eq_zero_of_halves h0 h1)
      obtain ⟨j, hj⟩ := closed_weight_pow _ (closed_half hc true) h1
      exact ⟨j, by rw [h0, (weight_zero_iff _).mpr rfl, hj]; omega⟩
    by_cases h1 : half f true = zero n
    · obtain ⟨j, hj⟩ := closed_weight_pow _ (closed_half hc false) h0
      exact ⟨j, by rw [h1, (weight_zero_iff _).mpr rfl, hj, Nat.add_zero]⟩
    obtain ⟨a, ha⟩ : ∃ a, half f false a = true := by
      apply Classical.byContradiction; intro hn; apply h0; funext x
      cases hx : half f false x
      · rfl
      · exact absurd ⟨x, hx⟩ hn
    obtain ⟨b, hb⟩ : ∃ b, half f true b = true := by
      apply Classical.byContradiction; intro hn; apply h1; funext x
      cases hx : half f true x
      · rfl
      · exact absurd ⟨x, hx⟩ hn
    -- the second half is the translate of the first by a + b
    have trans : half f true = fun y => half f false (padd n a (padd n b y)) := by
      funext y
      cases hy : half f true y
      · cases hs : half f false (padd n a (padd n b y))
        · rfl
        · have := hc (true,b) (false,a) (false, padd n a (padd n b y)) hb ha hs
          simp only [padd] at this
          rw [padd_swap] at this
          exact absurd this (by simpa [half] using hy)
      · have := hc (false,a) (true,b) (true,y) ha hb hy
        simp only [padd] at this
        exact this.symm ▸ rfl
    obtain ⟨j, hj⟩ := closed_weight_pow _ (closed_half hc false) h0
    have wt : weight (half f true) = weight (half f false) := by
      rw [trans]
      have := weight_translate (half f false) (padd n a b)
      have e : (fun y => half f false (padd n a (padd n b y))) =
          (fun y => half f false (padd n (padd n a b) y)) := by
        funext y; rw [padd_assoc]
      rw [e, this]
    exact ⟨j+1, by rw [wt, hj, Nat.pow_succ]; omega⟩

/-! ## Minimum weight -/

theorem half_add (u v : Word (n+1)) (b : Bool) : half (add u v) b = add (half u b) (half v b) := rfl

/-- Nonzero words of `RM(d, d+k)` have weight at least `2^k`. -/
theorem min_weight : ∀ {n d k : Nat} (f : Word n), d + k = n → RM n (d+1) f → f ≠ zero n →
    2 ^ k ≤ weight f
  | 0, d, k, f, hdk, _, hne => by
    have hk : k = 0 := by omega
    subst hk; exact weight_pos hne
  | n+1, 0, k, f, hdk, hf, hne => by
    obtain ⟨b, rfl⟩ := constant_rep f hf
    cases b
    · exact absurd rfl hne
    · have hk : k = n+1 := by omega
      subst hk; rw [weight_constant_true]; exact Nat.le_refl _
  | n+1, d+1, 0, f, _, _, hne => weight_pos hne
  | n+1, d+1, k+1, f, hdk, hf, hne => by
    change 2 ^ (k+1) ≤ weight (half f false) + weight (half f true)
    have r0 : RM n (d+2) (half f false) := hf.1 false
    have r1 : RM n (d+2) (half f true) := hf.1 true
    have rh : RM n (d+1) (add (half f false) (half f true)) := hf.2
    by_cases hh : add (half f false) (half f true) = zero n
    · have he := eq_of_add_eq_zero hh
      have h0 : half f false ≠ zero n := by
        intro h0; apply hne; apply eq_zero_of_halves h0; rw [← he, h0]
      have := min_weight (d := d+1) (k := k) _ (by omega) r0 h0
      rw [← he, Nat.pow_succ]; omega
    · have := min_weight (d := d) (k := k+1) _ (by omega) rh hh
      have hw := weight_add (half f false) (half f true)
      omega

/-! ## The low-weight theorem -/

private theorem pow_gap {c k : Nat} (hc : ∃ j, c = 2 ^ j) (h1 : 2 ^ k < 2 * c)
    (h2 : 4 * c ≤ 3 * 2 ^ k) : False := by
  obtain ⟨j, rfl⟩ := hc
  have hj : k < j + 1 := by
    have : 2 ^ k < 2 ^ (j+1) := by rw [Nat.pow_succ]; omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp this
  have : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The heavy-half case is impossible: if `f₁` is a flat of size `2^k`, `h = f₀ + f₁` a flat of
size `2^(k+1)` and the total weight is below `3 · 2^k`, then `f₀` cannot have weight at least
`(3/2) 2^k`. -/
private theorem heavy_half {f0 f1 h : Word n} {k : Nat} (e : f0 = add f1 h)
    (c1 : TernaryClosed f1) (ch : TernaryClosed h)
    (w1 : weight f1 = 2 ^ k) (wh : weight h = 2 ^ (k+1))
    (heavy : 3 * 2 ^ k ≤ 2 * weight f0) (total : 2 * (weight f0 + weight f1) < 3 * 2 ^ (k+1)) :
    False := by
  have hw := weight_add f1 h
  rw [← e, w1, wh, Nat.pow_succ] at hw
  rw [Nat.pow_succ] at total
  by_cases hp : product f1 h = zero n
  · rw [(weight_zero_iff _).mpr hp] at hw
    omega
  · apply pow_gap (k := k) (closed_weight_pow _ (closed_product c1 ch) hp) <;> omega

/-- **Low-weight theorem.**  A nonzero word of `RM(d, d+k)` of weight below `3 · 2^(k-1)` has
weight exactly `2^k` and ternary-closed support: it is the indicator of a `k`-flat. -/
theorem low_weight : ∀ {n d k : Nat} (f : Word n), d + k = n → RM n (d+1) f → f ≠ zero n →
    2 * weight f < 3 * 2 ^ k → weight f = 2 ^ k ∧ TernaryClosed f
  | n, d, 0, f, _, _, hne, hw => by
    have h1 : weight f = 1 := by have := weight_pos hne; simp at hw; omega
    exact ⟨h1, closed_of_single h1⟩
  | 0, d, k+1, f, hdk, _, _, _ => by omega
  | n+1, 0, k+1, f, hdk, hf, hne, _ => by
    obtain ⟨b, rfl⟩ := constant_rep f hf
    cases b
    · exact absurd rfl hne
    · have hk : k + 1 = n + 1 := by omega
      rw [hk, weight_constant_true]; exact ⟨rfl, closed_constant _⟩
  | n+1, d+1, k+1, f, hdk, hf, hne, hw => by
    have r0 : RM n (d+2) (half f false) := hf.1 false
    have r1 : RM n (d+2) (half f true) := hf.1 true
    have rh : RM n (d+1) (add (half f false) (half f true)) := hf.2
    have hwf : weight f = weight (half f false) + weight (half f true) := rfl
    have fj : f = join (half f false) (half f true) := by funext ⟨b,x⟩; cases b <;> rfl
    rw [hwf] at hw ⊢
    by_cases z0 : half f false = zero n
    · have z1 : half f true ≠ zero n := fun z1 => hne (eq_zero_of_halves z0 z1)
      have eh : add (half f false) (half f true) = half f true := by rw [z0, zero_add]
      rw [eh] at rh
      rw [z0, (weight_zero_iff _).mpr rfl] at hw ⊢
      obtain ⟨w, c⟩ := low_weight (d := d) (k := k+1) _ (by omega) rh z1 (by omega)
      exact ⟨by omega, by rw [fj, z0]; exact closed_join_right c⟩
    by_cases z1 : half f true = zero n
    · have eh : add (half f false) (half f true) = half f false := by rw [z1, add_zero]
      rw [eh] at rh
      rw [z1, (weight_zero_iff _).mpr rfl] at hw ⊢
      obtain ⟨w, c⟩ := low_weight (d := d) (k := k+1) _ (by omega) rh z0 (by omega)
      exact ⟨by omega, by rw [fj, z1]; exact closed_join_left c⟩
    have m0 := min_weight (d := d+1) (k := k) _ (by omega) r0 z0
    have m1 := min_weight (d := d+1) (k := k) _ (by omega) r1 z1
    rw [Nat.pow_succ] at hw
    by_cases zh : add (half f false) (half f true) = zero n
    · have he := eq_of_add_eq_zero zh
      rw [← he] at hw ⊢
      obtain ⟨w, c⟩ := low_weight (d := d+1) (k := k) _ (by omega) r0 z0 (by omega)
      exact ⟨by rw [w, Nat.pow_succ]; omega, by rw [fj, ← he]; exact closed_double c⟩
    have mh := min_weight (d := d) (k := k+1) _ (by omega) rh zh
    have sumw := weight_add (half f false) (half f true)
    obtain ⟨wh, ch⟩ := low_weight (d := d) (k := k+1) _ (by omega) rh zh
      (by rw [Nat.pow_succ]; omega)
    by_cases l0 : 2 * weight (half f false) < 3 * 2 ^ k
    · by_cases l1 : 2 * weight (half f true) < 3 * 2 ^ k
      · obtain ⟨w0, c0⟩ := low_weight (d := d+1) (k := k) _ (by omega) r0 z0 l0
        obtain ⟨w1, c1⟩ := low_weight (d := d+1) (k := k) _ (by omega) r1 z1 l1
        have disjw : weight (product (half f false) (half f true)) = 0 := by
          rw [wh, w0, w1, Nat.pow_succ] at sumw; omega
        have disj : ∀ x, half f false x = true → half f true x = false := by
          intro x hx
          have hz := congrFun ((weight_zero_iff _).mp disjw) x
          simp only [product, zero, hx, Bool.true_and] at hz
          exact hz
        exact ⟨by rw [w0, w1, Nat.pow_succ]; omega,
          by rw [fj]; exact closed_join_disjoint c0 c1 ch disj⟩
      · exfalso
        obtain ⟨w0, c0⟩ := low_weight (d := d+1) (k := k) _ (by omega) r0 z0 l0
        have e : half f true = add (half f false) (add (half f false) (half f true)) := by
          funext x; simp only [add]; cases half f false x <;> cases half f true x <;> rfl
        exact heavy_half e c0 ch w0 wh (by omega) (by rw [Nat.pow_succ]; omega)
    · exfalso
      have l1 : 2 * weight (half f true) < 3 * 2 ^ k := by omega
      obtain ⟨w1, c1⟩ := low_weight (d := d+1) (k := k) _ (by omega) r1 z1 l1
      have e : half f false = add (half f true) (add (half f false) (half f true)) := by
        funext x; simp only [add]; cases half f false x <;> cases half f true x <;> rfl
      exact heavy_half e c1 ch w1 wh (by omega) (by rw [Nat.pow_succ]; omega)

/-- **Level-`m` local step.**  A nonzero word orthogonal to every polynomial of degree at most
`m - 1` (that is, `Dual m`) with weight below `3 · 2^(m-1)` has weight `2^m` and is the
indicator of an affine `m`-flat. -/
theorem dual_low_weight {n m : Nat} (f : Word n) (hm : m ≤ n) (hD : Dual m f)
    (hne : f ≠ zero n) (hw : 2 * weight f < 3 * 2 ^ m) :
    weight f = 2 ^ m ∧ TernaryClosed f := by
  have hr : RM n ((n - m) + 1) f := (rm_duality f (by omega)).mp hD
  exact low_weight (d := n - m) (k := m) f (by omega) hr hne hw

/-! ## Sharpness at every level `m ≥ 2` -/

private def isZero : {n : Nat} → Word n → Bool
  | 0, f => !(f ())
  | _+1, f => isZero (half f false) && isZero (half f true)

private theorem isZero_spec (f : Word n) : isZero f = true ↔ f = zero n := by
  induction n with
  | zero =>
    constructor
    · intro h; funext p; cases p; cases e : f () <;> simp_all [isZero, zero]
    · rintro rfl; rfl
  | succ n ih =>
    change (_ && _) = true ↔ _
    rw [Bool.and_eq_true, ih, ih]
    constructor
    · rintro ⟨a,b⟩
      funext ⟨i,x⟩
      cases i
      · exact congrFun a x
      · exact congrFun b x
    · rintro rfl; exact ⟨rfl,rfl⟩

private def check : (n d : Nat) → Word n → Bool
  | _, 0, f => isZero f
  | 0, _+1, _ => true
  | n+1, d+1, f => check n (d+1) (half f false) && check n (d+1) (half f true) &&
      check n d (add (half f false) (half f true))

private theorem check_spec (f : Word n) (d : Nat) : check n d f = true ↔ RM n d f := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => exact isZero_spec f
    | succ => exact iff_of_true rfl trivial
  | succ n ih =>
    cases d with
    | zero => exact isZero_spec f
    | succ d =>
      simp only [check, RM, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨u,v⟩,h⟩
        exact ⟨fun b => by cases b <;> assumption, h⟩
      · rintro ⟨h,k⟩
        exact ⟨⟨h false, h true⟩,k⟩

/-- `x₁x₂ + x₃x₄` on `AG(4,2)`: six points, orthogonal to all affine functions. -/
def quadric4 : Word 4 := fun (a,b,c,d,()) => (a && b) ^^ (c && d)

theorem quadric4_props : weight quadric4 = 6 ∧ Dual 2 quadric4 ∧ ¬ TernaryClosed quadric4 := by
  refine ⟨rfl, (rm_duality quadric4 (d := 2) (e := 3) rfl).mpr ((check_spec quadric4 3).mp rfl), ?_⟩
  intro h
  have := h (true,true,false,false,()) (false,false,true,true,()) (true,true,true,false,())
    rfl rfl rfl
  exact absurd this (by decide)

theorem dual_double {m : Nat} {g : Word n} (h : Dual m g) : Dual (m+1) (join g g) := by
  intro q hq
  change (dot g (half q false) ^^ dot g (half q true)) = false
  rw [← dot_add_right]
  exact h _ hq.2

/-- **Sharpness.**  For every `m ≥ 2` some word orthogonal to all polynomials of degree at most
`m - 1` has weight exactly `3 · 2^(m-1)` and is not an affine flat. -/
theorem sharp_threshold : ∀ m : Nat, 2 ≤ m →
    ∃ f : Word (m+2), Dual m f ∧ weight f = 3 * 2 ^ (m-1) ∧ ¬ TernaryClosed f
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, _ => ⟨quadric4, quadric4_props.2.1, quadric4_props.1, quadric4_props.2.2⟩
  | m+3, _ => by
    obtain ⟨f, hD, hw, hc⟩ := sharp_threshold (m+2) (by omega)
    refine ⟨join f f, dual_double hD, ?_, fun h => hc (closed_half h false)⟩
    change weight f + weight f = _
    rw [hw]
    have e : m + 3 - 1 = (m + 2 - 1) + 1 := by omega
    rw [e, Nat.pow_succ]; omega

/-! ## Monomial expansion of Reed–Muller words -/

/-- The monomial `∏_{i ∈ T} x_i` for a mask `T`. -/
def mono : (n : Nat) → Cube n → Word n
  | 0, _, _ => true
  | n+1, (t,T), (b,x) => (!t || b) && mono n T x

/-- Number of variables in a mask. -/
def deg : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, (t,T) => t.toNat + deg n T

def xorSum {n : Nat} : List (Cube n) → Word n
  | [] => zero n
  | T :: Ts => add (mono n T) (xorSum Ts)

theorem dot_xorSum (f : Word n) : ∀ Ts : List (Cube n),
    (∀ T ∈ Ts, dot f (mono n T) = false) → dot f (xorSum Ts) = false
  | [], _ => dot_zero _
  | T :: Ts, h => by
    simp only [xorSum, dot_add_right, h T (List.mem_cons_self ..),
      dot_xorSum f Ts (fun T' hT' => h T' (List.mem_cons_of_mem _ hT')), Bool.false_xor]

/-- Every word of `RM n d` is a sum of monomials of degree below `d`. -/
theorem rm_monomials : ∀ {n d : Nat} (g : Word n), RM n d g →
    ∃ Ts : List (Cube n), (∀ T ∈ Ts, deg n T < d) ∧ g = xorSum Ts
  | n, 0, g, hg => ⟨[], by simp, by simpa [RM, xorSum] using hg⟩
  | 0, d+1, g, _ => by
    cases h : g ()
    · exact ⟨[], by simp, by funext p; cases p; simp [xorSum, zero, h]⟩
    · exact ⟨[()], by simp [deg], by funext p; cases p; simp [xorSum, add, zero, mono, h]⟩
  | n+1, d+1, g, hg => by
    obtain ⟨A, hA, eA⟩ := rm_monomials _ (hg.1 false)
    obtain ⟨B, hB, eB⟩ := rm_monomials _ hg.2
    refine ⟨A.map (fun T => ((false, T) : Cube (n+1))) ++ B.map (fun T => ((true, T) : Cube (n+1))), ?_, ?_⟩
    · intro T hT
      rcases List.mem_append.mp hT with h | h
      · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp h
        have := hA T' hT'; simp [deg]; omega
      · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp h
        have := hB T' hT'; simp [deg]; omega
    · have lift : ∀ (Ts : List (Cube n)) (t : Bool) (b : Bool) (x : Cube n),
          xorSum (n := n+1) (Ts.map (fun T => ((t, T) : Cube (n+1)))) ((b, x) : Cube (n+1)) =
            ((!t || b) && xorSum Ts x) := by
        intro Ts t b x
        induction Ts with
        | nil => simp [xorSum, zero]
        | cons T Ts ih =>
          simp only [List.map, xorSum, add, mono, ih]
          cases t <;> cases b <;> simp
      have app : ∀ (X Y : List (Cube (n+1))) (p : Cube (n+1)),
          xorSum (X ++ Y) p = (xorSum X p ^^ xorSum Y p) := by
        intro X Y p
        induction X with
        | nil => simp [xorSum, zero]
        | cons T X ih => simp only [List.cons_append, xorSum, add, ih, Bool.xor_assoc]
      funext ⟨b, x⟩
      rw [app, lift, lift]
      have h0 : g (false, x) = xorSum A x := congrFun eA x
      have h1 : (g (false, x) ^^ g (true, x)) = xorSum B x := congrFun eB x
      cases b
      · simp [h0]
      · simp only [Bool.not_true, Bool.false_or, Bool.not_false, Bool.true_or, Bool.true_and]
        rw [← h0, ← h1]; cases g (false, x) <;> cases g (true, x) <;> rfl

/-- Orthogonality to all monomials of degree below `m` gives `Dual m`. -/
theorem dual_of_monomials {m : Nat} (f : Word n)
    (h : ∀ T, deg n T < m → dot f (mono n T) = false) : Dual m f := by
  intro g hg
  obtain ⟨Ts, hdeg, rfl⟩ := rm_monomials g hg
  exact dot_xorSum f Ts (fun T hT => h T (hdeg T hT))

end LeanProof.LowWeight
