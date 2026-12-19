import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u17, half a: the *Suàn shù shū* (Zhangjiashan), Cullen's translation

Conventions.
* Numerators, denominators and multipliers of the fraction rules are positive whole numbers; the
  fractions themselves are rationals.
* Space for round solids is `Pt × ℝ` (a horizontal plane times the vertical), and for the
  rectilinear solids `(ℝ × ℝ) × ℝ` (coordinates `((x, y), z)`, `z` vertical); volume is Lebesgue
  measure. A solid stands with its base horizontal at height `0` and, for the rectilinear ones,
  its edges parallel to the `x`- and `y`-axes; this loses no generality, since volume is
  invariant under rigid motions. Positions are otherwise arbitrary.
* A cone, frustum or cylinder is the union of its horizontal sections, closed disks about a
  vertical axis whose radius varies linearly with height. The circumference of a disk of radius
  `r` is `2 π r`.
* The "straw-boy" (chú tóng) has horizontal rectangular base and top with parallel sides; its
  sections are rectangles whose centre and sides vary linearly with height (this is the convex
  hull of base and top).
* The yán chú is the convex hull of three parallel horizontal edges (its three "breadths") whose
  lines meet a perpendicular plane in a triangle with one horizontal side (the "length", at the
  top) and the opposite vertex at "height" `h` below it (the lower edge at the bottom, as in the
  Nine Chapters' tomb ramp). It is written as the set of points over that triangle between two
  affine functions.
-/

namespace OldestOpen.Listed.r3u17

open OldestOpen.Euclid MeasureTheory Real

namespace Ha

/-- Mutual subtraction: take the lesser from the greater until the two are equal. -/
def mutSub : ℕ → ℕ → ℕ
  | a, b =>
    if h0 : a = 0 ∨ b = 0 then a + b
    else if he : a = b then a
    else if hl : a < b then mutSub a (b - a) else mutSub (a - b) b
termination_by a b => a + b
decreasing_by all_goals omega

lemma mutSub_eq_aux : ∀ n a b, a + b ≤ n → mutSub a b = Nat.gcd a b := by
  intro n
  induction n with
  | zero =>
    intro a b h
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [mutSub]; simp
  | succ n ih =>
    intro a b hab
    rw [mutSub]
    by_cases h0 : a = 0 ∨ b = 0
    · rw [dif_pos h0]; rcases h0 with h | h <;> subst h <;> simp
    · rw [dif_neg h0]
      by_cases he : a = b
      · rw [dif_pos he]; subst he; simp
      · rw [dif_neg he]
        by_cases hl : a < b
        · rw [dif_pos hl, ih a (b - a) (by omega)]
          have hb : b = (b - a) + a := by omega
          conv_rhs => rw [hb]
          rw [Nat.gcd_add_self_right]
        · rw [dif_neg hl, ih (a - b) b (by omega)]
          have ha : a = (a - b) + b := by omega
          conv_rhs => rw [ha]
          rw [Nat.gcd_add_self_left]

lemma mutSub_eq (a b : ℕ) : mutSub a b = Nat.gcd a b := mutSub_eq_aux _ a b le_rfl

lemma divk (a b k : ℕ) (hb : 0 < b) (hk : 0 < k) (ha : k ∣ a) (hb' : k ∣ b) :
    ((a / k : ℕ) : ℚ) / ((b / k : ℕ) : ℚ) = a / b := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_div ha hk', Nat.cast_div hb' hk']
  have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

lemma mulk (a b k : ℕ) (hk : 0 < k) : ((k * a : ℕ) : ℚ) / ((k * b : ℕ) : ℚ) = a / b := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  exact mul_div_mul_left _ _ hk'

/-- Integral of a quadratic. -/
lemma quad (f : ℝ → ℝ) (p q s c d : ℝ) (hf : ∀ z, f z = p + q * z + s * z ^ 2) :
    ∫ z in c..d, f z = p * (d - c) + q * (d ^ 2 - c ^ 2) / 2 + s * (d ^ 3 - c ^ 3) / 3 := by
  rw [show f = fun z => p + q * z + s * z ^ 2 from funext hf]
  have hd : ∀ x ∈ Set.uIcc c d, HasDerivAt (fun x : ℝ => p * x + q * x ^ 2 / 2 + s * x ^ 3 / 3)
      (p + q * x + s * x ^ 2) x := by
    intro x _
    have := (((hasDerivAt_id' x).const_mul p).add (((hasDerivAt_pow 2 x).const_mul q).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul s).div_const 3)
    convert this using 1
    norm_num <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z : ℝ => p + q * z + s * z ^ 2).intervalIntegrable c d)]
  ring

/-- A lower integral of a nonnegative continuous function over an interval. -/
lemma lint_ind (g : ℝ → ℝ) (hg : Continuous g) (c d : ℝ) (hcd : c ≤ d)
    (hpos : ∀ z ∈ Set.Icc c d, 0 ≤ g z) :
    ∫⁻ z, (Set.Icc c d).indicator (fun z => ENNReal.ofReal (g z)) z =
      ENNReal.ofReal (∫ z in c..d, g z) := by
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    hg.integrableOn_Icc ?_, intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz using hpos z hz

lemma cball_vol (O : Pt) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall O r) = ENNReal.ofReal (π * r ^ 2) := by
  have h : (volume (Metric.closedBall O r)).toReal = π * r ^ 2 := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,
      InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
    try ring
  have hfin : volume (Metric.closedBall O r) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, h]

/-- A round solid: horizontal closed disks about the vertical through `O`, radius `ρ z` at height
`z ∈ [0, h]`. -/
def rsolid (O : Pt) (ρ : ℝ → ℝ) (h : ℝ) : Set (Pt × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧ dist q.1 O ≤ ρ q.2}

/-- Cone of base radius `r` and height `h`. -/
noncomputable def cone (O : Pt) (r h : ℝ) : Set (Pt × ℝ) := rsolid O (fun z => r * (1 - z / h)) h

/-- Frustum with lower radius `r₁`, upper radius `r₂`, height `h`. -/
noncomputable def frustum (O : Pt) (r₁ r₂ h : ℝ) : Set (Pt × ℝ) := rsolid O (fun z => r₁ + (r₂ - r₁) * (z / h)) h

/-- Cylinder of radius `r` and height (depth) `h`. -/
def cylinder (O : Pt) (r h : ℝ) : Set (Pt × ℝ) := rsolid O (fun _ => r) h

lemma round_vol (O : Pt) (ρ : ℝ → ℝ) (a b h : ℝ) (hρ : ρ = fun z => a + b * z) (hh : 0 < h)
    (ha : 0 ≤ a) (hah : 0 ≤ a + b * h) :
    (volume (rsolid O ρ h)).toReal = π * (a ^ 2 * h + a * b * h ^ 2 + b ^ 2 * h ^ 3 / 3) := by
  subst hρ
  have hnn : ∀ z ∈ Set.Icc 0 h, 0 ≤ a + b * z := by
    intro z hz
    have h1 : a * (1 - z / h) + (a + b * h) * (z / h) = a + b * z := by
      rw [show a * (1 - z / h) + (a + b * h) * (z / h) = a + b * z * (h / h) by ring,
        div_self hh.ne', mul_one]
    rw [← h1]
    have : z / h ≤ 1 := (div_le_one hh).2 hz.2
    exact add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hah (div_nonneg hz.1 hh.le))
  have hmeas : MeasurableSet (rsolid O (fun z => a + b * z) h) := by
    simp only [rsolid, Set.setOf_and]
    refine (measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_))
    all_goals fun_prop
  have hsl : ∀ z, volume ((fun p : Pt => (p, z)) ⁻¹' rsolid O (fun z => a + b * z) h) =
      (Set.Icc 0 h).indicator (fun z => ENNReal.ofReal (π * (a + b * z) ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc 0 h
    · rw [Set.indicator_of_mem hz]
      have : (fun p : Pt => (p, z)) ⁻¹' rsolid O (fun z => a + b * z) h =
          Metric.closedBall O (a + b * z) := by
        ext p; simp [rsolid, Metric.mem_closedBall, hz.1, hz.2]
      rw [this, cball_vol O (hnn z hz)]
    · rw [Set.indicator_of_notMem hz]
      have : (fun p : Pt => (p, z)) ⁻¹' rsolid O (fun z => a + b * z) h = ∅ := by
        ext p
        simp only [rsolid, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩; exact hz ⟨h1, h2⟩
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  simp_rw [hsl]
  have key := lint_ind (fun z => π * (a + b * z) ^ 2) (by fun_prop) 0 h hh.le
    (fun z _ => by beta_reduce; positivity)
  beta_reduce at key
  rw [key, ENNReal.toReal_ofReal]
  · refine (quad (fun z => π * (a + b * z) ^ 2) (π * a ^ 2) (2 * π * a * b) (π * b ^ 2) 0 h
      (fun z => by beta_reduce; ring)).trans ?_
    ring
  · exact intervalIntegral.integral_nonneg hh.le (fun z hz => by have := hnn z hz; positivity)

/-- The straw-boy: lower rectangle centre `(u₀, v₀)`, width `w₁` (along `x`), length `l₁`
(along `y`); upper rectangle centre `(u₁, v₁)`, width `w₂`, length `l₂`, at height `h`. -/
def chutong (u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧
    u₀ + (u₁ - u₀) * (q.2 / h) - (w₁ + (w₂ - w₁) * (q.2 / h)) / 2 ≤ q.1.1 ∧
    q.1.1 ≤ u₀ + (u₁ - u₀) * (q.2 / h) + (w₁ + (w₂ - w₁) * (q.2 / h)) / 2 ∧
    v₀ + (v₁ - v₀) * (q.2 / h) - (l₁ + (l₂ - l₁) * (q.2 / h)) / 2 ≤ q.1.2 ∧
    q.1.2 ≤ v₀ + (v₁ - v₀) * (q.2 / h) + (l₁ + (l₂ - l₁) * (q.2 / h)) / 2}

lemma interp_nonneg {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ x + (y - x) * t := by
  have : x + (y - x) * t = x * (1 - t) + y * t := by ring
  rw [this]; exact add_nonneg (mul_nonneg hx (by linarith)) (mul_nonneg hy ht0)

lemma chutong_vol (u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h : ℝ) (hw₁ : 0 < w₁) (hl₁ : 0 < l₁) (hw₂ : 0 < w₂)
    (hl₂ : 0 < l₂) (hh : 0 < h) :
    (volume (chutong u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h)).toReal =
      h * (2 * w₁ * l₁ + 2 * w₂ * l₂ + w₁ * l₂ + w₂ * l₁) / 6 := by
  set W : ℝ → ℝ := fun z => w₁ + (w₂ - w₁) * (z / h) with hW
  set L : ℝ → ℝ := fun z => l₁ + (l₂ - l₁) * (z / h) with hL
  have hWn : ∀ z ∈ Set.Icc 0 h, 0 ≤ W z ∧ 0 ≤ L z := by
    intro z hz
    have h0 : 0 ≤ z / h := div_nonneg hz.1 hh.le
    have h1 : z / h ≤ 1 := (div_le_one hh).2 hz.2
    exact ⟨interp_nonneg hw₁.le hw₂.le h0 h1, interp_nonneg hl₁.le hl₂.le h0 h1⟩
  have hmeas : MeasurableSet (chutong u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h) := by
    simp only [chutong, Set.setOf_and]
    refine (measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter
      ((measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter
      ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)))))
    all_goals fun_prop
  have hsl : ∀ z, volume ((fun p : ℝ × ℝ => (p, z)) ⁻¹' chutong u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h) =
      (Set.Icc 0 h).indicator (fun z => ENNReal.ofReal (W z * L z)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc 0 h
    · rw [Set.indicator_of_mem hz]
      have : (fun p : ℝ × ℝ => (p, z)) ⁻¹' chutong u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h =
          Set.Icc (u₀ + (u₁ - u₀) * (z / h) - W z / 2) (u₀ + (u₁ - u₀) * (z / h) + W z / 2) ×ˢ
          Set.Icc (v₀ + (v₁ - v₀) * (z / h) - L z / 2) (v₀ + (v₁ - v₀) * (z / h) + L z / 2) := by
        ext p
        simp only [chutong, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, hW, hL]
        exact ⟨fun ⟨_, _, h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩,
          fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨hz.1, hz.2, h1, h2, h3, h4⟩⟩
      rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ENNReal.ofReal_mul (hWn z hz).1]
      congr 1 <;> congr 1 <;> ring
    · rw [Set.indicator_of_notMem hz]
      have : (fun p : ℝ × ℝ => (p, z)) ⁻¹' chutong u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h = ∅ := by
        ext p
        simp only [chutong, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩; exact hz ⟨h1, h2⟩
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  simp_rw [hsl]
  have key := lint_ind (fun z => W z * L z) (by simp only [hW, hL]; fun_prop) 0 h hh.le
    (fun z hz => mul_nonneg (hWn z hz).1 (hWn z hz).2)
  beta_reduce at key
  rw [key, ENNReal.toReal_ofReal]
  · refine (quad (fun z => W z * L z) (w₁ * l₁) ((w₁ * (l₂ - l₁) + l₁ * (w₂ - w₁)) / h)
      ((w₂ - w₁) * (l₂ - l₁) / h ^ 2) 0 h (fun z => by simp only [hW, hL]; ring)).trans ?_
    field_simp <;> ring
  · exact intervalIntegral.integral_nonneg hh.le
      (fun z hz => mul_nonneg (hWn z hz).1 (hWn z hz).2)

/-- Height fraction and the position along the length at a point of the yán chú. -/
noncomputable def ys (Y₀ Y₁ l h y z : ℝ) : ℝ := (y - (Y₀ + (Y₁ - Y₀) * (z / h))) / l

/-- The yán chú: lower edge from `x₀`, breadth `a`, at `y = Y₀`, height `0`; upper edges at
height `h`, from `x₁` with breadth `b` at `y = Y₁`, and from `x₂` with breadth `c` at
`y = Y₁ + l`. -/
def yanchu (x₀ x₁ x₂ Y₀ Y₁ a b c l h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧ Y₀ + (Y₁ - Y₀) * (q.2 / h) ≤ q.1.2 ∧
    q.1.2 ≤ Y₀ + (Y₁ - Y₀) * (q.2 / h) + l * (q.2 / h) ∧
    x₀ + (x₁ - x₀) * (q.2 / h) + (x₂ - x₁) * ys Y₀ Y₁ l h q.1.2 q.2 ≤ q.1.1 ∧
    q.1.1 ≤ x₀ + (x₁ - x₀) * (q.2 / h) + (x₂ - x₁) * ys Y₀ Y₁ l h q.1.2 q.2 +
      (a + (b - a) * (q.2 / h) + (c - b) * ys Y₀ Y₁ l h q.1.2 q.2)}

lemma yanchu_vol (x₀ x₁ x₂ Y₀ Y₁ a b c l h : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : 0 < l) (hh : 0 < h) :
    (volume (yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h)).toReal = (a + b + c) * h * l / 6 := by
  set g : ℝ → ℝ := fun z => l * (z / h) * (a + (b - a) * (z / h)) + (c - b) * l * (z / h) ^ 2 / 2
    with hg
  have hgn : ∀ z ∈ Set.Icc 0 h, 0 ≤ g z := by
    intro z hz
    have h0 : 0 ≤ z / h := div_nonneg hz.1 hh.le
    have h1 : z / h ≤ 1 := (div_le_one hh).2 hz.2
    have : g z = l * (z / h) * (a * (1 - z / h) + b * (z / h) / 2 + c * (z / h) / 2) := by
      simp only [hg]; ring
    rw [this]
    apply mul_nonneg (mul_nonneg hl.le h0)
    have h2 : 0 ≤ 1 - z / h := by linarith
    have := mul_nonneg ha.le h2; have := mul_nonneg hb.le h0; have := mul_nonneg hc.le h0
    linarith
  have hmeas : MeasurableSet (yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h) := by
    simp only [yanchu, ys, Set.setOf_and]
    refine (measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter
      ((measurableSet_le ?_ ?_).inter ((measurableSet_le ?_ ?_).inter
      ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)))))
    all_goals fun_prop
  have hsl : ∀ z, volume ((fun p : ℝ × ℝ => (p, z)) ⁻¹' yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h) =
      (Set.Icc 0 h).indicator (fun z => ENNReal.ofReal (g z)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc 0 h
    · rw [Set.indicator_of_mem hz]
      set t := z / h with ht
      have ht0 : 0 ≤ t := div_nonneg hz.1 hh.le
      have ht1 : t ≤ 1 := (div_le_one hh).2 hz.2
      set A := Y₀ + (Y₁ - Y₀) * t with hA
      set len : ℝ → ℝ := fun y => a + (b - a) * t + (c - b) * ((y - A) / l) with hlen
      have hlenn : ∀ y ∈ Set.Icc A (A + l * t), 0 ≤ len y := by
        intro y hy
        have hs0 : 0 ≤ (y - A) / l := div_nonneg (by linarith [hy.1]) hl.le
        have hs1 : (y - A) / l ≤ t := by
          rw [div_le_iff₀ hl]; linarith [hy.2]
        have : len y = a * (1 - t) + b * (t - (y - A) / l) + c * ((y - A) / l) := by
          simp only [hlen]; ring
        rw [this]
        have h1t : 0 ≤ 1 - t := by linarith
        have h2 : 0 ≤ t - (y - A) / l := by linarith
        have := mul_nonneg ha.le h1t; have := mul_nonneg hb.le h2; have := mul_nonneg hc.le hs0
        linarith
      have hTm : MeasurableSet ((fun p : ℝ × ℝ => (p, z)) ⁻¹' yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h) :=
        hmeas.preimage (by fun_prop)
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hTm]
      have hfib : ∀ y, volume ((fun x : ℝ => (x, y)) ⁻¹'
          ((fun p : ℝ × ℝ => (p, z)) ⁻¹' yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h)) =
          (Set.Icc A (A + l * t)).indicator (fun y => ENNReal.ofReal (len y)) y := by
        intro y
        by_cases hy : y ∈ Set.Icc A (A + l * t)
        · rw [Set.indicator_of_mem hy]
          have : (fun x : ℝ => (x, y)) ⁻¹'
              ((fun p : ℝ × ℝ => (p, z)) ⁻¹' yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h) =
              Set.Icc (x₀ + (x₁ - x₀) * t + (x₂ - x₁) * ((y - A) / l))
                (x₀ + (x₁ - x₀) * t + (x₂ - x₁) * ((y - A) / l) + len y) := by
            have hy1 := hy.1
            have hy2 : y ≤ A + l * t := hy.2
            ext x
            simp only [yanchu, ys, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc, hlen]
            rw [← ht, ← hA]
            constructor
            · rintro ⟨-, -, -, -, h5, h6⟩; exact ⟨h5, h6⟩
            · rintro ⟨h5, h6⟩; exact ⟨hz.1, hz.2, hy1, by linarith, h5, h6⟩
          rw [this, Real.volume_Icc]
          congr 1; ring
        · rw [Set.indicator_of_notMem hy]
          have : (fun x : ℝ => (x, y)) ⁻¹'
              ((fun p : ℝ × ℝ => (p, z)) ⁻¹' yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h) = ∅ := by
            ext x
            simp only [yanchu, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false,
              iff_false]
            rw [← ht, ← hA]
            rintro ⟨-, -, h3, h4, -, -⟩; exact hy ⟨h3, by linarith⟩
          rw [this, measure_empty]
      simp_rw [hfib]
      have hAl : A ≤ A + l * t := by have := mul_nonneg hl.le ht0; linarith
      rw [lint_ind len (by simp only [hlen]; fun_prop) A (A + l * t) hAl hlenn]
      congr 1
      refine (quad len (a + (b - a) * t - (c - b) * A / l) ((c - b) / l) 0 A (A + l * t)
        (fun y => by simp only [hlen]; ring)).trans ?_
      simp only [hg, ← ht]
      field_simp <;> ring
    · rw [Set.indicator_of_notMem hz]
      have : (fun p : ℝ × ℝ => (p, z)) ⁻¹' yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h = ∅ := by
        ext p
        simp only [yanchu, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩; exact hz ⟨h1, h2⟩
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
  simp_rw [hsl]
  rw [lint_ind g (by simp only [hg]; fun_prop) 0 h hh.le hgn, ENNReal.toReal_ofReal]
  · refine (quad g 0 (l * a / h) (l * (b - a) / h ^ 2 + (c - b) * l / (2 * h ^ 2)) 0 h
      (fun z => by simp only [hg]; ring)).trans ?_
    field_simp <;> ring
  · exact intervalIntegral.integral_nonneg hh.le hgn

end Ha

/-- `zhangjiashan-suan-shu-shu-1h`: For positive whole numbers a, b, c, d: (a/b)(c/d) = (ac)/(bd). -/
def c01 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c01_true : c01 := by
  intro a b c d _ _ _ _; push_cast; rw [div_mul_div_comm]

/-- `zhangjiashan-suan-shu-shu-2`: For positive whole numbers a, b, c, d: (a/b)(c/d) = (ac)/(bd). -/
def c02 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c02_true : c02 := c01_true

/-- `zhangjiashan-suan-shu-shu-4`: For positive whole numbers: if a < a' then a/b < a'/b; if b < b' then a/b' < a/b. -/
def c03 : Prop :=
  ∀ a b a' b' : ℕ, 0 < a → 0 < b → 0 < a' → 0 < b' →
    (a < a' → (a : ℚ) / b < (a' : ℚ) / b) ∧ (b < b' → (a : ℚ) / b' < (a : ℚ) / b)

theorem c03_true : c03 := by
  intro a b a' b' ha hb _ _
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  refine ⟨fun h => div_lt_div_of_pos_right (by exact_mod_cast h) hb',
    fun h => div_lt_div_of_pos_left ha' hb' (by exact_mod_cast h)⟩

/-- `zhangjiashan-suan-shu-shu-5`: For n in {2, 3, 4, 5, 10, 100} and positive whole a, b: (a/b)/n = a/(nb). -/
def c04 : Prop :=
  ∀ n ∈ ({2, 3, 4, 5, 10, 100} : Finset ℕ), ∀ a b : ℕ, 0 < a → 0 < b →
    ((a : ℚ) / b) / n = (a : ℚ) / ((n * b : ℕ) : ℚ)

theorem c04_true : c04 := by
  intro n _ a b _ _; push_cast; rw [div_div, mul_comm (b : ℚ)]

/-- `zhangjiashan-suan-shu-shu-6`: For every positive whole n and positive whole a, b: (a/b)/n = a/(nb). -/
def c05 : Prop :=
  ∀ n a b : ℕ, 0 < n → 0 < a → 0 < b → ((a : ℚ) / b) / n = (a : ℚ) / ((n * b : ℕ) : ℚ)

theorem c05_true : c05 := by
  intro n a b _ _ _; push_cast; rw [div_div, mul_comm (b : ℚ)]

/-- `zhangjiashan-suan-shu-shu-7a`: For positive whole a, b, the number reached by repeatedly taking the lesser from the greater until the two are equal divides both a and b. -/
def c06 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Ha.mutSub a b ∣ a ∧ Ha.mutSub a b ∣ b

theorem c06_true : c06 := by
  intro a b _ _; rw [Ha.mutSub_eq]; exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b⟩

/-- `zhangjiashan-suan-shu-shu-7b`: For positive whole a, b: if 2 divides both then (a/2)/(b/2) = a/b; and for any positive k dividing both, (a/k)/(b/k) = a/b. -/
def c07 : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → 2 ∣ a → 2 ∣ b →
      ((a / 2 : ℕ) : ℚ) / ((b / 2 : ℕ) : ℚ) = (a : ℚ) / b) ∧
    (∀ a b k : ℕ, 0 < a → 0 < b → 0 < k → k ∣ a → k ∣ b →
      ((a / k : ℕ) : ℚ) / ((b / k : ℕ) : ℚ) = (a : ℚ) / b)

theorem c07_true : c07 :=
  ⟨fun a b _ hb h1 h2 => Ha.divk a b 2 hb (by norm_num) h1 h2,
    fun a b k _ hb hk h1 h2 => Ha.divk a b k hb hk h1 h2⟩

/-- `zhangjiashan-suan-shu-shu-7c`: For positive whole a, b, with g the number reached by mutual subtraction: g divides a and b, and (a/g)/(b/g) = a/b. -/
def c08 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Ha.mutSub a b ∣ a ∧ Ha.mutSub a b ∣ b ∧
    ((a / Ha.mutSub a b : ℕ) : ℚ) / ((b / Ha.mutSub a b : ℕ) : ℚ) = (a : ℚ) / b

theorem c08_true : c08 := by
  intro a b ha hb
  rw [Ha.mutSub_eq]
  exact ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b,
    Ha.divk a b _ hb (Nat.gcd_pos_of_pos_left b ha) (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)⟩

/-- `zhangjiashan-suan-shu-shu-8a`: For positive whole numbers: a/d + c/d = (a+c)/d; and multiplying numerator and denominator by the same k in 2..6 leaves the part unchanged. -/
def c09 : Prop :=
  (∀ a c d : ℕ, 0 < a → 0 < c → 0 < d → (a : ℚ) / d + (c : ℚ) / d = ((a + c : ℕ) : ℚ) / d) ∧
    ∀ k ∈ Finset.Icc 2 6, ∀ a b : ℕ, 0 < a → 0 < b →
      ((k * a : ℕ) : ℚ) / ((k * b : ℕ) : ℚ) = (a : ℚ) / b

theorem c09_true : c09 :=
  ⟨fun a c d _ _ _ => by push_cast; rw [add_div],
    fun k hk a b _ _ => Ha.mulk a b k (by simp at hk; omega)⟩

/-- `zhangjiashan-suan-shu-shu-8b`: For positive whole numbers: a/d + c/d = (a+c)/d; and if b is not d, a/b + c/d = (ad + cb)/(bd). -/
def c10 : Prop :=
  (∀ a c d : ℕ, 0 < a → 0 < c → 0 < d → (a : ℚ) / d + (c : ℚ) / d = ((a + c : ℕ) : ℚ) / d) ∧
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → b ≠ d →
      (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c10_true : c10 := by
  refine ⟨fun a c d _ _ _ => by push_cast; rw [add_div], fun a b c d _ hb _ hd _ => ?_⟩
  have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast; field_simp <;> ring

/-- `zhangjiashan-suan-shu-shu-8e`: For positive whole a, b, c, d: a/b + c/d = (ad + cb)/(bd). -/
def c11 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c11_true : c11 := by
  intro a b c d _ hb _ hd
  have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast; field_simp <;> ring

/-- `zhangjiashan-suan-shu-shu-8f`: Multiplying numerator and denominator by the same k in 2..10 leaves a part unchanged; and with like denominators a/d + c/d = (a+c)/d. -/
def c12 : Prop :=
  (∀ k ∈ Finset.Icc 2 10, ∀ a b : ℕ, 0 < a → 0 < b →
      ((k * a : ℕ) : ℚ) / ((k * b : ℕ) : ℚ) = (a : ℚ) / b) ∧
    ∀ a c d : ℕ, 0 < a → 0 < c → 0 < d → (a : ℚ) / d + (c : ℚ) / d = ((a + c : ℕ) : ℚ) / d

theorem c12_true : c12 :=
  ⟨fun k hk a b _ _ => Ha.mulk a b k (by simp at hk; omega),
    fun a c d _ _ _ => by push_cast; rw [add_div]⟩

/-- `zhangjiashan-suan-shu-shu-9b`: For k = 2, 3 or 4 and any whole number n, k times (n + 1/k) is a whole number. -/
def c13 : Prop :=
  ∀ k ∈ ({2, 3, 4} : Finset ℕ), ∀ n : ℕ, ∃ m : ℕ, (k : ℚ) * ((n : ℚ) + 1 / k) = m

theorem c13_true : c13 := by
  intro k hk n
  have hk0 : (k : ℚ) ≠ 0 := by
    have : 0 < k := by simp at hk; omega
    exact_mod_cast this.ne'
  exact ⟨k * n + 1, by rw [mul_add, mul_one_div_cancel hk0]; push_cast; ring⟩

/-- `zhangjiashan-suan-shu-shu-30`: For positive u (units per shi), q (amount bought), c (cash): a rate rho with rho q = c gives rho u = u c / q; doubling or tripling divisor and dividend, or breaking units (scaling u and q by any k > 0), leaves u c / q unchanged. -/
def c14 : Prop :=
  ∀ u q c : ℚ, 0 < u → 0 < q → 0 < c →
    (∀ ρ : ℚ, ρ * q = c → ρ * u = u * c / q) ∧
    (∀ n ∈ ({2, 3} : Finset ℚ), (n * (u * c)) / (n * q) = u * c / q) ∧
    (∀ k : ℚ, 0 < k → ((k * u) * c) / (k * q) = u * c / q)

theorem c14_true : c14 := by
  intro u q c _ hq _
  refine ⟨fun ρ hρ => ?_, fun n hn => ?_, fun k hk => ?_⟩
  · rw [← hρ]; field_simp <;> ring
  · have : n ≠ 0 := by simp at hn; rcases hn with rfl | rfl <;> norm_num
    exact mul_div_mul_left _ _ this
  · rw [mul_assoc]; exact mul_div_mul_left _ _ hk.ne'

/-- `zhangjiashan-suan-shu-shu-55r`: Every yan chu (convex hull of three parallel edges of breadths a, b, c, the upper two a length l apart, the lower at height h below), placed in any position along the axes, has volume (a + b + c) h l / 6. -/
def c15 : Prop :=
  ∀ x₀ x₁ x₂ Y₀ Y₁ a b c l h : ℝ, 0 < a → 0 < b → 0 < c → 0 < l → 0 < h →
    (volume (Ha.yanchu x₀ x₁ x₂ Y₀ Y₁ a b c l h)).toReal = (a + b + c) * h * l / 6

theorem c15_true : c15 := fun x₀ x₁ x₂ Y₀ Y₁ a b c l h ha hb hc hl hh =>
  Ha.yanchu_vol x₀ x₁ x₂ Y₀ Y₁ a b c l h ha hb hc hl hh

/-- `zhangjiashan-suan-shu-shu-57r`: Every chu tong (convex hull of two horizontal rectangles with parallel sides, any offset, at heights 0 and h) has volume (w2 l2 + w1 l1 + (l2 + l1) w2 + (l1 + l2) w1) h / 6. -/
def c16 : Prop :=
  ∀ u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h : ℝ, 0 < w₁ → 0 < l₁ → 0 < w₂ → 0 < l₂ → 0 < h →
    (volume (Ha.chutong u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h)).toReal =
      (w₂ * l₂ + w₁ * l₁ + (l₂ + l₁) * w₂ + (l₁ + l₂) * w₁) * h / 6

theorem c16_true : c16 := by
  intro u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h hw₁ hl₁ hw₂ hl₂ hh
  rw [Ha.chutong_vol u₀ v₀ w₁ l₁ u₁ v₁ w₂ l₂ h hw₁ hl₁ hw₂ hl₂ hh]; ring

/-- `zhangjiashan-suan-shu-shu-58r`: Every right circular cone of radius r > 0, height h > 0 has volume (2 pi r)^2 h / 36 (refuted: pi > 3). -/
def c17 : Prop :=
  ∀ (O : Pt) (r h : ℝ), 0 < r → 0 < h →
    (volume (Ha.cone O r h)).toReal = (2 * π * r) ^ 2 * h / 36

theorem c17_false : ¬ c17 := by
  intro H
  have h1 := H 0 1 1 one_pos one_pos
  rw [Ha.cone, Ha.round_vol (0 : Pt) (fun z : ℝ => (1 : ℝ) * (1 - z / 1)) 1 (-1) 1 (by funext z; ring) one_pos zero_le_one (by norm_num)] at h1
  have : π * (π - 3) = 0 := by linear_combination (-9) * h1
  rcases mul_eq_zero.1 this with h | h
  · exact Real.pi_pos.ne' h
  · linarith [Real.pi_gt_three]

/-- `zhangjiashan-suan-shu-shu-60r`: Every circular frustum with radii r2 < r1, height h has volume (C1 C2 + C1^2 + C2^2) h / 36 with Ci = 2 pi ri (refuted: pi > 3). -/
def c18 : Prop :=
  ∀ (O : Pt) (r₁ r₂ h : ℝ), 0 < r₂ → r₂ < r₁ → 0 < h →
    (volume (Ha.frustum O r₁ r₂ h)).toReal =
      ((2 * π * r₂) * (2 * π * r₁) + (2 * π * r₂) ^ 2 + (2 * π * r₁) ^ 2) * h / 36

theorem c18_false : ¬ c18 := by
  intro H
  have h1 := H 0 2 1 1 one_pos (by norm_num) one_pos
  rw [Ha.frustum, Ha.round_vol (0 : Pt) (fun z : ℝ => (2 : ℝ) + ((1 : ℝ) - 2) * (z / 1)) 2 (-1) 1 (by funext z; ring) one_pos (by norm_num)
    (by norm_num)] at h1
  have : π * (π - 3) = 0 := by linear_combination (-9 / 7) * h1
  rcases mul_eq_zero.1 this with h | h
  · exact Real.pi_pos.ne' h
  · linarith [Real.pi_gt_three]

/-- `zhangjiashan-suan-shu-shu-61r1`: Every cylinder of radius r > 0, depth h > 0 has volume (2 pi r)^2 h / 12 (refuted: pi > 3). -/
def c19 : Prop :=
  ∀ (O : Pt) (r h : ℝ), 0 < r → 0 < h →
    (volume (Ha.cylinder O r h)).toReal = (2 * π * r) ^ 2 * h / 12

theorem c19_false : ¬ c19 := by
  intro H
  have h1 := H 0 1 1 one_pos one_pos
  rw [Ha.cylinder, Ha.round_vol (0 : Pt) (fun _ : ℝ => (1 : ℝ)) 1 0 1 (by funext z; ring) one_pos zero_le_one (by norm_num)]
    at h1
  have : π * (π - 3) = 0 := by linear_combination (-3) * h1
  rcases mul_eq_zero.1 this with h | h
  · exact Real.pi_pos.ne' h
  · linarith [Real.pi_gt_three]

/-- `zhangjiashan-suan-shu-shu-61r2`: The closed disk of radius r > 0 has area (2 pi r)(2r)/4, circumference times diameter over 4. -/
def c20 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r) * (2 * r) / 4

theorem c20_true : c20 := by
  intro O r hr
  unfold area
  rw [Ha.cball_vol O hr.le, ENNReal.toReal_ofReal (by positivity)]; ring

/-- `zhangjiashan-suan-shu-shu-66a`: The positive lengths L with 23 L = 4 x 240 are exactly L = 41 17/23 bù. -/
def c21 : Prop :=
  {L : ℚ | 0 < L ∧ 23 * L = 4 * 240} = {41 + 17 / 23}

theorem c21_true : c21 := by
  ext L; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩; linarith
  · rintro rfl; norm_num

/-- `zhangjiashan-suan-shu-shu-66d`: For positive whole p, q, m, n: L satisfies (p/q) L = m/n iff L = mq/(pn); and (p/q)(r/s) = pr/(qs) for all positive whole r, s. -/
def c22 : Prop :=
  ∀ p q m n : ℕ, 0 < p → 0 < q → 0 < m → 0 < n →
    (∀ L : ℚ, ((p : ℚ) / q) * L = (m : ℚ) / n ↔ L = ((m * q : ℕ) : ℚ) / ((p * n : ℕ) : ℚ)) ∧
    (∀ r s : ℕ, 0 < r → 0 < s →
      ((p : ℚ) / q) * ((r : ℚ) / s) = ((p * r : ℕ) : ℚ) / ((q * s : ℕ) : ℚ))

theorem c22_true : c22 := by
  intro p q m n hp hq _ hn
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨fun L => ?_, fun r s _ _ => by push_cast; rw [div_mul_div_comm]⟩
  push_cast
  constructor
  · intro h; field_simp at h ⊢; linarith
  · rintro rfl; field_simp

/-- `zhangjiashan-suan-shu-shu-67a`: For n >= 1 and positive whole M divisible by 1, ..., n: L (1 + 1/2 + ... + 1/n) = 240 exactly when L = 240 M / (M/1 + M/2 + ... + M/n). -/
def c23 : Prop :=
  ∀ n M : ℕ, 1 ≤ n → 0 < M → (∀ k ∈ Finset.Icc 1 n, k ∣ M) →
    ∀ L : ℚ, L * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k) = 240 ↔
      L = (240 * M : ℚ) / ((∑ k ∈ Finset.Icc 1 n, M / k : ℕ) : ℚ)

theorem c23_true : c23 := by
  intro n M hn hM hdiv L
  have hsum : ((∑ k ∈ Finset.Icc 1 n, M / k : ℕ) : ℚ) =
      (M : ℚ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk0 : (k : ℚ) ≠ 0 := by
      have : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      exact_mod_cast (by omega : k ≠ 0)
    rw [Nat.cast_div (hdiv k hk) hk0]; ring
  have hpos : 0 < ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k := by
    apply Finset.sum_pos (fun k hk => ?_) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
    have : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hS := hpos.ne'
  rw [hsum]
  constructor
  · intro h; rw [← h]; field_simp
  · rintro rfl; field_simp

/-- `zhangjiashan-suan-shu-shu-68`: For positive whole A, p, q, B, r, s: (A + p/q)(B + r/s) = ((Aq + p)(Bs + r))/(qs). -/
def c24 : Prop :=
  ∀ A p q B r s : ℕ, 0 < A → 0 < p → 0 < q → 0 < B → 0 < r → 0 < s →
    ((A : ℚ) + (p : ℚ) / q) * ((B : ℚ) + (r : ℚ) / s) =
      (((A * q + p) * (B * s + r) : ℕ) : ℚ) / ((q * s : ℕ) : ℚ)

theorem c24_true : c24 := by
  intro A p q B r s _ _ hq _ _ hs
  have : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast; field_simp <;> ring

/-- `zhangjiashan-suan-shu-shu-69b`: 1 x 3 x 5 x 5 x 5 = 3 x 100 + 75; 25 x 3 = 75; and 300 x 300 / 240 = 3 x 100 + 75. -/
def c25 : Prop :=
  (1 * 3 * 5 * 5 * 5 : ℚ) = 3 * 100 + 75 ∧ (25 * 3 : ℚ) = 75 ∧
    ((300 : ℚ) * 300) / 240 = 3 * 100 + 75

theorem c25_true : c25 := by norm_num [c25]

end OldestOpen.Listed.r3u17
