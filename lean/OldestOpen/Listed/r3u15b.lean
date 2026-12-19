import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r3u15, half b: Peking University Qin slips *Suanshu* jia and yi (Tamura's edition), Yuelu Qin
slips *Shu* (Zhou–Dauben 2025).

Conventions.
* Plane figures live in `OldestOpen.Euclid.Pt`; area is `OldestOpen.Euclid.area` (Lebesgue measure).
* A figure in any position is given by a point `O` and an orthonormal pair `u, v` (`Hb.ON u v`);
  `Hb.co O u p` is the coordinate of `p` along `u` measured from `O`.
* Solids live in `Pt × ℝ` (horizontal plane, vertical height) with Lebesgue measure; volume is
  `Hb.vol`. `Hb.solid O u v L₀ W₀ L₁ W₁ h` is the solid of height `h` whose horizontal section at
  height `z` is the rectangle centred over `O`, sides along `u` and `v`, varying linearly from
  `L₀ × W₀` (bottom) to `L₁ × W₁` (top): a cuboid, a wall (prism on an isosceles trapezoid), the
  "piled fodder" wedge (`W₁ = 0`, top ridge of length `L₁`), the *chutong*.
* The winnowing-basket field is the isosceles trapezoid `Hb.trap` (the line joining the middles of
  tongue and heel is perpendicular to them, the natural reading of the figure).
* A circle of radius `r` has circumference `2πr`; the disc is `Metric.ball O r`.
* Hemp in a bundle is measured by the area of the bundle's circular cross-section (c27).
* Computing rules with fractions are stated in `ℚ`, with whole numbers in `ℕ`.
* Words supplied by the editors (【】 in Zhou–Dauben, ［ ］ supplements in Tamura) are left out (R7).
-/

namespace OldestOpen.Listed.r3u15

open MeasureTheory OldestOpen.Euclid
open scoped Real

namespace Hb

/-- `u, v` is an orthonormal pair of the plane. -/
def ON (u v : Pt) : Prop :=
  u 0 ^ 2 + u 1 ^ 2 = 1 ∧ v 0 ^ 2 + v 1 ^ 2 = 1 ∧ u 0 * v 0 + u 1 * v 1 = 0

/-- Coordinate of `p` along `u`, measured from `O`. -/
def co (O u p : Pt) : ℝ := (p 0 - O 0) * u 0 + (p 1 - O 1) * u 1

/-- Rectangle centred at `O` with side `A` along `u` and side `B` along `v`. -/
def rect (O u v : Pt) (A B : ℝ) : Set Pt := {p | |co O u p| ≤ A / 2 ∧ |co O v p| ≤ B / 2}

/-- Isosceles trapezoid: tongue of width `a` centred at `O`, heel of width `b`, axis of length `l`
along `u`. -/
def trap (O u v : Pt) (a b l : ℝ) : Set Pt :=
  {p | 0 ≤ co O u p ∧ co O u p ≤ l ∧ |co O v p| ≤ (a + (b - a) * co O u p / l) / 2}

/-- Solid with centred rectangular sections varying linearly from `L₀ × W₀` to `L₁ × W₁`. -/
def solid (O u v : Pt) (L₀ W₀ L₁ W₁ h : ℝ) : Set (Pt × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧ |co O u q.1| ≤ (L₀ + (L₁ - L₀) * q.2 / h) / 2 ∧
    |co O v q.1| ≤ (W₀ + (W₁ - W₀) * q.2 / h) / 2}

/-- Volume of a solid. -/
noncomputable def vol (S : Set (Pt × ℝ)) : ℝ := (volume S).toReal

/-- The hemp tax of problem [18] in liang: field `F` bu, quality factor `f`, height `h` chi,
`b` bu per bundle. -/
def tax18 (F f h b : ℚ) : ℚ := F * f * h / (15 * b)

/-- Reduction by repeated subtraction of the lesser from the greater until equal. -/
def subRed (a b : ℕ) : ℕ :=
  if _h0 : a = 0 ∨ b = 0 then a + b
  else if a = b then a
  else if _hab : a < b then subRed a (b - a) else subRed (a - b) b
termination_by a + b
decreasing_by all_goals omega

theorem subRed_eq : ∀ n a b, a + b ≤ n → subRed a b = Nat.gcd a b := by
  intro n
  induction n with
  | zero =>
    intro a b h
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    rw [subRed]; simp
  | succ n ih =>
    intro a b h
    rw [subRed]
    split_ifs with h0 h1 h2
    · rcases h0 with rfl | rfl <;> simp
    · subst h1; simp
    · rw [ih a (b - a) (by omega), Nat.gcd_sub_self_right h2.le]
    · rw [ih (a - b) b (by omega), Nat.gcd_sub_self_left (by omega)]

lemma dm (n m : ℕ) (hm : 0 < m) : (n : ℚ) / m = ((n / m : ℕ) : ℚ) + ((n % m : ℕ) : ℚ) / m := by
  have h := Nat.div_add_mod n m
  have hm' : (m : ℚ) ≠ 0 := by positivity
  nth_rewrite 1 [← h]
  push_cast
  field_simp

lemma rows {u v : Pt} (h : ON u v) :
    u 0 ^ 2 + v 0 ^ 2 = 1 ∧ u 1 ^ 2 + v 1 ^ 2 = 1 ∧ u 0 * u 1 + v 0 * v 1 = 0 := by
  obtain ⟨hu, hv, huv⟩ := h
  have e1 : v 0 ^ 2 = u 1 ^ 2 := by
    linear_combination (-v 0 ^ 2) * hu + u 1 ^ 2 * hv + (v 0 * u 0 - u 1 * v 1) * huv
  have e2 : v 1 ^ 2 = u 0 ^ 2 := by linear_combination hv - hu - e1
  have a1 : v 0 * (u 0 * u 1 + v 0 * v 1) = 0 := by linear_combination u 1 * huv + v 1 * e1
  have a2 : v 1 * (u 0 * u 1 + v 0 * v 1) = 0 := by linear_combination u 0 * huv + v 0 * e2
  refine ⟨by linear_combination hu + e1, by linear_combination hu + e2, ?_⟩
  linear_combination (-(u 0 * u 1 + v 0 * v 1)) * hv + v 0 * a1 + v 1 * a2

lemma abs_cross {u v : Pt} (h : ON u v) : |Euclid.BookI.Prop39to42Aux.cross u v| = 1 := by
  obtain ⟨hu, hv, huv⟩ := h
  have h2 : |Euclid.BookI.Prop39to42Aux.cross u v| ^ 2 = 1 := by
    rw [sq_abs, Euclid.BookI.Prop39to42Aux.cross]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu + hv - (u 0 * v 0 + u 1 * v 1) * huv
  nlinarith [abs_nonneg (Euclid.BookI.Prop39to42Aux.cross u v)]

lemma frame_eq {O u v : Pt} (hON : ON u v) (Φ : ℝ → ℝ → Prop) :
    {p : Pt | Φ (co O u p) (co O v p)} =
      Euclid.BookI.Prop39to42Aux.aff O u v '' {x : Pt | Φ (x 0) (x 1)} := by
  obtain ⟨r1, r2, r3⟩ := rows hON
  obtain ⟨hu, hv, huv⟩ := hON
  ext p
  constructor
  · intro hp
    refine ⟨!₂[co O u p, co O v p], by simpa using hp, ?_⟩
    rw [Euclid.BookI.Prop39to42Aux.aff_apply]
    ext i
    fin_cases i
    · simp [co]; linear_combination (p 0 - O 0) * r1 + (p 1 - O 1) * r3
    · simp [co]; linear_combination (p 0 - O 0) * r3 + (p 1 - O 1) * r2
  · rintro ⟨x, hx, rfl⟩
    have e1 : co O u (Euclid.BookI.Prop39to42Aux.aff O u v x) = x 0 := by
      rw [Euclid.BookI.Prop39to42Aux.aff_apply]; simp [co]
      linear_combination x 0 * hu + x 1 * huv
    have e2 : co O v (Euclid.BookI.Prop39to42Aux.aff O u v x) = x 1 := by
      rw [Euclid.BookI.Prop39to42Aux.aff_apply]; simp [co]
      linear_combination x 0 * huv + x 1 * hv
    show Φ _ _
    rw [e1, e2]; exact hx

lemma mpF : MeasurePreserving (fun p : Pt => (p 0, p 1)) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (ι := Fin 2))

lemma vol_box {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume {x : Pt | |x 0| ≤ A / 2 ∧ |x 1| ≤ B / 2} = ENNReal.ofReal (A * B) := by
  have : {x : Pt | |x 0| ≤ A / 2 ∧ |x 1| ≤ B / 2} = (fun p : Pt => (p 0, p 1)) ⁻¹'
      (Set.Icc (-(A / 2)) (A / 2) ×ˢ Set.Icc (-(B / 2)) (B / 2)) := by
    ext x; simp [abs_le]; tauto
  rw [this, mpF.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma vol_rect {O u v : Pt} (hON : ON u v) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (rect O u v A B) = ENNReal.ofReal (A * B) := by
  have : rect O u v A B = Euclid.BookI.Prop39to42Aux.aff O u v ''
      {x : Pt | |x 0| ≤ A / 2 ∧ |x 1| ≤ B / 2} :=
    frame_eq hON (fun s t => |s| ≤ A / 2 ∧ |t| ≤ B / 2)
  rw [this, Euclid.BookI.Prop39to42Aux.volume_aff_image, vol_box hA hB, abs_cross hON,
    ENNReal.ofReal_one, one_mul]

lemma lint_poly (h α β γ : ℝ) (hh : 0 < h) (hP : ∀ z ∈ Set.Icc 0 h, 0 ≤ α + β * z + γ * z ^ 2) :
    ∫⁻ z, (Set.Icc 0 h).indicator (fun z => ENNReal.ofReal (α + β * z + γ * z ^ 2)) z =
      ENNReal.ofReal (α * h + β * h ^ 2 / 2 + γ * h ^ 3 / 3) := by
  have hc : Continuous fun z : ℝ => α + β * z + γ * z ^ 2 := by fun_prop
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun z => α * z + β * z ^ 2 / 2 + γ * z ^ 3 / 3)]
    · ring
    · intro x _
      have := (((hasDerivAt_id' x).const_mul α).add
        (((hasDerivAt_pow 2 x).const_mul β).div_const 2)).add
        (((hasDerivAt_pow 3 x).const_mul γ).div_const 3)
      convert this using 1
      norm_num
      ring
    · exact hc.intervalIntegrable _ _
  · exact hc.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz using hP z hz

lemma lin_nn {a b h z : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z ∈ Set.Icc 0 h) :
    0 ≤ a + (b - a) * z / h := by
  have : a + (b - a) * z / h = (a * (h - z) + b * z) / h := by field_simp; ring
  rw [this]
  apply div_nonneg _ hh.le
  nlinarith [hz.1, hz.2]

lemma expand (L₀ W₀ L₁ W₁ h z : ℝ) (hh : h ≠ 0) :
    (L₀ + (L₁ - L₀) * z / h) * (W₀ + (W₁ - W₀) * z / h) =
      L₀ * W₀ + ((L₀ * (W₁ - W₀) + W₀ * (L₁ - L₀)) / h) * z +
        ((L₁ - L₀) * (W₁ - W₀) / h ^ 2) * z ^ 2 := by
  field_simp; ring

lemma vol_solid {O u v : Pt} (hON : ON u v) {L₀ W₀ L₁ W₁ h : ℝ} (hh : 0 < h) (h0 : 0 ≤ L₀)
    (h1 : 0 ≤ W₀) (h2 : 0 ≤ L₁) (h3 : 0 ≤ W₁) :
    vol (solid O u v L₀ W₀ L₁ W₁ h) =
      h / 6 * (2 * L₀ * W₀ + L₀ * W₁ + L₁ * W₀ + 2 * L₁ * W₁) := by
  have hmeas : MeasurableSet (solid O u v L₀ W₀ L₁ W₁ h) := by
    have hc : Continuous fun q : Pt × ℝ => co O u q.1 := by unfold co; fun_prop
    have hc' : Continuous fun q : Pt × ℝ => co O v q.1 := by unfold co; fun_prop
    refine IsClosed.measurableSet ?_
    simp only [solid, Set.setOf_and]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le (continuous_abs.comp hc) (by fun_prop)).inter
          (isClosed_le (continuous_abs.comp hc') (by fun_prop))))
  have key : ∀ z, volume ((fun p : Pt => (p, z)) ⁻¹' solid O u v L₀ W₀ L₁ W₁ h) =
      (Set.Icc 0 h).indicator (fun z => ENNReal.ofReal (L₀ * W₀ +
        ((L₀ * (W₁ - W₀) + W₀ * (L₁ - L₀)) / h) * z +
        ((L₁ - L₀) * (W₁ - W₀) / h ^ 2) * z ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Set.Icc 0 h
    · rw [Set.indicator_of_mem hz]
      have : (fun p : Pt => (p, z)) ⁻¹' solid O u v L₀ W₀ L₁ W₁ h =
          rect O u v (L₀ + (L₁ - L₀) * z / h) (W₀ + (W₁ - W₀) * z / h) := by
        ext p; simp [solid, rect, hz.1, hz.2]
      rw [this, vol_rect hON (lin_nn hh h0 h2 hz) (lin_nn hh h1 h3 hz), expand _ _ _ _ _ _ hh.ne']
    · rw [Set.indicator_of_notMem hz]
      have : (fun p : Pt => (p, z)) ⁻¹' solid O u v L₀ W₀ L₁ W₁ h = ∅ := by
        ext p
        simp only [solid, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨a1, a2, -⟩
        exact hz ⟨a1, a2⟩
      rw [this, measure_empty]
  unfold vol
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas, lintegral_congr key,
    lint_poly h _ _ _ hh ?_, ENNReal.toReal_ofReal]
  · field_simp; ring
  · have := mul_nonneg (mul_nonneg hh.le (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two h0) h1) (mul_nonneg h0 h3)) (mul_nonneg h2 h1))
      (mul_nonneg (mul_nonneg zero_le_two h2) h3))) (by norm_num : (0:ℝ) ≤ 1 / 6)
    have e : L₀ * W₀ * h + (L₀ * (W₁ - W₀) + W₀ * (L₁ - L₀)) / h * h ^ 2 / 2 +
        (L₁ - L₀) * (W₁ - W₀) / h ^ 2 * h ^ 3 / 3 =
        h * (2 * L₀ * W₀ + L₀ * W₁ + L₁ * W₀ + 2 * L₁ * W₁) * (1 / 6) := by
      field_simp; ring
    rw [e]; exact this
  · intro z hz
    rw [← expand _ _ _ _ _ _ hh.ne']
    exact mul_nonneg (lin_nn hh h0 h2 hz) (lin_nn hh h1 h3 hz)

lemma vol_trapStd {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    volume {x : Pt | 0 ≤ x 0 ∧ x 0 ≤ l ∧ |x 1| ≤ (a + (b - a) * x 0 / l) / 2} =
      ENNReal.ofReal ((a + b) / 2 * l) := by
  set R : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ q.1 ≤ l ∧ |q.2| ≤ (a + (b - a) * q.1 / l) / 2} with hRdef
  have hR : MeasurableSet R := by
    refine IsClosed.measurableSet ?_
    simp only [hRdef, Set.setOf_and]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
  have : {x : Pt | 0 ≤ x 0 ∧ x 0 ≤ l ∧ |x 1| ≤ (a + (b - a) * x 0 / l) / 2} =
      (fun p : Pt => (p 0, p 1)) ⁻¹' R := rfl
  have key : ∀ x, volume (Prod.mk x ⁻¹' R) =
      (Set.Icc 0 l).indicator (fun x => ENNReal.ofReal (a + ((b - a) / l) * x + 0 * x ^ 2)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc 0 l
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' R = Set.Icc (-((a + (b - a) * x / l) / 2)) ((a + (b - a) * x / l) / 2) := by
        ext y; simp [hRdef, hx.1, hx.2, abs_le]
      rw [this, Real.volume_Icc]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' R = ∅ := by
        ext y
        simp only [hRdef, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨a1, a2, -⟩
        exact hx ⟨a1, a2⟩
      rw [this, measure_empty]
  rw [this, mpF.measure_preimage hR.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hR, lintegral_congr key, lint_poly l _ _ _ hl ?_]
  · congr 1; field_simp; ring
  · intro z hz
    have := lin_nn hl ha.le hb.le hz
    have e : a + (b - a) / l * z + 0 * z ^ 2 = a + (b - a) * z / l := by ring
    rw [e]; exact this

lemma area_trap {O u v : Pt} (hON : ON u v) {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    area (trap O u v a b l) = (a + b) / 2 * l := by
  have : trap O u v a b l = Euclid.BookI.Prop39to42Aux.aff O u v ''
      {x : Pt | 0 ≤ x 0 ∧ x 0 ≤ l ∧ |x 1| ≤ (a + (b - a) * x 0 / l) / 2} :=
    frame_eq hON (fun s t => 0 ≤ s ∧ s ≤ l ∧ |t| ≤ (a + (b - a) * s / l) / 2)
  unfold area
  rw [this, Euclid.BookI.Prop39to42Aux.volume_aff_image, abs_cross hON, ENNReal.ofReal_one, one_mul,
    vol_trapStd ha hb hl, ENNReal.toReal_ofReal (by positivity)]

lemma area_ball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = π * r ^ 2 := by
  unfold area
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

lemma ON_std : ON !₂[1, 0] !₂[0, 1] := by simp [ON]

end Hb

/-- `pku-qin-suan-shu-jia-r19`: For quality factor f in {5,6,7}, any height h>0 and b>0 bu per bundle: 16*f/b equals the [18] tax 240*f*h/(15*b) liang. False (e.g. f=5, h=2, b=1). -/
def c26 : Prop :=
  ∀ f h b : ℚ, (f = 5 ∨ f = 6 ∨ f = 7) → 0 < h → 0 < b → 16 * f / b = Hb.tax18 240 f h b

theorem c26_false : ¬ c26 := by
  intro H
  have := H 5 2 1 (Or.inl rfl) (by norm_num) (by norm_num)
  norm_num [Hb.tax18] at this

/-- `pku-qin-suan-shu-jia-p21`: For x>0: x/10 times the area of the disc of circumference 28 equals the area of the disc of circumference 30 iff x = 75/7. False; the true answer is 10*(30/28)^2 = 11 47/98. -/
def c27 : Prop :=
  ∀ (O : Pt) (x : ℝ), 0 < x →
    (x / 10 * area (Metric.ball O (28 / (2 * π))) = area (Metric.ball O (30 / (2 * π))) ↔
      x = 75 / 7)

theorem c27_false : ¬ c27 := by
  intro H
  have h := (H 0 (75 / 7) (by norm_num)).2 rfl
  rw [Hb.area_ball _ (by positivity), Hb.area_ball _ (by positivity)] at h
  have hp := Real.pi_pos
  field_simp at h
  nlinarith [h]

/-- `pku-qin-suan-shu-jia-r23`: If the shrunk rate n + m/81 (m<81) equals w*T/E (weight per bundle times tax field over tally), then w*T*81/(81n+m) = E. -/
def c28 : Prop :=
  ∀ (w T E : ℚ) (n m : ℕ), 0 < w → 0 < T → 0 < E → m < 81 →
    (n : ℚ) + (m : ℚ) / 81 = w * T / E → w * T * 81 / (81 * (n : ℚ) + (m : ℚ)) = E

theorem c28_true : c28 := by
  intro w T E n m hw hT hE _ h
  have h81 : (81 * (n : ℚ) + (m : ℚ)) = 81 * (w * T / E) := by rw [← h]; ring
  rw [h81]
  field_simp

/-- `pku-qin-suan-shu-jia-r27a`: For a square of side s>0, moving each side out by 1 (side s+2) gives perimeter 4s+8; moving in by 1 (s>2) gives 4s-8. -/
def c29 : Prop :=
  ∀ s : ℝ, 0 < s → 4 * (s + 2) = 4 * s + 8 ∧ (2 < s → 4 * (s - 2) = 4 * s - 8)

theorem c29_true : c29 := fun s _ => ⟨by ring, fun _ => by ring⟩

/-- `pku-qin-suan-shu-jia-r27b`: For a circle of radius r>0, radius r+1 gives circumference 2*pi*r + 6, and (r>1) radius r-1 gives 2*pi*r - 6. False: the change is 2*pi. -/
def c30 : Prop :=
  ∀ r : ℝ, 0 < r → 2 * π * (r + 1) = 2 * π * r + 6 ∧ (1 < r → 2 * π * (r - 1) = 2 * π * r - 6)

theorem c30_false : ¬ c30 := by
  intro H
  have := (H 1 one_pos).1
  linarith [Real.pi_gt_three]

/-- `pku-qin-suan-shu-jia-r34`: For a length L > 0 and n > 0 men, a real x satisfies n x = L iff x = L/n. -/
def c31 : Prop := ∀ (L : ℝ) (n : ℕ), 0 < L → 0 < n → ∀ x : ℝ, (n : ℝ) * x = L ↔ x = L / n

theorem c31_true : c31 := by
  intro L n _ hn x
  have : (n : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff this, mul_comm]

/-- `pku-qin-suan-shu-jia-r36`: If a rope of length L = h + e hangs from height h and reaches distance d with L^2 = h^2 + d^2, then L = (d^2+e^2)/(2e); and the only positive L, h with L = h+1, L^2 = h^2+25 are 13 and 12. -/
def c32 : Prop :=
  (∀ d e h L : ℝ, 0 < d → 0 < e → 0 < h → L = h + e → L ^ 2 = h ^ 2 + d ^ 2 →
      L = (d ^ 2 + e ^ 2) / (2 * e)) ∧
    ∀ L h : ℝ, 0 < L → 0 < h → ((L = h + 1 ∧ L ^ 2 = h ^ 2 + 5 ^ 2) ↔ (L = 13 ∧ h = 12))

theorem c32_true : c32 := by
  refine ⟨fun d e h L hd he hh hL hP => ?_, fun L h hL hh => ?_⟩
  · rw [eq_div_iff (by positivity)]
    subst hL
    linear_combination hP
  · constructor
    · rintro ⟨h1, h2⟩
      subst h1
      have : h = 12 := by linear_combination h2 / 2
      subst this; norm_num
    · rintro ⟨rfl, rfl⟩; norm_num

/-- `pku-qin-suan-shu-jia-r38`: For positive whole a,b,c,d: a/b + c/d = (ad+cb)/(bd), and it equals the whole quotient plus the remainder over bd. -/
def c33 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) ∧
    (a : ℚ) / b + (c : ℚ) / d = (((a * d + c * b) / (b * d) : ℕ) : ℚ) +
      (((a * d + c * b) % (b * d) : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c33_true : c33 := by
  intro a b c d _ hb _ hd
  have e : (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) := by
    have : (b : ℚ) ≠ 0 := by positivity
    have : (d : ℚ) ≠ 0 := by positivity
    push_cast; field_simp
  exact ⟨e, by rw [e]; exact Hb.dm _ _ (Nat.mul_pos hb hd)⟩

/-- `pku-qin-suan-shu-jia-r39`: For positive a, b, mutual subtraction yields g dividing both with a/b = (a/g)/(b/g); and for 10/15 it yields 5, giving 2/3. -/
def c34 : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b →
    Hb.subRed a b ∣ a ∧ Hb.subRed a b ∣ b ∧
      (a : ℚ) / b = ((a / Hb.subRed a b : ℕ) : ℚ) / ((b / Hb.subRed a b : ℕ) : ℚ)) ∧
    Hb.subRed 10 15 = 5 ∧ 10 / Hb.subRed 10 15 = 2 ∧ 15 / Hb.subRed 10 15 = 3

theorem c34_true : c34 := by
  have e : ∀ a b, Hb.subRed a b = Nat.gcd a b := fun a b => Hb.subRed_eq (a + b) a b le_rfl
  refine ⟨fun a b ha hb => ?_, ?_⟩
  · rw [e]
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
    refine ⟨Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b, ?_⟩
    have hg' : ((Nat.gcd a b : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_div (Nat.gcd_dvd_left a b) hg', Nat.cast_div (Nat.gcd_dvd_right a b) hg']
    have : (b : ℚ) ≠ 0 := by positivity
    field_simp
  · rw [e]; norm_num

/-- `pku-qin-suan-shu-jia-r41`: For positive whole a,b,c,d: (a/b)(c/d) = (ac)/(bd). -/
def c35 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a : ℚ) / b * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c35_true : c35 := by
  intro a b c d _ _ _ _
  push_cast; rw [div_mul_div_comm]

/-- `pku-qin-suan-shu-jia-r42`: In chi: a body on a 1 cun by 1 cun base of height x has volume x/100, and a strip 1 cun wide and x long has area x/10. -/
def c36 : Prop :=
  ∀ O u v : Pt, Hb.ON u v → ∀ x : ℝ, 0 < x →
    Hb.vol (Hb.solid O u v (1 / 10) (1 / 10) (1 / 10) (1 / 10) x) = x / 100 ∧
      area (Hb.rect O u v (1 / 10) x) = x / 10

theorem c36_true : c36 := by
  intro O u v hON x hx
  refine ⟨?_, ?_⟩
  · rw [Hb.vol_solid hON hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; ring
  · unfold area
    rw [Hb.vol_rect hON (by norm_num) hx.le, ENNReal.toReal_ofReal (by positivity)]; ring

/-- `pku-qin-suan-shu-jia-r44`: For every wall-shaped granary (trapezoidal section, upper width a, lower width b, length L, height h), its volume equals ((b/2 + a)L + (a/2 + b)L)/3; refuted (height omitted). -/
def c37 : Prop :=
  ∀ O u v : Pt, Hb.ON u v → ∀ a b L h : ℝ, 0 < a → 0 < b → 0 < L → 0 < h →
    Hb.vol (Hb.solid O u v L b L a h) = ((b / 2 + a) * L + (a / 2 + b) * L) / 3

theorem c37_false : ¬ c37 := by
  intro H
  have := H 0 _ _ Hb.ON_std 1 1 1 2 one_pos one_pos one_pos two_pos
  rw [Hb.vol_solid Hb.ON_std two_pos zero_le_one zero_le_one zero_le_one zero_le_one] at this
  norm_num at this

/-- `pku-qin-suan-shu-jia-r49`: For a linear quantity m x + k with trial a1 giving excess E > 0 and trial a2 giving deficit D > 0, x = (E a2 + D a1)/(E + D) gives exactly 0. -/
def c38 : Prop :=
  ∀ m k a₁ a₂ E D : ℚ, 0 < E → 0 < D → m * a₁ + k = E → m * a₂ + k = -D →
    m * ((E * a₂ + D * a₁) / (E + D)) + k = 0

theorem c38_true : c38 := by
  intro m k a₁ a₂ E D hE hD h1 h2
  have hED : E + D ≠ 0 := by positivity
  rw [show m * ((E * a₂ + D * a₁) / (E + D)) + k = (m * (E * a₂ + D * a₁) + k * (E + D)) / (E + D) by
    field_simp]
  rw [div_eq_zero_iff]; left
  linear_combination E * h2 + D * h1

/-- `pku-qin-suan-shu-yi-p1`: A solid with a rectangular base b long and c thick tapering linearly to a top ridge of length a at height h has volume (a/2+b)*c*h/3, in any position. -/
def c39 : Prop :=
  ∀ O u v : Pt, Hb.ON u v → ∀ a b c h : ℝ, 0 < a → 0 < b → 0 < c → 0 < h →
    Hb.vol (Hb.solid O u v b c a 0 h) = (a / 2 + b) * c * h / 3

theorem c39_true : c39 := by
  intro O u v hON a b c h ha hb hc hh
  rw [Hb.vol_solid hON hh hb.le hc.le ha.le le_rfl]; ring

/-- `pku-qin-suan-shu-yi-p6`: For whole V > 0 and divisor D > 0, V/D equals the quotient plus (10 times remainder div D)/10 plus (10 times remainder mod D)/D/10. -/
def c40 : Prop := ∀ V D : ℕ, 0 < V → 0 < D →
  (V : ℚ) / D = ((V / D : ℕ) : ℚ) + ((10 * (V % D) / D : ℕ) : ℚ) / 10 + ((10 * (V % D) % D : ℕ) : ℚ) / D / 10

theorem c40_true : c40 := by
  intro V d _ hd
  have h2 := Hb.dm (10 * (V % d)) d hd
  push_cast at h2
  rw [Hb.dm V d hd]
  have : ((V % d : ℕ) : ℚ) / d = (10 * ((V % d : ℕ) : ℚ) / d) / 10 := by ring
  rw [this, h2]
  have : (d : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- `pku-qin-suan-shu-yi-p8-rule`: A rectangular block w wide, l long, h high (any position) has volume w*l*h. -/
def c41 : Prop :=
  ∀ O u v : Pt, Hb.ON u v → ∀ w l h : ℝ, 0 < w → 0 < l → 0 < h →
    Hb.vol (Hb.solid O u v l w l w h) = w * l * h

theorem c41_true : c41 := by
  intro O u v hON w l h hw hl hh
  rw [Hb.vol_solid hON hh hl.le hw.le hl.le hw.le]; ring

/-- **yuelu-qin-shu-p1-3-rule**. "The rule: with the same denominator, the numerators are added;
multiply the numerators by each other [and let the denominators be multiplied — supplied by the
editors]." Only the addition clause asserts a complete rule. -/
def c42 : Prop :=
  ∀ a b d : ℕ, 0 < a → 0 < b → 0 < d → (a : ℚ) / d + (b : ℚ) / d = ((a + b : ℕ) : ℚ) / d

theorem c42_true : c42 := by
  intro a b d _ _ _
  push_cast; ring

/-- **yuelu-qin-shu-p1-12**. "Winnowing-basket field: add the bu of the tongue and the heel and
halve it for the width; the line through the middle of the tongue to the middle of the heel is the
length; multiply them, and that gives the area in bu." -/
def c43 : Prop :=
  ∀ O u v : Pt, Hb.ON u v → ∀ a b l : ℝ, 0 < a → 0 < b → 0 < l →
    area (Hb.trap O u v a b l) = (a + b) / 2 * l

theorem c43_true : c43 := by
  intro O u v hON a b l ha hb hl
  exact Hb.area_trap hON ha hb hl

/-- **yuelu-qin-shu-p1-13a**. "Rule for the circular field: circumference times circumference,
divide by twelve." -/
def c44 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.ball O r) = (2 * π * r) ^ 2 / 12

theorem c44_false : ¬ c44 := by
  intro H
  have h := H 0 1 one_pos
  rw [Hb.area_ball _ zero_le_one] at h
  nlinarith [Real.pi_gt_three, Real.pi_pos]

/-- **yuelu-qin-shu-p1-13b**. "Another rule: half the circumference [times] half the diameter, the
field is fixed; the diameter times the circumference, divide by four; half the diameter times the
circumference, divide by two." (【乘】 supplied by the editors; the juxtaposition already names the
product.) -/
def c45 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    area (Metric.ball O r) = (2 * π * r) / 2 * ((2 * r) / 2) ∧
      area (Metric.ball O r) = (2 * r) * (2 * π * r) / 4 ∧
      area (Metric.ball O r) = (2 * r) / 2 * (2 * π * r) / 2

theorem c45_true : c45 := by
  intro O r hr
  rw [Hb.area_ball _ hr.le]
  refine ⟨by ring, by ring, by ring⟩

/-- **yuelu-qin-shu-p2-1**. "Rule for combining fractions: denominator times denominator is the
divisor; the numerators crosswise times the denominators, combined, are the dividend; divide the
dividend by the divisor, each gives one; what falls short of the divisor is named as a fraction of
the divisor." -/
def c46 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) ∧
    (a : ℚ) / b + (c : ℚ) / d = (((a * d + c * b) / (b * d) : ℕ) : ℚ) +
      (((a * d + c * b) % (b * d) : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

theorem c46_true : c46 := c33_true

/-- **yuelu-qin-shu-p6-5**. "The rule for all food and work: the number of people is the divisor,
the zhang of food or work the dividend; each divisor gives one zhang; what falls short of a zhang,
multiply by ten, each divisor gives one chi; what falls short of a chi, multiply by ten, each
divisor gives one cun to a person; what falls short of a cun is named as a fraction." -/
def c47 : Prop :=
  ∀ W n : ℕ, 0 < W → 0 < n →
    (W : ℚ) / n = ((W / n : ℕ) : ℚ) + ((10 * (W % n) / n : ℕ) : ℚ) / 10 +
      ((10 * (10 * (W % n) % n) / n : ℕ) : ℚ) / 100 +
      ((10 * (10 * (W % n) % n) % n : ℕ) : ℚ) / n / 100

theorem c47_true : c47 := by
  intro W n _ hn
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have h2 := Hb.dm (10 * (W % n)) n hn
  have h3 := Hb.dm (10 * (10 * (W % n) % n)) n hn
  push_cast at h2 h3
  rw [Hb.dm W n hn]
  have e1 : ((W % n : ℕ) : ℚ) / n = (10 * ((W % n : ℕ) : ℚ) / n) / 10 := by ring
  rw [e1, h2]
  have e2 : ((10 * (W % n) % n : ℕ) : ℚ) / n = (10 * ((10 * (W % n) % n : ℕ) : ℚ) / n) / 10 := by
    ring
  rw [e2, h3]
  field_simp
  ring

/-- **yuelu-qin-shu-p6-14**. "Rule for buying rice: the unit price is the divisor; the coins with
which one wants to buy rice multiply one shi, as the dividend; each divisor gives one sheng."
(Price `P` coins per shi of 100 sheng.) -/
def c48 : Prop :=
  ∀ P C x : ℚ, 0 < P → 0 < C → 0 < x → (x * P / 100 = C ↔ x = C * 100 / P)

theorem c48_true : c48 := by
  intro P C x hP _ _
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- **yuelu-qin-shu-p8-4**. "Rule for building a wall: add the upper and lower thickness and halve
it, multiply by the length [height supplied by the editors], and that gives the chi." As the
scribe wrote it: volume = half the sum of the thicknesses times the length. -/
def c49 : Prop :=
  ∀ O u v : Pt, Hb.ON u v → ∀ a b h L : ℝ, 0 < a → 0 < b → 0 < h → 0 < L →
    Hb.vol (Hb.solid O u v L b L a h) = (a + b) / 2 * L

theorem c49_false : ¬ c49 := by
  intro H
  have := H 0 _ _ Hb.ON_std 1 1 2 1 one_pos one_pos two_pos one_pos
  rw [Hb.vol_solid Hb.ON_std two_pos zero_le_one zero_le_one zero_le_one zero_le_one] at this
  norm_num at this

/-- **yuelu-qin-shu-p8-8**. "... chi; volume 15,600 chi. The rule: upper thickness times upper
length, lower thickness times lower length, add them; again add upper and lower [thickness] and the
lengths and multiply; together 2,600; multiply by the height, divide by six." Stated: the rule for
the volume (upper thickness `a`, upper length `b`, lower thickness `c`, lower length `d`). -/
def c50 : Prop :=
  ∀ O u v : Pt, Hb.ON u v → ∀ a b c d h : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < h →
    Hb.vol (Hb.solid O u v d c b a h) = (a * b + c * d + (a + c) * (b + d)) * h / 6

theorem c50_true : c50 := by
  intro O u v hON a b c d h ha hb hc hd hh
  rw [Hb.vol_solid hON hh hd.le hc.le hb.le ha.le]; ring

end OldestOpen.Listed.r3u15
