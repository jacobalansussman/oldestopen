import Mathlib
import OldestOpen.Euclid.Basic

/-!
Conventions (half a of unit r3u08).
* Plane geometry is in `OldestOpen.Euclid.Pt` (the Euclidean plane), angles are Mathlib's unoriented
  angles in radians.
* A circle of radius r has circumference 2πr and diameter 2r.
* A polygon inscribed in the circle of centre c and radius r has its vertices at the points
  `Ha.onC c r θ` (angle θ on that circle), taken in order θ 0 < θ 1 < ... < θ n = θ 0 + 2π;
  the point at θ n is the first vertex again, so the n summands are the n sides.
  An equilateral polygon inscribed in a circle is regular: vertices at θ₀ + 2πi/n.
* A sphere (solid) of radius r is the closed ball in `EuclideanSpace ℝ (Fin 3)`; its size is its
  Lebesgue measure.
* Terms of a progression "from the unit" are counted from the unit, which is the first term:
  the k-th term is a^(k-1). "Distant from X by as many terms as Y is from the unit" counts
  inclusively, as in Archimedes' own proof (Δ, the 4th term, is "as far from the unit" as Λ,
  the 11th, is from Θ, the 8th).
-/

namespace OldestOpen.Listed.r3u08

open Real EuclideanGeometry MeasureTheory OldestOpen.Euclid

namespace Ha

/-- The point at angle θ on the circle of centre `c` and radius `r`. -/
noncomputable def onC (c : Pt) (r θ : ℝ) : Pt := !₂[c 0 + r * cos θ, c 1 + r * sin θ]

lemma onC0 (c : Pt) (r θ : ℝ) : onC c r θ 0 = c 0 + r * cos θ := by simp [onC]
lemma onC1 (c : Pt) (r θ : ℝ) : onC c r θ 1 = c 1 + r * sin θ := by simp [onC]

lemma dist_onC (c : Pt) (r a b : ℝ) (hr : 0 ≤ r) :
    dist (onC c r a) (onC c r b) = r * √(2 - 2 * cos (b - a)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, onC0, onC0, onC1, onC1]
  have h : (c 0 + r * cos a - (c 0 + r * cos b)) ^ 2 + (c 1 + r * sin a - (c 1 + r * sin b)) ^ 2
      = r ^ 2 * (2 - 2 * cos (b - a)) := by
    rw [cos_sub]
    linear_combination r ^ 2 * sin_sq_add_cos_sq a + r ^ 2 * sin_sq_add_cos_sq b
  rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

lemma chord_lt (c : Pt) {r a b : ℝ} (hr : 0 < r) (h : a < b) :
    dist (onC c r a) (onC c r b) < r * (b - a) := by
  rw [dist_onC c r a b hr.le]
  apply mul_lt_mul_of_pos_left _ hr
  rw [Real.sqrt_lt' (by linarith)]
  have := Real.one_sub_sq_div_two_lt_cos (x := b - a) (sub_pos.mpr h).ne'
  linarith

lemma sin_conc {t y : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy : 0 < y) (hyπ : y ≤ π) :
    t * sin y < sin (t * y) := by
  have := strictConcaveOn_sin_Icc.2 (⟨le_rfl, pi_pos.le⟩ : (0:ℝ) ∈ Set.Icc 0 π)
    (⟨hy.le, hyπ⟩ : y ∈ Set.Icc 0 π) hy.ne (by linarith : (0:ℝ) < 1 - t) ht0 (by ring)
  simpa [smul_eq_mul] using this

lemma arctan_conc : StrictConcaveOn ℝ (Set.Ici 0) arctan := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) continuous_arctan.continuousOn
  rw [interior_Ici, Real.deriv_arctan]
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

lemma arctan_conc' {t u : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hu : 0 < u) :
    t * arctan u < arctan (t * u) := by
  have := arctan_conc.2 (Set.mem_Ici.mpr le_rfl : (0:ℝ) ∈ Set.Ici 0) (Set.mem_Ici.mpr hu.le) hu.ne
    (by linarith : (0:ℝ) < 1 - t) ht0 (by ring)
  simpa [smul_eq_mul] using this

/-- The k-th term (counted from the unit, the first) of the progression 1, 10, 100, ... -/
def t10 (k : ℕ) : ℕ := 10 ^ (k - 1)

end Ha

/-- `archimedes-sand-reckoner-s03`: For every point c of space and r > 0, the 2-dimensional Hausdorff measure of {c} is 0, and no natural multiple of it exceeds the Hausdorff measure of the sphere of centre c and radius r. -/
def c02 : Prop :=
  ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r →
    μH[2] ({c} : Set (EuclideanSpace ℝ (Fin 3))) = 0 ∧
      ∀ n : ℕ, ¬ (μH[2] (Metric.sphere c r) < n * μH[2] ({c} : Set (EuclideanSpace ℝ (Fin 3))))

theorem c02_true : c02 := by
  intro c r _
  have h : μH[2] ({c} : Set (EuclideanSpace ℝ (Fin 3))) = 0 := by
    haveI := Measure.nullSingletonClass_hausdorff (X := EuclideanSpace ℝ (Fin 3)) (d := 2)
      (by norm_num)
    exact measure_singleton c
  exact ⟨h, fun n => by simp [h]⟩

/-- `archimedes-sand-reckoner-s15`: Eye E a point, cylinder circle (O1,r1) with tangent points T1,T2, sun disc (O2,r2) with tangent points U1,U2, angle O2 E O1 < pi/2: if points of the sun lie on both sides of line EO1 at angles from EO1 greater than angle T1 E O1, then angle T1 E T2 < angle U1 E U2. -/
def c08 : Prop :=
  ∀ (E O₁ O₂ T₁ T₂ U₁ U₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → r₁ < dist E O₁ → r₂ < dist E O₂ →
    (T₁ ≠ T₂ ∧ dist O₁ T₁ = r₁ ∧ dist O₁ T₂ = r₁ ∧ ∠ E T₁ O₁ = π / 2 ∧ ∠ E T₂ O₁ = π / 2) →
    (U₁ ≠ U₂ ∧ dist O₂ U₁ = r₂ ∧ dist O₂ U₂ = r₂ ∧ ∠ E U₁ O₂ = π / 2 ∧ ∠ E U₂ O₂ = π / 2) →
    ∠ O₂ E O₁ < π / 2 →
    (∃ P Q : Pt, dist P O₂ ≤ r₂ ∧ dist Q O₂ ≤ r₂ ∧ ∠ T₁ E O₁ < ∠ P E O₁ ∧ ∠ T₁ E O₁ < ∠ Q E O₁ ∧
      (line[ℝ, E, O₁]).SOppSide P Q) →
    ∠ T₁ E T₂ < ∠ U₁ E U₂

/-- `archimedes-sand-reckoner-s17`: Same notation as c08: if every point of the sun disc makes with EO1 an angle at most angle T1 E O1 (the cylinder hides the whole sun), then angle U1 E U2 <= angle T1 E T2. -/
def c09 : Prop :=
  ∀ (E O₁ O₂ T₁ T₂ U₁ U₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → r₁ < dist E O₁ → r₂ < dist E O₂ →
    (T₁ ≠ T₂ ∧ dist O₁ T₁ = r₁ ∧ dist O₁ T₂ = r₁ ∧ ∠ E T₁ O₁ = π / 2 ∧ ∠ E T₂ O₁ = π / 2) →
    (U₁ ≠ U₂ ∧ dist O₂ U₁ = r₂ ∧ dist O₂ U₂ = r₂ ∧ ∠ E U₁ O₂ = π / 2 ∧ ∠ E U₂ O₂ = π / 2) →
    (∀ P : Pt, dist P O₂ ≤ r₂ → ∠ P E O₁ ≤ ∠ T₁ E O₁) →
    ∠ U₁ E U₂ ≤ ∠ T₁ E T₂

/-- `archimedes-sand-reckoner-s20`: For every circle of centre c and radius r > 0 and every polygon of n >= 3 vertices inscribed in it (vertices at angles theta_0 < theta_1 < ... < theta_n = theta_0 + 2 pi, the last being the first again), the sum of the n sides divided by r is less than 44/7. -/
def c11 : Prop :=
  ∀ (c : Pt) (r : ℝ) (n : ℕ) (θ : ℕ → ℝ), 0 < r → 3 ≤ n → (∀ i < n, θ i < θ (i + 1)) →
    θ n = θ 0 + 2 * π →
    (∑ i ∈ Finset.range n, dist (Ha.onC c r (θ i)) (Ha.onC c r (θ (i + 1)))) / r < 44 / 7

theorem c11_true : c11 := by
  intro c r n θ hr hn hθ hθn
  have key : ∀ i ∈ Finset.range n, dist (Ha.onC c r (θ i)) (Ha.onC c r (θ (i + 1)))
      < r * (θ (i + 1) - θ i) := fun i hi => Ha.chord_lt c hr (hθ i (Finset.mem_range.mp hi))
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) key
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => θ i), hθn] at hs
  rw [div_lt_iff₀ hr]
  have := mul_pos hr (by linarith [pi_lt_d4] : (0:ℝ) < 44 / 7 - 2 * π)
  nlinarith

/-- `archimedes-sand-reckoner-s21`: For every circle of radius r > 0 (diameter 2r, circumference 2 pi r): 3(2r) < 2 pi r and 2 pi r - 3(2r) < (2r)/7. -/
def c12 : Prop :=
  ∀ r : ℝ, 0 < r → 3 * (2 * r) < 2 * π * r ∧ 2 * π * r - 3 * (2 * r) < (2 * r) / 7

theorem c12_true : c12 := by
  intro r hr
  constructor
  · nlinarith [pi_gt_three]
  · nlinarith [pi_lt_d4]

/-- `archimedes-sand-reckoner-s22`: For right triangles ABC, A'B'C' (right angles at B, B', non-degenerate) with AB = A'B' and B'C' < BC: AC/A'C' < angle B'C'A' / angle BCA < BC/B'C'. -/
def c13 : Prop :=
  ∀ A B C A' B' C' : Pt, ∠ A B C = π / 2 → ∠ A' B' C' = π / 2 → A ≠ B → B ≠ C → A' ≠ B' →
    B' ≠ C' → dist A B = dist A' B' → dist B' C' < dist B C →
    dist A C / dist A' C' < ∠ B' C' A' / ∠ B C A ∧ ∠ B' C' A' / ∠ B C A < dist B C / dist B' C'

theorem c13_true : c13 := by
  intro A B C A' B' C' h1 h2 hAB hBC hAB' hBC' hleg hlt
  have sα := sin_angle_of_angle_eq_pi_div_two h1 (Or.inl hAB)
  have sβ := sin_angle_of_angle_eq_pi_div_two h2 (Or.inl hAB')
  have tα := tan_angle_of_angle_eq_pi_div_two h1
  have tβ := tan_angle_of_angle_eq_pi_div_two h2
  have pα := angle_pos_of_angle_eq_pi_div_two h1 (Or.inl hAB)
  have pβ := angle_pos_of_angle_eq_pi_div_two h2 (Or.inl hAB')
  have lα := angle_lt_pi_div_two_of_angle_eq_pi_div_two h1 hBC.symm
  have lβ := angle_lt_pi_div_two_of_angle_eq_pi_div_two h2 hBC'.symm
  have py1 := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h1
  have py2 := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A' B' C').2 h2
  rw [dist_comm C B] at tα py1
  rw [dist_comm C' B'] at tβ py2
  set α := ∠ B C A
  set β := ∠ B' C' A'
  set k := dist A B
  set h₁ := dist A C
  set h₂ := dist A' C'
  set b₁ := dist B C
  set b₂ := dist B' C'
  have hk : 0 < k := dist_pos.mpr hAB
  have hb₂ : 0 < b₂ := dist_pos.mpr hBC'
  have hb₁ : 0 < b₁ := by linarith
  rw [← hleg] at sβ tβ py2
  have hh₁ : 0 < h₁ := by
    have : 0 < h₁ * h₁ := by nlinarith
    nlinarith [dist_nonneg (x := A) (y := C)]
  have hh₂ : 0 < h₂ := by
    have : 0 < h₂ * h₂ := by nlinarith
    nlinarith [dist_nonneg (x := A') (y := C')]
  have hαβ : α < β := by
    rw [← strictMonoOn_tan.lt_iff_lt ⟨by linarith, lα⟩ ⟨by linarith, lβ⟩, tα, tβ]
    exact div_lt_div_of_pos_left hk hb₂ hlt
  constructor
  · have hc := Ha.sin_conc (t := α / β) (y := β) (div_pos pα pβ) ((div_lt_one pβ).2 hαβ) pβ
      (by linarith [pi_pos])
    rw [div_mul_cancel₀ _ pβ.ne', sα, sβ] at hc
    rw [div_lt_div_iff₀ hh₂ pα]
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hh₁] at hc
    nlinarith
  · have tαp : 0 < tan α := by rw [tα]; positivity
    have tβp : 0 < tan β := by rw [tβ]; positivity
    have htt : tan α < tan β := by rw [tα, tβ]; exact div_lt_div_of_pos_left hk hb₂ hlt
    have hc := Ha.arctan_conc' (t := tan α / tan β) (u := tan β) (div_pos tαp tβp)
      ((div_lt_one tβp).2 htt) tβp
    rw [div_mul_cancel₀ _ tβp.ne', arctan_tan (by linarith) lα, arctan_tan (by linarith) lβ,
      tα, tβ] at hc
    rw [div_lt_div_iff₀ pα hb₂]
    have e : k / b₁ / (k / b₂) = b₂ / b₁ := by field_simp
    rw [e, div_mul_eq_mul_div, div_lt_iff₀ hb₁] at hc
    nlinarith

/-- `archimedes-sand-reckoner-s24`: For every circle of centre c, radius r > 0, every starting angle theta_0 and every n > 6, the diameter 2r is less than one third of the perimeter of the regular n-gon inscribed with vertices at theta_0 + 2 pi i/n. -/
def c15 : Prop :=
  ∀ (c : Pt) (r θ₀ : ℝ) (n : ℕ), 0 < r → 6 < n →
    2 * r < (∑ i ∈ Finset.range n, dist (Ha.onC c r (θ₀ + 2 * π * i / n))
      (Ha.onC c r (θ₀ + 2 * π * (i + 1) / n))) / 3

theorem c15_true : c15 := by
  intro c r θ₀ n hr hn
  have hn' : (6:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hd : ∀ i : ℕ, dist (Ha.onC c r (θ₀ + 2 * π * i / n)) (Ha.onC c r (θ₀ + 2 * π * (i + 1) / n))
      = r * (2 * sin (π / n)) := by
    intro i
    rw [Ha.dist_onC c r _ _ hr.le]
    have e : θ₀ + 2 * π * (i + 1) / n - (θ₀ + 2 * π * i / n) = 2 * (π / n) := by
      field_simp; ring
    have e2 : 2 - 2 * cos (2 * (π / n)) = (2 * sin (π / n)) ^ 2 := by
      rw [cos_two_mul]; linear_combination (-4) * sin_sq_add_cos_sq (π / n)
    have hs : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hn0).2 (by nlinarith [pi_pos]))
    rw [e, e2, Real.sqrt_sq (by positivity)]
  simp only [hd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc := Ha.sin_conc (t := 6 / n) (y := π / 6) (by positivity) ((div_lt_one hn0).2 hn')
    (by positivity) (by linarith [pi_pos])
  rw [sin_pi_div_six, show 6 / (n:ℝ) * (π / 6) = π / n by field_simp] at hc
  have h3 : 3 < (n:ℝ) * sin (π / n) := by
    have := mul_lt_mul_of_pos_left hc hn0
    rw [show (n:ℝ) * (6 / n * (1 / 2)) = 3 by field_simp; ring] at this
    exact this
  nlinarith

/-- `archimedes-sand-reckoner-s25`: For every circle of radius r > 0: 3(2r) < 2 pi r. -/
def c16 : Prop := ∀ r : ℝ, 0 < r → 3 * (2 * r) < 2 * π * r

theorem c16_true : c16 := by
  intro r hr
  nlinarith [pi_gt_three]

/-- `archimedes-sand-reckoner-s29`: In the progression t(k)=10^(k-1): t8 = 1000 myriads, t9 = 10 t8 = a myriad myriads, t16 = 1000 myriads of t9, t17 = 10 t16 = a myriad myriads of t9, and every j-th term (1<=j<=8) of the (n+1)-th octad is 10^(j-1) units (10^8)^n. -/
def c17 : Prop :=
  Ha.t10 8 = 1000 * 10000 ∧ Ha.t10 9 = 10 * Ha.t10 8 ∧ Ha.t10 9 = 10000 * 10000 ∧
  Ha.t10 16 = 1000 * 10000 * Ha.t10 9 ∧ Ha.t10 17 = 10 * Ha.t10 16 ∧
  Ha.t10 17 = 10000 * 10000 * Ha.t10 9 ∧
  ∀ n j : ℕ, 1 ≤ j → j ≤ 8 → Ha.t10 (8 * n + j) = 10 ^ (j - 1) * (10 ^ 8) ^ n

theorem c17_true : c17 := by
  refine ⟨by norm_num [Ha.t10], by norm_num [Ha.t10], by norm_num [Ha.t10], by norm_num [Ha.t10],
    by norm_num [Ha.t10], by norm_num [Ha.t10], ?_⟩
  intro n j hj1 hj8
  rw [Ha.t10, show 8 * n + j - 1 = (j - 1) + 8 * n by omega, pow_add, pow_mul]

/-- `archimedes-sand-reckoner-s30`: For every number a >= 1 and places 1 <= p <= q in the progression 1, a, a^2, ... (k-th term a^(k-1)), there is a place m >= 1 with a^(p-1) * a^(q-1) = a^(m-1), m - q + 1 = p (counting inclusively from the greater factor to the product gives p terms), and m = p + q - 1. -/
def c18 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ p q : ℕ, 1 ≤ p → p ≤ q →
    ∃ m : ℕ, 1 ≤ m ∧ a ^ (p - 1) * a ^ (q - 1) = a ^ (m - 1) ∧ m - q + 1 = p ∧ m = p + q - 1

theorem c18_true : c18 := by
  intro a _ p q hp hpq
  refine ⟨p + q - 1, by omega, ?_, by omega, rfl⟩
  rw [← pow_add]
  congr 1
  omega

/-- `archimedes-sand-reckoner-s31`: For any two solid spheres (closed balls) in space of radii r1, r2 > 0, the ratio of their volumes (Lebesgue measure) equals (2r1/2r2)^3. -/
def c19 : Prop :=
  ∀ (x y : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    (volume (Metric.closedBall x r₁)).toReal / (volume (Metric.closedBall y r₂)).toReal
      = ((2 * r₁) / (2 * r₂)) ^ 3

theorem c19_true : c19 := by
  intro x y r₁ r₂ h1 h2
  rw [Measure.addHaar_closedBall volume x h1.le, Measure.addHaar_closedBall volume y h2.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hU : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  field_simp

/-- archimedes-catoptrica-c4 (Scholia in Eucl. Catoptr. 8; Heiberg pp. 348-349). "But also Θ
equals Λ ... or because the horn-like angle is less than every acute angle ..." Stated: the
horn-like angle between the circle (centre O, radius r, through P) and its tangent PT at P is
less than every acute rectilinear angle TPQ on the circle's side: the arm PQ, near P, runs
inside the circle. The equality of Θ and Λ depends on the scholion's figure and is not stated. -/
def c23 : Prop :=
  ∀ (O P T Q : Pt) (r : ℝ), 0 < r → dist O P = r → ∠ O P T = π / 2 → 0 < ∠ T P Q →
    ∠ T P Q < π / 2 → ∠ O P Q < π / 2 →
    ∃ ε > 0, ∀ s : ℝ, 0 < s → s < ε → dist O (AffineMap.lineMap P Q s) < r

theorem c23_true : c23 := by
  intro O P T Q r hr hOP _ _ _ hOPQ
  have hv : ‖O - P‖ = r := by rw [← dist_eq_norm]; exact hOP
  have hw : Q - P ≠ 0 := by
    intro hw
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hw,
      InnerProductGeometry.angle_zero_right] at hOPQ
    linarith
  have hang : InnerProductGeometry.angle (O - P) (Q - P) < π / 2 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub] at hOPQ; exact hOPQ
  have hwn : 0 < ‖Q - P‖ := norm_pos_iff.mpr hw
  have hc : 0 < @inner ℝ _ _ (O - P) (Q - P) := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
    apply mul_pos
    · apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [InnerProductGeometry.angle_nonneg (O - P) (Q - P), pi_pos]
      · exact hang
    · rw [hv]; positivity
  refine ⟨@inner ℝ _ _ (O - P) (Q - P) / ‖Q - P‖ ^ 2, by positivity, ?_⟩
  intro s hs hsε
  have hdist : dist O (AffineMap.lineMap P Q s) ^ 2
      = r ^ 2 - 2 * s * @inner ℝ _ _ (O - P) (Q - P) + s ^ 2 * ‖Q - P‖ ^ 2 := by
    rw [AffineMap.lineMap_apply, dist_eq_norm, vsub_eq_sub, vadd_eq_add]
    have : O - (s • (Q - P) + P) = (O - P) - s • (Q - P) := by abel
    rw [this, norm_sub_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hs]
    ring
  rw [lt_div_iff₀ (by positivity)] at hsε
  have h1 : s ^ 2 * ‖Q - P‖ ^ 2 < s * @inner ℝ _ _ (O - P) (Q - P) := by nlinarith
  have h2 : dist O (AffineMap.lineMap P Q s) ^ 2 < r ^ 2 := by rw [hdist]; nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith [dist_nonneg (x := O) (y := AffineMap.lineMap P Q s)]

/-- archimedes-distances-of-the-heavenly-bodies-c1 (Hippolytus, Refutatio IV.9.1). "He takes the
perimeter of the zodiac to be 4 second numbers and 4731 myriads of stades [447,310,000], so that
the straight line from the centre to the outermost surface is the sixth of the said number, and
that from the surface of the earth on which we walk to the zodiac is the sixth of the number
less four myriads of stades, which is from the centre of the earth to its surface." Stated: a
circle of circumference 447,310,000 has radius one sixth of it. -/
def c24 : Prop := ∀ R : ℝ, 0 < R → 2 * π * R = 447310000 → R = 447310000 / 6

theorem c24_false : ¬ c24 := by
  intro h
  have := h (447310000 / (2 * π)) (by positivity) (by field_simp)
  rw [div_eq_div_iff (by positivity) (by norm_num)] at this
  nlinarith [pi_gt_three]

end OldestOpen.Listed.r3u08
