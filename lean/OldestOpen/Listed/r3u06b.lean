import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u06, half b: [Ps.-Aristotle] *Mechanica*, Mohist Canons, Aratus *Phaenomena*

Conventions (beyond the shared rules):
- c26: the "equal straight lines" are the perpendiculars dropped from a point of each circle to its
  diameter (the half-chords ΘZ, ΩY of the figure), of common length `h ≤ r₁`; the foot of such a line lies
  at distance `√(r² - h²)` from the centre, and the segment it cuts off is the lesser one,
  `r - √(r² - h²)`.
- c28: the "containing lines" are the two positions of a line turning about a point (the rudder), so they
  are equal; the base is the distance between their ends.
- c33: a rhombus `ABDC` (sides `AB`, `BD`, `DC`, `CA`) is a parallelogram (`D - C = B - A`) with equal
  adjacent sides and an angle neither zero, straight nor right (Euclid I def. 22). Composing the two equal
  motions, one end point runs along the diagonal `AD`, the other along `BC`, while the side runs one side's
  length; "multiple" (πολλαπλασία) is read as at least twice (R18).
- c34: the line a circle unrolls when rolled alone is its length, the 1-dimensional Hausdorff measure of the
  circle; "as the size to the size" is the ratio of the radii, stated as an equality of cross-products.
- c45-c49: the sphere of the cosmos is the unit sphere of space with the axis of the poles along the third
  coordinate; the parallel at height `h` is `par h`, the circle of the signs (obliquity `ε`) is `zodiac ε`, the
  horizon of latitude `φ` has its pole at `(cos φ, 0, sin φ)` and the daily rotation turns the sphere about the
  axis (one revolution in time `2π`). Lengths of circles are 1-dimensional Hausdorff measure.
- c23: circles are measured by their length (1-dimensional Hausdorff measure), not by the formula `2πr`.
-/

namespace OldestOpen.Listed.r3u06

open OldestOpen.Euclid EuclideanGeometry InnerProductGeometry Real MeasureTheory

namespace Hb

/-- Space, for the circles of the sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A circle of radius `r'` has length at most `r'/r` times that of a circle of radius `r`. -/
lemma circle_le (c c' : Pt) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r') :
    Measure.hausdorffMeasure 1 (Metric.sphere c' r') ≤
      ENNReal.ofReal (r' / r) * Measure.hausdorffMeasure 1 (Metric.sphere c r) := by
  set k := r' / r with hk
  have hk0 : 0 < k := div_pos hr' hr
  let f : Pt → Pt := fun p => c' + k • (p - c)
  have hL : LipschitzWith (Real.toNNReal k) f := LipschitzWith.of_dist_le_mul fun x y => by
    simp only [f, dist_eq_norm]
    rw [show c' + k • (x - c) - (c' + k • (y - c)) = k • (x - y) by
      rw [smul_sub, smul_sub, smul_sub]; abel, norm_smul, Real.norm_of_nonneg hk0.le,
      Real.coe_toNNReal _ hk0.le]
  have hsub : Metric.sphere c' r' ⊆ f '' Metric.sphere c r := by
    intro q hq
    rw [mem_sphere_iff_norm] at hq
    refine ⟨c + (r / r') • (q - c'), ?_, ?_⟩
    · rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, hq,
        Real.norm_of_nonneg (div_pos hr hr').le]
      field_simp
    · simp only [f, add_sub_cancel_left, smul_smul]
      rw [show k * (r / r') = 1 by rw [hk]; field_simp, one_smul]; abel
  calc Measure.hausdorffMeasure 1 (Metric.sphere c' r')
      ≤ Measure.hausdorffMeasure 1 (f '' Metric.sphere c r) := measure_mono hsub
    _ ≤ (Real.toNNReal k : ENNReal) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (Metric.sphere c r) :=
        hL.hausdorffMeasure_image_le zero_le_one _
    _ = ENNReal.ofReal k * Measure.hausdorffMeasure 1 (Metric.sphere c r) := by
        rw [ENNReal.rpow_one]; rfl

/-! ### Lengths of circles -/

private lemma hm_sim {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (f : X → Y) {k : ℝ} (hk : 0 < k)
    (hf : ∀ x y, dist (f x) (f y) = k * dist x y) (s : Set X) :
    Measure.hausdorffMeasure 1 (f '' s) = ENNReal.ofReal k * Measure.hausdorffMeasure 1 s := by
  have l1 : LipschitzWith (Real.toNNReal k) f :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [hf, Real.coe_toNNReal _ hk.le]
  have l2 : AntilipschitzWith (Real.toNNReal k⁻¹) f :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [hf, Real.coe_toNNReal _ (inv_nonneg.2 hk.le), ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have i1 := l1.hausdorffMeasure_image_le zero_le_one s
  have i2 := l2.le_hausdorffMeasure_image zero_le_one s
  simp only [ENNReal.rpow_one] at i1 i2
  have i1' : Measure.hausdorffMeasure 1 (f '' s) ≤ ENNReal.ofReal k * Measure.hausdorffMeasure 1 s := i1
  have i2' : Measure.hausdorffMeasure 1 s ≤
      ENNReal.ofReal k⁻¹ * Measure.hausdorffMeasure 1 (f '' s) := i2
  apply le_antisymm i1'
  calc ENNReal.ofReal k * Measure.hausdorffMeasure 1 s
      ≤ ENNReal.ofReal k * (ENNReal.ofReal k⁻¹ * Measure.hausdorffMeasure 1 (f '' s)) := by gcongr
    _ = Measure.hausdorffMeasure 1 (f '' s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul]

private lemma cexp_lip : LipschitzWith 1 (fun t : ℝ => Complex.exp (↑t * Complex.I)) := by
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  have e : Complex.exp (↑s * Complex.I) - Complex.exp (↑t * Complex.I) =
      Complex.exp (↑t * Complex.I) * (Complex.exp (Complex.I * ↑(s - t)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)).trans_eq (Real.norm_eq_abs _)

/-- The length of the unit circle is finite. -/
private lemma ucirc_ne_top : Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) ≠ ⊤ := by
  have hsub : Metric.sphere (0 : ℂ) 1 ⊆
      (fun t : ℝ => Complex.exp (↑t * Complex.I)) '' Set.Icc (-π) π := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  have h1 := cexp_lip.hausdorffMeasure_image_le zero_le_one (Set.Icc (-π) π)
  rw [hausdorffMeasure_real, Real.volume_Icc, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans h1)

/-- The length of the unit circle is at least its diameter. -/
private lemma ucirc_ge : 2 ≤ Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) := by
  have hL : LipschitzWith 1 Complex.re := LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Complex.re '' Metric.sphere (0 : ℂ) 1 := by
    intro x hx
    have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    refine ⟨⟨x, √(1 - x ^ 2)⟩, ?_, rfl⟩
    rw [Metric.mem_sphere, Complex.dist_eq_re_im]
    simp only [Complex.zero_re, Complex.zero_im, sub_zero]
    rw [Real.sq_sqrt h0, show x ^ 2 + (1 - x ^ 2) = 1 by ring, Real.sqrt_one]
  have h1 := hL.hausdorffMeasure_image_le zero_le_one (Metric.sphere (0 : ℂ) 1)
  rw [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
  calc (2 : ENNReal) = volume (Set.Icc (-1 : ℝ) 1) := by
        rw [Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat]
    _ ≤ _ := (measure_mono hsub).trans h1

private lemma ucirc_ne_zero : Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) ucirc_ge).ne'

/-- A circle of the plane has length `r` times that of the unit circle. -/
private lemma sphere_meas (O : Pt) {r : ℝ} (hr : 0 < r) :
    Measure.hausdorffMeasure 1 (Metric.sphere O r) =
      ENNReal.ofReal r * Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) := by
  let e : ℂ ≃ₗᵢ[ℝ] Pt := Complex.orthonormalBasisOneI.repr
  let f : ℂ → Pt := fun z => O + r • e z
  have hf : ∀ z w, dist (f z) (f w) = r * dist z w := fun z w => by
    simp only [f, dist_eq_norm]
    rw [show O + r • e z - (O + r • e w) = r • e (z - w) by rw [map_sub, smul_sub]; abel, norm_smul,
      LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr.le]
  have him : f '' Metric.sphere 0 1 = Metric.sphere O r := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      rw [Metric.mem_sphere, dist_eq_norm, show f z - O = r • e z by simp [f]]
      rw [norm_smul, LinearIsometryEquiv.norm_map, hz, Real.norm_of_nonneg hr.le, mul_one]
    · intro hy
      rw [Metric.mem_sphere, dist_eq_norm] at hy
      refine ⟨e.symm (r⁻¹ • (y - O)), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_smul, hy,
          Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_cancel₀ hr.ne']
      · simp only [f, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        abel
  rw [← him, hm_sim f hr hf]

/-! ### The circles of the sphere (Aratus) -/

/-- The point of the circle of the signs at longitude `l` (obliquity `ε`), on the unit sphere with the axis of
the poles along the third coordinate. -/
private noncomputable def ecl (ε l : ℝ) : Fin 3 → ℝ := ![cos l, sin l * cos ε, sin l * sin ε]

/-- The daily rotation by the angle `t` about the axis. -/
private noncomputable def spin (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![cos t * p 0 + sin t * p 1, -sin t * p 0 + cos t * p 1, p 2]

/-- Height above the horizon of latitude `φ` (north pole at height `φ`). -/
private noncomputable def altF (φ : ℝ) (p : Fin 3 → ℝ) : ℝ := cos φ * p 0 + sin φ * p 2

/-- The parallel circle at height `h` of the unit sphere. -/
private def par (h : ℝ) : Set E3 := {x | ‖x‖ = 1 ∧ x.ofLp 2 = h}

/-- The circle of the signs (obliquity `ε`). -/
private def zodiac (ε : ℝ) : Set E3 := {x | ‖x‖ = 1 ∧ cos ε * x.ofLp 2 = sin ε * x.ofLp 1}

private noncomputable def alt3 (φ : ℝ) (x : E3) : ℝ := altF φ x.ofLp

private noncomputable def spin3 (t : ℝ) (x : E3) : E3 := WithLp.toLp 2 (spin t x.ofLp)

/-- `p` rises at time `t`: it is on the horizon, having been below it just before. -/
private def RisesAt (φ : ℝ) (p : E3) (t : ℝ) : Prop :=
  alt3 φ (spin3 t p) = 0 ∧ ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, alt3 φ (spin3 s p) < 0

/-- `p` sets at time `t`: it is on the horizon, having been above it just before. -/
private def SetsAt (φ : ℝ) (p : E3) (t : ℝ) : Prop :=
  alt3 φ (spin3 t p) = 0 ∧ ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, 0 < alt3 φ (spin3 s p)

/-- The places on the horizon where points of `A` rise. -/
private def risePlaces (φ : ℝ) (A : Set E3) : Set E3 :=
  {q | ∃ p ∈ A, ∃ t, RisesAt φ p t ∧ q = spin3 t p}

/-- The places on the horizon where points of `A` set. -/
private def setPlaces (φ : ℝ) (A : Set E3) : Set E3 :=
  {q | ∃ p ∈ A, ∃ t, SetsAt φ p t ∧ q = spin3 t p}

private lemma n3 (x : E3) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm1 (x : E3) : ‖x‖ = 1 ↔ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = 1 := by
  rw [← n3]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; rw [← Real.sqrt_sq (norm_nonneg x), h, Real.sqrt_one]

private lemma d3 (x y : E3) :
    dist x y = √((x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 + (x.ofLp 2 - y.ofLp 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

/-- A parallel circle at height `h` has length `√(1 - h²)` times that of the unit circle. -/
private lemma par_meas {h : ℝ} (hh : h ^ 2 < 1) :
    Measure.hausdorffMeasure 1 (par h) =
      ENNReal.ofReal √(1 - h ^ 2) * Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) := by
  set ρ := √(1 - h ^ 2) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have hρ2 : ρ ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by linarith)
  let f : ℂ → E3 := fun z => WithLp.toLp 2 ![ρ * z.re, ρ * z.im, h]
  have hf : ∀ z w, dist (f z) (f w) = ρ * dist z w := fun z w => by
    rw [d3, Complex.dist_eq_re_im]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [show ∀ X : ℝ, ρ * √X = √(ρ ^ 2 * X) from fun X => by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le]]
    congr 1; ring
  have him : f '' Metric.sphere 0 1 = par h := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_sphere, Complex.dist_eq_re_im] at hz
      simp only [Complex.zero_re, Complex.zero_im, sub_zero] at hz
      have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
        rw [← Real.sqrt_eq_one]; exact hz
      refine ⟨(norm1 _).2 ?_, ?_⟩
      · simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination ρ ^ 2 * hz2 + hρ2
      · simp [f]
    · rintro ⟨hx, hx2⟩
      rw [norm1, hx2] at hx
      refine ⟨⟨x.ofLp 0 / ρ, x.ofLp 1 / ρ⟩, ?_, ?_⟩
      · rw [Metric.mem_sphere, Complex.dist_eq_re_im]
        simp only [Complex.zero_re, Complex.zero_im, sub_zero]
        rw [div_pow, div_pow, ← add_div, hρ2, show x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 - h ^ 2 by linarith,
          div_self (by linarith), Real.sqrt_one]
      · ext i; fin_cases i
        · simp [f]; field_simp
        · simp [f]; field_simp
        · simp [f, hx2]
  rw [← him, hm_sim f hρ hf]

/-- The circle of the signs has the length of the unit circle. -/
private lemma zodiac_meas (ε : ℝ) :
    Measure.hausdorffMeasure 1 (zodiac ε) = Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) := by
  have hp := sin_sq_add_cos_sq ε
  let f : ℂ → E3 := fun z => WithLp.toLp 2 ![z.re, cos ε * z.im, sin ε * z.im]
  have hf : ∀ z w, dist (f z) (f w) = 1 * dist z w := fun z w => by
    rw [d3, Complex.dist_eq_re_im, one_mul]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    congr 1; linear_combination (z.im - w.im) ^ 2 * hp
  have him : f '' Metric.sphere 0 1 = zodiac ε := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_sphere, Complex.dist_eq_re_im] at hz
      simp only [Complex.zero_re, Complex.zero_im, sub_zero] at hz
      have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
        rw [← Real.sqrt_eq_one]; exact hz
      refine ⟨(norm1 _).2 ?_, ?_⟩
      · simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination hz2 + z.im ^ 2 * hp
      · simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
    · rintro ⟨hx, hz⟩
      rw [norm1] at hx
      refine ⟨⟨x.ofLp 0, cos ε * x.ofLp 1 + sin ε * x.ofLp 2⟩, ?_, ?_⟩
      · rw [Metric.mem_sphere, Complex.dist_eq_re_im]
        simp only [Complex.zero_re, Complex.zero_im, sub_zero]
        rw [Real.sqrt_eq_one]
        linear_combination hx + (sin ε * x.ofLp 1 - cos ε * x.ofLp 2) * hz
          + (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) * hp
      · ext i; fin_cases i
        · simp [f]
        · simp [f]; linear_combination sin ε * hz + x.ofLp 1 * hp
        · simp [f]; linear_combination (-cos ε) * hz + x.ofLp 2 * hp
  rw [← him, hm_sim f one_pos hf, ENNReal.ofReal_one, one_mul]

private lemma neg_bisect (A : Set E3) (F : E3 → ℝ) (hA : ∀ x, -x ∈ A ↔ x ∈ A)
    (hF : ∀ x, F (-x) = -F x) :
    Measure.hausdorffMeasure 1 (A ∩ {x | 0 < F x}) = Measure.hausdorffMeasure 1 (A ∩ {x | F x < 0}) := by
  have hiso : Isometry (fun x : E3 => -x) := Isometry.of_dist_eq fun x y => dist_neg_neg x y
  have him : (fun x : E3 => -x) '' (A ∩ {x | F x < 0}) = A ∩ {x | 0 < F x} := by
    ext y; constructor
    · rintro ⟨x, ⟨hx, hF'⟩, rfl⟩
      simp only [Set.mem_ofPred_eq] at hF'
      exact ⟨(hA x).2 hx, by simp only [Set.mem_ofPred_eq, hF]; linarith⟩
    · rintro ⟨hy, hF'⟩
      simp only [Set.mem_ofPred_eq] at hF'
      exact ⟨-y, ⟨(hA y).2 hy, by simp only [Set.mem_ofPred_eq, hF]; linarith⟩, neg_neg y⟩
  rw [← him, hiso.hausdorffMeasure_image (Or.inl zero_le_one)]

/-- Splitting a revolution into two half-turns. -/
private lemma split_rev (P : ℝ → Prop) :
    volume {t ∈ Set.Ico 0 (2 * π) | P t} =
      volume {t ∈ Set.Ico 0 π | P t} + volume {t ∈ Set.Ico 0 π | P (t + π)} := by
  rw [← measure_inter_add_sdiff _ (measurableSet_Iio : MeasurableSet (Set.Iio π))]
  have hπ := pi_pos
  congr 1
  · congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Iio]
    constructor
    · rintro ⟨⟨⟨h0, -⟩, hP⟩, h1⟩; exact ⟨⟨h0, h1⟩, hP⟩
    · rintro ⟨⟨h0, h1⟩, hP⟩; exact ⟨⟨⟨h0, by linarith⟩, hP⟩, h1⟩
  · rw [← measure_preimage_add_right volume π]
    congr 1; ext t
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Iio, not_lt]
    constructor
    · rintro ⟨⟨⟨h0, h1⟩, hP⟩, h2⟩; exact ⟨⟨by linarith, by linarith⟩, hP⟩
    · rintro ⟨⟨h0, h1⟩, hP⟩; exact ⟨⟨⟨by linarith, by linarith⟩, hP⟩, by linarith⟩

/-- A point of the plane from coordinates. -/
noncomputable def pt (x y : ℝ) : Pt := !₂[x, y]

lemma dist_pt (a b c d : ℝ) : dist (pt a b) (pt c d) = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

end Hb

/-- ps-aristotle-mechanica-1-g. *Mechanica* 1, 849a28-31: "for equal straight lines drawn in unequal
circles at right angles to the diameter cut off a smaller segment of the diameter in the greater
circles." -/
def c26 : Prop :=
  ∀ r₁ r₂ h : ℝ, 0 < h → h ≤ r₁ → r₁ < r₂ →
    r₂ - √(r₂ ^ 2 - h ^ 2) < r₁ - √(r₁ ^ 2 - h ^ 2)

theorem c26_true : c26 := by
  intro r₁ r₂ h hh h1 h12
  have ha := Real.sq_sqrt (show 0 ≤ r₁ ^ 2 - h ^ 2 by nlinarith)
  have hb := Real.sq_sqrt (show 0 ≤ r₂ ^ 2 - h ^ 2 by nlinarith)
  have ha0 := Real.sqrt_nonneg (r₁ ^ 2 - h ^ 2)
  have hb0 := Real.sqrt_nonneg (r₂ ^ 2 - h ^ 2)
  set a := √(r₁ ^ 2 - h ^ 2)
  set b := √(r₂ ^ 2 - h ^ 2)
  have har : a ≤ r₁ := by nlinarith
  have hbr : b < r₂ := by nlinarith
  have hab : a + b < r₁ + r₂ := by linarith
  nlinarith [mul_lt_mul_of_pos_left hab (sub_pos.2 h12)]

/-- ps-aristotle-mechanica-5-b. *Mechanica* 5, 851a15-20: "because the equal angle stands on a greater
base, and the more so the greater the lines containing it." -/
def c28 : Prop :=
  ∀ O A B A' B' : Pt, ∠ A O B = ∠ A' O B' → 0 < ∠ A O B → ∠ A O B < π →
    0 < dist O A → dist O A = dist O B → dist O A' = dist O B' → dist O A < dist O A' →
    dist A B < dist A' B'

theorem c28_true : c28 := by
  intro O A B A' B' hang h0 hπ hpos hAB hA'B' hlt
  have l1 := EuclideanGeometry.law_cos A O B
  have l2 := EuclideanGeometry.law_cos A' O B'
  rw [dist_comm A O, dist_comm B O, ← hAB] at l1
  rw [dist_comm A' O, dist_comm B' O, ← hA'B', ← hang] at l2
  have hc : Real.cos (∠ A O B) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
    rwa [Real.cos_zero] at this
  have h1 : dist A B * dist A B < dist A' B' * dist A' B' := by
    rw [l1, l2]
    nlinarith [mul_pos (sub_pos.2 hc) (show 0 < dist O A' * dist O A' - dist O A * dist O A by nlinarith)]
  nlinarith [dist_nonneg (x := A) (y := B), dist_nonneg (x := A') (y := B')]

/-- ps-aristotle-mechanica-23. *Mechanica* 23, 854b16-855a27: "Why, when both end points in the rhombus
are carried with two motions, does each of them not traverse an equal straight line, but the one a
multiple of the other? ... The one traverses the lesser diagonal, the side the greater [line], the side
... and the side, carried with one motion, has traversed more than A." -/
def c33 : Prop :=
  ∀ A B C D : Pt, dist A B = dist A C → 0 < dist A B → D -ᵥ C = B -ᵥ A →
    0 < ∠ B A C → ∠ B A C < π → ∠ B A C ≠ π / 2 →
    dist A D ≠ dist B C ∧ min (dist A D) (dist B C) < dist A B ∧
      2 * min (dist A D) (dist B C) ≤ max (dist A D) (dist B C)

theorem c33_false : ¬ c33 := by
  intro h
  have hAB : dist (Hb.pt 0 0) (Hb.pt 13 0) = 13 := by
    rw [Hb.dist_pt, show ((0:ℝ) - 13) ^ 2 + (0 - 0) ^ 2 = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAC : dist (Hb.pt 0 0) (Hb.pt (-5) 12) = 13 := by
    rw [Hb.dist_pt, show ((0:ℝ) - -5) ^ 2 + (0 - 12) ^ 2 = 13 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBC : dist (Hb.pt 13 0) (Hb.pt (-5) 12) = √468 := by
    rw [Hb.dist_pt]; norm_num
  have hAD : dist (Hb.pt 0 0) (Hb.pt 8 12) = √208 := by
    rw [Hb.dist_pt]; norm_num
  have hcos : Real.cos (∠ (Hb.pt 13 0) (Hb.pt 0 0) (Hb.pt (-5) 12)) = -65 / 169 := by
    have l := EuclideanGeometry.law_cos (Hb.pt 13 0) (Hb.pt 0 0) (Hb.pt (-5) 12)
    rw [hBC, dist_comm (Hb.pt 13 0), dist_comm (Hb.pt (-5) 12), hAB, hAC,
      Real.mul_self_sqrt (by norm_num)] at l
    linarith
  have hD : Hb.pt 8 12 -ᵥ Hb.pt (-5) 12 = Hb.pt 13 0 -ᵥ Hb.pt 0 0 := by
    ext i; fin_cases i <;> simp [Hb.pt] <;> norm_num
  have hne0 : ∠ (Hb.pt 13 0) (Hb.pt 0 0) (Hb.pt (-5) 12) ≠ 0 := by
    intro h0; rw [h0, Real.cos_zero] at hcos; norm_num at hcos
  have hneπ : ∠ (Hb.pt 13 0) (Hb.pt 0 0) (Hb.pt (-5) 12) ≠ π := by
    intro h0; rw [h0, Real.cos_pi] at hcos; norm_num at hcos
  have hne2 : ∠ (Hb.pt 13 0) (Hb.pt 0 0) (Hb.pt (-5) 12) ≠ π / 2 := by
    intro h0; rw [h0, Real.cos_pi_div_two] at hcos; norm_num at hcos
  obtain ⟨-, h2, -⟩ := h (Hb.pt 0 0) (Hb.pt 13 0) (Hb.pt (-5) 12) (Hb.pt 8 12) (hAB.trans hAC.symm)
    (by rw [hAB]; norm_num) hD (lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) (Ne.symm hne0))
    (lt_of_le_of_ne (EuclideanGeometry.angle_le_pi _ _ _) hneπ) hne2
  rw [hAD, hBC, hAB] at h2
  have e1 : (13:ℝ) ≤ √208 := Real.le_sqrt_of_sq_le (by norm_num)
  have e2 : (13:ℝ) ≤ √468 := Real.le_sqrt_of_sq_le (by norm_num)
  have := le_min e1 e2
  linarith

/-- ps-aristotle-mechanica-24-a. *Mechanica* 24, 855a28-b2: "But rolled separately, as the size of
the one is to the size of the other, so also their lines become to one another." -/
def c34 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    Measure.hausdorffMeasure 1 (Metric.sphere c₁ r₁) * ENNReal.ofReal r₂ =
      Measure.hausdorffMeasure 1 (Metric.sphere c₂ r₂) * ENNReal.ofReal r₁

theorem c34_true : c34 := by
  intro c₁ c₂ r₁ r₂ h1 h2
  have k : ∀ (c c' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
      Measure.hausdorffMeasure 1 (Metric.sphere c' r') * ENNReal.ofReal r ≤
        Measure.hausdorffMeasure 1 (Metric.sphere c r) * ENNReal.ofReal r' := by
    intro c c' r r' hr hr'
    calc Measure.hausdorffMeasure 1 (Metric.sphere c' r') * ENNReal.ofReal r
        ≤ ENNReal.ofReal (r' / r) * Measure.hausdorffMeasure 1 (Metric.sphere c r) *
            ENNReal.ofReal r := by gcongr; exact Hb.circle_le c c' r r' hr hr'
      _ = Measure.hausdorffMeasure 1 (Metric.sphere c r) * ENNReal.ofReal r' := by
        rw [mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (div_pos hr' hr).le,
          div_mul_cancel₀ _ hr.ne']
  exact le_antisymm (k c₂ c₁ r₂ r₁ h2 h1) (k c₁ c₂ r₁ r₂ h1 h2)

private lemma c37_core (Z A B : Pt) (hA : A ≠ Z) (hd : dist Z B = dist Z A) (hr : ∠ A Z B = π / 2) :
    ∠ Z B A = π / 4 := by
  have hB : B ≠ Z := by
    intro e; rw [e, dist_self] at hd; exact hA (dist_eq_zero.1 (by rw [dist_comm]; exact hd.symm))
  have e1 := EuclideanGeometry.angle_eq_angle_of_dist_eq hd
  have s := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A hB
  rw [EuclideanGeometry.angle_comm B A Z] at s
  linarith

/-- ps-aristotle-mechanica-25-d. *Mechanica* 25, 856b18-21: "and the angle B is half a right angle, for ZB is
equal to ZA, and the angle at Z is right ... since the oblong is double-sided and bent at the middle." The bed
`AZHI` is an oblong (a parallelogram with a right angle at `Z`) with `ZH` double `ZA`, and `B` is the middle of
`ZH`: then `ZB = ZA`, the angle at `Z` is right, and the angle at `B` is half a right angle. -/
def c37 : Prop :=
  ∀ A Z H I : Pt, A ≠ Z → H ≠ Z → Z - A = H - I → inner ℝ (A - Z) (H - Z) = 0 → dist Z H = 2 * dist Z A →
    dist Z (midpoint ℝ Z H) = dist Z A ∧ ∠ A Z (midpoint ℝ Z H) = π / 2 ∧ ∠ Z (midpoint ℝ Z H) A = π / 4

theorem c37_true : c37 := by
  intro A Z H I hA hH _ hi hd
  have hZB : dist Z (midpoint ℝ Z H) = dist Z A := by
    rw [dist_left_midpoint (𝕜 := ℝ), hd]; norm_num; ring
  have hang : ∠ A Z (midpoint ℝ Z H) = π / 2 := by
    rw [EuclideanGeometry.angle, midpoint_vsub_left, invOf_eq_inv,
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num),
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    exact hi
  exact ⟨hZB, hang, c37_core Z A _ hA hZB hang⟩

/-- ps-aristotle-mechanica-1-b. *Mechanica* 1, 848b1-10: "Why in the circle is the line farther from the
centre, moved by the same force, carried faster than the nearer, the lesser? ... The greater in equal time
describes a greater circle; for the outer is greater than the inner." Radii `r₁ < r₂` about one centre, turned
through the same angle `θ`, traverse the arcs `r₁ θ < r₂ θ`; and the outer circle is longer than the inner. -/
def c23 : Prop :=
  ∀ (O : Pt) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ →
    (∀ θ : ℝ, 0 < θ → r₁ * θ < r₂ * θ) ∧
    Measure.hausdorffMeasure 1 (Metric.sphere O r₁) < Measure.hausdorffMeasure 1 (Metric.sphere O r₂)

theorem c23_true : c23 := by
  intro O r₁ r₂ h1 h12
  refine ⟨fun θ hθ => mul_lt_mul_of_pos_right h12 hθ, ?_⟩
  rw [Hb.sphere_meas O h1, Hb.sphere_meas O (h1.trans h12)]
  rw [mul_comm (ENNReal.ofReal r₁), mul_comm (ENNReal.ofReal r₂)]
  exact ENNReal.mul_lt_mul_right Hb.ucirc_ne_zero Hb.ucirc_ne_top
    ((ENNReal.ofReal_lt_ofReal_iff (h1.trans h12)).2 h12)

namespace Hb

private lemma sin_sq_lt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < π / 2) : sin ε ^ 2 < 1 := by
  have hc : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  nlinarith [sin_sq_add_cos_sq ε]

private lemma lt_ucirc {c : ℝ} (hc : c < 1) :
    ENNReal.ofReal c * Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) <
      Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) := by
  calc _ = Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) * ENNReal.ofReal c := mul_comm _ _
    _ < Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) * 1 :=
        ENNReal.mul_lt_mul_right ucirc_ne_zero ucirc_ne_top (ENNReal.ofReal_lt_one.2 hc)
    _ = _ := mul_one _

end Hb

/-- aratus-phaenomena-circles-of-the-sphere-c01. *Phaenomena* 462-468: "four [circles] ... and they are fixed
and joined to one another, all of them; but in measure two are matched against two." The two tropics (the
parallels at heights `± sin ε` that the circle of the signs touches) are equal to each other, and the equator
equal to the circle of the signs. -/
def c45 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    Measure.hausdorffMeasure 1 (Hb.par (sin ε)) = Measure.hausdorffMeasure 1 (Hb.par (-sin ε)) ∧
    Measure.hausdorffMeasure 1 (Hb.par 0) = Measure.hausdorffMeasure 1 (Hb.zodiac ε)

theorem c45_true : c45 := by
  intro ε h0 h1
  have hs := Hb.sin_sq_lt h0 h1
  refine ⟨?_, ?_⟩
  · rw [Hb.par_meas hs, Hb.par_meas (h := -sin ε) (by rwa [neg_sq]), neg_sq]
  · rw [Hb.par_meas (h := 0) (by norm_num), Hb.zodiac_meas]
    norm_num

/-- aratus-phaenomena-circles-of-the-sphere-c02. *Phaenomena* 477-479: "To it [the Milky Way] no other circle
turns alike in colour, but in measure as great as it are two of the four, while the others turn much smaller."
The equator and the circle of the signs are equal (great circles), and each tropic is smaller than both. -/
def c46 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    Measure.hausdorffMeasure 1 (Hb.par 0) = Measure.hausdorffMeasure 1 (Hb.zodiac ε) ∧
    ∀ h ∈ ({sin ε, -sin ε} : Set ℝ),
      Measure.hausdorffMeasure 1 (Hb.par h) < Measure.hausdorffMeasure 1 (Hb.par 0) ∧
      Measure.hausdorffMeasure 1 (Hb.par h) < Measure.hausdorffMeasure 1 (Hb.zodiac ε)

theorem c46_true : c46 := by
  intro ε h0 h1
  have hs := Hb.sin_sq_lt h0 h1
  have hsin : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have e0 : Measure.hausdorffMeasure 1 (Hb.par 0) =
      Measure.hausdorffMeasure 1 (Metric.sphere (0 : ℂ) 1) := by
    rw [Hb.par_meas (h := 0) (by norm_num)]; norm_num
  have ez := Hb.zodiac_meas ε
  refine ⟨e0.trans ez.symm, fun h hh => ?_⟩
  have h2 : h ^ 2 = sin ε ^ 2 := by
    rcases hh with h' | h'
    · rw [h']
    · rw [Set.mem_singleton_iff.1 h', neg_sq]
  have hlt : √(1 - h ^ 2) < 1 := by
    calc √(1 - h ^ 2) < √1 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
      _ = 1 := Real.sqrt_one
  rw [Hb.par_meas (h := h) (by rw [h2]; exact hs), e0, ez]
  exact ⟨Hb.lt_ucirc hlt, Hb.lt_ucirc hlt⟩

/-- aratus-phaenomena-circles-of-the-sphere-c05. *Phaenomena* 511-514: "Midway between both [tropics], as large
as the circle of the grey Milky Way, a circle turns beneath the earth, looking as if cut in two; on it the days
are equal to the nights, at the waning of summer and at the beginning of spring." The horizon (of any latitude
`0 < φ < π/2`) cuts the equator into two equal halves, and a point of the equator spends as much of one
revolution above the horizon as below it. -/
def c47 : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < π / 2 →
    Measure.hausdorffMeasure 1 (Hb.par 0 ∩ {x | 0 < Hb.alt3 φ x}) =
      Measure.hausdorffMeasure 1 (Hb.par 0 ∩ {x | Hb.alt3 φ x < 0}) ∧
    ∀ p ∈ Hb.par 0, volume {t ∈ Set.Ico 0 (2 * π) | 0 < Hb.alt3 φ (Hb.spin3 t p)} =
      volume {t ∈ Set.Ico 0 (2 * π) | Hb.alt3 φ (Hb.spin3 t p) < 0}

theorem c47_true : c47 := by
  intro φ _ _
  refine ⟨Hb.neg_bisect _ _ (fun x => ?_) (fun x => ?_), fun p hp => ?_⟩
  · simp [Hb.par]
  · simp [Hb.alt3, Hb.altF] <;> ring
  · have hp2 : p.ofLp 2 = 0 := hp.2
    have key : ∀ t, Hb.alt3 φ (Hb.spin3 (t + π) p) = -Hb.alt3 φ (Hb.spin3 t p) := fun t => by
      simp [Hb.alt3, Hb.altF, Hb.spin3, Hb.spin, cos_add_pi, sin_add_pi, hp2] <;> ring
    rw [Hb.split_rev, Hb.split_rev]
    simp only [key, neg_pos, neg_lt_zero]
    exact add_comm _ _

/-- aratus-phaenomena-circles-of-the-sphere-c06. *Phaenomena* 525-528: "The axis passes perpendicularly through
the middle of all these [three parallel circles]; but the fourth is fixed obliquely between the two tropics, which
hold it on either side opposite, and the middle one cuts it in the middle." Each of the three parallels has its
centre on the axis and its plane perpendicular to it; the circle of the signs meets each tropic in exactly one
point and lies between them; and the equator cuts it into two equal halves. -/
def c48 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ h ∈ ({sin ε, 0, -sin ε} : Set ℝ), ∀ x ∈ Hb.par h,
      dist x (WithLp.toLp 2 ![0, 0, h]) = √(1 - h ^ 2) ∧
      inner ℝ (x - WithLp.toLp 2 ![0, 0, h]) (WithLp.toLp 2 ![0, 0, 1] : Hb.E3) = 0) ∧
    (∃! x, x ∈ Hb.zodiac ε ∩ Hb.par (sin ε)) ∧ (∃! x, x ∈ Hb.zodiac ε ∩ Hb.par (-sin ε)) ∧
    (∀ x ∈ Hb.zodiac ε, -sin ε ≤ x.ofLp 2 ∧ x.ofLp 2 ≤ sin ε) ∧
    Measure.hausdorffMeasure 1 (Hb.zodiac ε ∩ {x | 0 < x.ofLp 2}) =
      Measure.hausdorffMeasure 1 (Hb.zodiac ε ∩ {x | x.ofLp 2 < 0})

theorem c48_true : c48 := by
  intro ε h0 h1
  have hsin : 0 < sin ε := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hp := sin_sq_add_cos_sq ε
  -- the one point where the circle of the signs meets the parallel at height `σ · sin ε`
  have touch : ∀ σ : ℝ, σ ^ 2 = 1 → ∃! x, x ∈ Hb.zodiac ε ∩ Hb.par (σ * sin ε) := by
    intro σ hσ
    refine ⟨WithLp.toLp 2 ![0, σ * cos ε, σ * sin ε], ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [Hb.norm1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination σ ^ 2 * hp + hσ
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · rw [Hb.norm1]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination σ ^ 2 * hp + hσ
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · rintro y ⟨⟨hn, hz⟩, -, hy2⟩
      rw [Hb.norm1] at hn
      rw [hy2] at hz hn
      have hy1 : y.ofLp 1 = σ * cos ε := by
        apply mul_left_cancel₀ hsin.ne'; linear_combination -hz
      rw [hy1] at hn
      have hy0 : y.ofLp 0 = 0 := by
        have : y.ofLp 0 ^ 2 = 0 := by linear_combination hn - σ ^ 2 * hp - hσ
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      ext i; fin_cases i
      · simp [hy0]
      · simp [hy1]
      · simp [hy2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h _ x ⟨hn, hx2⟩
    rw [Hb.norm1, hx2] at hn
    refine ⟨?_, ?_⟩
    · rw [Hb.d3]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hx2]; congr 1; linear_combination hn
    · simp [PiLp.inner_apply, Fin.sum_univ_three, hx2]
  · simpa using touch 1 (by norm_num)
  · simpa using touch (-1) (by norm_num)
  · rintro x ⟨hn, hz⟩
    rw [Hb.norm1] at hn
    have hsq : x.ofLp 2 ^ 2 ≤ sin ε ^ 2 := by
      have e : x.ofLp 2 ^ 2 * cos ε ^ 2 = sin ε ^ 2 * x.ofLp 1 ^ 2 := by
        linear_combination (cos ε * x.ofLp 2 + sin ε * x.ofLp 1) * hz
      have key : sin ε ^ 2 - x.ofLp 2 ^ 2 = sin ε ^ 2 * x.ofLp 0 ^ 2 := by
        linear_combination (-sin ε ^ 2) * hn - e + x.ofLp 2 ^ 2 * hp
      nlinarith [mul_nonneg (sq_nonneg (sin ε)) (sq_nonneg (x.ofLp 0))]
    exact abs_le_of_sq_le_sq' hsq hsin.le
  · refine Hb.neg_bisect _ _ (fun x => ?_) (fun x => ?_)
    · simp only [Hb.zodiac, Set.mem_ofPred_eq, norm_neg, WithLp.ofLp_neg, Pi.neg_apply, mul_neg, neg_inj]
    · simp

/-- aratus-phaenomena-circles-of-the-sphere-c08. *Phaenomena* 537-540: "it [the circle of the signs] passes
along as much of the water of Ocean as rolls from Capricorn rising to Cancer rising; as much as it occupies
everywhere in rising, so much elsewhere in setting." The places on the horizon where points of the circle of the
signs rise make an arc as long as the arc of the horizon from the rising place of the beginning of Capricorn to
that of the beginning of Cancer; and the places where they set make an arc as long. (Latitude `φ` with
`0 < φ`, `φ + ε < π/2`, as in Euclid's *Phaenomena*.) -/
def c49 : Prop :=
  ∀ ε φ : ℝ, (0 < ε ∧ 0 < φ ∧ φ + ε < π / 2) → ∀ q₁ q₂ : Hb.E3,
    q₁ ∈ Hb.risePlaces φ {WithLp.toLp 2 (Hb.ecl ε (3 * π / 2))} →
    q₂ ∈ Hb.risePlaces φ {WithLp.toLp 2 (Hb.ecl ε (π / 2))} →
    Measure.hausdorffMeasure 1 (Hb.risePlaces φ (Hb.zodiac ε)) =
      ENNReal.ofReal (InnerProductGeometry.angle q₁ q₂) ∧
    Measure.hausdorffMeasure 1 (Hb.risePlaces φ (Hb.zodiac ε)) =
      Measure.hausdorffMeasure 1 (Hb.setPlaces φ (Hb.zodiac ε))

end OldestOpen.Listed.r3u06
