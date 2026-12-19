import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u33, half a: Wang Chong (Lunheng), Hero (Belopoeica, Catoptrica)

Conventions (beyond the shared rules):
* Plane geometry is in `OldestOpen.Euclid.Pt`; space is `Ha.E3 = EuclideanSpace ℝ (Fin 3)`.
* A (right circular) cylinder (Euclid XI def. 21, rectangle turned about a side) of base radius `r` and axis `h` is the
  image of the standard one `{x | x₀² + x₁² ≤ r², 0 ≤ x₂ ≤ h}` under a rigid motion `y ↦ p + R y` (`R` a linear
  isometry); similar cylinders (XI def. 24) have axes proportional to the diameters of their bases. Volume is Lebesgue
  measure.
* A plane mirror is a straight line; "equal angles" of incident and reflected ray at a mirror point `E` of the line
  `PQ` (with `E` between `P` and `Q`) means `∠ P E Γ = ∠ Δ E Q`. For a circular mirror the angle with the
  circumference is the angle with the tangent (R8).
* For the reflected sight lines (Catoptrica 11, 12, 15, 16) the law of equal angles is written with the mirror's
  normal `n` at the point of incidence: a ray arriving in direction `u` leaves in direction
  `rdir n u = u - (2⟪u,n⟫/⟪n,n⟫) n` (its mirror image in the tangent line), and the reflected ray at `X` of the sight
  line from the eye `B` is `rray n X B = {X + t • rdir n (X - B) | t > 0}`. For a circle of centre `O` the normal at
  `X` is `X - O`. A plane mirror is `{X | ⟪X - M, n⟫ = 0}` with `n ≠ 0`.
-/

namespace OldestOpen.Listed.r3u33

open OldestOpen.Euclid EuclideanGeometry MeasureTheory Real

namespace Ha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard solid cylinder: base the disc of radius `r` in the plane `x₂ = 0`, axis of length `h`. -/
noncomputable def stdCyl (r h : ℝ) : Set E3 := {x | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ h}

/-- The cylinder of base radius `r` and axis `h` placed by the rigid motion `y ↦ p + R y`. -/
noncomputable def cyl (p : E3) (R : E3 ≃ₗᵢ[ℝ] E3) (r h : ℝ) : Set E3 := (fun x => R.symm (x - p)) ⁻¹' stdCyl r h

/-- Volume (Lebesgue measure) as a real number. -/
noncomputable def vol (K : Set E3) : ℝ := (volume K).toReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Direction of a ray arriving in direction `u` after reflection at a mirror with normal `n` (equal angles). -/
noncomputable def rdir (n u : V) : V := u - (2 * inner ℝ u n / inner ℝ n n) • n

/-- The reflected ray at the mirror point `X` (normal `n`) of the sight line from the eye `B`. -/
noncomputable def rray (n X B : V) : Set V := {Y | ∃ t : ℝ, 0 < t ∧ Y = X + t • rdir n (X - B)}

lemma std_closed (r h : ℝ) : IsClosed (stdCyl r h) := by
  have e : stdCyl r h = {x : E3 | x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2} ∩ ({x : E3 | 0 ≤ x 2} ∩ {x : E3 | x 2 ≤ h}) := rfl
  rw [e]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

lemma volume_cyl (p : E3) (R : E3 ≃ₗᵢ[ℝ] E3) (r h : ℝ) : volume (cyl p R r h) = volume (stdCyl r h) := by
  have e : cyl p R r h = (fun x => x + (-p)) ⁻¹' (R.symm ⁻¹' stdCyl r h) := by
    ext x; simp [cyl, sub_eq_add_neg]
  rw [e, measure_preimage_add_right,
    (LinearIsometryEquiv.measurePreserving R.symm).measure_preimage (std_closed r h).measurableSet.nullMeasurableSet]

lemma std_scale {k : ℝ} (hk : 0 < k) (r h : ℝ) :
    stdCyl (k * r) (k * h) = (fun y => k⁻¹ • y) ⁻¹' stdCyl r h := by
  ext x
  simp only [stdCyl, Set.mem_preimage, Set.mem_setOf_eq, PiLp.smul_apply, smul_eq_mul]
  have e : (k⁻¹ * x 0) ^ 2 + (k⁻¹ * x 1) ^ 2 = (k ^ 2)⁻¹ * (x 0 ^ 2 + x 1 ^ 2) := by ring
  rw [e, inv_mul_le_iff₀ (by positivity), mul_nonneg_iff_of_pos_left (inv_pos.2 hk), inv_mul_le_iff₀ hk, mul_pow]

lemma volume_std_scale {k : ℝ} (hk : 0 < k) (r h : ℝ) :
    vol (stdCyl (k * r) (k * h)) = k ^ 3 * vol (stdCyl r h) := by
  unfold vol
  rw [std_scale hk, Measure.addHaar_preimage_smul volume (inv_ne_zero hk.ne'), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  congr 1
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]

lemma volume_std_ne_top (r h : ℝ) (hr : 0 < r) (hh : 0 < h) : volume (stdCyl r h) ≠ ⊤ := by
  refine ((measure_mono (fun x (hx : x ∈ stdCyl r h) => ?_)).trans_lt
    (measure_closedBall_lt_top (x := (0 : E3)) (r := r + h))).ne
  obtain ⟨h1, h2, h3⟩ := hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left]
  · simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith
  · positivity

lemma volume_std_pos (r h : ℝ) (hr : 0 < r) (hh : 0 < h) : 0 < volume (stdCyl r h) := by
  have hU : IsOpen {x : E3 | x 0 ^ 2 + x 1 ^ 2 < r ^ 2 ∧ 0 < x 2 ∧ x 2 < h} := by
    have e : {x : E3 | x 0 ^ 2 + x 1 ^ 2 < r ^ 2 ∧ 0 < x 2 ∧ x 2 < h} =
        {x : E3 | x 0 ^ 2 + x 1 ^ 2 < r ^ 2} ∩ ({x : E3 | 0 < x 2} ∩ {x : E3 | x 2 < h}) := rfl
    rw [e]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have hne : ({x : E3 | x 0 ^ 2 + x 1 ^ 2 < r ^ 2 ∧ 0 < x 2 ∧ x 2 < h}).Nonempty := by
    refine ⟨!₂[0, 0, h / 2], ?_⟩
    simp only [Set.mem_setOf_eq]
    simp
    exact ⟨by positivity, by linarith⟩
  refine (hU.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro x ⟨h1, h2, h3⟩
  exact ⟨h1.le, h2.le, h3.le⟩

lemma vol_std_pos (r h : ℝ) (hr : 0 < r) (hh : 0 < h) : 0 < vol (stdCyl r h) :=
  ENNReal.toReal_pos (volume_std_pos r h hr hh).ne' (volume_std_ne_top r h hr hh)

lemma vol_cyl (p : E3) (R : E3 ≃ₗᵢ[ℝ] E3) (r h : ℝ) : vol (cyl p R r h) = vol (stdCyl r h) := by
  unfold vol; rw [volume_cyl]

/-- Squared norm of a combination of two orthogonal vectors. -/
lemma nsq {u v : Pt} (huv : inner ℝ u v = 0) (α β : ℝ) :
    ‖α • u + β • v‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huv, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

lemma mem_line {P Q X : Pt} : X ∈ line[ℝ, P, Q] ↔ ∃ r : ℝ, X = P + r • (Q - P) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨r, h⟩; exact ⟨r, by rw [← h]; abel⟩
  · rintro ⟨r, h⟩; exact ⟨r, by rw [h]; abel⟩

lemma sbtw_param {P E Q : Pt} (h : Sbtw ℝ P E Q) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ E = P + r • (Q - P) := by
  obtain ⟨⟨r, ⟨h0, h1⟩, hE⟩, hne1, hne2⟩ := h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hE
  refine ⟨r, lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_, by rw [← hE]; abel⟩
  · rintro rfl; apply hne1; rw [← hE]; simp
  · rintro rfl; apply hne2; rw [← hE]; simp

lemma sbtw_of {Y w : Pt} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hw : w ≠ 0) :
    Sbtw ℝ (Y - α • w) Y (Y + β • w) := by
  refine ⟨⟨α / (α + β), ⟨by positivity, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show Y + β • w - (Y - α • w) = (α + β) • w by module, smul_smul,
      div_mul_cancel₀ _ (by positivity : α + β ≠ 0)]
    abel
  · intro h
    have : α • w = 0 := by
      calc α • w = Y - (Y - α • w) := by abel
        _ = 0 := by rw [← h, sub_self]
    exact (smul_eq_zero.1 this).elim hα.ne' hw
  · intro h
    have : β • w = 0 := by
      calc β • w = (Y + β • w) - Y := by abel
        _ = 0 := by rw [← h, sub_self]
    exact (smul_eq_zero.1 this).elim hβ.ne' hw

lemma ai {P Q X Y W : Pt} (hX : X ∈ line[ℝ, P, Q]) (hY : Y ∈ line[ℝ, P, Q]) (hXY : X ≠ Y)
    (hW : W ∉ line[ℝ, P, Q]) : AffineIndependent ℝ ![W, X, Y] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  apply hW
  have : W ∈ line[ℝ, X, Y] := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXY
  exact affineSpan_pair_le_of_mem_of_mem hX hY this

lemma cs_strict {v w : Pt} (hv : v ≠ 0) (h : ∀ c : ℝ, w ≠ c • v) :
    inner ℝ v w ^ 2 < ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  have hw : w ≠ 0 := by simpa using h 0
  have hle := abs_real_inner_le_norm v w
  have hpos : 0 < ‖v‖ * ‖w‖ := mul_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)
  have hne : |inner ℝ v w| ≠ ‖v‖ * ‖w‖ := by
    intro heq
    have h1 : |inner ℝ v w / (‖v‖ * ‖w‖)| = 1 := by
      rw [abs_div, heq, abs_of_pos hpos, div_self hpos.ne']
    obtain ⟨-, r, -, hr⟩ := (abs_real_inner_div_norm_mul_norm_eq_one_iff v w).1 h1
    exact h r hr
  have hlt : |inner ℝ v w| < ‖v‖ * ‖w‖ := lt_of_le_of_ne hle hne
  have := pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
  rwa [sq_abs, mul_pow] at this

lemma ineq {G D V pg pd σ X Y : ℝ} (hG : 0 < G) (hD : 0 < D) (hc : pg * D + pd * G = 0)
    (hs : pg ^ 2 < V ^ 2 * G ^ 2) (hσ : σ ≠ 0) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hX2 : X ^ 2 = G ^ 2 - 2 * σ * pg + σ ^ 2 * V ^ 2) (hY2 : Y ^ 2 = D ^ 2 - 2 * σ * pd + σ ^ 2 * V ^ 2) :
    G + D < X + Y := by
  have key : G ^ 2 * (X ^ 2 * Y ^ 2 - (G * D + σ * (pg + pd) - σ ^ 2 * V ^ 2) ^ 2) =
      σ ^ 2 * (G + D) ^ 2 * (V ^ 2 * G ^ 2 - pg ^ 2) := by
    rw [hX2, hY2]
    linear_combination (σ * (-2 * D * G ^ 2 + D * pg * σ - 2 * G ^ 3 - G * pd * σ + 2 * G * pg * σ)) * hc
  have hpos : 0 < σ ^ 2 * (G + D) ^ 2 * (V ^ 2 * G ^ 2 - pg ^ 2) :=
    mul_pos (mul_pos (by positivity) (by positivity)) (by linarith)
  rw [← key] at hpos
  have h1 : 0 < X ^ 2 * Y ^ 2 - (G * D + σ * (pg + pd) - σ ^ 2 * V ^ 2) ^ 2 :=
    pos_of_mul_pos_right hpos (by positivity)
  have h2 : (G * D + σ * (pg + pd) - σ ^ 2 * V ^ 2) ^ 2 < (X * Y) ^ 2 := by rw [mul_pow]; linarith
  have h3 := (abs_lt.1 (abs_lt_of_sq_lt_sq h2 (mul_nonneg hX hY))).2
  have h4 : (G + D) ^ 2 < (X + Y) ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h4

/-- Hero's lemma for a plane mirror: the broken line through the point of equal angles is shorter than through any
other point of the mirror line. -/
lemma key {P Q E Γ Δ Z : Pt} (hPEQ : Sbtw ℝ P E Q) (hΓ : Γ ∉ line[ℝ, P, Q]) (hΔ : Δ ∉ line[ℝ, P, Q])
    (hang : ∠ P E Γ = ∠ Δ E Q) (hZ : Z ∈ line[ℝ, P, Q]) (hZE : Z ≠ E) :
    dist Γ E + dist E Δ < dist Γ Z + dist Z Δ := by
  obtain ⟨r, hr0, hr1, hE⟩ := sbtw_param hPEQ
  obtain ⟨z, hZ'⟩ := mem_line.1 hZ
  have hPQ : P ≠ Q := hPEQ.left_ne_right
  obtain ⟨v, rfl⟩ : ∃ v, Q = P + v := ⟨Q - P, by abel⟩
  have hv : v ≠ 0 := by rintro rfl; exact hPQ (by simp)
  simp only [add_sub_cancel_left] at hE hZ'
  have off : ∀ X : Pt, X ∉ line[ℝ, P, P + v] → ∀ c : ℝ, X - E ≠ c • v := by
    intro X hX c hc
    apply hX
    rw [mem_line]
    refine ⟨r + c, ?_⟩
    rw [add_sub_cancel_left, add_smul, ← hc, hE]
    abel
  have hsg := cs_strict hv (off Γ hΓ)
  have hg0 : Γ - E ≠ 0 := by simpa using off Γ hΓ 0
  have hd0 : Δ - E ≠ 0 := by simpa using off Δ hΔ 0
  have hc := congrArg Real.cos hang
  simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, vsub_eq_sub] at hc
  have e1 : P - E = (-r) • v := by rw [hE]; module
  have e2 : P + v - E = (1 - r) • v := by rw [hE]; module
  rw [e1, e2, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_neg, abs_of_pos hr0, abs_of_pos (sub_pos.2 hr1), real_inner_comm v (Δ - E)] at hc
  have hV : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hG : 0 < ‖Γ - E‖ := norm_pos_iff.2 hg0
  have hD : 0 < ‖Δ - E‖ := norm_pos_iff.2 hd0
  have hr1' : 0 < 1 - r := sub_pos.2 hr1
  rw [div_eq_div_iff (by positivity) (by positivity)] at hc
  have hcond : inner ℝ v (Γ - E) * ‖Δ - E‖ + inner ℝ v (Δ - E) * ‖Γ - E‖ = 0 := by
    have h2 : r * (1 - r) * ‖v‖ * (inner ℝ v (Γ - E) * ‖Δ - E‖ + inner ℝ v (Δ - E) * ‖Γ - E‖) = 0 := by
      linear_combination -hc
    have : r * (1 - r) * ‖v‖ ≠ 0 := by positivity
    exact (mul_eq_zero.1 h2).resolve_left this
  have dZ : Z = E + (z - r) • v := by rw [hZ', hE]; module
  have hσ : z - r ≠ 0 := by
    intro h0; apply hZE; rw [dZ, h0, zero_smul, add_zero]
  have d1 : dist Γ E = ‖Γ - E‖ := dist_eq_norm Γ E
  have d2 : dist E Δ = ‖Δ - E‖ := by rw [dist_comm]; exact dist_eq_norm Δ E
  have d3 : dist Γ Z = ‖(Γ - E) - (z - r) • v‖ := by rw [dist_eq_norm, dZ]; congr 1; abel
  have d4 : dist Z Δ = ‖(Δ - E) - (z - r) • v‖ := by rw [dist_comm, dist_eq_norm, dZ]; congr 1; abel
  rw [d1, d2, d3, d4]
  have n1 : ‖(Γ - E) - (z - r) • v‖ ^ 2 =
      ‖Γ - E‖ ^ 2 - 2 * (z - r) * inner ℝ v (Γ - E) + (z - r) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm v (Γ - E)]
    ring
  have n2 : ‖(Δ - E) - (z - r) • v‖ ^ 2 =
      ‖Δ - E‖ ^ 2 - 2 * (z - r) * inner ℝ v (Δ - E) + (z - r) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm v (Δ - E)]
    ring
  exact ineq hG hD hcond hsg hσ (norm_nonneg _) (norm_nonneg _) n1 n2

lemma inner_rdir (n u : V) (hn : n ≠ 0) : inner ℝ (rdir n u) n = - inner ℝ u n := by
  have : inner ℝ n n ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  unfold rdir
  rw [inner_sub_left, real_inner_smul_left]
  field_simp <;> ring

lemma back (O A : V) (hA : A ≠ O) : O ∈ rray (A - O) A O := by
  have : inner ℝ (A - O) (A - O) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hA))
  refine ⟨1, one_pos, ?_⟩
  unfold rdir
  rw [mul_div_assoc, div_self this, mul_one]
  module

lemma inner2 (a b c d : ℝ) : inner ℝ (!₂[a, b] : Pt) !₂[c, d] = a * c + b * d := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

end Ha

open Ha

/-! ## Not statable (R9): c01–c11, c20 have no Lean. -/

/-- `hero-belopoeica-cylinders`: For two right circular cylinders (rigid images of the standard one) with positive radii and heights proportional to their base diameters, the ratio of their volumes is the cube of the ratio of the diameters. -/
def c12 : Prop :=
  ∀ (p₁ p₂ : E3) (R₁ R₂ : E3 ≃ₗᵢ[ℝ] E3) (r₁ h₁ r₂ h₂ : ℝ), 0 < r₁ → 0 < h₁ → 0 < r₂ → 0 < h₂ →
    h₁ / (2 * r₁) = h₂ / (2 * r₂) →
    vol (cyl p₁ R₁ r₁ h₁) / vol (cyl p₂ R₂ r₂ h₂) = ((2 * r₁) / (2 * r₂)) ^ 3

theorem c12_true : c12 := by
  intro p₁ p₂ R₁ R₂ r₁ h₁ r₂ h₂ hr₁ hh₁ hr₂ hh₂ hs
  rw [div_eq_div_iff (by positivity) (by positivity)] at hs
  obtain ⟨k, hk, rfl, rfl⟩ : ∃ k, 0 < k ∧ r₂ = k * r₁ ∧ h₂ = k * h₁ := by
    refine ⟨r₂ / r₁, by positivity, by field_simp, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hr₁.ne']
    linarith
  rw [vol_cyl, vol_cyl, volume_std_scale hk]
  have := vol_std_pos r₁ h₁ hr₁ hh₁
  field_simp

/-- `hero-belopoeica-scaling`: With HΘ = 3·AB, ΓΔ, EZ two mean proportionals between AB and HΘ, and similar cylinders on AB and ΓΔ: (AB/ΓΔ)³ = AB/HΘ, the cylinder on AB is to that on ΓΔ as AB to HΘ, and the cylinder on ΓΔ is three times that on AB. -/
def c13 : Prop :=
  ∀ (p₁ p₂ : E3) (R₁ R₂ : E3 ≃ₗᵢ[ℝ] E3) (a c e hθ ℓ₁ ℓ₂ : ℝ), 0 < a → 0 < c → 0 < e → 0 < hθ → 0 < ℓ₁ →
    0 < ℓ₂ → ℓ₁ / a = ℓ₂ / c → hθ = 3 * a → a / c = c / e → c / e = e / hθ →
    (a / c) ^ 3 = a / hθ ∧ vol (cyl p₁ R₁ (a / 2) ℓ₁) / vol (cyl p₂ R₂ (c / 2) ℓ₂) = a / hθ ∧
      vol (cyl p₂ R₂ (c / 2) ℓ₂) = 3 * vol (cyl p₁ R₁ (a / 2) ℓ₁)

theorem c13_true : c13 := by
  intro p₁ p₂ R₁ R₂ a c e hθ ℓ₁ ℓ₂ ha hc he hhθ hℓ₁ hℓ₂ hsim h3 h1 h2
  have t1 : (a / c) ^ 3 = a / hθ := by
    calc (a / c) ^ 3 = (a / c) * (a / c) * (a / c) := by ring
      _ = (a / c) * (c / e) * (e / hθ) := by rw [← h2, ← h1]
      _ = a / hθ := by field_simp
  have hr := c12_true p₁ p₂ R₁ R₂ (a / 2) ℓ₁ (c / 2) ℓ₂ (by positivity) hℓ₁ (by positivity) hℓ₂
    (by rw [show 2 * (a / 2) = a by ring, show 2 * (c / 2) = c by ring]; exact hsim)
  rw [show 2 * (a / 2) = a by ring, show 2 * (c / 2) = c by ring, t1] at hr
  refine ⟨t1, hr, ?_⟩
  have hp : 0 < vol (cyl p₂ R₂ (c / 2) ℓ₂) := by
    rw [vol_cyl]; exact vol_std_pos _ _ (by positivity) hℓ₂
  rw [h3, div_eq_div_iff hp.ne' (by positivity)] at hr
  have : a * (3 * vol (cyl p₁ R₁ (a / 2) ℓ₁) - vol (cyl p₂ R₂ (c / 2) ℓ₂)) = 0 := by linear_combination hr
  have := (mul_eq_zero.1 this).resolve_left ha.ne'
  linarith

/-- `hero-belopoeica-two-means`: For AB ⟂ BC there are Z on ΔA produced beyond A and H on ΔC produced beyond C (Δ the fourth vertex) with B between Z and H, the centre E equidistant from Z and H, and AB:AZ = AZ:ΓH = ΓH:BΓ. -/
def c14 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 →
    ∃ Z H : Pt, Sbtw ℝ (A + C - B) A Z ∧ Sbtw ℝ (A + C - B) C H ∧ Sbtw ℝ Z B H ∧
      dist (midpoint ℝ A C) Z = dist (midpoint ℝ A C) H ∧
      dist A B / dist A Z = dist A Z / dist C H ∧ dist A Z / dist C H = dist C H / dist B C

theorem c14_true : c14 := by
  intro A B C hAB hCB hang
  obtain ⟨u, rfl⟩ : ∃ u, A = B + u := ⟨A - B, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, C = B + v := ⟨C - B, by abel⟩
  have hu : u ≠ 0 := by rintro rfl; simp at hAB
  have hv : v ≠ 0 := by rintro rfl; simp at hCB
  have huv : inner ℝ u v = 0 := by
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two u v).2
    apply this
    simpa [EuclideanGeometry.angle, vsub_eq_sub] using hang
  set a := ‖u‖ with ha_def
  set c := ‖v‖ with hc_def
  have ha : 0 < a := norm_pos_iff.2 hu
  have hc : 0 < c := norm_pos_iff.2 hv
  set s : ℝ := (a ^ 2 / c ^ 2) ^ ((3 : ℕ)⁻¹ : ℝ) with hs_def
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs3 : s ^ 3 = a ^ 2 / c ^ 2 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hs3' : a ^ 2 = s ^ 3 * c ^ 2 := by rw [hs3]; field_simp
  obtain ⟨t, ht⟩ : ∃ t, t = s⁻¹ := ⟨_, rfl⟩
  have htp : 0 < t := by rw [ht]; positivity
  have hst : s * t = 1 := by rw [ht]; exact mul_inv_cancel₀ hs.ne'
  have hw : u - s • v ≠ 0 := by
    intro h
    have : inner ℝ u (u - s • v) = 0 := by rw [h, inner_zero_right]
    rw [inner_sub_right, real_inner_smul_right, huv, real_inner_self_eq_norm_sq] at this
    nlinarith
  refine ⟨B + u - s • v, B + v - t • u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sbtw_of (Y := B + u) (w := -v) one_pos hs (neg_ne_zero.2 hv)
    convert this using 1 <;> module
  · have := sbtw_of (Y := B + v) (w := -u) one_pos htp (neg_ne_zero.2 hu)
    convert this using 1 <;> module
  · have := sbtw_of (Y := B) (w := s • v - u) one_pos htp (by rw [← neg_sub]; exact neg_ne_zero.2 hw)
    convert this using 1
    · module
    · rw [smul_sub, smul_smul, mul_comm t s, hst]; module
  · have e1 : midpoint ℝ (B + u) (B + v) - (B + u - s • v) = (-(1 / 2 : ℝ)) • u + (s + 1 / 2) • v := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    have e2 : midpoint ℝ (B + u) (B + v) - (B + v - t • u) = (t + 1 / 2) • u + (-(1 / 2 : ℝ)) • v := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [dist_eq_norm, dist_eq_norm, e1, e2]
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, nsq huv, nsq huv, ← ha_def, ← hc_def]
    linear_combination (-(t + t ^ 2)) * hs3' + (-(c ^ 2 * (s ^ 2 + s * (s * t + 1)))) * hst
  · have dAB : dist (B + u) B = a := by rw [dist_eq_norm, add_sub_cancel_left]
    have dAZ : dist (B + u) (B + u - s • v) = s * c := by
      rw [dist_eq_norm, show B + u - (B + u - s • v) = s • v by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs]
    have dCH : dist (B + v) (B + v - t • u) = t * a := by
      rw [dist_eq_norm, show B + v - (B + v - t • u) = t • u by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos htp]
    rw [dAB, dAZ, dCH, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination t * hs3' + s ^ 2 * c ^ 2 * hst
  · have dAZ : dist (B + u) (B + u - s • v) = s * c := by
      rw [dist_eq_norm, show B + u - (B + u - s • v) = s • v by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs]
    have dCH : dist (B + v) (B + v - t • u) = t * a := by
      rw [dist_eq_norm, show B + v - (B + v - t • u) = t • u by abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos htp]
    have dBC : dist B (B + v) = c := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    rw [dAZ, dCH, dBC, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-t ^ 2) * hs3' + (-(s * c ^ 2 * (s * t + 1))) * hst

/-- `hero-catoptrica-frag-2` (Olympiodorus, In Meteor. 212–213). Mirror AB, eye Γ, object Δ, E the point of the
mirror where the sight line is broken at equal angles (`∠AEΓ = ∠ΔEB`), Z another point of the mirror: "it is clear that
the angle ΓZA is greater than the angle ΔZE. I say that the straight lines ΓZ, ZΔ, which contain the unequal angles,
are greater than the straight lines ΓE, EΔ, which contain the equal angles with AB." (The angle clause is for Z
between A and E, as the lettering has it; Z is taken, as in the source, to be a point where the sight
line is broken at unequal angles.) -/
def c15 : Prop :=
  ∀ A B E Γ Δ Z : Pt, Sbtw ℝ A E B → Γ ∉ line[ℝ, A, B] → Δ ∉ line[ℝ, A, B] →
    (line[ℝ, A, B]).SSameSide Γ Δ → ∠ A E Γ = ∠ Δ E B → Z ∈ line[ℝ, A, B] → Z ≠ E →
    (¬ ∃ X Y : Pt, X ∈ line[ℝ, A, B] ∧ Y ∈ line[ℝ, A, B] ∧ Sbtw ℝ X Z Y ∧ ∠ Γ Z X = ∠ Δ Z Y) →
    dist Γ E + dist E Δ < dist Γ Z + dist Z Δ ∧ (Sbtw ℝ A Z E → ∠ Δ Z E < ∠ Γ Z A)

theorem c15_true : c15 := by
  intro A B E Γ Δ Z hAEB hΓ hΔ _ hang hZ hZE _
  refine ⟨key hAEB hΓ hΔ hang hZ hZE, fun hAZE => ?_⟩
  have hEl : E ∈ line[ℝ, A, B] := Wbtw.mem_affineSpan hAEB.wbtw
  have p1 := (OldestOpen.Euclid.BookI.Prop16_true Γ E Z A (ai hEl hZ hZE.symm hΓ) hAZE.symm).1
  have q1 := angle_eq_angle_of_angle_eq_pi Γ hAZE.symm.angle₁₂₃_eq_pi
  have hZEB : Sbtw ℝ Z E B := hAEB.trans_left_right hAZE
  have p2 := (OldestOpen.Euclid.BookI.Prop16_true Δ Z E B (ai hZ hEl hZE hΔ) hZEB).1
  have c1 := angle_comm Z E Γ
  have c2 := angle_comm Γ E A
  have c3 := angle_comm E Z Δ
  linarith

/-- `hero-catoptrica-3-6`: Every curve in 3-dimensional space, continuous on [0,1], from p to q has length (variation on [0,1]) at least the distance pq. -/
def c16 : Prop :=
  ∀ (p q : E3) (γ : ℝ → E3), ContinuousOn γ (Set.Icc 0 1) → γ 0 = p → γ 1 = q →
    ENNReal.ofReal (dist p q) ≤ eVariationOn γ (Set.Icc 0 1)

theorem c16_true : c16 := by
  intro p q γ _ h0 h1
  rw [← edist_dist, ← h0, ← h1]
  exact eVariationOn.edist_le γ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- `hero-catoptrica-7`: For a plane mirror line with A strictly between E and B, eye G and object D strictly on the same side, and ∠EAG = ∠BAD: GA + AD < GB + BD. -/
def c17 : Prop :=
  ∀ E A B G D : Pt, Sbtw ℝ E A B → G ∉ line[ℝ, E, B] → D ∉ line[ℝ, E, B] → (line[ℝ, E, B]).SSameSide G D →
    ∠ E A G = ∠ B A D → dist G A + dist A D < dist G B + dist B D

theorem c17_true : c17 := by
  intro E A B G D hEAB hG hD _ hang
  have hang' : ∠ E A G = ∠ D A B := by rw [hang, angle_comm]
  exact key hEAB hG hD hang' (right_mem_affineSpan_pair ℝ E B) hEAB.ne_right.symm

/-- `hero-catoptrica-7-8`: With E, A, B, H in order on the mirror line, G, D strictly on the same side and ∠EAG = ∠BAD: ∠EBG < ∠EAG, ∠BAD < ∠HBD, and ∠EBG < ∠HBD. -/
def c18 : Prop :=
  ∀ E A B H G D : Pt, Sbtw ℝ E A B → Sbtw ℝ A B H → G ∉ line[ℝ, E, B] → D ∉ line[ℝ, E, B] →
    (line[ℝ, E, B]).SSameSide G D → ∠ E A G = ∠ B A D →
    ∠ E B G < ∠ E A G ∧ ∠ B A D < ∠ H B D ∧ ∠ E B G < ∠ H B D

theorem c18_true : c18 := by
  intro E A B H G D hEAB hABH hG hD _ hang
  have hAl : A ∈ line[ℝ, E, B] := Wbtw.mem_affineSpan hEAB.wbtw
  have hBl : B ∈ line[ℝ, E, B] := right_mem_affineSpan_pair ℝ E B
  have hAB : A ≠ B := hEAB.ne_right
  have p1 := (OldestOpen.Euclid.BookI.Prop16_true G B A E (ai hBl hAl hAB.symm hG) hEAB.symm).1
  have q1 := angle_eq_angle_of_angle_eq_pi G hEAB.symm.angle₁₂₃_eq_pi
  have p2 := (OldestOpen.Euclid.BookI.Prop16_true D A B H (ai hAl hBl hAB hD) hABH).1
  have c1 := angle_comm A B G
  have c2 := angle_comm G A E
  have c3 := angle_comm G B E
  have c4 := angle_comm D B H
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `hero-catoptrica-8`: For a convex circular mirror (centre O, radius r > 0), G, D beyond the tangent PQ at A making equal angles with it, and any other point B of the circle at which GB, BD make unequal angles with the tangent there: GA + AD < GB + BD. -/
def c19 : Prop :=
  ∀ (O A P Q G D B : Pt) (r : ℝ), 0 < r → dist A O = r → Sbtw ℝ P A Q → ∠ O A P = π / 2 →
    inner ℝ (G - A) (O - A) < 0 → inner ℝ (D - A) (O - A) < 0 → ∠ P A G = ∠ D A Q →
    dist B O = r → B ≠ A →
    (¬ ∃ X Y : Pt, inner ℝ (X - B) (B - O) = 0 ∧ inner ℝ (Y - B) (B - O) = 0 ∧ Sbtw ℝ X B Y ∧
      ∠ G B X = ∠ D B Y) →
    dist G A + dist A D < dist G B + dist B D

theorem c19_true : c19 := by
  intro O A P Q G D B r hr hAO hPAQ hOAP hG hD hang hBO hBA _
  have hn0 : O - A ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h, dist_self] at hAO; linarith
  have hPn : inner ℝ (P - A) (O - A) = 0 := by
    have := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (O -ᵥ A) (P -ᵥ A)).2 hOAP
    rw [vsub_eq_sub, vsub_eq_sub, real_inner_comm] at this
    exact this
  obtain ⟨a, ha0, ha1, hA⟩ := sbtw_param hPAQ
  have hw : inner ℝ (Q - P) (O - A) = 0 := by
    have e : P - A = (-a) • (Q - P) := by rw [hA]; module
    rw [e, real_inner_smul_left] at hPn
    have := (mul_eq_zero.1 hPn).resolve_left (by linarith)
    exact this
  have online : ∀ X ∈ line[ℝ, P, Q], inner ℝ (X - A) (O - A) = 0 := by
    intro X hX
    obtain ⟨x, rfl⟩ := mem_line.1 hX
    have : P + x • (Q - P) - A = (x - a) • (Q - P) := by rw [hA]; module
    rw [this, real_inner_smul_left, hw, mul_zero]
  have hGl : G ∉ line[ℝ, P, Q] := fun h => by have := online G h; linarith
  have hDl : D ∉ line[ℝ, P, Q] := fun h => by have := online D h; linarith
  have hB : 0 < inner ℝ (B - A) (O - A) := by
    have h1 : ‖B - O‖ = ‖A - O‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hBO, hAO]
    have h3 : ‖B - O‖ ^ 2 = ‖B - A‖ ^ 2 - 2 * inner ℝ (B - A) (O - A) + ‖O - A‖ ^ 2 := by
      rw [show B - O = (B - A) - (O - A) by abel, norm_sub_sq_real]
    have h4 : ‖O - A‖ = ‖A - O‖ := norm_sub_rev O A
    have h5 : 0 < ‖B - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hBA)
    rw [h1, h4] at h3
    nlinarith
  set gG := inner ℝ (G - A) (O - A) with hgG
  set gB := inner ℝ (B - A) (O - A) with hgB
  have hne : gG - gB ≠ 0 := by intro h; linarith
  set l := gG / (gG - gB) with hl
  have hl0 : 0 < l := div_pos_of_neg_of_neg hG (by linarith)
  have hl1 : l < 1 := by rw [hl, div_lt_one_of_neg (by linarith)]; linarith
  set Z := G + l • (B - G) with hZdef
  have hZn : inner ℝ (Z - A) (O - A) = 0 := by
    have : Z - A = (G - A) + l • ((B - A) - (G - A)) := by rw [hZdef]; module
    rw [this, inner_add_left, real_inner_smul_left, inner_sub_left (B - A) (G - A), ← hgG, ← hgB, hl]
    field_simp <;> ring
  have hZl : Z ∈ line[ℝ, P, Q] := by
    have : Fact (Module.finrank ℝ Pt = 1 + 1) := ⟨by simp⟩
    have hK := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 1) hn0
    have hwm : Q - P ∈ (ℝ ∙ (O - A))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; exact hw
    have hzm : Z - A ∈ (ℝ ∙ (O - A))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]; exact hZn
    have hw0 : (⟨Q - P, hwm⟩ : (ℝ ∙ (O - A))ᗮ) ≠ 0 := by
      intro h
      apply hPAQ.left_ne_right
      have := congrArg Subtype.val h
      simp only [Submodule.coe_zero] at this
      exact (sub_eq_zero.1 this).symm
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hw0).1 hK ⟨Z - A, hzm⟩
    have hc' : c • (Q - P) = Z - A := by simpa using congrArg Subtype.val hc
    rw [mem_line]
    refine ⟨a + c, ?_⟩
    rw [add_smul, hc', hA]
    abel
  have dGZ : dist G Z = l * dist G B := by
    rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm,
      show Z - G = l • (B - G) by rw [hZdef]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
  have dZB : dist Z B = (1 - l) * dist G B := by
    rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm,
      show B - Z = (1 - l) • (B - G) by rw [hZdef]; module, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  by_cases hZA : Z = A
  · have e1 : dist G A + dist A B = dist G B := by rw [← hZA, dGZ, dZB]; ring
    have hnot : ¬ Wbtw ℝ A B D := by
      rintro ⟨t, ⟨ht0, _⟩, hBt⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hBt
      have : B - A = t • (D - A) := by rw [← hBt]; abel
      have e : gB = t * inner ℝ (D - A) (O - A) := by rw [hgB, this, real_inner_smul_left]
      nlinarith
    have := dist_lt_dist_add_dist_iff.2 hnot
    linarith
  · have h1 := key hPAQ hGl hDl hang hZl hZA
    have h2 := dist_triangle Z B D
    have : dist G Z + dist Z B = dist G B := by rw [dGZ, dZB]; ring
    linarith

/-- `hero-catoptrica-10`: With perpendiculars AD, BG to the plane mirror AG (B, D strictly on one side) and H between A and G with AD:BG = AH:HG: ∠AHD = ∠GHB, ∠ADH = ∠GBH (similar triangles), and H is the only point of the mirror line where the sight line from B to D is broken at equal angles. -/
def c21 : Prop :=
  ∀ A G B D H : Pt, A ≠ G → D ≠ A → B ≠ G → ∠ D A G = π / 2 → ∠ B G A = π / 2 →
    (line[ℝ, A, G]).SSameSide B D → Sbtw ℝ A H G → dist A D / dist B G = dist A H / dist H G →
    ∠ A H D = ∠ G H B ∧ ∠ A D H = ∠ G B H ∧
      ∀ P : Pt, (∃ X Y : Pt, X ∈ line[ℝ, A, G] ∧ Y ∈ line[ℝ, A, G] ∧ Sbtw ℝ X P Y ∧
        ∠ B P X = ∠ D P Y) → P = H

/-- The similar-triangles part of `c21`. -/
private def c21_sim : Prop :=
  ∀ A G B D H : Pt, A ≠ G → D ≠ A → B ≠ G → ∠ D A G = π / 2 → ∠ B G A = π / 2 →
    (line[ℝ, A, G]).SSameSide B D → Sbtw ℝ A H G → dist A D / dist B G = dist A H / dist H G →
    ∠ A H D = ∠ G H B ∧ ∠ A D H = ∠ G B H

private theorem c21_sim_true : c21_sim := by
  intro A G B D H hAG hDA hBG hA hG _ hAHG hrat
  have rA : ∠ D A H = π / 2 := by rw [angle_eq_angle_of_angle_eq_pi D hAHG.angle₁₂₃_eq_pi]; exact hA
  have rG : ∠ B G H = π / 2 := by rw [angle_eq_angle_of_angle_eq_pi B hAHG.symm.angle₁₂₃_eq_pi]; exact hG
  have rA' : ∠ H A D = π / 2 := by rw [angle_comm]; exact rA
  have rG' : ∠ H G B = π / 2 := by rw [angle_comm]; exact rG
  have k1 := cos_angle_mul_dist_of_angle_eq_pi_div_two rA
  have k2 := cos_angle_mul_dist_of_angle_eq_pi_div_two rA'
  have k3 := cos_angle_mul_dist_of_angle_eq_pi_div_two rG
  have k4 := cos_angle_mul_dist_of_angle_eq_pi_div_two rG'
  have pA := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two D A H).2 rA
  have pG := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B G H).2 rG
  have hx : 0 < dist A H := dist_pos.2 hAHG.ne_left.symm
  have hy : 0 < dist H G := dist_pos.2 hAHG.ne_right
  have hp : 0 < dist A D := dist_pos.2 hDA.symm
  have hq : 0 < dist B G := dist_pos.2 hBG
  rw [div_eq_div_iff hq.ne' hy.ne'] at hrat
  rw [dist_comm H A] at k1 pA
  rw [dist_comm H D, dist_comm D A] at k2
  rw [dist_comm D A] at pA
  rw [dist_comm H B] at k4
  set x := dist A H; set y := dist H G; set p := dist A D; set q := dist B G
  set m := dist D H; set n := dist B H
  have hm : 0 < m := by nlinarith [dist_nonneg (x := D) (y := H)]
  have hn : 0 < n := by nlinarith [dist_nonneg (x := B) (y := H)]
  have xy : x * n = y * m := by
    have : (x * n) ^ 2 = (y * m) ^ 2 := by
      rw [mul_pow, mul_pow]
      have e1 : m ^ 2 = p ^ 2 + x ^ 2 := by nlinarith
      have e2 : n ^ 2 = q ^ 2 + y ^ 2 := by nlinarith
      rw [e1, e2]
      linear_combination (-(p * y + q * x)) * hrat
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 this
  have pq : p * n = q * m := by
    have : (p * n) ^ 2 = (q * m) ^ 2 := by
      rw [mul_pow, mul_pow]
      have e1 : m ^ 2 = p ^ 2 + x ^ 2 := by nlinarith
      have e2 : n ^ 2 = q ^ 2 + y ^ 2 := by nlinarith
      rw [e1, e2]
      linear_combination (p * y + q * x) * hrat
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 this
  have cosEq : ∀ θ φ : ℝ, 0 ≤ θ → θ ≤ π → 0 ≤ φ → φ ≤ π → Real.cos θ = Real.cos φ → θ = φ :=
    fun θ φ h1 h2 h3 h4 h => Real.injOn_cos ⟨h1, h2⟩ ⟨h3, h4⟩ h
  constructor
  · apply cosEq _ _ (angle_nonneg _ _ _) (angle_le_pi _ _ _) (angle_nonneg _ _ _) (angle_le_pi _ _ _)
    have : (Real.cos (∠ A H D) - Real.cos (∠ G H B)) * (m * n) = 0 := by
      linear_combination n * k1 - m * k3 + xy
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith
  · apply cosEq _ _ (angle_nonneg _ _ _) (angle_le_pi _ _ _) (angle_nonneg _ _ _) (angle_le_pi _ _ _)
    have : (Real.cos (∠ A D H) - Real.cos (∠ G B H)) * (m * n) = 0 := by
      linear_combination n * k2 - m * k4 + pq
    have := (mul_eq_zero.1 this).resolve_right (by positivity)
    linarith

theorem c21_true : c21 := by
  intro A G B D H hAG hDA hBG hA hG hs hAHG hrat
  obtain ⟨h1, h2⟩ := c21_sim_true A G B D H hAG hDA hBG hA hG hs hAHG hrat
  refine ⟨h1, h2, fun P ⟨X, Y, hX, hY, hXPY, hang⟩ => ?_⟩
  by_contra hPH
  have hB : B ∉ line[ℝ, A, G] := hs.2.1
  have hD : D ∉ line[ℝ, A, G] := hs.2.2
  have hH : H ∈ line[ℝ, A, G] := Wbtw.mem_affineSpan hAHG.wbtw
  have hle : line[ℝ, X, Y] ≤ line[ℝ, A, G] := affineSpan_pair_le_of_mem_of_mem hX hY
  have hP : P ∈ line[ℝ, A, G] := hle (Wbtw.mem_affineSpan hXPY.wbtw)
  have hHXY : H ∈ line[ℝ, X, Y] :=
    (collinear_triple_of_mem_affineSpan_pair hX hY hH).mem_affineSpan_of_mem_of_ne (by simp) (by simp)
      (by simp) hXPY.left_ne_right
  have k1 := key hAHG hD hB (by rw [h1, angle_comm]) hP hPH
  have k2 := key hXPY (fun h => hB (hle h)) (fun h => hD (hle h)) (by rw [angle_comm]; exact hang) hHXY
    (Ne.symm hPH)
  linarith [dist_comm D H, dist_comm H B, dist_comm D P, dist_comm P B]

/-- `hero-catoptrica-11`: For a plane mirror and an eye B off it, the reflected rays of the sight lines falling at two distinct mirror points neither meet nor are parallel. -/
def c22 : Prop :=
  ∀ M n B A G : Pt, n ≠ 0 → inner ℝ (B - M) n ≠ 0 → inner ℝ (A - M) n = 0 → inner ℝ (G - M) n = 0 → A ≠ G →
    Disjoint (rray n A B) (rray n G B) ∧ ¬ ∃ c : ℝ, rdir n (A - B) = c • rdir n (G - B)

theorem c22_true : c22 := by
  intro M n B A G hn hB hA hG hAG
  have eA : inner ℝ (A - B) n = inner ℝ (M - B) n := by
    rw [show A - B = (A - M) + (M - B) by abel, inner_add_left, hA, zero_add]
  have eG : inner ℝ (G - B) n = inner ℝ (M - B) n := by
    rw [show G - B = (G - M) + (M - B) by abel, inner_add_left, hG, zero_add]
  have hA' : inner ℝ A n = inner ℝ M n := by rw [inner_sub_left] at hA; linarith
  have hG' : inner ℝ G n = inner ℝ M n := by rw [inner_sub_left] at hG; linarith
  have hMB : inner ℝ (M - B) n ≠ 0 := by
    rw [show M - B = -(B - M) by abel, inner_neg_left]; exact neg_ne_zero.2 hB
  have hr : rdir n (A - B) - (A - B) = rdir n (G - B) - (G - B) := by
    unfold rdir; rw [eA, eG]; abel
  constructor
  · rw [Set.disjoint_left]
    rintro Y ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    have hi := congrArg (fun x => inner ℝ x n) h
    simp only [inner_add_left, real_inner_smul_left, inner_rdir _ _ hn, eA, eG] at hi
    have hst : s = t := by
      have : (s - t) * inner ℝ (M - B) n = 0 := by linear_combination -hi + hA' - hG'
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hMB)
    subst hst
    have e : A + s • rdir n (A - B) - (G + s • rdir n (G - B)) =
        (1 + s) • (A - G) + s • ((rdir n (A - B) - (A - B)) - (rdir n (G - B) - (G - B))) := by module
    rw [hr, ← h] at e
    simp only [sub_self, smul_zero, add_zero] at e
    rcases smul_eq_zero.1 e.symm with h1 | h1
    · linarith
    · exact hAG (sub_eq_zero.1 h1)
  · rintro ⟨c, hc⟩
    have hi := congrArg (fun x => inner ℝ x n) hc
    simp only [real_inner_smul_left, inner_rdir _ _ hn, eA, eG] at hi
    have hc1 : c = 1 := by
      have : (c - 1) * inner ℝ (M - B) n = 0 := by linear_combination hi
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hMB)
    subst hc1
    rw [one_smul] at hc
    rw [hc] at hr
    exact hAG (sub_left_inj.1 (sub_right_inj.1 hr))

/-- `hero-catoptrica-12`: For a convex circular mirror and an eye outside the tangents at two distinct points of incidence, the reflected rays neither meet nor are parallel. -/
def c23 : Prop :=
  ∀ (O E G B : Pt) (r : ℝ), 0 < r → dist G O = r → dist B O = r → G ≠ B →
    0 < inner ℝ (E - G) (G - O) → 0 < inner ℝ (E - B) (B - O) →
    Disjoint (rray (G - O) G E) (rray (B - O) B E) ∧ ¬ ∃ c : ℝ, rdir (G - O) (G - E) = c • rdir (B - O) (B - E)

/-- `hero-catoptrica-15`: For a circle and for a sphere, the sight line from the centre O to a point A of the mirror is reflected back through O. -/
def c24 : Prop :=
  (∀ (O A : Pt) (r : ℝ), 0 < r → dist A O = r → O ∈ rray (A - O) A O) ∧
    (∀ (O A : E3) (r : ℝ), 0 < r → dist A O = r → O ∈ rray (A - O) A O)

theorem c24_true : c24 := by
  constructor
  · intro O A r hr h
    exact back O A (fun e => by rw [e, dist_self] at h; linarith)
  · intro O A r hr h
    exact back O A (fun e => by rw [e, dist_self] at h; linarith)

/-- `hero-catoptrica-16`: For a circle with the eye B on it, the reflected rays at any two further distinct points A, G of the circle meet (refuted by an explicit configuration whose reflected rays do not meet). -/
def c25 : Prop :=
  ∀ (O B A G : Pt) (r : ℝ), 0 < r → dist B O = r → dist A O = r → dist G O = r → A ≠ B → G ≠ B → A ≠ G →
    ∃ Y, Y ∈ rray (G - O) G B ∧ Y ∈ rray (A - O) A B

theorem c25_false : ¬ c25 := by
  intro h
  have hd : ∀ a b : ℝ, dist (!₂[a, b] : Pt) 0 = Real.sqrt (a ^ 2 + b ^ 2) := by
    intro a b; rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  obtain ⟨Y, ⟨t, ht, hY1⟩, ⟨s, hs, hY2⟩⟩ := h 0 !₂[-1, 0] !₂[0, 1] !₂[-4 / 5, 3 / 5] 1 one_pos
    (by rw [hd]; norm_num) (by rw [hd]; norm_num) (by rw [hd]; norm_num)
    (by intro e; have := congrArg (· 0) e; norm_num at this)
    (by intro e; have := congrArg (· 1) e; norm_num at this)
    (by intro e; have := congrArg (· 0) e; norm_num at this)
  have eG : (!₂[-4 / 5, 3 / 5] : Pt) - 0 = !₂[-4 / 5, 3 / 5] := sub_zero _
  have eA : (!₂[0, 1] : Pt) - 0 = !₂[0, 1] := sub_zero _
  have uG : (!₂[-4 / 5, 3 / 5] : Pt) - !₂[-1, 0] = !₂[1 / 5, 3 / 5] := by
    ext i; fin_cases i <;> simp <;> norm_num
  have uA : (!₂[0, 1] : Pt) - !₂[-1, 0] = !₂[1, 1] := by
    ext i; fin_cases i <;> simp
  rw [eG, uG, rdir, inner2, inner2] at hY1
  rw [eA, uA, rdir, inner2, inner2] at hY2
  have h := hY1.symm.trans hY2
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp at h0 h1
  norm_num at h0 h1
  linarith

end OldestOpen.Listed.r3u33
