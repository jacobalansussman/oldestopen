import Mathlib

/-!
Conventions (half a of unit r3u07: Aristarchus, On the Sizes and Distances of the Sun and Moon).
* Space is `Ha.E3 := EuclideanSpace ℝ (Fin 3)`; angles are Mathlib's unoriented angles in radians.
  A "sphere" (sun, moon, earth) of centre `c` and radius `r > 0`; its solid is the closed ball and
  its size (Prop. 10, 16) is the Lebesgue measure of the closed ball.
* The hypotheses are posits; a proposition drawn from them is stated as an implication (R16),
  with the hypotheses its proof uses:
  - hyp. 2 (the earth is a point and centre relative to the moon's sphere): our eye is the
    earth's centre; the moon's centre is at distance `d`, the sun's at distance `D` from it.
    As in the treatise, the distances are the same at the halving and at the eclipses.
  - hyps. 3-4 (at the halving the dividing great circle verges to our eye, and the moon is then
    a quadrant less one thirtieth of a quadrant from the sun): the triangle eye-moon-sun has a
    right angle at the moon and the angle `29/30 · π/2` at the eye; with distances, `Ha.halving`:
    `d = D cos(29/30 · π/2)`.
  - hyp. 6 (the moon subtends one fifteenth of a sign, i.e. 2°): `Ha.moon2`,
    `2 · arcsin(rM/d) = π/90` (the full angle of the cone of tangents from the eye).
  - Prop. 8 (at a total solar eclipse one cone with vertex at our eye comprehends sun and moon):
    `Ha.eclipse`, `rS/D = rM/d` (equal apparent sizes).
  - hyp. 5 (the breadth of the shadow is two moons), as Aristarchus uses it in Prop. 13: in the
    plane through the axis, the shadow cone (comprehending sun and earth, half-angle `α` with
    `sin α = (rS - rE)/D`, vertex at distance `v = rE·D/(rS - rE)` beyond the earth's centre)
    has its side through the point `N` at distance `L = √(d² - rM²)` from the earth's centre and
    at angle `β = 2 arcsin(rM/d)` (the moon's apparent diameter) from the axis: `N` is the end
    of the diameter of the dividing circle of the moon when the moon touches the axis.
    `Ha.shadow`: `L sin β cos α = (v - L cos β) sin α`. The other end `Ξ` is the mirror point,
    so the chord `ΞN` is `2 L sin β` (`Ha.chord`); it meets the axis at distance `L cos β`.
  - `Ha.Model` collects all of these (with `rE < rS`, the shadow being a cone).
* The dividing circle seen from the eye (Props. 12-14) is the circle of contact of the cone of
  tangents from the eye; its diameter is `2 rM √(d² - rM²)/d`.
* Props. 1-3 use the text's own objects (R15): a right circular cone (vertex `V`, unit axis `w`,
  half-angle `α`) *comprehends* a ball when the ball lies inside it, its centre is on the axis and
  its sphere touches the cone's surface; a point `P` of a sphere is lit by a luminous ball when some
  segment from a point of the luminous ball reaches `P` without meeting the lit ball elsewhere; the
  dividing circle is the boundary, on the sphere, of the lit part; "greater than a hemisphere" is
  compared by surface measure `μH[2]` (R11).
-/

namespace OldestOpen.Listed.r3u07

open Real EuclideanGeometry MeasureTheory

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace Ha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Hyps. 3-4 at the halving, with distances: `d = D cos 87°`. -/
def halving (d D : ℝ) : Prop := d = D * cos (29 / 30 * (π / 2))

/-- Hyp. 6: the moon's apparent diameter is a fifteenth of a sign, 2°. -/
def moon2 (d rM : ℝ) : Prop := 2 * arcsin (rM / d) = π / 90

/-- Prop. 8 (total solar eclipse): sun and moon have equal apparent sizes from the eye. -/
def eclipse (d D rM rS : ℝ) : Prop := rS / D = rM / d

/-- Hyp. 5 as used in Prop. 13 (see the file header). -/
def shadow (d D rE rM rS : ℝ) : Prop :=
  Real.sqrt (d ^ 2 - rM ^ 2) * sin (2 * arcsin (rM / d)) * cos (arcsin ((rS - rE) / D)) =
    (rE * D / (rS - rE) - Real.sqrt (d ^ 2 - rM ^ 2) * cos (2 * arcsin (rM / d))) *
      sin (arcsin ((rS - rE) / D))

/-- All the hypotheses of the treatise, with distances `d`, `D` and radii `rE`, `rM`, `rS`. -/
def Model (d D rE rM rS : ℝ) : Prop :=
  0 < d ∧ 0 < D ∧ 0 < rE ∧ 0 < rM ∧ 0 < rS ∧ rE < rS ∧
    halving d D ∧ moon2 d rM ∧ eclipse d D rM rS ∧ shadow d D rE rM rS

/-- The chord `ΞN` in the earth's shadow (Prop. 13). -/
noncomputable def chord (d rM : ℝ) : ℝ :=
  2 * Real.sqrt (d ^ 2 - rM ^ 2) * sin (2 * arcsin (rM / d))

/-- The line `OΠ` through the sun's centre perpendicular to the axis, ending on the cone's sides. -/
noncomputable def OPi (D rE rS : ℝ) : ℝ :=
  2 * (rE * D / (rS - rE) + D) * tan (arcsin ((rS - rE) / D))

/-- Distance from the earth's centre to the point where the chord `ΞN` meets the axis. -/
noncomputable def axisCut (d rM : ℝ) : ℝ :=
  Real.sqrt (d ^ 2 - rM ^ 2) * cos (2 * arcsin (rM / d))

/-- Diameter of the dividing circle when the cone's vertex is at the eye. -/
noncomputable def divDiamEye (d rM : ℝ) : ℝ := 2 * (rM * Real.sqrt (d ^ 2 - rM ^ 2) / d)

/-- Solid right circular cone, vertex `V`, unit axis `w`, half-angle `α`. -/
private def solidCone (V w : E3) (α : ℝ) : Set E3 := {x | ‖x - V‖ * Real.cos α ≤ ⟪x - V, w⟫}

/-- Its surface. -/
private def coneSurf (V w : E3) (α : ℝ) : Set E3 := {x | ‖x - V‖ * Real.cos α = ⟪x - V, w⟫}

/-- The cone `(V, w, α)` comprehends the ball `(c, ρ)`. -/
private def ComprehendsOne (V w : E3) (α : ℝ) (c : E3) (ρ : ℝ) : Prop :=
  Metric.closedBall c ρ ⊆ solidCone V w α ∧ ⟪c - V, w⟫ = ‖c - V‖ ∧
    (Metric.sphere c ρ ∩ coneSurf V w α).Nonempty

/-- The cone `(V, w, α)` comprehends both balls. -/
private def Comprehends (V w : E3) (α : ℝ) (c₁ : E3) (ρ₁ : ℝ) (c₂ : E3) (ρ₂ : ℝ) : Prop :=
  ‖w‖ = 1 ∧ 0 < α ∧ α < π / 2 ∧ ComprehendsOne V w α c₁ ρ₁ ∧ ComprehendsOne V w α c₂ ρ₂

/-- `X` is a circle (positive radius) in a plane perpendicular to `n`. -/
private def IsCirclePerp (X : Set E3) (n : E3) : Prop :=
  ∃ O : E3, ∃ ρ : ℝ, 0 < ρ ∧ X = {x | ⟪x - O, n⟫ = 0 ∧ dist x O = ρ}

/-- Points of the sphere `(M, r)` lit by the luminous ball `(S, R)`. -/
private def lit (S : E3) (R : ℝ) (M : E3) (r : ℝ) : Set E3 :=
  {P | P ∈ Metric.sphere M r ∧
    ∃ Q ∈ Metric.closedBall S R, Disjoint (openSegment ℝ Q P) (Metric.closedBall M r)}

/-- The circle dividing dark and bright on the sphere `(M, r)`. -/
private def dividing (S : E3) (R : ℝ) (M : E3) (r : ℝ) : Set E3 :=
  {P | P ∈ Metric.sphere M r ∧ P ∈ closure (lit S R M r) ∧
    P ∈ closure (Metric.sphere M r \ lit S R M r)}

lemma cube_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a ^ 3 < b ^ 3 := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have h2 : 0 < b ^ 2 + a * b + a ^ 2 := by nlinarith [mul_nonneg ha hb.le]
  nlinarith [mul_pos (sub_pos.mpr hab) h2]

lemma cos87 : cos (29 / 30 * (π / 2)) = sin (π / 60) := by
  rw [show 29 / 30 * (π / 2) = π / 2 - π / 60 by ring]; exact cos_pi_div_two_sub _

lemma nums : 0.01745 < sin (π / 180) ∧ sin (π / 180) < 0.017454 ∧
    0.0523 < sin (π / 60) ∧ sin (π / 60) < 0.05237 ∧
    0.9998 < cos (π / 180) ∧ cos (π / 180) < 1 ∧ cos (π / 180) ^ 2 = 1 - sin (π / 180) ^ 2 := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have a0 : 0 < π / 180 := by positivity
  have b0 : 0 < π / 60 := by positivity
  have hs1 : 0.01745 < sin (π / 180) := by
    have h := sin_gt_sub_cube a0
    have h3 := cube_lt a0.le (show π / 180 < 0.0175 by linarith)
    norm_num at h3
    linarith
  have hs2 : sin (π / 180) < 0.017454 := by have := sin_lt a0; linarith
  have hc1 : 0.0523 < sin (π / 60) := by
    have h := sin_gt_sub_cube b0
    have h3 := cube_lt b0.le (show π / 60 < 0.0524 by linarith)
    norm_num at h3
    linarith
  have hc2 : sin (π / 60) < 0.05237 := by have := sin_lt b0; linarith
  have hC0 : 0 < cos (π / 180) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hCs : cos (π / 180) ^ 2 = 1 - sin (π / 180) ^ 2 := by
    linarith [sin_sq_add_cos_sq (π / 180)]
  refine ⟨hs1, hs2, hc1, hc2, ?_, ?_, hCs⟩
  · by_contra h; push_neg at h
    nlinarith [mul_le_mul h h hC0.le (by norm_num), mul_lt_mul'' hs2 hs2 (by linarith) (by linarith)]
  · by_contra h; push_neg at h
    nlinarith [mul_le_mul h h zero_le_one hC0.le, mul_pos (by linarith : (0:ℝ) < sin (π / 180))
      (by linarith : (0:ℝ) < sin (π / 180))]

lemma moon_s {d rM : ℝ} (hd : 0 < d) (hr : 0 < rM) (h : moon2 d rM) : rM / d = sin (π / 180) := by
  have h' : arcsin (rM / d) = π / 180 := by unfold moon2 at h; linarith
  have hlt : rM / d < 1 := by
    by_contra hc; push_neg at hc
    rw [arcsin_of_one_le hc] at h'; linarith [pi_pos]
  rw [← h', sin_arcsin (by have := div_pos hr hd; linarith) hlt.le]

lemma L_eq {d rM : ℝ} (hd : 0 < d) (hr : 0 < rM) (h : moon2 d rM) :
    Real.sqrt (d ^ 2 - rM ^ 2) = d * cos (π / 180) := by
  have hs := moon_s hd hr h
  rw [div_eq_iff hd.ne'] at hs
  have hC0 : 0 < cos (π / 180) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h2 := sin_sq_add_cos_sq (π / 180)
  rw [show d ^ 2 - rM ^ 2 = (d * cos (π / 180)) ^ 2 by rw [hs]; linear_combination (-d ^ 2) * h2]
  exact Real.sqrt_sq (mul_nonneg hd.le hC0.le)

lemma key9 {d D rM rS : ℝ} (hd : 0 < d) (hD : 0 < D) (hh : halving d D)
    (he : eclipse d D rM rS) : rM = rS * sin (π / 60) := by
  unfold halving at hh; unfold eclipse at he
  rw [cos87] at hh
  rw [div_eq_div_iff hD.ne' hd.ne', hh] at he
  have : D * (rS * sin (π / 60) - rM) = 0 := by linear_combination he
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hD.ne'
  · linarith

lemma vol (x : E3) {r : ℝ} (hr : 0 < r) :
    (volume (Metric.closedBall x r)).toReal = r ^ 3 * (volume (Metric.ball (0 : E3) 1)).toReal := by
  rw [Measure.addHaar_closedBall volume x hr.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

lemma U_pos : 0 < (volume (Metric.ball (0 : E3) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma qb {x : ℝ} (hx0 : 0 < x) (hx : x < 0.017454) :
    0.9998 < Real.sqrt (1 - x ^ 2) ∧ Real.sqrt (1 - x ^ 2) ≤ 1 := by
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hq := Real.sq_sqrt h0
  have hq0 := Real.sqrt_nonneg (1 - x ^ 2)
  constructor <;> nlinarith

lemma unpack {d D rE rM rS : ℝ} (h : Model d D rE rM rS) :
    rM = d * sin (π / 180) ∧ d = D * sin (π / 60) ∧ rS = D * sin (π / 180) ∧
    Real.sqrt (d ^ 2 - rM ^ 2) = d * cos (π / 180) ∧
    sin (2 * arcsin (rM / d)) = 2 * sin (π / 180) * cos (π / 180) ∧
    cos (2 * arcsin (rM / d)) = 2 * cos (π / 180) ^ 2 - 1 := by
  obtain ⟨hd, hD, -, hM, -, -, hh, hm, he, -⟩ := h
  have hs := moon_s hd hM hm
  have harc : arcsin (rM / d) = π / 180 := by unfold moon2 at hm; linarith
  refine ⟨?_, ?_, ?_, L_eq hd hM hm, by rw [harc, sin_two_mul], by rw [harc, cos_two_mul]⟩
  · rw [div_eq_iff hd.ne'] at hs; linarith
  · unfold halving at hh; rw [hh, cos87]
  · unfold eclipse at he; rw [hs, div_eq_iff hD.ne'] at he; linarith

lemma core15 {D s c C q x rE rS d : ℝ} (hD : 0 < D) (hs1 : 0.01745 < s) (hs2 : s < 0.017454)
    (hc1 : 0.0523 < c) (hc2 : c < 0.05237) (hC1 : 0.9998 < C) (hC2 : C < 1)
    (hCs : C ^ 2 = 1 - s ^ 2) (hq1 : 0.9998 < q) (hq2 : q ≤ 1) (hx0 : 0 < x)
    (hd : d = D * c) (hrS : rS = D * s) (hxD : x * D = rS - rE)
    (hsh : d * C * (2 * s * C) * q = rE - d * C * (2 * C ^ 2 - 1) * x) :
    19 * rE < 3 * rS ∧ 6 * rS < 43 * rE := by
  have hs0 : 0 < s := by linarith
  have hss : s ^ 2 < 0.000305 := by nlinarith
  have hT1 : 0.99939 < 2 * C ^ 2 - 1 := by nlinarith
  have hT2 : 2 * C ^ 2 - 1 ≤ 1 := by nlinarith
  have hC21 : 0.99969 < C ^ 2 := by nlinarith
  have hP1 : 0.0522 < c * C * (2 * C ^ 2 - 1) := by
    have h1 := mul_lt_mul'' hc1 hC1 (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' h1 hT1 (by norm_num) (by norm_num)
    linarith
  have hP2 : c * C * (2 * C ^ 2 - 1) < 0.05238 := by
    have h1 : c * C ≤ c := mul_le_of_le_one_right (by linarith) hC2.le
    have h2 : c * C * (2 * C ^ 2 - 1) ≤ c * C :=
      mul_le_of_le_one_right (mul_nonneg (by linarith) (by linarith)) hT2
    linarith
  have hQ1 : 0.05227 < c * C ^ 2 * q := by
    have h1 := mul_lt_mul'' hc1 hC21 (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' h1 hq1 (by norm_num) (by norm_num)
    linarith
  have hQ2 : c * C ^ 2 * q < 0.05238 := by
    have h1 : c * C ^ 2 ≤ c := mul_le_of_le_one_right (by linarith) (by nlinarith)
    have h2 : c * C ^ 2 * q ≤ c * C ^ 2 :=
      mul_le_of_le_one_right (mul_nonneg (by linarith) (sq_nonneg _)) hq2
    linarith
  have hrE : rE = D * (s - x) := by linarith
  have KD : D * (2 * s * (c * C ^ 2 * q)) = D * (s - x - c * C * (2 * C ^ 2 - 1) * x) := by
    rw [hd, hrE] at hsh; linear_combination hsh
  have K := mul_left_cancel₀ hD.ne' KD
  constructor
  · have hx1 : 16 * s < 19 * x := by
      by_contra hn; push_neg at hn
      nlinarith [mul_lt_mul_of_pos_right hP2 hx0, mul_lt_mul_of_pos_left hQ2 hs0]
    rw [hrE, hrS]; nlinarith [mul_pos hD (sub_pos.mpr hx1)]
  · have hx2 : 43 * x < 37 * s := by
      by_contra hn; push_neg at hn
      nlinarith [mul_lt_mul_of_pos_right hP1 hx0, mul_lt_mul_of_pos_left hQ1 hs0]
    rw [hrE, hrS]; nlinarith [mul_pos hD (sub_pos.mpr hx2)]

lemma p15 {d D rE rM rS : ℝ} (h : Model d D rE rM rS) : 19 * rE < 3 * rS ∧ 6 * rS < 43 * rE := by
  obtain ⟨hrM, hdD, hrS, hL, hsb, hcb⟩ := unpack h
  obtain ⟨hd, hD, hE, hM, hS, hES, -, -, -, hsh⟩ := h
  obtain ⟨hs1, hs2, hc1, hc2, hC1, hC2, hCs⟩ := nums
  have hne : rS - rE ≠ 0 := (sub_pos.mpr hES).ne'
  have hDne : D ≠ 0 := hD.ne'
  unfold shadow at hsh
  rw [hL, hsb, hcb] at hsh
  have hx0 : 0 < (rS - rE) / D := div_pos (by linarith) hD
  have hxs : (rS - rE) / D < sin (π / 180) := by
    rw [div_lt_iff₀ hD]; linarith
  rw [sin_arcsin (by linarith) (by linarith), cos_arcsin] at hsh
  have hv : rE * D / (rS - rE) * ((rS - rE) / D) = rE := by field_simp
  rw [sub_mul, hv] at hsh
  obtain ⟨hq1, hq2⟩ := qb hx0 (by linarith)
  exact core15 hD hs1 hs2 hc1 hc2 hC1 hC2 hCs hq1 hq2 hx0 hdD hrS (by field_simp)
    (by linear_combination hsh)

lemma core13 {d D s c C q rM rS OP ch : ℝ} (hD : 0 < D) (hs1 : 0.01745 < s)
    (hs2 : s < 0.017454) (hc1 : 0.0523 < c) (hc2 : c < 0.05237) (hC1 : 0.9998 < C) (hC2 : C < 1)
    (hCs : C ^ 2 = 1 - s ^ 2) (hq1 : 0.9998 < q) (hrM : rM = d * s) (hd : d = D * c)
    (hrS : rS = D * s) (hch : ch = 4 * (d * s) * C ^ 2) (hOP : OP * q = 2 * rS) :
    ch < 2 * (2 * rM) ∧ 88 / 45 * (2 * rM) < ch ∧ ch < 2 * rS / 9 ∧
      22 / 225 * (2 * rS) < ch ∧ 979 / 10125 * OP < ch := by
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by rw [hd]; positivity
  have hds : 0 < d * s := mul_pos hd0 hs0
  have hrS0 : 0 < rS := by rw [hrS]; positivity
  have hss : s ^ 2 < 0.000305 := by nlinarith
  have hC2lt : C ^ 2 < 1 := by nlinarith
  have hC2gt : 0.99969 < C ^ 2 := by nlinarith
  have hcC1 : 0.0522 < c * C ^ 2 := by
    have := mul_lt_mul'' hc1 hC2gt (by norm_num) (by norm_num); linarith
  have hcC2 : c * C ^ 2 < 0.0524 := by
    have : c * C ^ 2 ≤ c := mul_le_of_le_one_right hc0.le hC2lt.le
    linarith
  have hdsr : d * s = c * rS := by rw [hd, hrS]; ring
  have hOP0 : 0 < OP := by
    by_contra hn; push_neg at hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (by linarith : (0:ℝ) ≤ q)]
  rw [hch, hrM]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hC2lt hds]
  · nlinarith [mul_lt_mul_of_pos_left hC2gt hds]
  · rw [hdsr]; nlinarith [mul_lt_mul_of_pos_left hcC2 hrS0]
  · rw [hdsr]; nlinarith [mul_lt_mul_of_pos_left hcC1 hrS0]
  · rw [hdsr]
    nlinarith [mul_lt_mul_of_pos_left hcC1 hrS0, mul_lt_mul_of_pos_right hq1 hOP0]

end Ha

/-! ### Aratus, Phaenomena 544-552, 748-751 (c01, c03, c04): not statable (claims about the sky). -/

/-- aratus-phaenomena-circles-of-the-sphere-c11 (Phaenomena 553-558). "As much of it [the zodiac]
as sinks below the hollow ocean, so much is carried above the earth; every night six twelfths of the
circle always set, and as many rise." Stated (the mathematics, R9): two distinct great circles of a
sphere (the zodiac and the horizon) bisect each other: the arcs of the one on the two sides of the
other's plane have equal length. -/
def c02 : Prop :=
  ∀ (O nh nz : Ha.E3) (r : ℝ), 0 < r → LinearIndependent ℝ ![nh, nz] →
    μH[1] ({x | x ∈ Metric.sphere O r ∧ ⟪x - O, nz⟫ = 0} ∩ {x | 0 < ⟪x - O, nh⟫}) =
      μH[1] ({x | x ∈ Metric.sphere O r ∧ ⟪x - O, nz⟫ = 0} ∩ {x | ⟪x - O, nh⟫ < 0})

theorem c02_true : c02 := by
  intro O nh nz r _ _
  have key : {x | x ∈ Metric.sphere O r ∧ ⟪x - O, nz⟫ = 0} ∩ {x | ⟪x - O, nh⟫ < 0} =
      (AffineIsometryEquiv.pointReflection ℝ O).toIsometryEquiv ⁻¹'
        ({x | x ∈ Metric.sphere O r ∧ ⟪x - O, nz⟫ = 0} ∩ {x | 0 < ⟪x - O, nh⟫}) := by
    ext x
    have e : (AffineIsometryEquiv.pointReflection ℝ O).toIsometryEquiv x - O = -(x - O) := by
      show (AffineIsometryEquiv.pointReflection ℝ O) x - O = _
      rw [AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_sphere, dist_eq_norm,
      e, norm_neg, inner_neg_left, neg_eq_zero, Left.neg_pos_iff]
  rw [key, IsometryEquiv.hausdorffMeasure_preimage]

/-! ### Aristarchus, hypotheses 4-6 (c05-c07): posits, not statable. -/

/-- aristarchus-on-sizes-and-distances-pr (preface, pp. 352-354). "He deduces, then, that the
distance of the sun from the earth is greater than eighteen times but less than twenty times the
distance of the moon from the earth, through the hypothesis about the halving; that the diameter
of the sun has the same ratio to the diameter of the moon; and that the diameter of the sun has to
the diameter of the earth a ratio greater than 19 to 3 but less than 43 to 6, through the ratio
found about the distances, the hypothesis about the shadow, and that the moon subtends a fifteenth
part of a sign." -/
def c08 : Prop :=
  ∀ d D rE rM rS : ℝ, Ha.Model d D rE rM rS →
    (18 * d < D ∧ D < 20 * d) ∧ (2 * rS) / (2 * rM) = D / d ∧
      (19 * (2 * rE) < 3 * (2 * rS) ∧ 6 * (2 * rS) < 43 * (2 * rE))

theorem c08_true : c08 := by
  intro d D rE rM rS h
  obtain ⟨hrM, hdD, hrS, -⟩ := Ha.unpack h
  have h15 := Ha.p15 h
  obtain ⟨hd, hD, -, hM, -⟩ := h
  obtain ⟨hs1, -, hc1, hc2, -⟩ := Ha.nums
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hdD]; nlinarith [mul_lt_mul_of_pos_left hc2 hD]
  · rw [hdD]; nlinarith [mul_lt_mul_of_pos_left hc1 hD]
  · rw [div_eq_div_iff (by linarith) hd.ne', hrS, hrM]; ring
  · linarith [h15.1]
  · linarith [h15.2]

/-- aristarchus-on-sizes-and-distances-1 (Prop. 1). "Two equal spheres are comprehended by one and
the same cylinder, two unequal spheres by one and the same cone which has its vertex in the
direction of the lesser sphere; and the straight line drawn through the centres of the spheres is
at right angles to each of the circles in which the surface of the cylinder, or of the cone,
touches the spheres." Equal spheres need only distinct centres; unequal spheres are taken apart,
as in Aristarchus' figure (R17), the larger at `A`; the cone's vertex is nearer the lesser. -/
def c09 : Prop :=
  (∀ (A B : Ha.E3) (r : ℝ), A ≠ B → 0 < r →
    ∃ P₁ P₂ : Ha.E3, ∃ ρ : ℝ, P₁ ≠ P₂ ∧
      Metric.closedBall A r ⊆ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set Ha.E3) ≤ ρ} ∧
      Metric.closedBall B r ⊆ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set Ha.E3) ≤ ρ} ∧
      Ha.IsCirclePerp (Metric.sphere A r ∩ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set Ha.E3) = ρ})
        (B - A) ∧
      Ha.IsCirclePerp (Metric.sphere B r ∩ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set Ha.E3) = ρ})
        (B - A)) ∧
  (∀ (A B : Ha.E3) (R r : ℝ), 0 < r → r < R → R + r < dist A B →
    ∃ V w : Ha.E3, ∃ α : ℝ, Ha.Comprehends V w α A R B r ∧ dist V B < dist V A ∧
      Ha.IsCirclePerp (Metric.sphere A R ∩ Ha.coneSurf V w α) (B - A) ∧
      Ha.IsCirclePerp (Metric.sphere B r ∩ Ha.coneSurf V w α) (B - A))

/-- aristarchus-on-sizes-and-distances-2 (Prop. 2). "If a sphere be illuminated by a sphere
greater than itself, the illuminated portion of the former sphere will be greater than a
hemisphere." Separate spheres; the illuminated portion is compared with half the sphere by
surface measure (R11). -/
def c10 : Prop :=
  ∀ (A B : Ha.E3) (R r : ℝ), 0 < r → r < R → R + r < dist A B →
    (μH[2] (Metric.sphere B r)).toReal / 2 < (μH[2] (Ha.lit A R B r)).toReal

/-- aristarchus-on-sizes-and-distances-3 (Prop. 3). "The circle in the moon which divides the dark
and the bright portions is least when the cone comprehending both the sun and the moon has its
vertex at our eye." Stated with the proof's figure: the moon (radius `r`) is carried at a fixed
distance from the eye `E`; at `M₀` the cone comprehending sun `(S, R)` and moon has its vertex at
the eye; at any other position `M` the dividing circle (the actual boundary of the lit part, R15)
has a greater diameter. Moon and sun are apart and the sun is the greater. -/
def c11 : Prop :=
  ∀ (E S M₀ M : Ha.E3) (R r : ℝ), 0 < r → r < R → R + r < dist S M₀ → R + r < dist S M →
    (∃ w α, Ha.Comprehends E w α S R M₀ r) → dist E M = dist E M₀ → M ≠ M₀ →
    Metric.diam (Ha.dividing S R M₀ r) < Metric.diam (Ha.dividing S R M r)

/-! ### Prop. 4 (c12): "not perceptibly different" — a claim about perception, not statable.
### Prop. 5 (c13): rests on Prop. 4's perceptual indifference, not statable. -/

/-- aristarchus-on-sizes-and-distances-6 (Prop. 6). "The moon moves lower than the sun, and, when
it is halved, is distant less than a quadrant from the sun." Stated from hyp. 3 as the proof uses
it: at the halving the angle eye-moon-sun is right. -/
def c14 : Prop :=
  ∀ E M S : Ha.E3, E ≠ M → M ≠ S → ∠ E M S = π / 2 →
    dist E M < dist E S ∧ ∠ M E S < π / 2

theorem c14_true : c14 := by
  intro E M S hEM hMS hR
  have hpy := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two E M S).mpr hR
  have hSM : 0 < dist S M := dist_pos.mpr hMS.symm
  have hEMp : 0 < dist E M := dist_pos.mpr hEM
  have hES := (dist_nonneg : (0:ℝ) ≤ dist E S)
  constructor
  · nlinarith [mul_pos hSM hSM]
  · have hcos := cos_angle_mul_dist_of_angle_eq_pi_div_two (p₁ := S) (p₂ := M) (p₃ := E)
      (by rw [angle_comm]; exact hR)
    by_contra hge; push_neg at hge
    have := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [angle_le_pi M E S, pi_pos])
    nlinarith [(dist_nonneg : (0:ℝ) ≤ dist S E)]

/-- aristarchus-on-sizes-and-distances-7 (Prop. 7). "The distance of the sun from the earth is
greater than eighteen times, but less than twenty times, the distance of the moon from the
earth." From hyps. 3-4: right angle at the moon, `29/30` of a right angle at the eye. -/
def c15 : Prop :=
  ∀ E M S : Ha.E3, E ≠ M → M ≠ S → ∠ E M S = π / 2 → ∠ M E S = 29 / 30 * (π / 2) →
    18 * dist E M < dist E S ∧ dist E S < 20 * dist E M

theorem c15_true : c15 := by
  intro E M S hEM hMS hR hA
  have hcos := cos_angle_mul_dist_of_angle_eq_pi_div_two (p₁ := S) (p₂ := M) (p₃ := E)
    (by rw [angle_comm]; exact hR)
  rw [hA, Ha.cos87, dist_comm S E] at hcos
  obtain ⟨-, -, hc1, hc2, -⟩ := Ha.nums
  have h0 : 0 < dist E M := dist_pos.mpr hEM
  have hES : (0:ℝ) ≤ dist E S := dist_nonneg
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hc2.le hES,
    mul_le_mul_of_nonneg_right hc1.le hES]

/-! ### Prop. 8 (c16): rests on observation of total eclipses, not statable. -/

/-- aristarchus-on-sizes-and-distances-9 (Prop. 9). "The diameter of the sun is greater than
eighteen times, but less than twenty times, the diameter of the moon." -/
def c17 : Prop :=
  ∀ d D rM rS : ℝ, 0 < d → 0 < D → 0 < rM → 0 < rS → Ha.halving d D → Ha.eclipse d D rM rS →
    18 * (2 * rM) < 2 * rS ∧ 2 * rS < 20 * (2 * rM)

theorem c17_true : c17 := by
  intro d D rM rS hd hD hM hS hh he
  have k := Ha.key9 hd hD hh he
  obtain ⟨-, -, hc1, hc2, -⟩ := Ha.nums
  rw [k]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left hc2 hS, mul_lt_mul_of_pos_left hc1 hS]

/-- aristarchus-on-sizes-and-distances-10 (Prop. 10). "The sun has to the moon a ratio greater
than that which 5832 has to 1, but less than that which 8000 has to 1." As in the proof, from Prop. 9's conclusion (R17): if the sun's diameter is more
than 18 and less than 20 times the moon's, the sun (as a solid) is more than 5832 and less than
8000 times the moon. -/
def c18 : Prop :=
  ∀ (S M : Ha.E3) (R r : ℝ), 0 < r → 18 * (2 * r) < 2 * R → 2 * R < 20 * (2 * r) →
    5832 * (volume (Metric.closedBall M r)).toReal < (volume (Metric.closedBall S R)).toReal ∧
      (volume (Metric.closedBall S R)).toReal < 8000 * (volume (Metric.closedBall M r)).toReal

theorem c18_true : c18 := by
  intro S M R r hr h1 h2
  have hR : 0 < R := by linarith
  rw [Ha.vol S hR, Ha.vol M hr]
  have hU := Ha.U_pos
  have a := Ha.cube_lt (by linarith : (0:ℝ) ≤ 18 * r) (by linarith : 18 * r < R)
  have b := Ha.cube_lt hR.le (by linarith : R < 20 * r)
  constructor <;> nlinarith [mul_lt_mul_of_pos_right a hU, mul_lt_mul_of_pos_right b hU]

/-- aristarchus-on-sizes-and-distances-11 (Prop. 11). "The diameter of the moon is less than two
forty-fifths, but greater than one thirtieth, of the distance by which the centre of the moon is
distant from our eye." -/
def c19 : Prop :=
  ∀ d rM : ℝ, 0 < d → 0 < rM → Ha.moon2 d rM → 2 * rM < 2 / 45 * d ∧ 1 / 30 * d < 2 * rM

theorem c19_true : c19 := by
  intro d rM hd hM hm
  have hs := Ha.moon_s hd hM hm
  rw [div_eq_iff hd.ne'] at hs
  obtain ⟨hs1, hs2, -⟩ := Ha.nums
  rw [hs]
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hs1 hd, mul_lt_mul_of_pos_right hs2 hd]

/-- aristarchus-on-sizes-and-distances-12 (Prop. 12). "The diameter of the circle which divides the
dark and the bright portions in the moon is less than the diameter of the moon, but has to it a
ratio greater than that which 89 has to 90." (As in the proof: the cone's vertex at our eye.) -/
def c20 : Prop :=
  ∀ d rM : ℝ, 0 < d → 0 < rM → Ha.moon2 d rM →
    Ha.divDiamEye d rM < 2 * rM ∧ 89 / 90 * (2 * rM) < Ha.divDiamEye d rM

theorem c20_true : c20 := by
  intro d rM hd hM hm
  unfold Ha.divDiamEye
  rw [Ha.L_eq hd hM hm]
  have e : rM * (d * cos (π / 180)) / d = rM * cos (π / 180) := by
    rw [div_eq_iff hd.ne']; ring
  rw [e]
  obtain ⟨-, -, -, -, hC1, hC2, -⟩ := Ha.nums
  constructor <;> nlinarith [mul_lt_mul_of_pos_left hC1 hM, mul_lt_mul_of_pos_left hC2 hM]

/-- aristarchus-on-sizes-and-distances-13 (Prop. 13). "The straight line subtending the portion
intercepted within the earth's shadow of the circumference of the circle in which the extremities
of the diameter of the circle dividing the dark and the bright portions in the moon move is less
than double of the diameter of the moon, but has to it a ratio greater than that which 88 has to
45; it is less than one ninth part of the diameter of the sun, but has to it a ratio greater than
that which 22 has to 225; and it has to the straight line drawn from the centre of the sun at
right angles to the axis and meeting the sides of the cone a ratio greater than that which 979
has to 10125." -/
def c21 : Prop :=
  ∀ d D rE rM rS : ℝ, Ha.Model d D rE rM rS →
    Ha.chord d rM < 2 * (2 * rM) ∧ 88 / 45 * (2 * rM) < Ha.chord d rM ∧
      Ha.chord d rM < 2 * rS / 9 ∧ 22 / 225 * (2 * rS) < Ha.chord d rM ∧
      979 / 10125 * Ha.OPi D rE rS < Ha.chord d rM

theorem c21_true : c21 := by
  intro d D rE rM rS h
  obtain ⟨hrM, hdD, hrS, hL, hsb, -⟩ := Ha.unpack h
  obtain ⟨hd, hD, hE, hM, hS, hES, -⟩ := h
  obtain ⟨hs1, hs2, hc1, hc2, hC1, hC2, hCs⟩ := Ha.nums
  have hne : rS - rE ≠ 0 := (sub_pos.mpr hES).ne'
  have hDne : D ≠ 0 := hD.ne'
  have hx0 : 0 < (rS - rE) / D := div_pos (by linarith) hD
  have hxs : (rS - rE) / D < sin (π / 180) := by
    rw [div_lt_iff₀ hD]; linarith
  obtain ⟨hq1, -⟩ := Ha.qb hx0 (by linarith)
  have hq0 : Real.sqrt (1 - ((rS - rE) / D) ^ 2) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt (1 - ((rS - rE) / D) ^ 2) := by linarith
    exact this.ne'
  have hOP : Ha.OPi D rE rS * Real.sqrt (1 - ((rS - rE) / D) ^ 2) = 2 * rS := by
    unfold Ha.OPi
    rw [tan_eq_sin_div_cos, sin_arcsin (by linarith) (by linarith), cos_arcsin]
    generalize Real.sqrt (1 - ((rS - rE) / D) ^ 2) = q at hq0 ⊢
    field_simp
    ring
  have hch : Ha.chord d rM = 4 * (d * sin (π / 180)) * cos (π / 180) ^ 2 := by
    unfold Ha.chord; rw [hL, hsb]; ring
  exact Ha.core13 hD hs1 hs2 hc1 hc2 hC1 hC2 hCs hq1 hrM hdD hrS hch hOP

/-- aristarchus-on-sizes-and-distances-14 (Prop. 14). "The straight line joined from the centre of
the earth to the centre of the moon has to the straight line cut off from the axis towards the
centre of the moon by the straight line subtending the circumference within the earth's shadow a
ratio greater than that which 675 has to 1." (Moon's centre on the axis, at distance `d`.) -/
def c22 : Prop :=
  ∀ d D rE rM rS : ℝ, Ha.Model d D rE rM rS →
    0 < d - Ha.axisCut d rM ∧ 675 * (d - Ha.axisCut d rM) < d

theorem c22_true : c22 := by
  intro d D rE rM rS h
  obtain ⟨-, -, -, hL, -, hcb⟩ := Ha.unpack h
  obtain ⟨hd, -⟩ := h
  obtain ⟨hs1, hs2, -, -, hC1, hC2, hCs⟩ := Ha.nums
  unfold Ha.axisCut
  rw [hL, hcb]
  have hss : sin (π / 180) ^ 2 < 0.000305 := by nlinarith
  have hT1 : 0.99939 < 2 * cos (π / 180) ^ 2 - 1 := by nlinarith
  have hT2 : 2 * cos (π / 180) ^ 2 - 1 ≤ 1 := by nlinarith
  have hCT1 : 0.9991 < cos (π / 180) * (2 * cos (π / 180) ^ 2 - 1) := by
    have := mul_lt_mul'' hC1 hT1 (by norm_num) (by norm_num); linarith
  have hCT2 : cos (π / 180) * (2 * cos (π / 180) ^ 2 - 1) < 1 := by
    have : cos (π / 180) * (2 * cos (π / 180) ^ 2 - 1) ≤ cos (π / 180) :=
      mul_le_of_le_one_right (by linarith) hT2
    linarith
  constructor <;> nlinarith [mul_lt_mul_of_pos_left hCT1 hd, mul_lt_mul_of_pos_left hCT2 hd]

/-- aristarchus-on-sizes-and-distances-15 (Prop. 15). "The diameter of the sun has to the diameter
of the earth a ratio greater than that which 19 has to 3, but less than that which 43 has to 6." -/
def c23 : Prop :=
  ∀ d D rE rM rS : ℝ, Ha.Model d D rE rM rS →
    19 * (2 * rE) < 3 * (2 * rS) ∧ 6 * (2 * rS) < 43 * (2 * rE)

theorem c23_true : c23 := by
  intro d D rE rM rS h
  have := Ha.p15 h
  constructor <;> linarith [this.1, this.2]

/-- aristarchus-on-sizes-and-distances-16 (Prop. 16). "The sun has to the earth a ratio greater
than that which 6859 has to 27, but less than that which 79507 has to 216." As in the proof, from Prop. 15's conclusion (R17): if the sun's diameter has
to the earth's a ratio between 19 : 3 and 43 : 6, the sun (as a solid) has to the earth a ratio
between 6859 : 27 and 79507 : 216. -/
def c24 : Prop :=
  ∀ (S G : Ha.E3) (R e : ℝ), 0 < e → 19 / 3 < (2 * R) / (2 * e) → (2 * R) / (2 * e) < 43 / 6 →
    6859 / 27 < (volume (Metric.closedBall S R)).toReal / (volume (Metric.closedBall G e)).toReal ∧
      (volume (Metric.closedBall S R)).toReal / (volume (Metric.closedBall G e)).toReal < 79507 / 216

theorem c24_true : c24 := by
  intro S G R e he h1 h2
  obtain ⟨q, hq⟩ : ∃ q, q = R / e := ⟨_, rfl⟩
  rw [mul_div_mul_left R e two_ne_zero, ← hq] at h1 h2
  have hR : R = q * e := by rw [hq]; field_simp
  have q0 : 0 < q := by linarith
  have hU := Ha.U_pos
  rw [Ha.vol S (by rw [hR]; positivity), Ha.vol G he, hR]
  have hk : (q * e) ^ 3 * (volume (Metric.ball (0 : Ha.E3) 1)).toReal /
      (e ^ 3 * (volume (Metric.ball (0 : Ha.E3) 1)).toReal) = q ^ 3 := by
    field_simp
  rw [hk]
  have a := Ha.cube_lt (by norm_num) h1
  have b := Ha.cube_lt q0.le h2
  norm_num at a b
  exact ⟨a, b⟩

/-- aristarchus-on-sizes-and-distances-17 (Prop. 17). "The diameter of the earth is to the
diameter of the moon in a greater ratio than that which 108 has to 43, but in a less ratio than
that which 60 has to 19." As in the proof, from the conclusions of Props. 9 and 15 (R17). -/
def c25 : Prop :=
  ∀ R e r : ℝ, 0 < r → 0 < e → 18 < (2 * R) / (2 * r) → (2 * R) / (2 * r) < 20 →
    19 / 3 < (2 * R) / (2 * e) → (2 * R) / (2 * e) < 43 / 6 →
    108 / 43 < (2 * e) / (2 * r) ∧ (2 * e) / (2 * r) < 60 / 19

theorem c25_true : c25 := by
  intro R e r hr he h1 h2 h3 h4
  rw [mul_div_mul_left _ _ two_ne_zero] at h1 h2 h3 h4 ⊢
  rw [lt_div_iff₀ hr] at h1
  rw [div_lt_iff₀ hr] at h2
  rw [lt_div_iff₀ he] at h3
  rw [div_lt_iff₀ he] at h4
  rw [lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> linarith

end OldestOpen.Listed.r3u07
