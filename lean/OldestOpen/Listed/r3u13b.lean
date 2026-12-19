import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u13, half b: Archimedes, *On Conoids and Spheroids* 28-32 (Mugler) and *On Spirals* (preface, 1-7)

Conventions (beyond `OldestOpen.Euclid.Basic`):
- Solids live in space `E3 := EuclideanSpace ℝ (Fin 3)`; volume is Lebesgue measure (`vol`, as a real number).
- Curved surfaces are measured by the normalized 2-dimensional Hausdorff measure `surf s = (π/4) μH[2] s`
  (Mathlib's `μH[2]` carries no normalizing constant; with the factor `π/4` it agrees with area on planes).
- For a centre `c` and a unit vector `u`, `ht c u x = ⟪x - c, u⟫` is the height of `x` along the axis `u`, and
  `‖x - c‖² - ht² ` the square of its distance from the axis.
- A spheroid (Archimedes' definition: an ellipse turned about one of its axes) with centre `c`, unit axis `u`,
  half-axis `a` along the axis of revolution and half-axis `b ≠ a` across it, is the solid
  `(ht/a)² + (dist² from axis)/b² ≤ 1`. The axis of the spheroid has length `2a`.
- A right-angled conoid (a parabola turned about its diameter) with vertex `A`, unit axis `u` and parameter `p > 0`
  is the solid `dist² from axis ≤ p·ht, ht ≥ 0`.
- A segment of a solid is its part on one side of the cutting plane; its base is the section; its vertex is the point
  where a tangent plane parallel to the cutting plane touches (the extreme point in the direction normal to the cut);
  its axis is the part, inside the segment, of the line joining the two vertices (for the conoid: the line from the
  vertex parallel to the axis up to the cutting plane).
- A cone, or segment of a cone ("ἀπότμαμα κώνου"), with apex `V` and base `D` is the union of the segments from `V`
  to the points of `D` (`coneOn V D`).
- A sphere's solid segment `seg c r n t` is the part of the closed ball on the side `ht c n ≥ t`; its surface
  `segSurf c r n t` the part of the sphere there. Similar figures: one is the image of the other under a map
  multiplying all distances by a fixed positive factor.
- The circumference of a circle of radius `r` is `2πr`; the arc cut off by an angle `θ` at the centre is `rθ`.
- Uniform motion along a straight line: position `P₀ + τ • w` at time `τ`, `w ≠ 0`.
- Problems solved with two mean proportionals, conic intersections or a verging (neusis) construction assert only
  that the required figure exists (rule R6 for mechanical constructions); the problems of *Spirals* 3-4, which the
  text solves with straightedge and compass, assert constructible points.
-/

namespace OldestOpen.Listed.r3u13

open OldestOpen.Euclid EuclideanGeometry Real

namespace Hb

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid (Lebesgue measure, as a real number). -/
noncomputable def vol (s : Set E3) : ℝ := (MeasureTheory.volume s).toReal

/-- Area of a curved surface: normalized 2-dimensional Hausdorff measure. -/
noncomputable def surf (s : Set E3) : ℝ := (π / 4) * (MeasureTheory.Measure.hausdorffMeasure 2 s).toReal

/-- Height of `x` along the axis through `c` with unit direction `u`. -/
noncomputable def ht (c u x : E3) : ℝ := inner ℝ (x - c) u

/-- The spheroid with centre `c`, unit axis `u`, half-axis `a` along `u` and `b` across it. -/
def spheroid (c u : E3) (a b : ℝ) : Set E3 :=
  {x | (ht c u x / a) ^ 2 + (‖x - c‖ ^ 2 - ht c u x ^ 2) / b ^ 2 ≤ 1}

/-- The right-angled conoid (paraboloid of revolution) with vertex `A`, unit axis `u`, parameter `p`. -/
def conoid (A u : E3) (p : ℝ) : Set E3 :=
  {x | 0 ≤ ht A u x ∧ ‖x - A‖ ^ 2 - ht A u x ^ 2 ≤ p * ht A u x}

/-- The cone (or segment of a cone) with apex `V` and base `D`. -/
def coneOn (V : E3) (D : Set E3) : Set E3 := {x | ∃ y ∈ D, x ∈ segment ℝ V y}

/-- The solid segment of the ball `(c, r)` on the side `ht c n ≥ t`. -/
def seg (c : E3) (r : ℝ) (n : E3) (t : ℝ) : Set E3 := {x | dist x c ≤ r ∧ t ≤ ht c n x}

/-- The spherical surface of that segment. -/
def segSurf (c : E3) (r : ℝ) (n : E3) (t : ℝ) : Set E3 := {x | dist x c = r ∧ t ≤ ht c n x}

/-- Admissible data of a segment of a sphere: positive radius, unit normal, plane meeting the ball's interior. -/
def SegData (r : ℝ) (n : E3) (t : ℝ) : Prop := 0 < r ∧ ‖n‖ = 1 ∧ -r < t ∧ t < r

/-- Similar figures. -/
def Similar (X Y : Set E3) : Prop :=
  ∃ (f : E3 → E3) (k : ℝ), 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' X = Y

/-- A filled ellipse that is not a circle (a "section of an acute-angled cone"). -/
def IsEllipse (s : Set E3) : Prop :=
  ∃ o e₁ e₂ : E3, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ inner ℝ e₁ e₂ = 0 ∧ ‖e₁‖ ≠ ‖e₂‖ ∧
    s = {x | ∃ α β : ℝ, α ^ 2 + β ^ 2 ≤ 1 ∧ x = o + α • e₁ + β • e₂}

lemma dist_lm (c p : Pt) (t : ℝ) : dist c (AffineMap.lineMap c p t) = |t| * dist c p := by
  rw [dist_comm, dist_lineMap_left, Real.norm_eq_abs]

lemma cons_int {S : Set Pt} {c p : Pt} (hc : Constructible S c) (hp : Constructible S p) (hcp : c ≠ p) :
    ∀ n : ℕ, Constructible S (AffineMap.lineMap c p (n : ℝ)) ∧
      Constructible S (AffineMap.lineMap c p ((n : ℝ) + 1)) := by
  intro n
  induction n with
  | zero => exact ⟨by simpa using hc, by simpa using hp⟩
  | succ n ih =>
    refine ⟨by push_cast; exact ih.2, ?_⟩
    push_cast
    refine .lineCircle hc hp ih.2 ih.1 hcp (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [dist_lineMap_lineMap, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq,
      show (n : ℝ) + 1 + 1 - (n + 1) = 1 by ring, show (n : ℝ) - (n + 1) = -1 by ring]
    simp

lemma cons_dyadic {S : Set Pt} {c p : Pt} (hc : Constructible S c) (hp : Constructible S p) (hcp : c ≠ p) :
    ∀ k n : ℕ, Constructible S (AffineMap.lineMap c p (((n : ℝ) + 1) / 2 ^ k)) := by
  intro k
  induction k with
  | zero => intro n; simpa using (cons_int hc hp hcp n).2
  | succ k ih =>
    intro n
    have hd : 0 < dist c p := dist_pos.2 hcp
    have hne : c ≠ AffineMap.lineMap c p (((n : ℝ) + 1) / 2 ^ k) := by
      intro h
      have h2 := congrArg (dist c) h
      rw [dist_self, dist_lm] at h2
      have : 0 < |((n : ℝ) + 1) / 2 ^ k| * dist c p := by positivity
      linarith
    have := BookI.Prop09to12Aux.constructible_midpoint hc (ih n) hne
    convert this using 1
    rw [midpoint_eq_smul_add, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    simp only [invOf_eq_inv]
    rw [pow_succ]
    module

lemma dist_motion (P w : Pt) (a b : ℝ) (h : a < b) : dist (P + a • w) (P + b • w) = (b - a) * ‖w‖ := by
  rw [dist_eq_norm, show P + a • w - (P + b • w) = (a - b) • w by rw [sub_smul]; abel, norm_smul,
    Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring


/-- The square of the ratio in *Spirals* 6-7 as a function of the position `t` of the cut on the chord. -/
noncomputable def Psi (r q t : ℝ) : ℝ :=
  2 * t ^ 2 * q * √(r ^ 2 - 2 * t * (1 - t) * q) * (r * √(r ^ 2 - 2 * t * (1 - t) * q) + r ^ 2 - (1 - t) * q) /
    ((r + √(r ^ 2 - 2 * t * (1 - t) * q)) ^ 2 * r * (2 * r ^ 2 - q))

lemma psi_cont (r q : ℝ) (hr : 0 < r) (hq : q < 2 * r ^ 2) : Continuous (Psi r q) := by
  show Continuous fun t => Psi r q t
  simp only [Psi]
  have hs : Continuous fun t : ℝ => √(r ^ 2 - 2 * t * (1 - t) * q) := Real.continuous_sqrt.comp (by fun_prop)
  have hn : Continuous fun t : ℝ => 2 * t ^ 2 * q * √(r ^ 2 - 2 * t * (1 - t) * q) *
      (r * √(r ^ 2 - 2 * t * (1 - t) * q) + r ^ 2 - (1 - t) * q) := by fun_prop
  have hd : Continuous fun t : ℝ => (r + √(r ^ 2 - 2 * t * (1 - t) * q)) ^ 2 * r * (2 * r ^ 2 - q) := by
    fun_prop
  refine hn.div hd (fun t => ?_)
  have := add_pos_of_pos_of_nonneg hr (Real.sqrt_nonneg (r ^ 2 - 2 * t * (1 - t) * q))
  have h2 : 0 < 2 * r ^ 2 - q := by linarith
  exact (mul_pos (mul_pos (pow_pos this 2) hr) h2).ne'

lemma psi_zero (r q : ℝ) : Psi r q 0 = 0 := by simp [Psi]

lemma psi_one (r q : ℝ) (hr : 0 < r) (hq : q < 2 * r ^ 2) : Psi r q 1 = q / (2 * r ^ 2 - q) := by
  have h2 : 2 * r ^ 2 - q ≠ 0 := by linarith
  simp only [Psi, sub_self, mul_zero, zero_mul, sub_zero, Real.sqrt_sq hr.le]
  field_simp
  ring

lemma chord_setup (O A B : Pt) (r : ℝ) (hr : r = dist A O) (hAB : A ≠ B) (hAB' : dist A O = dist B O)
    (hlt : dist A B < 2 * dist A O) :
    ∃ q : ℝ, ‖A - O‖ = r ∧ ‖B - O‖ = r ∧ inner ℝ (A - O) (B - O) = r ^ 2 - q ∧ 0 < q ∧ q < 2 * r ^ 2 ∧
      0 < r ∧ ((dist A B / 2) / dist O (midpoint ℝ A B)) ^ 2 = q / (2 * r ^ 2 - q) ∧
      0 ≤ (dist A B / 2) / dist O (midpoint ℝ A B) := by
  refine ⟨r ^ 2 - inner ℝ (A - O) (B - O), ?_⟩
  set q := r ^ 2 - inner ℝ (A - O) (B - O) with hqdef
  have hAn : ‖A - O‖ = r := by rw [hr, dist_eq_norm]
  have hBn : ‖B - O‖ = r := by rw [hr, hAB', dist_eq_norm]
  have hin : inner ℝ (A - O) (B - O) = r ^ 2 - q := by rw [hqdef]; ring
  have hr0 : 0 < r := by
    rw [hr]
    apply dist_pos.2
    intro h
    apply hAB
    have := hAB'
    rw [h, dist_self] at this
    rw [h, dist_eq_zero.1 this.symm]
  have hd2 : dist A B ^ 2 = 2 * q := by
    rw [dist_eq_norm, show A - B = (A - O) - (B - O) by abel, norm_sub_sq_real, hAn, hBn, hin]
    ring
  have hdpos : 0 < dist A B := dist_pos.2 hAB
  have hq0 : 0 < q := by nlinarith
  have hq2 : q < 2 * r ^ 2 := by
    have h1 : dist A B < 2 * r := by rw [hr]; exact hlt
    nlinarith
  have hM : O - midpoint ℝ A B = (-(1 / 2 : ℝ)) • ((A - O) + (B - O)) := by
    rw [midpoint_eq_smul_add]
    simp only [invOf_eq_inv]
    module
  have hm2 : dist O (midpoint ℝ A B) ^ 2 = r ^ 2 - q / 2 := by
    rw [dist_eq_norm, hM, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, hAn, hBn, hin]
    ring
  have h1 : r ^ 2 - q / 2 ≠ 0 := by linarith
  have h2 : 2 * r ^ 2 - q ≠ 0 := by linarith
  refine ⟨hAn, hBn, hin, hq0, hq2, hr0, ?_, by positivity⟩
  rw [div_pow, div_pow, hd2, hm2, div_eq_div_iff h1 h2]
  ring

lemma chord_core (O A B f X : Pt) (r q t ρ : ℝ) (hr : 0 < r) (hA : ‖A - O‖ = r) (hB : ‖B - O‖ = r)
    (hq : inner ℝ (A - O) (B - O) = r ^ 2 - q) (hq0 : 0 < q) (hq2 : q < 2 * r ^ 2) (ht1 : t ≠ 1)
    (hf : f = (1 - t) • (A - O) + t • (B - O)) (hρ : ρ = ‖f‖) (hX : X = O + (r / ρ) • f) :
    ρ ^ 2 = r ^ 2 - 2 * t * (1 - t) * q ∧ 0 < ρ ∧ dist X O = r ∧ 0 < dist X B ∧
      dist (O + f) X ^ 2 = Psi r q t * dist X B ^ 2 := by
  have hf2 : ρ ^ 2 = r ^ 2 - 2 * t * (1 - t) * q := by
    rw [hρ, ← real_inner_self_eq_norm_sq, hf]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (A - O) (B - O), hq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hA, hB]
    ring
  have hsq : 0 < ρ ^ 2 := by rw [hf2]; nlinarith [sq_nonneg (t - 1 / 2)]
  have hρ0 : 0 < ρ := by
    by_contra h
    have : ρ = 0 := le_antisymm (not_lt.1 h) (hρ ▸ norm_nonneg f)
    rw [this] at hsq
    norm_num at hsq
  have hrρ : 0 < r / ρ := div_pos hr hρ0
  have hXO : dist X O = r := by
    rw [hX, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrρ, ← hρ,
      div_mul_cancel₀ _ hρ0.ne']
  have hfb : inner ℝ f (B - O) = r ^ 2 - (1 - t) * q := by
    rw [hf]
    simp only [inner_add_left, real_inner_smul_left]
    rw [hq, real_inner_self_eq_norm_sq, hB]
    ring
  have hXB2 : dist X B ^ 2 * ρ = 2 * r * (r * ρ - r ^ 2 + (1 - t) * q) := by
    rw [dist_eq_norm, show X - B = (r / ρ) • f - (B - O) by rw [hX]; abel, norm_sub_sq_real,
      real_inner_smul_left, hfb, norm_smul, Real.norm_eq_abs, abs_of_pos hrρ, ← hρ, hB,
      div_mul_cancel₀ _ hρ0.ne']
    field_simp
    ring
  have hFX : dist (O + f) X ^ 2 = (r - ρ) ^ 2 := by
    rw [dist_eq_norm, show O + f - X = (1 - r / ρ) • f by rw [hX]; module, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, ← hρ]
    field_simp
    ring
  have hsqrt : √(r ^ 2 - 2 * t * (1 - t) * q) = ρ := by rw [← hf2, Real.sqrt_sq hρ0.le]
  have hs : 0 < (1 - t) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 ht1.symm)))
  have hXBpos : 0 < dist X B := by
    rcases (dist_nonneg (x := X) (y := B)).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : 2 * r * (r * ρ - r ^ 2 + (1 - t) * q) = 0 := by rw [← hXB2, ← h]; ring
    have e : r * ρ = r ^ 2 - (1 - t) * q := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · linarith
      · linarith
    have : (1 - t) ^ 2 * q * (2 * r ^ 2 - q) = 0 := by
      linear_combination (r * ρ + r ^ 2 - (1 - t) * q) * e - r ^ 2 * hf2
    have : 0 < (1 - t) ^ 2 * q * (2 * r ^ 2 - q) := mul_pos (mul_pos hs hq0) (by linarith)
    linarith
  have hkey : (r - ρ) ^ 2 * ((r + ρ) ^ 2 * r * (2 * r ^ 2 - q)) =
      2 * t ^ 2 * q * ρ * (r * ρ + r ^ 2 - (1 - t) * q) * dist X B ^ 2 := by
    linear_combination (-2 * t ^ 2 * q * (r * ρ + r ^ 2 - (1 - t) * q)) * hXB2 +
      (-(4 * r ^ 3 * t ^ 2 * q + r * (2 * r ^ 2 - q) * (2 * r ^ 2 - ρ ^ 2 - (r ^ 2 - 2 * t * (1 - t) * q)))) * hf2
  have hden : 0 < (r + ρ) ^ 2 * r * (2 * r ^ 2 - q) := by
    have : 0 < r + ρ := by linarith
    exact mul_pos (mul_pos (pow_pos this 2) hr) (by linarith)
  refine ⟨hf2, hρ0, hXO, hXBpos, ?_⟩
  rw [hFX, Psi, hsqrt, div_mul_eq_mul_div, eq_div_iff hden.ne']
  linear_combination hkey

end Hb

open Hb

/-! ### *On Conoids and Spheroids* -/

/-- `archimedes-on-conoids-and-spheroids-28`: The segment of a spheroid cut off perpendicular to the axis on the far side of a plane at axial height t from the centre has, to the cone with the same base and vertex, the ratio (a + (a+t))/(a+t). -/
def c26 : Prop :=
  ∀ (c u : E3) (a b t : ℝ), ‖u‖ = 1 → 0 < a → 0 < b → a ≠ b → 0 < t → t < a →
    vol {x | x ∈ spheroid c u a b ∧ t ≤ ht c u x} /
      vol (coneOn (c + a • u) {x | x ∈ spheroid c u a b ∧ ht c u x = t}) = (a + (a + t)) / (a + t)

/-- `archimedes-on-conoids-and-spheroids-30`: For an oblique cut of a spheroid, the lesser segment has to the cone with the same base and vertex V the ratio (half VW + WP)/WP, VW the diameter joining the tangent points and P where it meets the plane. -/
def c27 : Prop :=
  ∀ (c u n V W P : E3) (a b t : ℝ), ‖u‖ = 1 → ‖n‖ = 1 → |inner ℝ n u| < 1 → 0 < a → 0 < b → a ≠ b → 0 < t →
    V ∈ spheroid c u a b → (∀ x ∈ spheroid c u a b, ht c n x ≤ ht c n V) →
    W ∈ spheroid c u a b → (∀ x ∈ spheroid c u a b, ht c n W ≤ ht c n x) → t < ht c n V →
    P ∈ line[ℝ, V, W] → ht c n P = t →
    vol {x | x ∈ spheroid c u a b ∧ t ≤ ht c n x} /
      vol (coneOn V {x | x ∈ spheroid c u a b ∧ ht c n x = t}) = (dist V W / 2 + dist W P) / dist W P

/-- `archimedes-on-conoids-and-spheroids-31`: The greater segment of a spheroid cut perpendicular to the axis at height t has to the cone with the same base and vertex the ratio (a + (a-t))/(a-t). -/
def c28 : Prop :=
  ∀ (c u : E3) (a b t : ℝ), ‖u‖ = 1 → 0 < a → 0 < b → a ≠ b → 0 < t → t < a →
    vol {x | x ∈ spheroid c u a b ∧ ht c u x ≤ t} /
      vol (coneOn (c - a • u) {x | x ∈ spheroid c u a b ∧ ht c u x = t}) = (a + (a - t)) / (a - t)

/-- `archimedes-on-conoids-and-spheroids-32`: For an oblique cut of a spheroid, the greater segment has to the cone with the same base and vertex W the ratio (half VW + VP)/VP. -/
def c29 : Prop :=
  ∀ (c u n V W P : E3) (a b t : ℝ), ‖u‖ = 1 → ‖n‖ = 1 → |inner ℝ n u| < 1 → 0 < a → 0 < b → a ≠ b → 0 < t →
    V ∈ spheroid c u a b → (∀ x ∈ spheroid c u a b, ht c n x ≤ ht c n V) →
    W ∈ spheroid c u a b → (∀ x ∈ spheroid c u a b, ht c n W ≤ ht c n x) → t < ht c n V →
    P ∈ line[ℝ, V, W] → ht c n P = t →
    vol {x | x ∈ spheroid c u a b ∧ ht c n x ≤ t} /
      vol (coneOn W {x | x ∈ spheroid c u a b ∧ ht c n x = t}) = (dist V W / 2 + dist V P) / dist V P

/-! ### *On Spirals*, preface -/

/-- `archimedes-on-spirals-pr1`: The surface of a sphere of radius r equals four times the area of a circle of radius r, and from any two points at distance r one can construct two points whose circle has area equal to the sphere's surface. -/
def c30 : Prop :=
  ∀ (c : E3) (r : ℝ), 0 < r →
    surf (Metric.sphere c r) = 4 * area (Metric.closedBall (0 : Pt) r) ∧
      ∀ A B : Pt, dist A B = r → ∃ C D : Pt, Constructible {A, B} C ∧ Constructible {A, B} D ∧
        area (Metric.closedBall C (dist C D)) = surf (Metric.sphere c r)

/-- `archimedes-on-spirals-pr2`: For every right circular cone (base disc centre O, radius ρ > 0, apex V ≠ O on the perpendicular) there is a ball of positive radius with the same volume; and the same for the right circular cylinder on that base with axis OV. -/
def c31 : Prop :=
  ∀ (O V : E3) (ρ : ℝ), O ≠ V → 0 < ρ →
    let D := {x : E3 | inner ℝ (x - O) (V - O) = 0 ∧ dist x O ≤ ρ}
    (∃ (c : E3) (R : ℝ), 0 < R ∧ vol (Metric.closedBall c R) = vol (coneOn V D)) ∧
    (∃ (c : E3) (R : ℝ), 0 < R ∧
      vol (Metric.closedBall c R) = vol {x | ∃ y ∈ D, x ∈ segment ℝ y (y + (V - O))})

/-- `archimedes-on-spirals-pr3`: For every ball of radius r > 0 and every k > 0 there is a plane meeting the ball's interior such that the volume of the segment on one side divided by the volume of the segment on the other side is k. -/
def c32 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 0 < k →
    ∃ (n : E3) (t : ℝ), SegData r n t ∧ vol (seg c r n t) / vol (seg c r (-n) (-t)) = k

/-- `archimedes-on-spirals-pr4`: For every sphere of radius r > 0 and every k > 0 there is a plane meeting the ball's interior such that the surface area of the spherical cap on one side divided by that on the other side is k. -/
def c33 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 0 < k →
    ∃ (n : E3) (t : ℝ), SegData r n t ∧ surf (segSurf c r n t) / surf (segSurf c r (-n) (-t)) = k

/-- `archimedes-on-spirals-pr5`: Given two sphere segments, there is a sphere segment similar to the second and of equal volume to the first. -/
def c34 : Prop :=
  ∀ (c₁ n₁ c₂ n₂ : E3) (r₁ t₁ r₂ t₂ : ℝ), SegData r₁ n₁ t₁ → SegData r₂ n₂ t₂ →
    ∃ (c n : E3) (r t : ℝ), SegData r n t ∧ Similar (seg c₂ r₂ n₂ t₂) (seg c r n t) ∧
      vol (seg c r n t) = vol (seg c₁ r₁ n₁ t₁)

/-- `archimedes-on-spirals-pr6`: For any two segments of spheres X and Y there is a segment of a sphere Z similar to X whose spherical surface has the same area as the spherical surface of Y. -/
def c35 : Prop :=
  ∀ (c₁ n₁ c₂ n₂ : E3) (r₁ t₁ r₂ t₂ : ℝ), SegData r₁ n₁ t₁ → SegData r₂ n₂ t₂ →
    ∃ (c n : E3) (r t : ℝ), SegData r n t ∧ Similar (seg c₁ r₁ n₁ t₁) (seg c r n t) ∧
      surf (segSurf c r n t) = surf (segSurf c₂ r₂ n₂ t₂)

/-- `archimedes-on-spirals-pr7`: For every ball of radius r > 0 and every k > 3/2 there is a plane meeting the ball's interior such that the volume of the segment divided by the volume of the cone with apex at the segment's vertex and base the section is k. -/
def c36 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 3 / 2 < k →
    ∃ (n : E3) (t : ℝ), SegData r n t ∧
      vol (seg c r n t) / vol (coneOn (c + r • n) {x | dist x c ≤ r ∧ ht c n x = t}) = k

/-- `archimedes-on-spirals-pr8`: For every ball and every plane at distance t, 0 < t < r, from the centre: (volume of greater segment)/(volume of less) = ((area of greater spherical surface)/(area of less))². -/
def c37 : Prop :=
  ∀ (c n : E3) (r t : ℝ), ‖n‖ = 1 → 0 < t → t < r →
    vol (seg c r (-n) (-t)) / vol (seg c r n t) =
      (surf (segSurf c r (-n) (-t)) / surf (segSurf c r n t)) ^ 2

/-- `archimedes-on-spirals-pr9`: For every ball and plane at distance t, 0 < t < r, from the centre, with ρ = (greater cap area)/(less cap area) and q = (greater segment volume)/(less): ρ = (r + t)/(r − t), q < ρ², and ρ^(3/2) < q. -/
def c38 : Prop :=
  ∀ (c n : E3) (r t : ℝ), ‖n‖ = 1 → 0 < t → t < r →
    let ρ := surf (segSurf c r (-n) (-t)) / surf (segSurf c r n t)
    let q := vol (seg c r (-n) (-t)) / vol (seg c r n t)
    ρ = (r + t) / (r - t) ∧ q < ρ ^ 2 ∧ ρ ^ (3 / 2 : ℝ) < q

/-- `archimedes-on-spirals-pr10`: For every ball cut by a plane at distance t from the centre with (r + t)² = 3(r − t)²: every segment of any sphere whose spherical surface has the same area as the greater segment's has volume at most the greater segment's volume. -/
def c39 : Prop :=
  ∀ (c n : E3) (r t : ℝ), ‖n‖ = 1 → 0 < t → t < r → (r + t) ^ 2 = 3 * (r - t) ^ 2 →
    ∀ (c' n' : E3) (r' t' : ℝ), SegData r' n' t' →
      surf (segSurf c' r' n' t') = surf (segSurf c r (-n) (-t)) →
      vol (seg c' r' n' t') ≤ vol (seg c r (-n) (-t))

/-- `archimedes-on-spirals-pr11`: For every hemisphere and every segment of any sphere whose spherical surface has the same area as the hemisphere's, the segment's volume is at most the hemisphere's. -/
def c40 : Prop :=
  ∀ (c n : E3) (r : ℝ), 0 < r → ‖n‖ = 1 →
    ∀ (c' n' : E3) (r' t' : ℝ), SegData r' n' t' →
      surf (segSurf c' r' n' t') = surf (segSurf c r n 0) → vol (seg c' r' n' t') ≤ vol (seg c r n 0)

/-- `archimedes-on-spirals-pr12`: A paraboloid of revolution cut perpendicular to the axis at height h has a circular section, and the segment is 3/2 the cone with the same base and vertex. -/
def c41 : Prop :=
  ∀ (A u : E3) (p h : ℝ), ‖u‖ = 1 → 0 < p → 0 < h →
    (∃ (o : E3) (ρ : ℝ), 0 < ρ ∧
      {x | x ∈ conoid A u p ∧ ht A u x = h} = {x | ht A u x = h ∧ dist x o ≤ ρ}) ∧
    vol {x | x ∈ conoid A u p ∧ ht A u x ≤ h} =
      3 / 2 * vol (coneOn A {x | x ∈ conoid A u p ∧ ht A u x = h})

/-- `archimedes-on-spirals-pr13`: An oblique plane section of a paraboloid of revolution is an ellipse, and two segments are in the ratio of the squares of their axes measured along the axis direction. -/
def c42 : Prop :=
  ∀ (A u : E3) (p : ℝ), ‖u‖ = 1 → 0 < p →
    (∀ (n V : E3) (t : ℝ), ‖n‖ = 1 → 0 < inner ℝ n u → inner ℝ n u < 1 →
      V ∈ conoid A u p → (∀ x ∈ conoid A u p, ht A n V ≤ ht A n x) → ht A n V < t →
      IsEllipse {x | x ∈ conoid A u p ∧ ht A n x = t}) ∧
    (∀ (n₁ V₁ n₂ V₂ : E3) (t₁ t₂ ℓ₁ ℓ₂ : ℝ), ‖n₁‖ = 1 → ‖n₂‖ = 1 → 0 < inner ℝ n₁ u → 0 < inner ℝ n₂ u →
      V₁ ∈ conoid A u p → (∀ x ∈ conoid A u p, ht A n₁ V₁ ≤ ht A n₁ x) → ht A n₁ V₁ < t₁ →
      V₂ ∈ conoid A u p → (∀ x ∈ conoid A u p, ht A n₂ V₂ ≤ ht A n₂ x) → ht A n₂ V₂ < t₂ →
      0 < ℓ₁ → ht A n₁ (V₁ + ℓ₁ • u) = t₁ → 0 < ℓ₂ → ht A n₂ (V₂ + ℓ₂ • u) = t₂ →
      vol {x | x ∈ conoid A u p ∧ ht A n₁ x ≤ t₁} / vol {x | x ∈ conoid A u p ∧ ht A n₂ x ≤ t₂} =
        ℓ₁ ^ 2 / ℓ₂ ^ 2)

/-- `archimedes-on-spirals-pr14`: For positive reals b < a and any m > 0 there is a whole number n ≥ 1 with n·(a − b) > m. -/
def c43 : Prop := ∀ a b m : ℝ, 0 < b → b < a → 0 < m → ∃ n : ℕ, 1 ≤ n ∧ m < n * (a - b)

theorem c43_true : c43 := by
  intro a b m _ hab _
  obtain ⟨n, hn⟩ := exists_nat_gt (m / (a - b))
  refine ⟨n + 1, by omega, ?_⟩
  have h := (div_lt_iff₀ (sub_pos.2 hab)).1 hn
  push_cast
  nlinarith [sub_pos.2 hab]

/-! ### *On Spirals* 1-7 -/

/-- `archimedes-on-spirals-p1`: For a point moving in the plane with position P₀ + τ·w (w ≠ 0) and time intervals τ₁ < τ₁′, τ₂ < τ₂′: the distance covered in the first divided by that in the second equals (τ₁′ − τ₁)/(τ₂′ − τ₂). -/
def c44 : Prop :=
  ∀ (P₀ w : Pt), w ≠ 0 → ∀ τ₁ τ₁' τ₂ τ₂' : ℝ, τ₁ < τ₁' → τ₂ < τ₂' →
    dist (P₀ + τ₁ • w) (P₀ + τ₁' • w) / dist (P₀ + τ₂ • w) (P₀ + τ₂' • w) = (τ₁' - τ₁) / (τ₂' - τ₂)

theorem c44_true : c44 := by
  intro P₀ w hw τ₁ τ₁' τ₂ τ₂' h1 h2
  rw [dist_motion _ _ _ _ h1, dist_motion _ _ _ _ h2]
  exact mul_div_mul_right _ _ (norm_pos_iff.2 hw).ne'

/-- `archimedes-on-spirals-p2`: For two points with positions P₀ + τ·w and Q₀ + τ·v (w, v ≠ 0, on distinct lines), if the first lengths on each are traversed in equal times and the second lengths on each in equal times, then (first length on line 1)/(second length on line 1) = (first length on line 2)/(second length on line 2). -/
def c45 : Prop :=
  ∀ (P₀ w Q₀ v : Pt), w ≠ 0 → v ≠ 0 → line[ℝ, P₀, P₀ + w] ≠ line[ℝ, Q₀, Q₀ + v] →
    ∀ σ₁ σ₁' σ₂ σ₂' ρ₁ ρ₁' ρ₂ ρ₂' : ℝ, σ₁ < σ₁' → σ₂ < σ₂' → ρ₁ < ρ₁' → ρ₂ < ρ₂' →
      σ₁' - σ₁ = ρ₁' - ρ₁ → σ₂' - σ₂ = ρ₂' - ρ₂ →
      dist (P₀ + σ₁ • w) (P₀ + σ₁' • w) / dist (P₀ + σ₂ • w) (P₀ + σ₂' • w) =
        dist (Q₀ + ρ₁ • v) (Q₀ + ρ₁' • v) / dist (Q₀ + ρ₂ • v) (Q₀ + ρ₂' • v)

theorem c45_true : c45 := by
  intro P₀ w Q₀ v hw hv _ σ₁ σ₁' σ₂ σ₂' ρ₁ ρ₁' ρ₂ ρ₂' h1 h2 h3 h4 e1 e2
  rw [dist_motion _ _ _ _ h1, dist_motion _ _ _ _ h2, dist_motion _ _ _ _ h3, dist_motion _ _ _ _ h4,
    mul_div_mul_right _ _ (norm_pos_iff.2 hw).ne', mul_div_mul_right _ _ (norm_pos_iff.2 hv).ne', e1, e2]

/-- `archimedes-on-spirals-p3`: Given finitely many (at least one) circles, from their centres and points on them one can construct a segment longer than the sum of their circumferences 2*pi*r. -/
def c46 : Prop :=
  ∀ (m : ℕ) (cc pp : Fin m → Pt), 0 < m → (∀ i, pp i ≠ cc i) →
    ∃ X Y : Pt, Constructible (Set.range cc ∪ Set.range pp) X ∧ Constructible (Set.range cc ∪ Set.range pp) Y ∧
      ∑ i, 2 * π * dist (pp i) (cc i) < dist X Y

theorem c46_true : c46 := by
  intro m cc pp hm hne
  set i₀ : Fin m := ⟨0, hm⟩
  have hc : Constructible (Set.range cc ∪ Set.range pp) (cc i₀) := .base (Or.inl ⟨i₀, rfl⟩)
  have hp : Constructible (Set.range cc ∪ Set.range pp) (pp i₀) := .base (Or.inr ⟨i₀, rfl⟩)
  have hd : 0 < dist (cc i₀) (pp i₀) := dist_pos.2 (hne i₀).symm
  obtain ⟨n, hn⟩ := exists_nat_gt ((∑ i, 2 * π * dist (pp i) (cc i)) / dist (cc i₀) (pp i₀))
  refine ⟨cc i₀, AffineMap.lineMap (cc i₀) (pp i₀) (n : ℝ), hc, (cons_int hc hp (hne i₀).symm n).1, ?_⟩
  rw [dist_lm, abs_of_nonneg (Nat.cast_nonneg n)]
  exact (div_lt_iff₀ hd).1 hn

/-- `archimedes-on-spirals-p4`: Given a segment AB and a circle with circumference 2*pi*r unequal to AB, one can construct a segment strictly between the two in length. -/
def c47 : Prop :=
  ∀ A B c p : Pt, A ≠ B → p ≠ c → dist A B ≠ 2 * π * dist p c →
    ∃ X Y : Pt, Constructible {A, B, c, p} X ∧ Constructible {A, B, c, p} Y ∧
      min (dist A B) (2 * π * dist p c) < dist X Y ∧ dist X Y < max (dist A B) (2 * π * dist p c)

theorem c47_true : c47 := by
  intro A B c p hAB hpc hne
  set lo := min (dist A B) (2 * π * dist p c)
  set hi := max (dist A B) (2 * π * dist p c)
  have hlh : lo < hi := min_lt_max.2 hne
  have hlo : 0 < lo := lt_min (dist_pos.2 hAB) (by have := dist_pos.2 hpc; positivity)
  have hc : Constructible {A, B, c, p} c := .base (by simp)
  have hp : Constructible {A, B, c, p} p := .base (by simp)
  have hd : 0 < dist c p := dist_pos.2 hpc.symm
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist c p / (hi - lo)) (by norm_num : (1 : ℝ) < 2)
  set n := ⌊lo * 2 ^ k / dist c p⌋₊
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have e1 : lo * 2 ^ k < ((n : ℝ) + 1) * dist c p := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one _)
  have e2 : (n : ℝ) * dist c p ≤ lo * 2 ^ k := (le_div_iff₀ hd).1 (Nat.floor_le (by positivity))
  have e3 : dist c p < 2 ^ k * (hi - lo) := (div_lt_iff₀ (sub_pos.2 hlh)).1 hk
  refine ⟨c, AffineMap.lineMap c p (((n : ℝ) + 1) / 2 ^ k), hc, cons_dyadic hc hp hpc.symm k n, ?_⟩
  rw [dist_lm, abs_of_pos (by positivity), div_mul_eq_mul_div, lt_div_iff₀ h2k, div_lt_iff₀ h2k]
  constructor
  · linarith
  · nlinarith

/-- `archimedes-on-spirals-p5`: Given a circle with centre O, contact point A and any length s, there is a point Z on the tangent at A such that, where OZ meets the circle at X, XZ/OA < OA * angle AOZ / s. -/
def c48 : Prop :=
  ∀ (O A : Pt) (s : ℝ), A ≠ O → 0 < s →
    ∃ Z : Pt, inner ℝ (Z - A) (A - O) = 0 ∧ Z ≠ A ∧
      ∀ X : Pt, Wbtw ℝ O X Z → dist X O = dist A O →
        dist X Z / dist A O < dist A O * ∠ A O Z / s

theorem c48_true : c48 := by
  intro O A s hAO hs
  set r := dist A O with hrdef
  have hr : 0 < r := dist_pos.2 hAO
  set δ := min r (r ^ 2 / s) / 2 with hδdef
  have hδ : 0 < δ := by have : 0 < min r (r ^ 2 / s) := lt_min hr (by positivity); linarith
  obtain ⟨w, hw, hwn⟩ := BookI.Prop09to12Aux.exists_inner_eq_zero_norm_eq (A - O) hδ.le
  refine ⟨A + w, by simpa using hw, ?_, ?_⟩
  · intro h
    have : w = 0 := by simpa using h
    rw [this, norm_zero] at hwn
    linarith
  · intro X hX hXr
    have hrA : ‖A - O‖ = r := (dist_eq_norm A O).symm
    set D := dist (A + w) O with hDdef
    have hD2 : D ^ 2 = r ^ 2 + δ ^ 2 := by
      rw [hDdef, dist_eq_norm, show A + w - O = w + (A - O) by abel, norm_add_sq_real, hw, hwn, hrA]
      ring
    have hD0 : 0 ≤ D := dist_nonneg
    have hDr : r ≤ D := by nlinarith
    have hDpos : 0 < D := by linarith
    have hangle : ∠ (A + w) A O = π / 2 := by
      rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      simp only [vsub_eq_sub, add_sub_cancel_left]
      rw [← neg_sub A O, inner_neg_right, hw, neg_zero]
    have hsin := EuclideanGeometry.sin_angle_mul_dist_of_angle_eq_pi_div_two hangle
    have hZA : dist (A + w) A = δ := by rw [dist_eq_norm, add_sub_cancel_left, hwn]
    rw [hZA] at hsin
    have hθ : Real.sin (∠ A O (A + w)) ≤ ∠ A O (A + w) :=
      Real.sin_le (EuclideanGeometry.angle_nonneg _ _ _)
    have hXZ : dist X (A + w) = D - r := by
      have := hX.dist_add_dist
      rw [dist_comm O X, hXr, dist_comm O (A + w)] at this
      linarith
    rw [hXZ, div_lt_div_iff₀ hr hs]
    have hδs : δ * s ≤ r ^ 2 / 2 := by
      have h1 : δ ≤ r ^ 2 / s / 2 := by have := min_le_right r (r ^ 2 / s); rw [hδdef]; linarith
      have := mul_le_mul_of_nonneg_right h1 hs.le
      rwa [show r ^ 2 / s / 2 * s = r ^ 2 / 2 by field_simp] at this
    have key1 : (D - r) * D ≤ δ ^ 2 := by nlinarith
    have key2 : δ ≤ ∠ A O (A + w) * D := by nlinarith
    have h1 : (D - r) * D * s ≤ δ ^ 2 * s := mul_le_mul_of_nonneg_right key1 hs.le
    have h2 : δ ^ 2 * s ≤ δ * (r ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_left hδs hδ.le
      calc δ ^ 2 * s = δ * (δ * s) := by ring
        _ ≤ _ := this
    have h3 : δ * (r ^ 2 / 2) < r ^ 2 * δ := by nlinarith [mul_pos (pow_pos hr 2) hδ]
    have h4 : r ^ 2 * δ ≤ r ^ 2 * (∠ A O (A + w) * D) := mul_le_mul_of_nonneg_left key2 (by positivity)
    have : (D - r) * s * D < r * ∠ A O (A + w) * r * D := by
      calc (D - r) * s * D = (D - r) * D * s := by ring
        _ < r ^ 2 * (∠ A O (A + w) * D) := by linarith
        _ = r * ∠ A O (A + w) * r * D := by ring
    exact lt_of_mul_lt_mul_right this hDpos.le

/-- `archimedes-on-spirals-p6`: For a circle with centre O, chord AB (A ≠ B, AB < diameter) and any k with 0 < k < (AB/2)/OM (M the midpoint of AB), there are X on the circle and F strictly between A and B, with F strictly between O and X, such that FX / XB = k. -/
def c49 : Prop :=
  ∀ (O A B : Pt) (k : ℝ), A ≠ B → dist A O = dist B O → dist A B < 2 * dist A O → 0 < k →
    k < (dist A B / 2) / dist O (midpoint ℝ A B) →
    ∃ X F : Pt, dist X O = dist A O ∧ Sbtw ℝ A F B ∧ Sbtw ℝ O F X ∧ dist F X / dist X B = k

theorem c49_true : c49 := by
  intro O A B k hAB hAB' hlt hk hkl
  obtain ⟨q, hA, hB, hq, hq0, hq2, hr, hX2, hX0⟩ := chord_setup O A B (dist A O) rfl hAB hAB' hlt
  set r := dist A O with hrdef
  have hk2 : k ^ 2 < q / (2 * r ^ 2 - q) := by
    rw [← hX2, sq, sq]; exact mul_self_lt_mul_self hk.le hkl
  obtain ⟨t, ⟨ht0, ht1⟩, hψ⟩ := intermediate_value_Icc zero_le_one (psi_cont r q hr hq2).continuousOn
    (show k ^ 2 ∈ Set.Icc (Psi r q 0) (Psi r q 1) by
      rw [psi_zero, psi_one r q hr hq2]; exact ⟨by positivity, hk2.le⟩)
  have htne0 : t ≠ 0 := by rintro rfl; rw [psi_zero] at hψ; have := pow_pos hk 2; linarith
  have htne1 : t ≠ 1 := by rintro rfl; rw [psi_one r q hr hq2] at hψ; linarith
  have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne0)
  have htl : t < 1 := lt_of_le_of_ne ht1 htne1
  set f : Pt := (1 - t) • (A - O) + t • (B - O) with hf
  set ρ := ‖f‖ with hρ
  set X : Pt := O + (r / ρ) • f with hX
  obtain ⟨hf2, hρ0, hXO, hXB, hmain⟩ := chord_core O A B f X r q t ρ hr hA hB hq hq0 hq2 htne1 hf hρ hX
  have hρr : ρ < r := by nlinarith [mul_pos htp (sub_pos.2 htl)]
  refine ⟨X, O + f, hXO, ?_, ?_, ?_⟩
  · have : O + f = AffineMap.lineMap A B t := by rw [AffineMap.lineMap_apply_module, hf]; module
    rw [this]; exact sbtw_lineMap_iff.2 ⟨hAB, htp, htl⟩
  · have e : ρ / r * (r / ρ) = 1 := by field_simp
    have : O + f = AffineMap.lineMap O X (ρ / r) := by
      rw [AffineMap.lineMap_apply_module, hX, smul_add, smul_smul, e, one_smul]; module
    rw [this]
    refine sbtw_lineMap_iff.2 ⟨?_, div_pos hρ0 hr, (div_lt_one hr).2 hρr⟩
    intro h; rw [← h, dist_self] at hXO; linarith
  · rw [div_eq_iff hXB.ne', ← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, mul_pow, hmain, hψ]

/-- `archimedes-on-spirals-p7`: For a circle with centre O, chord AB (A ≠ B, AB < diameter) and any k > (AB/2)/OM, there are X on the circle and F on AB produced beyond B, with X strictly between O and F, such that XF / XB = k. -/
def c50 : Prop :=
  ∀ (O A B : Pt) (k : ℝ), A ≠ B → dist A O = dist B O → dist A B < 2 * dist A O →
    (dist A B / 2) / dist O (midpoint ℝ A B) < k →
    ∃ X F : Pt, dist X O = dist A O ∧ Sbtw ℝ A B F ∧ Sbtw ℝ O X F ∧ dist X F / dist X B = k

theorem c50_true : c50 := by
  intro O A B k hAB hAB' hlt hkl
  obtain ⟨q, hA, hB, hq, hq0, hq2, hr, hX2, hX0⟩ := chord_setup O A B (dist A O) rfl hAB hAB' hlt
  set r := dist A O with hrdef
  have hk : 0 < k := lt_of_le_of_lt hX0 hkl
  have hk2 : q / (2 * r ^ 2 - q) < k ^ 2 := by
    rw [← hX2, sq, sq]; exact mul_self_lt_mul_self hX0 hkl
  set M := 2 * k ^ 2 * (2 * r ^ 2 - q) / q with hM
  set T := max 1 M + 1 with hT
  have hT1 : 1 < T := by have := le_max_left 1 M; linarith
  have hTM : M < T ^ 2 := by have := le_max_right 1 M; nlinarith
  have hTq : 2 * k ^ 2 * (2 * r ^ 2 - q) < T ^ 2 * q := by
    have := (div_lt_iff₀ hq0).1 (hM ▸ hTM); linarith
  have hψT : k ^ 2 < Psi r q T := by
    have hTT : 0 ≤ T * (T - 1) * q := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hq0.le
    have hnn : 0 ≤ r ^ 2 - 2 * T * (1 - T) * q := by nlinarith
    set ρT := √(r ^ 2 - 2 * T * (1 - T) * q) with hρT
    have hρT2 : ρT ^ 2 = r ^ 2 - 2 * T * (1 - T) * q := Real.sq_sqrt hnn
    have hρTr : r ≤ ρT := by
      have := Real.sqrt_le_sqrt (show r ^ 2 ≤ r ^ 2 - 2 * T * (1 - T) * q by nlinarith)
      rwa [Real.sqrt_sq hr.le] at this
    have hden : 0 < (r + ρT) ^ 2 * r * (2 * r ^ 2 - q) :=
      mul_pos (mul_pos (pow_pos (by linarith) 2) hr) (by linarith)
    unfold Psi
    rw [← hρT, lt_div_iff₀ hden]
    have a1 : (r + ρT) ^ 2 ≤ 4 * ρT ^ 2 := by nlinarith
    have a2 : k ^ 2 * ((r + ρT) ^ 2 * r * (2 * r ^ 2 - q)) ≤ k ^ 2 * (4 * ρT ^ 2 * r * (2 * r ^ 2 - q)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 hr.le) (by linarith)
    have a3 : k ^ 2 * (4 * ρT ^ 2 * r * (2 * r ^ 2 - q)) < 2 * T ^ 2 * q * ρT * (r * ρT) := by
      have hρT0 : 0 < ρT := by linarith
      have h := mul_lt_mul_of_pos_left hTq (show 0 < 2 * r * ρT ^ 2 by positivity)
      linarith
    have a4 : 2 * T ^ 2 * q * ρT * (r * ρT) ≤ 2 * T ^ 2 * q * ρT * (r * ρT + r ^ 2 - (1 - T) * q) := by
      have hρT0 : 0 < ρT := by linarith
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  obtain ⟨t, ⟨ht0, ht1⟩, hψ⟩ := intermediate_value_Icc hT1.le (psi_cont r q hr hq2).continuousOn
    (show k ^ 2 ∈ Set.Icc (Psi r q 1) (Psi r q T) by
      rw [psi_one r q hr hq2]; exact ⟨hk2.le, hψT.le⟩)
  have htne1 : t ≠ 1 := by rintro rfl; rw [psi_one r q hr hq2] at hψ; linarith
  have htp : 1 < t := lt_of_le_of_ne ht0 (Ne.symm htne1)
  set f : Pt := (1 - t) • (A - O) + t • (B - O) with hf
  set ρ := ‖f‖ with hρ
  set X : Pt := O + (r / ρ) • f with hX
  obtain ⟨hf2, hρ0, hXO, hXB, hmain⟩ := chord_core O A B f X r q t ρ hr hA hB hq hq0 hq2 htne1 hf hρ hX
  have hρr : r < ρ := by nlinarith [mul_pos (show (0 : ℝ) < t by linarith) (sub_pos.2 htp)]
  have hFl : O + f = AffineMap.lineMap A B t := by rw [AffineMap.lineMap_apply_module, hf]; module
  refine ⟨X, O + f, hXO, ?_, ?_, ?_⟩
  · have e1 : 1 / t * t = 1 := by field_simp
    have e2 : 1 / t * (1 - t) = 1 / t - 1 := by rw [mul_sub, mul_one, e1]
    have hBl : B = AffineMap.lineMap A (O + f) (1 / t) := by
      rw [hFl, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul,
        e1, e2]
      module
    have hAF : A ≠ O + f := by
      intro h; apply hAB; rw [hBl, ← h, AffineMap.lineMap_same_apply]
    rw [hBl]
    exact sbtw_lineMap_iff.2 ⟨hAF, by positivity, (div_lt_one (by linarith)).2 htp⟩
  · have : X = AffineMap.lineMap O (O + f) (r / ρ) := by rw [AffineMap.lineMap_apply_module, hX]; module
    rw [this]
    refine sbtw_lineMap_iff.2 ⟨?_, div_pos hr hρ0, (div_lt_one hρ0).2 hρr⟩
    intro h
    have : f = 0 := by simpa using h
    rw [hρ, this, norm_zero] at hρ0
    exact lt_irrefl _ hρ0
  · have hFX : dist X (O + f) = dist (O + f) X := dist_comm _ _
    rw [hFX, div_eq_iff hXB.ne', ← pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero, mul_pow, hmain, hψ]

end OldestOpen.Listed.r3u13
