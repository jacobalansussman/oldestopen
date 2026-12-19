import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Listed claims, unit r3u24, half a (Diocles, *On Burning Mirrors* via Eutocius; Jubilees; AO 6478;
Zenodorus, *On Isometric Figures* via Pappus V)

Conventions (definitions relied on, stated once here):
* The plane is `OldestOpen.Euclid.Pt`, plane area is `OldestOpen.Euclid.area` (Lebesgue measure). Space is
  `Ha.E3 := EuclideanSpace ℝ (Fin 3)` and the volume of a solid is its Lebesgue measure `Ha.vol`.
* Magnitudes are positive reals; a ratio `x : y` is `x / y`; "`x, y` are two means between `a, b`" is
  `a / x = x / y ∧ x / y = y / b`.
* Diocles' circle (c01, c02): centre `O`, radius `r`, an orthonormal pair `d, e` (`Ha.Frame`); the diameter `ΓΔ`
  is `Γ = O - r d`, `Δ = O + r d`, the perpendicular radius ends at `O + r e` (`B` in c01, `Z` in c02). A point of the
  arc between `O + r e` and `Δ` is `Ha.cZ = O + r cos φ d + r sin φ e` (`0 < φ ≤ π/2`), the point cut off by the equal
  arc on the other side of `O + r e` is `Ha.cE = O - r cos φ d + r sin φ e`, and the foot of the parallel through
  `Ha.cZ` on `ΓΔ` is `Ha.cH = O + r cos φ d`. Diocles' curve is the set of points where `ΔE` meets that parallel
  (the curve drawn through such points "by applying a ruler" is taken to be exactly this set). In c02 the point `H`
  with `ΓH : HK = A : B` is the centre and `K` lies on the radius towards the curve's end, so `HK = r B / A`;
  the line `ΓK` meets the curve inside the circle only when `B ≤ A`, which is assumed (the two given lines named so).
* Circles: circumference `2 π r`; a circle's points `O + r • u θ`, `u θ = (cos θ, sin θ)`. A polygon circumscribed
  about a circle: vertices `W 0, …, W n = W 0`, side `W k W (k+1)` touching the circle at `O + r u (θ k)`
  (the point lies on the side, the side is perpendicular to the radius), contacts in order, consecutive ones less
  than a semicircle apart.
* A regular ("equilateral and equiangular") `n`-gon: vertices `C + R u (ψ + 2πk/n)`, figure the convex hull,
  perimeter `n ·` side.
* A rectilinear figure with `n` sides (c18, c25): a simple closed polygon, vertices `V 0, …, V (n-1)`, `V` periodic
  with period `n` (`Ha.SPoly`); its figure is the compact region with interior points whose frontier is the polygon
  (`Ha.PRegion`), perimeter the sum of the sides. The text puts no convexity on the figures; for the maximum claims
  the competitors are the simple polygons with the same number of sides.
* Triangles are three affinely independent points; "isoperimetric triangles on the same base" have the same sum of
  the two other sides; isosceles triangles on bases `PQ` are similar when leg/base agree.
* Cones (Euclid's, right): `Ha.cone v o r` is the convex hull of the apex `v` and the disc of radius `r` about `o`
  perpendicular to `v - o`; the height is `dist v o`. A segment of the sphere with centre `C`, radius `R` cut off by
  the plane `⟪x - C, n⟫ = t` (`‖n‖ = 1`, `-R < t < R`) is `Ha.seg C n R t`; its height is `R - t`.
* Hyperbola (c09), by Apollonius' symptom: diameter `ΔE`, vertex `Δ`, parameter `p`; the ordinate at abscissa `x`
  (measured from `Δ` along `EΔ` produced) is parallel to the unit vector `w` and its square is `p x + (p / ΔE) x²`
  (the rectangle applied to `p` exceeding by a figure similar to `ΔE · p`). As in Diocles' proof (Apollonius II.1)
  the ordinates are parallel to `ΓB`. A line is an asymptote of a curve when it does not meet it and comes nearer
  to it than any given distance.
* AO 6478 (c11): the scribe's written numbers (`lim` = 1000, `me` = 100), not the obvious corrections.
-/

namespace OldestOpen.Listed.r3u24

open EuclideanGeometry OldestOpen.Euclid Real

namespace Ha

/-! ### Plane helpers -/

/-- A point of the plane from its coordinates. -/
noncomputable def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

lemma dsq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma dist_of_sq {x y : Pt} {v : ℝ} (hv : 0 ≤ v) (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = v ^ 2) :
    dist x y = v := by
  rw [← dsq] at h
  exact (pow_left_inj₀ dist_nonneg hv two_ne_zero).1 h

/-- Twice the area of a triangle, squared, through its sides (Heron). -/
lemma key4 (P Q R : Pt) : 4 * BookI.Prop39to42Aux.cross (P - Q) (R - Q) ^ 2 =
    2 * (dist P Q ^ 2 * dist Q R ^ 2 + dist Q R ^ 2 * dist R P ^ 2 + dist R P ^ 2 * dist P Q ^ 2)
      - ((dist P Q ^ 2) ^ 2 + (dist Q R ^ 2) ^ 2 + (dist R P ^ 2) ^ 2) := by
  rw [dsq, dsq, dsq]
  simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply]
  ring

lemma area3 (P Q R : Pt) : area (convexHull ℝ {P, Q, R}) =
    |BookI.Prop39to42Aux.cross (P - Q) (R - Q)| * area BookI.Prop39to42Aux.T0 :=
  BookI.Prop39to42Aux.area_tri P Q R

/-- The isosceles triangle on the base from `(0,0)` to `(2m,0)` with apex `(m,h)` and legs `l`. -/
lemma iso_tri {m h l : ℝ} (hm : 0 < m) (hh : 0 < h) (hl : 0 ≤ l) (hl2 : m ^ 2 + h ^ 2 = l ^ 2) :
    AffineIndependent ℝ ![pt 0 0, pt m h, pt (2 * m) 0] ∧ dist (pt 0 0) (pt m h) = l ∧
      dist (pt m h) (pt (2 * m) 0) = l ∧ dist (pt 0 0) (pt (2 * m) 0) = 2 * m ∧
      area (convexHull ℝ {pt 0 0, pt m h, pt (2 * m) 0}) = 2 * m * h * area BookI.Prop39to42Aux.T0 := by
  have hc : BookI.Prop39to42Aux.cross (pt 0 0 - pt m h) (pt (2 * m) 0 - pt m h) = 2 * m * h := by
    simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply, pt_zero, pt_one]; ring
  refine ⟨BookI.Prop39to42Aux.ai_of_cross_ne_zero (by rw [hc]; positivity), ?_, ?_, ?_, ?_⟩
  · exact dist_of_sq hl (by simp only [pt_zero, pt_one]; linear_combination hl2)
  · exact dist_of_sq hl (by simp only [pt_zero, pt_one]; linear_combination hl2)
  · exact dist_of_sq (by positivity) (by simp only [pt_zero, pt_one]; ring)
  · rw [area3, hc, abs_of_pos (by positivity)]

/-- `4 cross² = (base² - (difference of the sides)²)((sum of the sides)² - base²)`. -/
lemma tri_sq (X B C : Pt) : 4 * BookI.Prop39to42Aux.cross (X - B) (C - B) ^ 2 =
    (dist B C ^ 2 - (dist X B - dist X C) ^ 2) * ((dist X B + dist X C) ^ 2 - dist B C ^ 2) := by
  rw [key4, dist_comm C X]; ring

/-! ### Diocles' circle -/

/-- An orthonormal pair. -/
def Frame (d e : Pt) : Prop := ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ inner ℝ d e = (0 : ℝ)

/-- The point of the arc at angle `φ` from `Δ`. -/
noncomputable def cZ (O d e : Pt) (r φ : ℝ) : Pt := O + (r * cos φ) • d + (r * sin φ) • e
/-- The point cut off by the equal arc on the other side of the radius `O + r e`. -/
noncomputable def cE (O d e : Pt) (r φ : ℝ) : Pt := O + (-(r * cos φ)) • d + (r * sin φ) • e
/-- The foot on `ΓΔ` of the parallel through `cZ`. -/
noncomputable def cH (O d : Pt) (r φ : ℝ) : Pt := O + (r * cos φ) • d

lemma coef {d e : Pt} (hf : Frame d e) {a b a' b' : ℝ} (h : a • d + b • e = a' • d + b' • e) :
    a = a' ∧ b = b' := by
  obtain ⟨hd, he, hde⟩ := hf
  have h1 : inner ℝ d d = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hd]; norm_num
  have h2 : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h3 : inner ℝ e d = (0 : ℝ) := by rw [real_inner_comm]; exact hde
  have k1 := congrArg (fun v => inner ℝ v d) h
  have k2 := congrArg (fun v => inner ℝ v e) h
  simp only [inner_add_left, real_inner_smul_left, h1, h2, h3, hde] at k1 k2
  constructor <;> linarith

lemma nrm {d : Pt} (hd : ‖d‖ = 1) (a : ℝ) : ‖a • d‖ = |a| := by
  rw [norm_smul, hd, Real.norm_eq_abs, mul_one]

lemma trig {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ π / 2) :
    0 ≤ cos φ ∧ cos φ < 1 ∧ 0 < sin φ := by
  have hc : 0 ≤ cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ1⟩
  have hs : 0 < sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith [Real.pi_pos])
  have h := Real.sin_sq_add_cos_sq φ
  exact ⟨hc, by nlinarith, hs⟩

/-- The point of Diocles' curve on the parallel at `φ`. -/
noncomputable def cP (O d e : Pt) (r φ : ℝ) : Pt :=
  O + (r * cos φ) • d + ((r * sin φ) * ((r - r * cos φ) / (r + r * cos φ))) • e

lemma cis_pt {O d e Θ : Pt} {r φ : ℝ} (hf : Frame d e) (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ ≤ π / 2)
    (h1 : Θ ∈ line[ℝ, O + r • d, cE O d e r φ]) (h2 : Θ ∈ line[ℝ, cH O d r φ, cZ O d e r φ]) :
    Θ = cP O d e r φ := by
  obtain ⟨hc0, hc1, hs⟩ := trig hφ0 hφ1
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h1
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h2
  have e1 : Θ - O = (r - u * (r * cos φ + r)) • d + (u * (r * sin φ)) • e := by
    rw [← hu, AffineMap.lineMap_apply]; simp only [cE, vsub_eq_sub, vadd_eq_add]; module
  have e2 : Θ - O = (r * cos φ) • d + (t * (r * sin φ)) • e := by
    rw [← ht, AffineMap.lineMap_apply]; simp only [cH, cZ, vsub_eq_sub, vadd_eq_add]; module
  obtain ⟨k1, k2⟩ := coef hf (e1.symm.trans e2)
  have hrs : r * sin φ ≠ 0 := by positivity
  have htu : t = u := (mul_right_cancel₀ hrs k2).symm
  have hu' : u = (r - r * cos φ) / (r + r * cos φ) := by
    rw [eq_div_iff (by positivity)]; linarith
  have hΘ : Θ = O + (Θ - O) := by abel
  rw [hΘ, e2, htu, hu', cP]; module

lemma cis_dists {O d e : Pt} {r φ : ℝ} (hf : Frame d e) (hr : 0 < r) (hφ0 : 0 < φ) (hφ1 : φ ≤ π / 2) :
    dist (O - r • d) (cH O d r φ) = r + r * cos φ ∧
    dist (cH O d r φ) (cZ O d e r φ) = r * sin φ ∧
    dist (cH O d r φ) (O + r • d) = r - r * cos φ ∧
    dist (cH O d r φ) (cP O d e r φ) = r * sin φ * ((r - r * cos φ) / (r + r * cos φ)) := by
  obtain ⟨hc0, hc1, hs⟩ := trig hφ0 hφ1
  have hw : 0 < (r - r * cos φ) / (r + r * cos φ) := by
    apply div_pos <;> nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, show O - r • d - cH O d r φ = (-(r + r * cos φ)) • d by simp only [cH]; module,
      nrm hf.1, abs_neg, abs_of_pos (by positivity)]
  · rw [dist_eq_norm, show cH O d r φ - cZ O d e r φ = (-(r * sin φ)) • e by simp only [cH, cZ]; module,
      nrm hf.2.1, abs_neg, abs_of_pos (by positivity)]
  · rw [dist_eq_norm, show cH O d r φ - (O + r • d) = (-(r - r * cos φ)) • d by simp only [cH]; module,
      nrm hf.1, abs_neg, abs_of_pos (by nlinarith)]
  · rw [dist_eq_norm, show cH O d r φ - cP O d e r φ =
        (-(r * sin φ * ((r - r * cos φ) / (r + r * cos φ)))) • e by simp only [cH, cP]; module,
      nrm hf.2.1, abs_neg, abs_of_pos (by positivity)]

lemma means (r C S : ℝ) (hr : 0 < r) (hS : 0 < S) (hC : 0 ≤ C) (hC1 : C < 1) (h : S ^ 2 + C ^ 2 = 1) :
    (r + r * C) / (r * S) = (r * S) / (r - r * C) ∧
      (r * S) / (r - r * C) = (r - r * C) / (r * S * ((r - r * C) / (r + r * C))) := by
  have h1 : r - r * C ≠ 0 := by nlinarith
  have h2 : r + r * C ≠ 0 := by positivity
  have h3 : r * S ≠ 0 := by positivity
  have first : (r + r * C) / (r * S) = (r * S) / (r - r * C) := by
    rw [div_eq_div_iff h3 h1]; linear_combination (-r ^ 2) * h
  refine ⟨first, ?_⟩
  have : (r - r * C) / (r * S * ((r - r * C) / (r + r * C))) = (r + r * C) / (r * S) := by
    field_simp
  rw [this]; exact first.symm

lemma four {A B G m δ θ N Ξ : ℝ} (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hm : 0 < m) (hδ : 0 < δ)
    (hθ : 0 < θ) (h1 : G / m = m / δ) (h2 : m / δ = δ / θ) (h3 : G / θ = A / B)
    (hN : N / A = m / G) (hΞ : Ξ / A = δ / G) : A / N = N / Ξ ∧ N / Ξ = Ξ / B := by
  have eN : N = A * m / G := by
    rw [div_eq_div_iff hA.ne' hG.ne'] at hN; rw [eq_div_iff hG.ne']; linarith
  have eΞ : Ξ = A * δ / G := by
    rw [div_eq_div_iff hA.ne' hG.ne'] at hΞ; rw [eq_div_iff hG.ne']; linarith
  have i1 : A / (A * m / G) = G / m := by field_simp
  have i2 : (A * m / G) / (A * δ / G) = m / δ := by field_simp
  have h3' : G * B = A * θ := by rw [div_eq_div_iff hθ.ne' hB.ne'] at h3; linarith
  have i3 : (A * δ / G) / B = δ / θ := by
    rw [div_div, div_eq_div_iff (by positivity) hθ.ne']
    linear_combination (-δ) * h3'
  rw [eN, eΞ, i1, i2, i3]
  exact ⟨h1, h2⟩

/-! ### Circles and polygons (as in unit r3u10) -/

/-- Unit vector at angle `θ`. -/
noncomputable def u (θ : ℝ) : Pt := !₂[Real.cos θ, Real.sin θ]

lemma inner_u (a b : ℝ) : @inner ℝ _ _ (u a) (u b) = Real.cos (a - b) := by
  simp [u, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  ring

lemma norm_u (a : ℝ) : ‖u a‖ = 1 := by
  have h := inner_u a a
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  have : 0 ≤ ‖u a‖ := norm_nonneg _
  nlinarith

lemma real_key (r x c s W d : ℝ) (hr : 0 < r) (hx : 0 < x) (hc : 0 < c) (htan : x * c < s)
    (hsc : s ^ 2 + c ^ 2 = 1) (hwc : r ≤ W * c) (e1 : W ^ 2 = d ^ 2 + r ^ 2) (hd : 0 ≤ d) :
    r * x < d := by
  have A1 : r ^ 2 ≤ (W * c) ^ 2 := pow_le_pow_left₀ hr.le hwc 2
  rw [mul_pow] at A1
  have A2 : (x * c) ^ 2 < s ^ 2 := pow_lt_pow_left₀ htan (by positivity) two_ne_zero
  have M : r ^ 2 * (x * c) ^ 2 < r ^ 2 * s ^ 2 := mul_lt_mul_of_pos_left A2 (by positivity)
  have E1 : r ^ 2 * s ^ 2 = r ^ 2 - r ^ 2 * c ^ 2 := by linear_combination r ^ 2 * hsc
  have E2 : d ^ 2 * c ^ 2 = W ^ 2 * c ^ 2 - r ^ 2 * c ^ 2 := by linear_combination (-c ^ 2) * e1
  have E3 : (r * x) ^ 2 * c ^ 2 = r ^ 2 * (x * c) ^ 2 := by ring
  have A3 : (r * x) ^ 2 * c ^ 2 < d ^ 2 * c ^ 2 := by linarith
  have A4 : (r * x) ^ 2 < d ^ 2 := lt_of_mul_lt_mul_right A3 (sq_nonneg c)
  exact lt_of_pow_lt_pow_left₀ 2 hd A4

lemma core (p q D1 D2 : Pt) (r x : ℝ) (hr : 0 < r) (hx0 : 0 < x) (hx1 : x < π / 2)
    (hpn : ‖p‖ = r) (hqn : ‖q‖ = r) (hpq : @inner ℝ _ _ p q = r ^ 2 * Real.cos (2 * x))
    (hA : @inner ℝ _ _ D1 p = 0) (hB : @inner ℝ _ _ D2 q = 0) (hw : D1 + p = D2 + q) :
    r * x < ‖D1‖ ∧ r * x < ‖D2‖ := by
  have e1 : ‖D1 + p‖ ^ 2 = ‖D1‖ ^ 2 + r ^ 2 := by rw [norm_add_sq_real, hA, hpn]; ring
  have e2 : ‖D1 + p‖ ^ 2 = ‖D2‖ ^ 2 + r ^ 2 := by rw [hw, norm_add_sq_real, hB, hqn]; ring
  have hwp : @inner ℝ _ _ (D1 + p) p = r ^ 2 := by
    rw [inner_add_left, hA, real_inner_self_eq_norm_sq, hpn]; ring
  have hwq : @inner ℝ _ _ (D1 + p) q = r ^ 2 := by
    rw [hw, inner_add_left, hB, real_inner_self_eq_norm_sq, hqn]; ring
  have hcpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hpq2 : ‖p + q‖ ^ 2 = (2 * r * Real.cos x) ^ 2 := by
    rw [norm_add_sq_real, hpn, hqn, hpq, Real.cos_two_mul]; ring
  have hnpq : ‖p + q‖ = 2 * r * Real.cos x :=
    (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hpq2
  have hcs : @inner ℝ _ _ (D1 + p) (p + q) ≤ ‖D1 + p‖ * ‖p + q‖ := real_inner_le_norm _ _
  rw [inner_add_right, hwp, hwq, hnpq] at hcs
  have hwc : r ≤ ‖D1 + p‖ * Real.cos x :=
    le_of_mul_le_mul_left (by linarith [hcs] : (2 * r) * r ≤ (2 * r) * (‖D1 + p‖ * Real.cos x))
      (by positivity)
  have htan := Real.lt_tan hx0 hx1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcpos] at htan
  have hsc := Real.sin_sq_add_cos_sq x
  exact ⟨real_key r x _ _ _ _ hr hx0 hcpos htan hsc hwc e1 (norm_nonneg _),
    real_key r x _ _ _ _ hr hx0 hcpos htan hsc hwc e2 (norm_nonneg _)⟩

lemma tangents_gt (O W : Pt) (r α β : ℝ) (hr : 0 < r) (h1 : α < β) (h2 : β < α + π)
    (hA : @inner ℝ _ _ (W - (O + r • u α)) (r • u α) = 0)
    (hB : @inner ℝ _ _ (W - (O + r • u β)) (r • u β) = 0) :
    r * (β - α) < dist (O + r • u α) W + dist W (O + r • u β) := by
  have hpn : ‖r • u α‖ = r := by rw [norm_smul, norm_u, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hqn : ‖r • u β‖ = r := by rw [norm_smul, norm_u, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hpq : @inner ℝ _ _ (r • u α) (r • u β) = r ^ 2 * Real.cos (2 * ((β - α) / 2)) := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_u,
      show 2 * ((β - α) / 2) = -(α - β) by ring, Real.cos_neg]; ring
  have hw : (W - (O + r • u α)) + r • u α = (W - (O + r • u β)) + r • u β := by abel
  obtain ⟨k1, k2⟩ := core _ _ _ _ r ((β - α) / 2) hr (by linarith) (by linarith) hpn hqn hpq hA hB hw
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  linarith

lemma area_ball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = π * r ^ 2 := by
  unfold area
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

/-- Regular `n`-gon: vertex `k`. -/
noncomputable def reg (C : Pt) (R ψ : ℝ) (n k : ℕ) : Pt := C + R • u (ψ + 2 * π * k / n)

/-- Its figure. -/
noncomputable def regFig (C : Pt) (R ψ : ℝ) (n : ℕ) : Set Pt := convexHull ℝ (reg C R ψ n '' Set.Iio n)

/-- Its perimeter. -/
noncomputable def regPer (C : Pt) (R ψ : ℝ) (n : ℕ) : ℝ := n * dist (reg C R ψ n 0) (reg C R ψ n 1)

/-- A convex rectilinear figure with `n` sides, vertices in counter-clockwise order. -/
def CPoly (V : ℕ → Pt) (n : ℕ) : Prop :=
  3 ≤ n ∧ (∀ k, V (k + n) = V k) ∧
    ∀ k < n, ∀ j < n, j ≠ k → j ≠ (k + 1) % n →
      0 < BookI.Prop39to42Aux.cross (V (k + 1) - V k) (V j - V k)

/-- Its perimeter. -/
noncomputable def perim (V : ℕ → Pt) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, dist (V k) (V (k + 1))

/-- Its figure. -/
def fig (V : ℕ → Pt) (n : ℕ) : Set Pt := convexHull ℝ (V '' Set.Iio n)

/-- Equilateral. -/
def Equilat (V : ℕ → Pt) (n : ℕ) : Prop := ∀ k < n, dist (V k) (V (k + 1)) = dist (V 0) (V 1)

/-- Equiangular. -/
def Equiang (V : ℕ → Pt) (n : ℕ) : Prop := ∀ k < n, ∠ (V k) (V (k + 1)) (V (k + 2)) = ∠ (V 0) (V 1) (V 2)

/-- Side `k` of a polygon. -/
private def pside (V : ℕ → Pt) (k : ℕ) : Set Pt := segment ℝ (V k) (V (k + 1))

/-- A simple rectilinear figure with `n` sides: vertices `V 0, …, V (n-1)`, `V` periodic with period `n`, no three
consecutive vertices on a line, consecutive sides meeting only at their common end, other sides disjoint. -/
def SPoly (V : ℕ → Pt) (n : ℕ) : Prop :=
  3 ≤ n ∧ (∀ k, V (k + n) = V k) ∧ (∀ k, AffineIndependent ℝ ![V k, V (k + 1), V (k + 2)]) ∧
    ∀ i j, i < j → j < n →
      (j = i + 1 → pside V i ∩ pside V j = {V j}) ∧
      (i = 0 ∧ j = n - 1 → pside V i ∩ pside V j = {V 0}) ∧
      (j ≠ i + 1 → ¬ (i = 0 ∧ j = n - 1) → Disjoint (pside V i) (pside V j))

/-- `R` is the region bounded by the polygon: compact, with interior points, frontier the polygon. -/
def PRegion (V : ℕ → Pt) (n : ℕ) (R : Set Pt) : Prop :=
  IsCompact R ∧ frontier R = (⋃ k ∈ Finset.range n, pside V k) ∧ (interior R).Nonempty

/-- The greatest of the isoperimetric figures with `n` sides is equilateral and equiangular. -/
def MaxRegular : Prop :=
  ∀ (V : ℕ → Pt) (n : ℕ) (R : Set Pt), SPoly V n → PRegion V n R →
    (∀ (W : ℕ → Pt) (R' : Set Pt), SPoly W n → PRegion W n R' → perim W n = perim V n → area R' ≤ area R) →
    Equilat V n ∧ Equiang V n

/-- The configuration of Pappus V.15: isosceles `AEB`, `ΓZΔ` with equal legs, `AB > ΓΔ`. -/
def V15 (A B E Γ Δ Z : Pt) : Prop :=
  AffineIndependent ℝ ![A, E, B] ∧ AffineIndependent ℝ ![Γ, Z, Δ] ∧ dist A E = dist E B ∧
    dist Γ Z = dist Z Δ ∧ dist A E = dist Γ Z ∧ dist Γ Δ < dist A B

/-- `tan x / x` increases on `(0, π/2)`. -/
lemma tan_div_mono : StrictMonoOn (fun x => Real.tan x / x) (Set.Ioo 0 (π / 2)) := by
  have hd : ∀ x ∈ Set.Ioo (0 : ℝ) (π / 2), HasDerivAt (fun x => Real.tan x / x)
      ((1 / Real.cos x ^ 2 * x - Real.tan x * 1) / x ^ 2) x := by
    intro x hx
    have hc : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).ne'
    exact (Real.hasDerivAt_tan hc).div (hasDerivAt_id' x) hx.1.ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (π / 2))
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    have hcpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hs : Real.sin (2 * x) < 2 * x := Real.sin_lt (by linarith [hx.1])
    rw [Real.sin_two_mul] at hs
    have e : 1 / Real.cos x ^ 2 * x - Real.tan x * 1 = (x - Real.sin x * Real.cos x) / Real.cos x ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]; field_simp
    rw [e]
    apply div_pos (div_pos (by linarith) (by positivity)) (by nlinarith [hx.1])

lemma ratio_lt_tan {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < π / 2) :
    a / b < Real.tan a / Real.tan b := by
  have h := tan_div_mono ⟨hb, by linarith⟩ ⟨by linarith, ha⟩ hba
  simp only at h
  have htb : 0 < Real.tan b := Real.tan_pos_of_pos_of_lt_pi_div_two hb (by linarith)
  rw [div_lt_div_iff₀ hb (by linarith)] at h
  rw [div_lt_div_iff₀ hb htb]
  linarith

/-! ### Space -/

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume (Lebesgue measure). -/
noncomputable def vol (s : Set E3) : ℝ := (MeasureTheory.volume s).toReal

/-- The disc of radius `r` about `o`, perpendicular to `w`. -/
def disc (o w : E3) (r : ℝ) : Set E3 := {q | inner ℝ (q - o) w = (0 : ℝ) ∧ dist q o ≤ r}

/-- The right cone with apex `v`, base the disc of radius `r` about `o` perpendicular to `v - o`. -/
def cone (v o : E3) (r : ℝ) : Set E3 := convexHull ℝ (insert v (disc o (v - o) r))

/-- The segment of the ball `C, R` beyond the plane `⟪x - C, n⟫ = t`. -/
def seg (C n : E3) (R t : ℝ) : Set E3 := {x | x ∈ Metric.closedBall C R ∧ t ≤ inner ℝ (x - C) n}

/-! ### Hyperbola -/

/-- One branch of the hyperbola with diameter `ΔE`, vertex `Δ`, parameter `p`, ordinates along `w`. -/
def Hyp (Δ E w : Pt) (p : ℝ) : Set Pt :=
  {Q | ∃ x y : ℝ, 0 ≤ x ∧ y ^ 2 = p * x + p / dist Δ E * x ^ 2 ∧
    Q = Δ + (x / dist Δ E) • (Δ - E) + y • w}

/-- `ℓ` is an asymptote of `K`: it never meets it and comes nearer to it than any given distance. -/
def Asymptote (ℓ : AffineSubspace ℝ Pt) (K : Set Pt) : Prop :=
  (∀ Q ∈ K, Q ∉ ℓ) ∧ ∀ ε > 0, ∃ Q ∈ K, Metric.infDist Q (ℓ : Set Pt) < ε

end Ha

open Ha

/-- `diocles-on-burning-mirrors-cissoid-curve`: For a circle (centre O, radius r, diameter ΓΔ, orthonormal d,e) and any 0<φ≤π/2, the point Θ where ΔE meets the parallel ZH satisfies ΓH:HZ = HZ:HΔ = HΔ:HΘ. -/
def c01 : Prop :=
  ∀ (O d e : Pt) (r φ : ℝ) (Θ : Pt), Frame d e → 0 < r → 0 < φ → φ ≤ π / 2 →
    Θ ∈ line[ℝ, O + r • d, cE O d e r φ] → Θ ∈ line[ℝ, cH O d r φ, cZ O d e r φ] →
    dist (O - r • d) (cH O d r φ) / dist (cH O d r φ) (cZ O d e r φ) =
        dist (cH O d r φ) (cZ O d e r φ) / dist (cH O d r φ) (O + r • d) ∧
      dist (cH O d r φ) (cZ O d e r φ) / dist (cH O d r φ) (O + r • d) =
        dist (cH O d r φ) (O + r • d) / dist (cH O d r φ) Θ

theorem c01_true : c01 := by
  intro O d e r φ Θ hf hr hφ0 hφ1 h1 h2
  rw [cis_pt hf hr hφ0 hφ1 h1 h2]
  obtain ⟨d1, d2, d3, d4⟩ := cis_dists (O := O) (e := e) hf hr hφ0 hφ1
  obtain ⟨hc0, hc1, hs⟩ := trig hφ0 hφ1
  rw [d1, d2, d3, d4]
  exact means r (cos φ) (sin φ) hr hs hc0 hc1 (Real.sin_sq_add_cos_sq φ)

/-- `diocles-on-burning-mirrors-two-means`: For given lines A ≥ B > 0, with ΓH:HK = A:B (H the centre), ΓK meets Diocles' curve at Θ, ΛM, ΛΔ are means between ΓΛ, ΛΘ, ΓΛ:ΛΘ = A:B, and N, Ξ in the same ratio are two means between A and B. -/
def c02 : Prop :=
  ∀ (O d e : Pt) (r A B : ℝ), Frame d e → 0 < r → 0 < B → B ≤ A →
    ∃ (φ : ℝ) (Θ : Pt), 0 < φ ∧ φ ≤ π / 2 ∧
      Θ ∈ line[ℝ, O + r • d, cE O d e r φ] ∧ Θ ∈ line[ℝ, cH O d r φ, cZ O d e r φ] ∧
      Θ ∈ line[ℝ, O - r • d, O + (r * B / A) • e] ∧
      dist (O - r • d) (cH O d r φ) / dist (cH O d r φ) (cZ O d e r φ) =
        dist (cH O d r φ) (cZ O d e r φ) / dist (cH O d r φ) (O + r • d) ∧
      dist (cH O d r φ) (cZ O d e r φ) / dist (cH O d r φ) (O + r • d) =
        dist (cH O d r φ) (O + r • d) / dist (cH O d r φ) Θ ∧
      dist (O - r • d) (cH O d r φ) / dist (cH O d r φ) Θ = A / B ∧
      ∀ N Ξ : ℝ, N / A = dist (cH O d r φ) (cZ O d e r φ) / dist (O - r • d) (cH O d r φ) →
        Ξ / A = dist (cH O d r φ) (O + r • d) / dist (O - r • d) (cH O d r φ) →
        A / N = N / Ξ ∧ N / Ξ = Ξ / B

theorem c02_true : c02 := by
  intro O d e r A B hf hr hB hBA
  have hA : 0 < A := by linarith
  set g : ℝ → ℝ := fun φ => Real.sin φ * (1 - Real.cos φ) / (1 + Real.cos φ) ^ 2 with hg
  have hcont : ContinuousOn g (Set.Icc 0 (π / 2)) := by
    apply ContinuousOn.div
    · exact (Real.continuous_sin.mul (continuous_const.sub Real.continuous_cos)).continuousOn
    · exact ((continuous_const.add Real.continuous_cos).pow 2).continuousOn
    · intro x hx
      have : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      have : 0 < 1 + Real.cos x := by linarith
      exact pow_ne_zero 2 this.ne'
  have hmem : B / A ∈ Set.Ioc (g 0) (g (π / 2)) := by
    simp only [hg, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
    exact ⟨by positivity, (div_le_one hA).2 hBA⟩
  obtain ⟨φ, ⟨hφ0, hφ1⟩, hgφ⟩ := intermediate_value_Ioc (by positivity) hcont hmem
  obtain ⟨hc0, hc1, hs⟩ := trig hφ0 hφ1
  simp only [hg] at hgφ
  have hw : r * sin φ * ((r - r * cos φ) / (r + r * cos φ)) = (1 + cos φ) * (r * B / A) := by
    rw [show r * B / A = r * (B / A) by ring, ← hgφ]; field_simp
  have hk : r - (r - r * cos φ) / (r + r * cos φ) * (r * cos φ + r) = r * cos φ := by
    field_simp; ring
  have m1 : cP O d e r φ ∈ line[ℝ, O + r • d, cE O d e r φ] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(r - r * cos φ) / (r + r * cos φ), ?_⟩
    calc AffineMap.lineMap (O + r • d) (cE O d e r φ) ((r - r * cos φ) / (r + r * cos φ))
        = O + (r - (r - r * cos φ) / (r + r * cos φ) * (r * cos φ + r)) • d +
            ((r - r * cos φ) / (r + r * cos φ) * (r * sin φ)) • e := by
          rw [AffineMap.lineMap_apply]; simp only [cE, vsub_eq_sub, vadd_eq_add]; module
      _ = cP O d e r φ := by rw [hk, cP]; module
  have m2 : cP O d e r φ ∈ line[ℝ, cH O d r φ, cZ O d e r φ] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(r - r * cos φ) / (r + r * cos φ), ?_⟩
    rw [AffineMap.lineMap_apply]; simp only [cH, cZ, cP, vsub_eq_sub, vadd_eq_add]; module
  have m3 : cP O d e r φ ∈ line[ℝ, O - r • d, O + (r * B / A) • e] := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨1 + cos φ, ?_⟩
    rw [AffineMap.lineMap_apply]; simp only [cP, vsub_eq_sub, vadd_eq_add]; rw [hw]; module
  obtain ⟨d1, d2, d3, d4⟩ := cis_dists (O := O) (e := e) hf hr hφ0 hφ1
  obtain ⟨q1, q2⟩ := means r (cos φ) (sin φ) hr hs hc0 hc1 (Real.sin_sq_add_cos_sq φ)
  have hθpos : 0 < r * sin φ * ((r - r * cos φ) / (r + r * cos φ)) := by
    apply mul_pos (by positivity); apply div_pos <;> nlinarith
  have q3 : (r + r * cos φ) / (r * sin φ * ((r - r * cos φ) / (r + r * cos φ))) = A / B := by
    rw [hw, div_eq_div_iff (by positivity) hB.ne']
    field_simp
  refine ⟨φ, cP O d e r φ, hφ0, hφ1, m1, m2, m3, ?_, ?_, ?_, ?_⟩
  · rw [d1, d2, d3]; exact q1
  · rw [d2, d3, d4]; exact q2
  · rw [d1, d4]; exact q3
  · intro N Ξ hN hΞ
    rw [d1, d2] at hN; rw [d1, d3] at hΞ
    exact four hA hB (by positivity) (by positivity) (by nlinarith) hθpos q1 q2 q3 hN hΞ

/-- `diocles-on-burning-mirrors-same-as-pappus`: Circle centre O, diameter Γ=O−rd, A=O+rd, radius OB along e; E=O+εe and Θ=O+τe on OB (0<ε,τ<r); ruler about A meets the circle at K (arc point at angle φ on Γ's side), and ΓE at H, with Θ the midpoint of HK. Then H lies on the parallel through the mirror point N (so H is on Diocles' curve) and ΓΔ, ΔΘ, x, ΔE is a continued proportion for some x>0. -/
def c03 : Prop :=
  ∀ (O d e : Pt) (r φ ε τ : ℝ) (H : Pt), Frame d e → 0 < r → 0 < φ → φ < π / 2 → 0 < ε → ε < r →
    0 < τ → τ < r → H ∈ line[ℝ, O - r • d, O + ε • e] → H ∈ line[ℝ, O + r • d, cE O d e r φ] →
    O + τ • e = midpoint ℝ H (cE O d e r φ) →
    H ∈ line[ℝ, cH O d r φ, cZ O d e r φ] ∧
      ∃ x : ℝ, 0 < x ∧ dist (O - r • d) O / dist O (O + τ • e) = dist O (O + τ • e) / x ∧
        dist O (O + τ • e) / x = x / dist O (O + ε • e)

theorem c03_true : c03 := by
  intro O d e r φ ε τ H hf hr hφ0 hφ1 hε0 _ hτ0 _ h1 h2 hmid
  obtain ⟨hc0, hc1, hs⟩ := trig hφ0 hφ1.le
  have hpy := Real.sin_sq_add_cos_sq φ
  have hH : H = O + (r * cos φ) • d + (2 * τ - r * sin φ) • e := by
    have hm : O + τ • e = (1 / 2 : ℝ) • (H + cE O d e r φ) := by
      rw [hmid, midpoint_eq_smul_add, invOf_eq_inv]; norm_num
    have : H = (2 : ℝ) • (O + τ • e) - cE O d e r φ := by rw [hm]; module
    rw [this]; simp only [cE]; module
  have e0 : H - O = (r * cos φ) • d + (2 * τ - r * sin φ) • e := by rw [hH]; abel
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h2
  obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h1
  have e1 : H - O = (r - u * (r * cos φ + r)) • d + (u * (r * sin φ)) • e := by
    rw [← hu, AffineMap.lineMap_apply]; simp only [cE, vsub_eq_sub, vadd_eq_add]; module
  have e2 : H - O = (-r + v * r) • d + (v * ε) • e := by
    rw [← hv, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module
  obtain ⟨k1, k2⟩ := coef hf (e1.symm.trans e0)
  obtain ⟨k3, k4⟩ := coef hf (e2.symm.trans e0)
  have hv1 : v = 1 + cos φ := by
    have : r * (v - 1 - cos φ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hr.ne'
    · linarith
  have hu1 : u * (1 + cos φ) = 1 - cos φ := by
    have : r * (u * (1 + cos φ) - (1 - cos φ)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hr.ne'
    · linarith
  have hτ : τ * (1 + cos φ) = r * sin φ := by
    have : 2 * τ = r * sin φ * (1 + u) := by linarith
    linear_combination (1 + cos φ) / 2 * this + r * sin φ / 2 * hu1
  have hε : ε * (1 + cos φ) = 2 * τ - r * sin φ := by rw [← k4, hv1]; ring
  have hc : 0 < 1 + cos φ := by linarith
  have key : τ ^ 3 = r ^ 2 * ε := by
    have h3 : (τ ^ 3 - r ^ 2 * ε) * (1 + cos φ) ^ 3 = 0 := by
      linear_combination (τ ^ 2 * (1 + cos φ) ^ 2 + τ * (1 + cos φ) * (r * sin φ) + r ^ 2 * sin φ ^ 2
        - 2 * r ^ 2 * (1 + cos φ)) * hτ - r ^ 2 * (1 + cos φ) ^ 2 * hε + r ^ 3 * sin φ * hpy
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h (by positivity)
  have dΓ : dist (O - r • d) O = r := by
    rw [dist_eq_norm, show O - r • d - O = (-r) • d by module, nrm hf.1, abs_neg, abs_of_pos hr]
  have dΘ : dist O (O + τ • e) = τ := by
    rw [dist_eq_norm, show O - (O + τ • e) = (-τ) • e by module, nrm hf.2.1, abs_neg, abs_of_pos hτ0]
  have dE : dist O (O + ε • e) = ε := by
    rw [dist_eq_norm, show O - (O + ε • e) = (-ε) • e by module, nrm hf.2.1, abs_neg, abs_of_pos hε0]
  refine ⟨?_, τ ^ 2 / r, by positivity, ?_, ?_⟩
  · rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(2 * τ - r * sin φ) / (r * sin φ), ?_⟩
    rw [AffineMap.lineMap_apply, hH]; simp only [cH, cZ, vsub_eq_sub, vadd_eq_add]
    have hrs : r * sin φ ≠ 0 := by positivity
    have hq : (2 * τ - r * sin φ) / (r * sin φ) * (r * sin φ) = 2 * τ - r * sin φ := by field_simp
    rw [show O + (r * cos φ) • d + (r * sin φ) • e - (O + (r * cos φ) • d) = (r * sin φ) • e by abel,
      smul_smul, hq]
    abel
  · rw [dΓ, dΘ]; field_simp
  · rw [dΘ, dE, show τ / (τ ^ 2 / r) = r / τ by rw [div_div_eq_mul_div]; field_simp,
      show τ ^ 2 / r / ε = τ ^ 2 / (r * ε) by rw [div_div], div_eq_div_iff hτ0.ne' (by positivity)]
    linear_combination -key

/-- `diocles-on-burning-mirrors-archimedes-segment`: For a ball of radius R cut by a plane at signed distance t from the centre, the segment of height R − t has the same volume as the right cone on the same base circle whose height is (R − t)(R + (R + t))/(R + t). -/
def c04 : Prop :=
  ∀ (C n : E3) (R t : ℝ), 0 < R → ‖n‖ = 1 → -R < t → t < R →
    vol (seg C n R t) =
      vol (cone (C + t • n + ((R - t) * (R + (R + t)) / (R + t)) • n) (C + t • n) (√(R ^ 2 - t ^ 2)))

/-- `diocles-on-burning-mirrors-cones-heights`: Two right cones whose base discs have the same radius have volumes in the ratio of their heights. -/
def c05 : Prop :=
  ∀ (v₁ o₁ v₂ o₂ : E3) (ρ : ℝ), 0 < ρ → v₁ ≠ o₁ → v₂ ≠ o₂ →
    vol (cone v₁ o₁ ρ) / vol (cone v₂ o₂ ρ) = dist v₁ o₁ / dist v₂ o₂

/-- `diocles-on-burning-mirrors-reduction`: For a sphere of radius R with diameter AB cut at Z (AZ = a, ZB = b), if ΘZ:ZA = (R + ZB):ZB and HZ:ZB = (R + ZA):ZA, with Θ beyond A and H beyond B, then ΘA:AZ = R:ZB and HB:BZ = R:ZA. -/
def c06 : Prop :=
  ∀ R a b t h : ℝ, 0 < R → 0 < a → 0 < b → 0 < t → 0 < h → a + b = 2 * R →
    (t + a) / a = (R + b) / b → (h + b) / b = (R + a) / a →
    t / a = R / b ∧ h / b = R / a

theorem c06_true : c06 := by
  intro R a b t h hR ha hb ht hh _ h1 h2
  rw [div_eq_div_iff ha.ne' hb.ne'] at h1
  rw [div_eq_div_iff hb.ne' ha.ne'] at h2
  constructor
  · rw [div_eq_div_iff ha.ne' hb.ne']; linear_combination h1
  · rw [div_eq_div_iff hb.ne' ha.ne']; linear_combination h2

/-- `diocles-on-burning-mirrors-aux-problem`: For any length L = AB, given line g > 0 and ratio k > 0, there are positive x = AE and y = EB with x + y = L, and positive z = ZA and h = HB, such that (z + x):(y + h) = k, z:x = g:y and h:y = g:x. -/
def c07 : Prop :=
  ∀ L g k : ℝ, 0 < L → 0 < g → 0 < k →
    ∃ x y z h : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < h ∧ x + y = L ∧
      (z + x) / (y + h) = k ∧ z / x = g / y ∧ h / y = g / x

theorem c07_true : c07 := by
  intro L g k hL hg hk
  set F : ℝ → ℝ := fun x => x ^ 2 * (g + (L - x)) - k * (L - x) ^ 2 * (x + g) with hF
  have hcont : ContinuousOn F (Set.Icc 0 L) := by
    apply Continuous.continuousOn; simp only [hF]; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo (F 0) (F L) := by
    simp only [hF]; constructor <;> nlinarith [mul_pos hk (mul_pos (mul_pos hL hL) hg), mul_pos (mul_pos hL hL) hg]
  obtain ⟨x, ⟨hx0, hxL⟩, hFx⟩ := intermediate_value_Ioo hL.le hcont hmem
  simp only [hF] at hFx
  have hy : 0 < L - x := by linarith
  refine ⟨x, L - x, g * x / (L - x), g * (L - x) / x, hx0, hy, by positivity, by positivity, by ring, ?_, ?_, ?_⟩
  · rw [div_eq_iff (by positivity)]
    field_simp
    linear_combination hFx
  · field_simp
  · field_simp

/-- `diocles-on-burning-mirrors-cut-sphere`: Any ball can be cut by some plane into two segments whose volumes have any given positive ratio. -/
def c08 : Prop :=
  ∀ (C : E3) (R p q : ℝ), 0 < R → 0 < p → 0 < q →
    ∃ (n : E3) (t : ℝ), ‖n‖ = 1 ∧ -R < t ∧ t < R ∧ vol (seg C n R t) / vol (seg C (-n) R (-t)) = p / q

/-- `diocles-on-burning-mirrors-hyperbola-asymptotes`: In the source's construction (AE=ΔA, ΔZ∥AB, ZΓ=AZ, ΓΔ meets AB at B, ΔE·H = ΓB²) the lines ΓA and AB never meet the hyperbola branch with diameter ΔE, parameter H, ordinates ∥ ΓB, and come arbitrarily near it. -/
def c09 : Prop :=
  ∀ (A P₁ P₂ Δ E Z Γ B : Pt) (α β p : ℝ), AffineIndependent ℝ ![P₁, A, P₂] → 0 < α → 0 < β →
    Δ = A + α • (P₁ - A) + β • (P₂ - A) → E = A + (A - Δ) →
    Z ∈ line[ℝ, A, P₁] → AffineSubspace.Parallel line[ℝ, Δ, Z] line[ℝ, A, P₂] → Γ = Z + (Z - A) →
    B ∈ line[ℝ, A, P₂] → B ∈ line[ℝ, Γ, Δ] → p * dist Δ E = dist Γ B ^ 2 →
    Asymptote line[ℝ, A, P₁] (Hyp Δ E ((‖B - Γ‖)⁻¹ • (B - Γ)) p) ∧
      Asymptote line[ℝ, A, P₂] (Hyp Δ E ((‖B - Γ‖)⁻¹ • (B - Γ)) p)

-- c10 (jubilees-364-day-calendar-passage-6-32b): not statable; a claim about the calendar keeping its seasons and
-- festivals (the physical and religious world), not a mathematical statement.

/-- `ao-6478-uruk-ziqpu-star-distances-total` (rev. 25). "Total: 6 me 54 lim 2 me (654,200) double-hours of
distance of heaven." The heaven-distance column as the scribe wrote it, in order from obv. 5' to rev. 23'
(obv. 11' "9", rev. 1' "27", rev. 15' "2 lim"). The weight total ("1 talent 2/3 mina") cannot be checked, several
weights being lost. -/
def c11 : Prop :=
  ([16200, 21600, 27000, 9, 18000, 18000, 36000, 18000, 36000, 36000, 18000, 27000, 27000, 18000,
    27, 18000, 54000, 9000, 36000, 36000, 18000, 2000, 18000, 18000, 45000, 14400] : List ℕ).sum = 654200

theorem c11_false : ¬ c11 := by
  unfold c11; decide

/-- `zenodorus-on-isometric-figures-v-4` (Pappus V.4, prop. 1). "Let there be two equilateral and equiangular
polygons `ABΓ, ΔEZ`, and let their perimeters be equal, and `ΔEZ` have more angles; I say that `ΔEZ` is greater
than `ABΓ`." -/
def c13 : Prop :=
  ∀ (C₁ C₂ : Pt) (R₁ R₂ ψ₁ ψ₂ : ℝ) (m n : ℕ), 3 ≤ m → m < n → 0 < R₁ → 0 < R₂ →
    regPer C₁ R₁ ψ₁ m = regPer C₂ R₂ ψ₂ n → area (regFig C₁ R₁ ψ₁ m) < area (regFig C₂ R₂ ψ₂ n)

/-- `zenodorus-on-isometric-figures-v-5` (Pappus V.5, prop. 2). "Let again the polygon `ABΓ` be equilateral and
equiangular, having its perimeter equal to the circumference of the circle `ΔEZ`; I say that the circle `ΔEZ` is
greater than the polygon `ABΓ`." -/
def c15 : Prop :=
  ∀ (C O : Pt) (R ψ r : ℝ) (n : ℕ), 3 ≤ n → 0 < R → 0 < r →
    regPer C R ψ n = 2 * π * r → area (regFig C R ψ n) < area (Metric.ball O r)

/-- `zenodorus-on-isometric-figures-v-3` (Pappus V.3). "Of equilateral and equiangular plane figures having an equal
perimeter the one with more angles is always greater, and the circle is greatest of all when it has a perimeter
equal to theirs." -/
def c12 : Prop := c13 ∧ c15

/-- `zenodorus-on-isometric-figures-v-4-lem` (Pappus V.4). "But `AK` has to `KM` a greater ratio than the angle
`AHK` to the angle `MHK` (this is shown in the lemmas to the Sphaerica)." (Right angle at `K`, `M` on `KA`, so
`AK` is the greater.) -/
def c14 : Prop :=
  ∀ A H K M : Pt, H ≠ K → ∠ H K A = π / 2 → Sbtw ℝ K M A →
    ∠ A H K / ∠ M H K < dist A K / dist K M

theorem c14_true : c14 := by
  intro A H K M hHK hang hbt
  have hKA : K ≠ A := hbt.left_ne_right
  obtain ⟨t, ⟨ht0, ht1⟩, hM⟩ := hbt.1
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · subst h; simp at hM; exact absurd hM.symm hbt.2.1
  have ht1' : t < 1 := by
    rcases ht1.lt_or_eq with h | h
    · exact h
    · subst h; simp at hM; exact absurd hM.symm hbt.2.2
  have hAKH : ∠ A K H = π / 2 := by rw [angle_comm]; exact hang
  have hMKH : ∠ M K H = π / 2 := by
    have hrv : t • (A -ᵥ K) = M -ᵥ K := by rw [← hM, AffineMap.lineMap_vsub_left]
    rw [angle_smul_left_of_pos H htpos hrv]; exact hAKH
  have tA := tan_angle_of_angle_eq_pi_div_two hAKH
  have tM := tan_angle_of_angle_eq_pi_div_two hMKH
  have lA := angle_lt_pi_div_two_of_angle_eq_pi_div_two hAKH hHK
  have lM := angle_lt_pi_div_two_of_angle_eq_pi_div_two hMKH hHK
  have hMK : dist M K = t * dist K A := by
    rw [← hM, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos htpos]
  have dAK : 0 < dist A K := dist_pos.2 hKA.symm
  have dHK : 0 < dist H K := dist_pos.2 hHK
  have dMK : 0 < dist M K := by rw [hMK, dist_comm]; positivity
  have hlt : dist M K < dist A K := by rw [hMK, dist_comm K A]; nlinarith
  have pA : 0 < ∠ K H A := by
    rcases (angle_nonneg K H A).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.tan_zero] at tA; exact absurd tA.symm (by positivity)
  have pM : 0 < ∠ K H M := by
    rcases (angle_nonneg K H M).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.tan_zero] at tM; exact absurd tM.symm (by positivity)
  have hba : ∠ K H M < ∠ K H A := by
    have := (Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith, lM⟩ ⟨by linarith, lA⟩).1
      (by rw [tA, tM]; exact div_lt_div_of_pos_right hlt dHK)
    exact this
  have key := ratio_lt_tan pM hba lA
  rw [tA, tM] at key
  rw [angle_comm A H K, angle_comm M H K, dist_comm K M]
  calc ∠ K H A / ∠ K H M < dist A K / dist H K / (dist M K / dist H K) := key
    _ = dist A K / dist M K := by field_simp

/-- `zenodorus-on-isometric-figures-v-5-a` (Pappus V.5). "Since the perimeter of the polygon `ΛMNΞO` is greater
than the circumference of the circle `ΔEZ`, as is assumed by Archimedes in *On the Sphere and Cylinder*, because it
encloses it." -/
def c16 : Prop :=
  ∀ (O : Pt) (r : ℝ) (n : ℕ) (θ : ℕ → ℝ) (W : ℕ → Pt), 0 < r → 3 ≤ n →
    (∀ k < n, θ k < θ (k + 1) ∧ θ (k + 1) < θ k + π) → θ n = θ 0 + 2 * π → W n = W 0 →
    (∀ k < n, O + r • u (θ k) ∈ segment ℝ (W k) (W (k + 1)) ∧
      @inner ℝ _ _ (W k - (O + r • u (θ k))) (r • u (θ k)) = 0 ∧
      @inner ℝ _ _ (W (k + 1) - (O + r • u (θ k))) (r • u (θ k)) = 0) →
    2 * π * r < ∑ k ∈ Finset.range n, dist (W k) (W (k + 1))

theorem c16_true : c16 := by
  intro O r n θ W hr hn hθ hθn hWn hT
  have hun : u (θ n) = u (θ 0) := by simp only [u, hθn, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsplit : ∀ k ∈ Finset.range n, dist (W k) (W (k + 1)) =
      dist (W k) (O + r • u (θ k)) + dist (O + r • u (θ k)) (W (k + 1)) :=
    fun k hk => (dist_add_dist_of_mem_segment (hT k (Finset.mem_range.mp hk)).1).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hshift : ∑ k ∈ Finset.range n, dist (W k) (O + r • u (θ k)) =
      ∑ k ∈ Finset.range n, dist (W (k + 1)) (O + r • u (θ (k + 1))) := by
    have e1 := Finset.sum_range_succ (fun k => dist (W k) (O + r • u (θ k))) n
    have e2 := Finset.sum_range_succ' (fun k => dist (W k) (O + r • u (θ k))) n
    simp only [hWn, hun] at e1
    linarith
  rw [hshift, ← Finset.sum_add_distrib]
  have hlt : ∀ k ∈ Finset.range n, r * (θ (k + 1) - θ k) <
      dist (W (k + 1)) (O + r • u (θ (k + 1))) + dist (O + r • u (θ k)) (W (k + 1)) := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have hB : @inner ℝ _ _ (W (k + 1) - (O + r • u (θ (k + 1)))) (r • u (θ (k + 1))) = 0 := by
      by_cases h : k + 1 < n
      · exact (hT (k + 1) h).2.1
      · have hkn : k + 1 = n := by omega
        rw [hkn, hWn, hun]
        exact (hT 0 (by omega)).2.1
    have := tangents_gt O (W (k + 1)) r (θ k) (θ (k + 1)) hr (hθ k hk).1 (hθ k hk).2
      (hT k hk).2.2 hB
    linarith
  calc 2 * π * r = ∑ k ∈ Finset.range n, r * (θ (k + 1) - θ k) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub, hθn]; ring
    _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hlt

/-- `zenodorus-on-isometric-figures-v-6` (Pappus V.6). "That the rectangle contained by the perimeter of the circle
and the radius is double the circle Archimedes proved, but it will be shown next all the same." -/
def c17 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r → (2 * π * r) * r = 2 * area (Metric.ball O r)

theorem c17_true : c17 := by
  intro O r hr
  rw [area_ball O hr.le]; ring

/-- `zenodorus-on-isometric-figures-v-9` (Pappus V.9). "The circle is greater not only than the regular plane
figures, which are equilateral and equiangular, but also than the unequal-sided and unequal-angled ones, when it has
the same perimeter as they. For it will be shown that of isoperimetric polygonal figures having equally many sides
the greatest is equilateral and equiangular." -/
def c18 : Prop :=
  (∀ (V : ℕ → Pt) (n : ℕ) (R : Set Pt) (O : Pt) (r : ℝ), SPoly V n → PRegion V n R → 0 < r →
    perim V n = 2 * π * r → area R < area (Metric.ball O r)) ∧ MaxRegular

/-- `zenodorus-on-isometric-figures-v-10` (Pappus V.10). "Let `ABΓ` be a triangle having `AB` greater than `BΓ`,
and `E` a straight line less than `AB` and greater than `BΓ`; [to show] that it is possible to construct on `AΓ`
two straight lines such that together they equal `AB, BΓ`, and one of them equals `E`." (`E` is the given segment
`PQ`.) -/
def c19 : Prop :=
  ∀ A B Γ P Q : Pt, AffineIndependent ℝ ![A, B, Γ] → dist B Γ < dist A B →
    dist B Γ < dist P Q → dist P Q < dist A B →
    ∃ Z : Pt, Constructible {A, B, Γ, P, Q} Z ∧ AffineIndependent ℝ ![A, Z, Γ] ∧
      dist A Z + dist Z Γ = dist A B + dist B Γ ∧ (dist A Z = dist P Q ∨ dist Z Γ = dist P Q)

theorem c19_true : c19 := by
  intro A B Γ P Q hT h1 h2 h3
  have hA : Constructible {A, B, Γ, P, Q} A := .of_mem (by simp)
  have hB : Constructible {A, B, Γ, P, Q} B := .of_mem (by simp)
  have hΓ : Constructible {A, B, Γ, P, Q} Γ := .of_mem (by simp)
  have hP : Constructible {A, B, Γ, P, Q} P := .of_mem (by simp)
  have hQ : Constructible {A, B, Γ, P, Q} Q := .of_mem (by simp)
  have hBΓ0 : 0 ≤ dist B Γ := dist_nonneg
  have hAB : A ≠ B := by
    intro h; rw [h, dist_self] at h3; linarith
  have dAB : 0 < dist A B := dist_pos.2 hAB
  have hc := BookI.Prop39to42Aux.cross_ne_zero_of_ai hT
  have hAΓ : A ≠ Γ := by
    intro h; subst h; apply hc; simp only [BookI.Prop39to42Aux.cross]; ring
  -- strict triangle inequalities in `ABΓ`
  have k := key4 A B Γ
  have e : 4 * BookI.Prop39to42Aux.cross (A - B) (Γ - B) ^ 2 =
      (dist A Γ ^ 2 - (dist A B - dist B Γ) ^ 2) * ((dist A B + dist B Γ) ^ 2 - dist A Γ ^ 2) := by
    rw [k, dist_comm Γ A]; ring
  have hpos : 0 < 4 * BookI.Prop39to42Aux.cross (A - B) (Γ - B) ^ 2 := by positivity
  have t1 : dist A Γ ≤ dist A B + dist B Γ := dist_triangle A B Γ
  have t2 : |dist A B - dist Γ B| ≤ dist A Γ := abs_dist_sub_le A Γ B
  rw [dist_comm Γ B] at t2
  have f1 : 0 ≤ (dist A B + dist B Γ) ^ 2 - dist A Γ ^ 2 := by nlinarith [dist_nonneg (x := A) (y := Γ)]
  have f2 : 0 ≤ dist A Γ ^ 2 - (dist A B - dist B Γ) ^ 2 := by
    have := abs_le.1 t2; nlinarith [dist_nonneg (x := A) (y := Γ)]
  rw [e] at hpos
  have g1 : 0 < (dist A B + dist B Γ) ^ 2 - dist A Γ ^ 2 := by
    rcases f1.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  have g2 : 0 < dist A Γ ^ 2 - (dist A B - dist B Γ) ^ 2 := by
    rcases f2.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
  have dAΓ : 0 ≤ dist A Γ := dist_nonneg
  have s1 : dist A Γ < dist A B + dist B Γ := by nlinarith
  have s2 : dist A B - dist B Γ < dist A Γ := by
    by_contra hcon; rw [not_lt] at hcon
    have := pow_le_pow_left₀ dAΓ hcon 2; linarith
  -- the segment `AB + BΓ - E`
  set X : Pt := AffineMap.lineMap A B (1 + dist B Γ / dist A B) with hX
  have hXc : Constructible {A, B, Γ, P, Q} X := by
    refine .lineCircle hA hB hB hΓ hAB (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hX, dist_lineMap_right, show (1 : ℝ) - (1 + dist B Γ / dist A B) = -(dist B Γ / dist A B) by ring,
      norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_comm Γ B]
    field_simp
  obtain ⟨L, hL, hAL⟩ := BookI.Prop20to23Aux.constructible_transfer hA hP hQ
  set Y : Pt := AffineMap.lineMap A B (dist P Q / dist A B) with hY
  have hYc : Constructible {A, B, Γ, P, Q} Y := by
    refine .lineCircle hA hB hA hL hAB (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hY, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by positivity), dist_comm L A, hAL]
    field_simp
  have hYX : dist Y X = dist A B + dist B Γ - dist P Q := by
    rw [hY, hX, dist_lineMap_lineMap, Real.dist_eq,
      abs_of_neg (by
        rw [sub_neg, div_lt_iff₀ dAB,
          show (1 + dist B Γ / dist A B) * dist A B = dist A B + dist B Γ by field_simp]
        linarith)]
    field_simp; ring
  obtain ⟨Z, hZ, hZA, hZΓ⟩ := BookI.Prop20to23Aux.constructible_third_vertex hA hΓ hP hQ hYc hXc hAΓ
    (by rw [hYX]; linarith) (by rw [hYX]; linarith) (by rw [hYX]; linarith)
  rw [dist_comm] at hZA
  rw [hYX] at hZΓ
  refine ⟨Z, hZ, ?_, by rw [hZA, hZΓ]; ring, Or.inl hZA⟩
  apply BookI.Prop39to42Aux.ai_of_cross_ne_zero
  intro h0
  have k2 := key4 A Z Γ
  rw [h0, dist_comm Γ A, hZA, hZΓ] at k2
  have : 0 < (dist A Γ ^ 2 - (2 * dist P Q - (dist A B + dist B Γ)) ^ 2) *
      ((dist A B + dist B Γ) ^ 2 - dist A Γ ^ 2) := by
    apply mul_pos _ g1
    have u1 : 2 * dist P Q - (dist A B + dist B Γ) < dist A Γ := by linarith
    have u2 : -dist A Γ < 2 * dist P Q - (dist A B + dist B Γ) := by linarith
    nlinarith
  nlinarith

/-- `zenodorus-on-isometric-figures-v-11` (Pappus V.11, prop. 5). "Of isoperimetric triangles having the same base
the isosceles is greatest, and the more nearly isosceles is always greater." -/
def c20 : Prop :=
  ∀ B C X Y : Pt, AffineIndependent ℝ ![X, B, C] → AffineIndependent ℝ ![Y, B, C] →
    dist X B + dist X C = dist Y B + dist Y C →
    (dist X B = dist X C → area (convexHull ℝ {Y, B, C}) ≤ area (convexHull ℝ {X, B, C})) ∧
    (|dist X B - dist X C| < |dist Y B - dist Y C| →
      area (convexHull ℝ {Y, B, C}) < area (convexHull ℝ {X, B, C}))

theorem c20_true : c20 := by
  intro B C X Y hX hY hper
  have cY := BookI.Prop39to42Aux.cross_ne_zero_of_ai hY
  have kX := tri_sq X B C
  have kY := tri_sq Y B C
  rw [hper] at kX
  have tY : |dist B Y - dist C Y| ≤ dist B C := abs_dist_sub_le B C Y
  rw [dist_comm B Y, dist_comm C Y] at tY
  have fY : 0 ≤ dist B C ^ 2 - (dist Y B - dist Y C) ^ 2 := by
    have := abs_le.1 tY; nlinarith [dist_nonneg (x := B) (y := C)]
  have pY : 0 < 4 * BookI.Prop39to42Aux.cross (Y - B) (C - B) ^ 2 := by positivity
  rw [kY] at pY
  have gS : 0 < (dist Y B + dist Y C) ^ 2 - dist B C ^ 2 := by
    rcases (lt_or_ge 0 ((dist Y B + dist Y C) ^ 2 - dist B C ^ 2)) with h | h
    · exact h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos fY h]
  have T0 := BookI.Prop39to42Aux.area_T0_pos
  have cmp : ∀ (hle : (dist X B - dist X C) ^ 2 ≤ (dist Y B - dist Y C) ^ 2),
      BookI.Prop39to42Aux.cross (Y - B) (C - B) ^ 2 ≤ BookI.Prop39to42Aux.cross (X - B) (C - B) ^ 2 := by
    intro hle; nlinarith
  constructor
  · intro hiso
    rw [area3, area3]
    apply mul_le_mul_of_nonneg_right _ T0.le
    apply sq_le_sq.1
    apply cmp
    rw [hiso, sub_self]; nlinarith [sq_nonneg (dist Y B - dist Y C)]
  · intro hlt
    rw [area3, area3]
    apply mul_lt_mul_of_pos_right _ T0
    apply sq_lt_sq.1
    have hlt2 : (dist X B - dist X C) ^ 2 < (dist Y B - dist Y C) ^ 2 := sq_lt_sq.2 hlt
    nlinarith

/-- `zenodorus-on-isometric-figures-v-12` (Pappus V.12, prop. 6). "Again let there be two similar right-angled
triangles `ABΓ, ΔEZ` having the angles `Γ, Z` equal; I say that the square on `AΓ, ΔZ` as one line is equal to the
square on `BΓ, EZ` as one and the square on `AB, ΔE` as one." (Right angles at `B`, `E`, as in the proof.) -/
def c21 : Prop :=
  ∀ A B Γ Δ E Z : Pt, AffineIndependent ℝ ![A, B, Γ] → AffineIndependent ℝ ![Δ, E, Z] →
    ∠ A B Γ = π / 2 → ∠ Δ E Z = π / 2 → ∠ B Γ A = ∠ E Z Δ →
    (dist A Γ + dist Δ Z) ^ 2 = (dist B Γ + dist E Z) ^ 2 + (dist A B + dist Δ E) ^ 2

theorem c21_true : c21 := by
  intro A B Γ Δ E Z _ _ h1 h2 h3
  have c1 := cos_angle_mul_dist_of_angle_eq_pi_div_two h1
  have s1 := sin_angle_mul_dist_of_angle_eq_pi_div_two h1
  have c2 := cos_angle_mul_dist_of_angle_eq_pi_div_two h2
  have s2 := sin_angle_mul_dist_of_angle_eq_pi_div_two h2
  rw [h3] at c1 s1
  rw [dist_comm B Γ, dist_comm E Z, ← c1, ← s1, ← c2, ← s2]
  linear_combination (-(dist A Γ + dist Δ Z) ^ 2) * Real.sin_sq_add_cos_sq (∠ E Z Δ)

/-- `zenodorus-on-isometric-figures-v-13` (Pappus V.13, prop. 7). "Similar isosceles triangles together are greater
than isosceles triangles together on the same bases, dissimilar to one another and to the similar ones, but
isoperimetric with them." (Bases `P₁Q₁`, `P₂Q₂`; similar `X₁, X₂`; dissimilar `Y₁, Y₂`.) -/
def c22 : Prop :=
  ∀ P₁ Q₁ P₂ Q₂ X₁ X₂ Y₁ Y₂ : Pt,
    AffineIndependent ℝ ![P₁, X₁, Q₁] → AffineIndependent ℝ ![P₂, X₂, Q₂] →
    AffineIndependent ℝ ![P₁, Y₁, Q₁] → AffineIndependent ℝ ![P₂, Y₂, Q₂] →
    dist P₁ X₁ = dist X₁ Q₁ → dist P₂ X₂ = dist X₂ Q₂ →
    dist P₁ Y₁ = dist Y₁ Q₁ → dist P₂ Y₂ = dist Y₂ Q₂ →
    dist P₁ X₁ / dist P₁ Q₁ = dist P₂ X₂ / dist P₂ Q₂ →
    dist P₁ Y₁ / dist P₁ Q₁ ≠ dist P₂ Y₂ / dist P₂ Q₂ →
    dist P₁ Y₁ / dist P₁ Q₁ ≠ dist P₁ X₁ / dist P₁ Q₁ →
    dist P₂ Y₂ / dist P₂ Q₂ ≠ dist P₂ X₂ / dist P₂ Q₂ →
    dist P₁ X₁ + dist X₁ Q₁ + dist P₁ Q₁ + (dist P₂ X₂ + dist X₂ Q₂ + dist P₂ Q₂) =
      dist P₁ Y₁ + dist Y₁ Q₁ + dist P₁ Q₁ + (dist P₂ Y₂ + dist Y₂ Q₂ + dist P₂ Q₂) →
    area (convexHull ℝ {P₁, Y₁, Q₁}) + area (convexHull ℝ {P₂, Y₂, Q₂}) <
      area (convexHull ℝ {P₁, X₁, Q₁}) + area (convexHull ℝ {P₂, X₂, Q₂})

theorem c22_false : ¬ c22 := by
  intro h
  obtain ⟨a1, d1, d1', b1, r1⟩ := iso_tri (m := 1) (h := 195 / 28) (l := 197 / 28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a2, d2, d2', b2, r2⟩ := iso_tri (m := 2) (h := 195 / 14) (l := 197 / 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a3, d3, d3', b3, r3⟩ := iso_tri (m := 1) (h := 12 / 35) (l := 37 / 35)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a4, d4, d4', b4, r4⟩ := iso_tri (m := 2) (h := 399 / 20) (l := 401 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := h _ _ _ _ _ _ _ _ a1 a2 a3 a4 (by rw [d1, d1']) (by rw [d2, d2']) (by rw [d3, d3'])
    (by rw [d4, d4']) (by rw [d1, b1, d2, b2]; norm_num) (by rw [d3, b3, d4, b4]; norm_num)
    (by rw [d3, b3, d1]; norm_num) (by rw [d4, b4, d2]; norm_num)
    (by rw [d1, d1', b1, d2, d2', b2, d3, d3', d4, d4']; norm_num)
  rw [r1, r2, r3, r4] at this
  have T0 := BookI.Prop39to42Aux.area_T0_pos
  nlinarith

/-- `zenodorus-on-isometric-figures-v-15` (Pappus V.15, prop. 8). "Let there be on unequal bases `AB, ΓΔ` isosceles
triangles `AEB, ΓΔZ`, and let `AE` be equal to `ΓZ`, and `AB` greater than `ΔΓ` (so the triangles are dissimilar);
it is required to construct on `AB, ΓΔ` similar isosceles triangles such that their four sides together equal
`AEB, ΓZΔ` together." (Constructed with straightedge and compass from the six given points.) -/
def c23 : Prop :=
  ∀ A B E Γ Δ Z : Pt, V15 A B E Γ Δ Z →
    ∃ K M : Pt, Constructible {A, B, E, Γ, Δ, Z} K ∧ Constructible {A, B, E, Γ, Δ, Z} M ∧
      AffineIndependent ℝ ![A, K, B] ∧ AffineIndependent ℝ ![Γ, M, Δ] ∧
      dist A K = dist K B ∧ dist Γ M = dist M Δ ∧ dist A K / dist A B = dist Γ M / dist Γ Δ ∧
      dist A K + dist K B + dist Γ M + dist M Δ = dist A E + dist E B + dist Γ Z + dist Z Δ

/-- `zenodorus-on-isometric-figures-v-16` (Pappus V.16). "The triangle `AEB` is sometimes greater than the triangle
`ΓZΔ`, sometimes less, sometimes equal to it." (In the configuration of V.15.) -/
def c24 : Prop :=
  (∃ A B E Γ Δ Z : Pt, V15 A B E Γ Δ Z ∧
      area (convexHull ℝ {Γ, Z, Δ}) < area (convexHull ℝ {A, E, B})) ∧
    (∃ A B E Γ Δ Z : Pt, V15 A B E Γ Δ Z ∧
      area (convexHull ℝ {A, E, B}) < area (convexHull ℝ {Γ, Z, Δ})) ∧
    (∃ A B E Γ Δ Z : Pt, V15 A B E Γ Δ Z ∧
      area (convexHull ℝ {A, E, B}) = area (convexHull ℝ {Γ, Z, Δ}))

theorem c24_true : c24 := by
  have T0 := BookI.Prop39to42Aux.area_T0_pos
  obtain ⟨a48, l48, l48', b48, r48⟩ := iso_tri (m := 24) (h := 7) (l := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a40, l40, l40', b40, r40⟩ := iso_tri (m := 20) (h := 15) (l := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a14, l14, l14', b14, r14⟩ := iso_tri (m := 7) (h := 24) (l := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨_, _, _, _, _, _, ⟨a40, a14, by rw [l40, l40'], by rw [l14, l14'], by rw [l40, l14],
      by rw [b14, b40]; norm_num⟩, by rw [r40, r14]; nlinarith⟩,
    ⟨_, _, _, _, _, _, ⟨a48, a40, by rw [l48, l48'], by rw [l40, l40'], by rw [l48, l40],
      by rw [b40, b48]; norm_num⟩, by rw [r48, r40]; nlinarith⟩,
    ⟨_, _, _, _, _, _, ⟨a48, a14, by rw [l48, l48'], by rw [l14, l14'], by rw [l48, l14],
      by rw [b14, b48]; norm_num⟩, by rw [r48, r14]; ring⟩⟩

/-- `zenodorus-on-isometric-figures-v-18` (Pappus V.18, prop. 9). "These things written beforehand, we shall show
what was proposed, namely that of isoperimetric rectilinear figures having equally many sides the greatest is
equilateral and equiangular." (The rider "and the more nearly equilateral is always greater" has no single
meaning for figures of more than three sides and is not stated.) -/
def c25 : Prop := MaxRegular

end OldestOpen.Listed.r3u24
