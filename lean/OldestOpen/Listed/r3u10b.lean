import Mathlib

/-!
# Listed claims, unit r3u10, half b (Archimedes, On the Sphere and Cylinder I.11 – I.32)

Conventions (Archimedes' objects, stated once here):
* Space is `Hb.E3 := EuclideanSpace ℝ (Fin 3)`, the plane of a single circle `Hb.P2 := EuclideanSpace ℝ (Fin 2)`.
  The volume of a solid is its Lebesgue measure `Hb.vol`. The area of a surface (curved or plane) lying in space
  is its 2-dimensional Hausdorff measure `Hb.sarea` (unnormalised; every claim compares such areas with each other,
  a "circle" being measured as a plane disc lying in space, so the normalising constant plays no part).
* A right (isosceles) cone or right cylinder is given by `Hb.Rnd`: base centre `o`, axis vector `a ≠ 0`, an
  orthonormal pair `e1, e2` perpendicular to `a`, radius `r > 0`. Its base is the disc of radius `r` about `o`
  in the plane of `e1, e2`; the cone has apex `o + a`, the cylinder has its other base at `o + a`. Every right
  cone and right cylinder in space arises so. The "surface" of a cone is its lateral surface without the base;
  its side is the distance from the apex to a point of the base circle; its height is `‖a‖`.
* "A surface is equal to a circle whose radius is ρ": its area equals the area of every plane disc of radius ρ
  (`Hb.disc`). "A solid is equal to a cone with base equal to X and height h": its volume equals that of every
  right cone whose base has area X and whose height is h.
* "A has to B the ratio c : d" for areas and volumes is written `A = (c / d) * B` (for positive magnitudes the
  same as `A / B = c / d`); "duplicate" and "triplicate" ratio are the square and the cube.
* A cone cut by a plane parallel to its base: the plane through the points dividing the sides from the apex in
  the fraction `l ∈ (0,1)`.
* A rhombus of isosceles cones (I.18–I.20): two right cones on the same base circle with apices on opposite sides
  of the base, `o + a` and `o - t • a`, `t > 0`.
* The figures of I.23–I.32: a great circle of the sphere (centre `O`, radius `R`) carries an equilateral polygon
  of `4n` sides with a vertex on the fixed diameter; the figure is the solid traced when the polygon turns about
  that diameter (`Hb.rev`), its surface the surface traced by the perimeter. The polygon's vertices are
  `O + ρ cos(kπ/2n) u + ρ sin(kπ/2n) w` (`u` the unit axis, `w` a unit vector perpendicular to it): `ρ = R` for
  the inscribed figure; `ρ = R / cos(π/4n)` for the circumscribed one (its sides touch the great circle at the
  midpoints of the arcs cut off by the inscribed polygon's sides and it turns about the same diameter, I.28 and
  the proof of I.32). "The lines joining the angles parallel to a line subtending two sides" are the chords from
  vertex `k` to vertex `4n - k`, `1 ≤ k ≤ 2n - 1`.
* I.11: the cylindrical surface between two sides is either of the two parts, the part over an arc from angle
  `φ₁` to `φ₂` of the base circle (`φ₁ < φ₂ < φ₁ + 2π`). I.12: tangents at the ends of the arc meet only on the
  side of the lesser arc; the surface "between the lines" is the part they enclose, over an arc less than a
  semicircle (R8). The point where the tangents at angles `α` and `β` meet is `Hb.Rnd.tmeet`.
* Polygons of the porisms after I.12 (pyramids and prisms in or about a cone or cylinder): any polygon inscribed
  in the base circle (vertices at increasing angles `φ 0 < ... < φ k = φ 0 + 2π`), or any polygon circumscribed
  about it (touching at increasing angles, consecutive ones less than `π` apart, periodic with period `k`).
* I.21–I.22 are plane claims about a circle (`Hb.onC c r θ` is the point at angle `θ`). The height of a segment
  of a circle is the distance from the midpoint of its arc to the midpoint of its base.
-/

namespace OldestOpen.Listed.r3u10

open Real MeasureTheory

namespace Hb

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean plane. -/
abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-- Volume of a solid (Lebesgue measure). -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- Area of a surface in space (2-dimensional Hausdorff measure). -/
noncomputable def sarea (s : Set E3) : ℝ := (Measure.hausdorffMeasure (2 : ℝ) s).toReal

/-- A plane disc in space: centre `c`, normal `v`, radius `ρ`. -/
def disc (c v : E3) (ρ : ℝ) : Set E3 := {p | inner ℝ (p - c) v = 0 ∧ dist p c ≤ ρ}

/-- A right cone or cylinder: base centre, axis vector, orthonormal base directions, radius. -/
structure Rnd where
  o : E3
  a : E3
  e1 : E3
  e2 : E3
  r : ℝ

/-- Non-degeneracy. -/
def Rnd.Valid (K : Rnd) : Prop :=
  K.a ≠ 0 ∧ ‖K.e1‖ = 1 ∧ ‖K.e2‖ = 1 ∧ inner ℝ K.e1 K.e2 = 0 ∧ inner ℝ K.e1 K.a = 0 ∧
    inner ℝ K.e2 K.a = 0 ∧ 0 < K.r

/-- The point at angle `φ` of the base circle. -/
noncomputable def Rnd.circ (K : Rnd) (φ : ℝ) : E3 := K.o + (K.r * cos φ) • K.e1 + (K.r * sin φ) • K.e2

/-- The base disc. -/
def Rnd.base (K : Rnd) : Set E3 :=
  {p | ∃ x y : ℝ, x ^ 2 + y ^ 2 ≤ K.r ^ 2 ∧ p = K.o + x • K.e1 + y • K.e2}

/-- The apex of the cone. -/
def Rnd.apex (K : Rnd) : E3 := K.o + K.a

/-- The height (of cone or cylinder). -/
noncomputable def Rnd.height (K : Rnd) : ℝ := ‖K.a‖

/-- The cone over a set with a given apex. -/
def coneOver (v : E3) (B : Set E3) : Set E3 := convexHull ℝ (insert v B)

/-- The solid cone. -/
def Rnd.cone (K : Rnd) : Set E3 := coneOver K.apex K.base

/-- The lateral surface of the cone. -/
def Rnd.coneLat (K : Rnd) : Set E3 :=
  {p | ∃ φ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ p = K.apex + s • (K.circ φ - K.apex)}

/-- The side of the cone. -/
noncomputable def Rnd.side (K : Rnd) : ℝ := dist K.apex (K.circ 0)

/-- The perpendicular from a point `X` to a side of the cone. -/
noncomputable def Rnd.perp (K : Rnd) (X : E3) : ℝ :=
  Metric.infDist X (affineSpan ℝ {K.apex, K.circ 0} : Set E3)

/-- Point at angle `φ` of the section circle at fraction `l` from the apex. -/
noncomputable def Rnd.secPt (K : Rnd) (l φ : ℝ) : E3 := K.apex + l • (K.circ φ - K.apex)

/-- Centre of that section circle. -/
noncomputable def Rnd.secCtr (K : Rnd) (l : ℝ) : E3 := K.apex + l • (K.o - K.apex)

/-- The section disc. -/
def Rnd.secDisc (K : Rnd) (l : ℝ) : Set E3 := (fun p => K.apex + l • (p - K.apex)) '' K.base

/-- The cone's surface between the section plane at fraction `l` and the base. -/
def Rnd.frustLat (K : Rnd) (l : ℝ) : Set E3 :=
  {p | ∃ φ s : ℝ, s ∈ Set.Icc l 1 ∧ p = K.apex + s • (K.circ φ - K.apex)}

/-- The cone on the same base with apex `o - t • a` (the other cone of a rhombus). -/
def Rnd.opp (K : Rnd) (t : ℝ) : Rnd := ⟨K.o, (-t) • K.a, K.e1, K.e2, K.r⟩

/-- Lateral surface of the cylinder. -/
def Rnd.cylLat (K : Rnd) : Set E3 :=
  {p | ∃ φ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ p = K.circ φ + s • K.a}

/-- The part of the cylinder surface over the arc from `φ₁` to `φ₂`. -/
def Rnd.cylPiece (K : Rnd) (φ₁ φ₂ : ℝ) : Set E3 :=
  {p | ∃ φ s : ℝ, φ ∈ Set.Icc φ₁ φ₂ ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧ p = K.circ φ + s • K.a}

/-- Where the tangents to the base circle at angles `α`, `β` meet. -/
noncomputable def Rnd.tmeet (K : Rnd) (α β : ℝ) : E3 :=
  K.o + (K.r / cos ((β - α) / 2) * cos ((α + β) / 2)) • K.e1 +
    (K.r / cos ((β - α) / 2) * sin ((α + β) / 2)) • K.e2

/-- The parallelogram on `X Y` with the side `a`. -/
def rect (X Y a : E3) : Set E3 := convexHull ℝ {X, Y, Y + a, X + a}

/-- An orthonormal pair (axis `u`, direction `w` in the plane of the great circle). -/
def Frame (u w : E3) : Prop := ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ u w = 0

/-- Vertex `k` of the `4n`-gon of circumradius `ρ` in the plane of `u, w`, vertex `0` on the axis. -/
noncomputable def vtx (O u w : E3) (ρ : ℝ) (n k : ℕ) : E3 :=
  O + (ρ * cos ((k : ℝ) * π / (2 * (n : ℝ)))) • u + (ρ * sin ((k : ℝ) * π / (2 * (n : ℝ)))) • w

/-- The polygon (region). -/
noncomputable def polyRegion (O u w : E3) (ρ : ℝ) (n : ℕ) : Set E3 := convexHull ℝ (vtx O u w ρ n '' Set.Iio (4 * n))

/-- The polygon's perimeter. -/
noncomputable def polyPerim (O u w : E3) (ρ : ℝ) (n : ℕ) : Set E3 :=
  ⋃ k ∈ Set.Iio (4 * n), segment ℝ (vtx O u w ρ n k) (vtx O u w ρ n (k + 1))

/-- The sum of the chords from vertex `k` to vertex `4n - k`. -/
noncomputable def chordSum (O u w : E3) (ρ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 (2 * n), dist (vtx O u w ρ n k) (vtx O u w ρ n (4 * n - k))

/-- Circumradius of the circumscribed `4n`-gon. -/
noncomputable def cr (R : ℝ) (n : ℕ) : ℝ := R / cos (π / (4 * (n : ℝ)))

/-- Coordinate along the axis. -/
noncomputable def ax (O u p : E3) : ℝ := inner ℝ (p - O) u

/-- Component perpendicular to the axis. -/
noncomputable def radial (O u p : E3) : E3 := (p - O) - (ax O u p) • u

/-- The solid or surface traced by `S` turning about the axis through `O` along `u`. -/
def rev (O u : E3) (S : Set E3) : Set E3 :=
  {p | ∃ q ∈ S, ax O u p = ax O u q ∧ ‖radial O u p‖ = ‖radial O u q‖}

/-- The point at angle `θ` of the circle of centre `c`, radius `r`. -/
noncomputable def onC (c : P2) (r θ : ℝ) : P2 := !₂[c 0 + r * cos θ, c 1 + r * sin θ]

/-- Vertex number `j` of a polygon with equal sides subtending angle `x`, starting at angle `θ`. -/
noncomputable def rv (c : P2) (r θ x j : ℝ) : P2 := onC c r (θ + j * x)

lemma onC0 (c : P2) (r θ : ℝ) : onC c r θ 0 = c 0 + r * cos θ := by simp [onC]
lemma onC1 (c : P2) (r θ : ℝ) : onC c r θ 1 = c 1 + r * sin θ := by simp [onC]

lemma dist_onC0 (c : P2) (r a b : ℝ) (hr : 0 ≤ r) :
    dist (onC c r a) (onC c r b) = r * √(2 - 2 * cos (b - a)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, onC0, onC0, onC1, onC1]
  have h : (c 0 + r * cos a - (c 0 + r * cos b)) ^ 2 + (c 1 + r * sin a - (c 1 + r * sin b)) ^ 2
      = r ^ 2 * (2 - 2 * cos (b - a)) := by
    rw [cos_sub]
    linear_combination r ^ 2 * sin_sq_add_cos_sq a + r ^ 2 * sin_sq_add_cos_sq b
  rw [Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

lemma dist_onC (c : P2) (r a b : ℝ) (hr : 0 ≤ r) :
    dist (onC c r a) (onC c r b) = 2 * r * |sin ((b - a) / 2)| := by
  rw [dist_onC0 c r a b hr]
  have h := cos_two_mul ((b - a) / 2)
  rw [show 2 * ((b - a) / 2) = b - a by ring] at h
  have h2 : 2 - 2 * cos (b - a) = (2 * sin ((b - a) / 2)) ^ 2 := by
    rw [h]; linear_combination (-4) * sin_sq_add_cos_sq ((b - a) / 2)
  rw [h2, Real.sqrt_sq_eq_abs, abs_mul, abs_two]; ring

lemma dist_mid (c : P2) (r θ y : ℝ) (hr : 0 ≤ r) :
    dist (onC c r θ) (midpoint ℝ (onC c r (θ + y)) (onC c r (θ - y))) = r * (1 - cos y) := by
  have h0 : 0 ≤ r * (1 - cos y) := mul_nonneg hr (by linarith [cos_le_one y])
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq h0]
  congr 1
  simp only [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, onC0, onC1,
    Real.dist_eq, sq_abs, invOf_eq_inv, cos_add, cos_sub, sin_add, sin_sub]
  linear_combination (r ^ 2 * (1 - cos y) ^ 2) * sin_sq_add_cos_sq θ

lemma tele (x : ℝ) (m : ℕ) :
    2 * sin (x / 2) * ∑ k ∈ Finset.range m, sin (((k : ℝ) + 1) * x) =
      cos (x / 2) - cos (((m : ℝ) + 1 / 2) * x) := by
  induction m with
  | zero => simp; ring_nf
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih,
      show ((m : ℝ) + 1 / 2) * x = ((m : ℝ) + 1) * x - x / 2 by ring,
      show (((m + 1 : ℕ) : ℝ) + 1 / 2) * x = ((m : ℝ) + 1) * x + x / 2 by push_cast; ring,
      cos_sub, cos_add]
    ring

lemma hom_sub (O p : E3) (k : ℝ) : AffineMap.homothety O k p - O = k • (p - O) := by
  rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

lemma ax_hom (O u p : E3) (k : ℝ) : ax O u (AffineMap.homothety O k p) = k * ax O u p := by
  rw [ax, ax, hom_sub, real_inner_smul_left]

lemma radial_hom (O u p : E3) (k : ℝ) :
    radial O u (AffineMap.homothety O k p) = k • radial O u p := by
  simp only [radial, hom_sub, ax_hom]
  module

lemma rev_hom (O u : E3) (S : Set E3) {k : ℝ} (hk : 0 < k) :
    rev O u (AffineMap.homothety O k '' S) = AffineMap.homothety O k '' rev O u S := by
  ext p
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, h1, h2⟩
    refine ⟨AffineMap.homothety O k⁻¹ p, ⟨q, hq, ?_, ?_⟩, ?_⟩
    · rw [ax_hom, h1, ax_hom, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    · rw [radial_hom, norm_smul, h2, radial_hom, norm_smul, ← mul_assoc, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), abs_of_pos hk, inv_mul_cancel₀ hk.ne', one_mul]
    · rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ hk.ne', AffineMap.homothety_one,
        AffineMap.id_apply]
  · rintro ⟨p', ⟨q, hq, h1, h2⟩, rfl⟩
    refine ⟨AffineMap.homothety O k q, ⟨q, hq, rfl⟩, ?_, ?_⟩
    · rw [ax_hom, ax_hom, h1]
    · rw [radial_hom, radial_hom, norm_smul, norm_smul, h2]

lemma vtx_hom (O u w : E3) (ρ k : ℝ) (n i : ℕ) :
    vtx O u w (k * ρ) n i = AffineMap.homothety O k (vtx O u w ρ n i) := by
  rw [AffineMap.homothety_apply]
  simp only [vtx, vsub_eq_sub, vadd_eq_add]
  module

lemma perim_hom (O u w : E3) (ρ k : ℝ) (n : ℕ) :
    polyPerim O u w (k * ρ) n = AffineMap.homothety O k '' polyPerim O u w ρ n := by
  simp only [polyPerim, Set.image_iUnion₂, image_segment ℝ, vtx_hom]

lemma region_hom (O u w : E3) (ρ k : ℝ) (n : ℕ) :
    polyRegion O u w (k * ρ) n = AffineMap.homothety O k '' polyRegion O u w ρ n := by
  have hf : vtx O u w (k * ρ) n = AffineMap.homothety O k ∘ vtx O u w ρ n :=
    funext fun i => vtx_hom O u w ρ k n i
  rw [polyRegion, polyRegion, hf, Set.image_comp, AffineMap.image_convexHull]

lemma sarea_hom (O : E3) (S : Set E3) {k : ℝ} (hk : 0 < k) :
    sarea (AffineMap.homothety O k '' S) = k ^ 2 * sarea S := by
  rw [sarea, sarea, hausdorffMeasure_homothety_image (by norm_num : (0 : ℝ) ≤ 2) O hk.ne' S,
    ENNReal.toReal_smul, NNReal.smul_def, NNReal.coe_rpow, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos hk, Real.rpow_two, smul_eq_mul]

lemma vol_hom (O : E3) (S : Set E3) {k : ℝ} (hk : 0 < k) :
    vol (AffineMap.homothety O k '' S) = k ^ 3 * vol S := by
  rw [vol, vol, Measure.addHaar_image_homothety, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), finrank_euclideanSpace_fin, abs_of_pos (pow_pos hk 3)]

lemma dist_hom (O a b : E3) {k : ℝ} (hk : 0 < k) :
    dist (AffineMap.homothety O k a) (AffineMap.homothety O k b) = k * dist a b := by
  have h : AffineMap.homothety O k a - AffineMap.homothety O k b = k • (a - b) := by
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos hk]

lemma side_pos (O u w : E3) (ρ : ℝ) (n : ℕ) (hf : Frame u w) (hρ : 0 < ρ) (hn : 1 ≤ n) :
    0 < dist (vtx O u w ρ n 0) (vtx O u w ρ n 1) := by
  obtain ⟨_, hw, huw⟩ := hf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hin : inner ℝ (vtx O u w ρ n 1 - vtx O u w ρ n 0) w = ρ * sin (π / (2 * n)) := by
    simp [vtx, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw,
      huw]
  have hs : 0 < sin (π / (2 * n)) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [pi_pos]
  rw [dist_pos]
  intro h
  rw [h, sub_self, inner_zero_left] at hin
  nlinarith [mul_pos hρ hs]

end Hb

open Hb

/-- `archimedes-on-the-sphere-and-cylinder-i-11`: For every right cylinder and every arc of its base circle (less than the whole circle), the area of the part of the lateral surface over the arc is greater than the area of the rectangle formed by the two sides at the ends of the arc and the chords joining their ends. -/
def c26 : Prop :=
  ∀ (K : Rnd) (φ₁ φ₂ : ℝ), K.Valid → φ₁ < φ₂ → φ₂ < φ₁ + 2 * π →
    sarea (rect (K.circ φ₁) (K.circ φ₂) K.a) < sarea (K.cylPiece φ₁ φ₂)

/-- `archimedes-on-the-sphere-and-cylinder-i-12`: For every right cylinder and every arc of its base circle less than a semicircle, the area of the lateral surface over the arc is less than the sum of the areas of the two rectangles on the tangent segments from the arc's ends to the point where the tangents meet, with the cylinder's side. -/
def c27 : Prop :=
  ∀ (K : Rnd) (φ₁ φ₂ : ℝ), K.Valid → φ₁ < φ₂ → φ₂ < φ₁ + π →
    sarea (K.cylPiece φ₁ φ₂) <
      sarea (rect (K.circ φ₁) (K.tmeet φ₁ φ₂) K.a) + sarea (rect (K.tmeet φ₁ φ₂) (K.circ φ₂) K.a)

/-- `archimedes-on-the-sphere-and-cylinder-i-12-cor1`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-12-cor1** (porism). "If a pyramid is inscribed in an isosceles cone, the surface of the pyramid without the base is less than the conical surface ...; and if a pyramid is circumscribed about an isosceles cone, the surface of the pyramid without the base is greater than the surface of the cone without the base." -/
def c28 : Prop :=
  (∀ (K : Rnd) (k : ℕ) (φ : ℕ → ℝ), K.Valid → 3 ≤ k → (∀ i < k, φ i < φ (i + 1)) →
      φ k = φ 0 + 2 * π →
      sarea (⋃ i ∈ Finset.range k, convexHull ℝ {K.apex, K.circ (φ i), K.circ (φ (i + 1))}) <
        sarea K.coneLat) ∧
  (∀ (K : Rnd) (k : ℕ) (φ : ℕ → ℝ), K.Valid → 3 ≤ k → (∀ i, φ i < φ (i + 1)) →
      (∀ i, φ (i + 1) < φ i + π) → (∀ i, φ (i + k) = φ i + 2 * π) →
      sarea K.coneLat <
        sarea (⋃ i ∈ Finset.range k, convexHull ℝ {K.apex, K.tmeet (φ i) (φ (i + 1)),
          K.tmeet (φ (i + 1)) (φ (i + 2))}))

/-- `archimedes-on-the-sphere-and-cylinder-i-12-cor2`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-12-cor2** (porism). "If a prism is inscribed in a right cylinder, the surface of the prism made up of the parallelograms is less than the surface of the cylinder without the base ...; and if a prism is circumscribed about a right cylinder, the surface of the prism made up of the parallelograms is greater than the surface of the cylinder without the base." -/
def c29 : Prop :=
  (∀ (K : Rnd) (k : ℕ) (φ : ℕ → ℝ), K.Valid → 3 ≤ k → (∀ i < k, φ i < φ (i + 1)) →
      φ k = φ 0 + 2 * π →
      sarea (⋃ i ∈ Finset.range k, rect (K.circ (φ i)) (K.circ (φ (i + 1))) K.a) < sarea K.cylLat) ∧
  (∀ (K : Rnd) (k : ℕ) (φ : ℕ → ℝ), K.Valid → 3 ≤ k → (∀ i, φ i < φ (i + 1)) →
      (∀ i, φ (i + 1) < φ i + π) → (∀ i, φ (i + k) = φ i + 2 * π) →
      sarea K.cylLat <
        sarea (⋃ i ∈ Finset.range k, rect (K.tmeet (φ i) (φ (i + 1))) (K.tmeet (φ (i + 1)) (φ (i + 2))) K.a))

/-- `archimedes-on-the-sphere-and-cylinder-i-13`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-13** (I.13). "The surface of any right cylinder without the base is equal to a circle whose radius is a mean proportional between the side of the cylinder and the diameter of the base of the cylinder." -/
def c30 : Prop :=
  ∀ (K : Rnd) (c v : E3), K.Valid → v ≠ 0 →
    sarea K.cylLat = sarea (disc c v √(K.height * (2 * K.r)))

/-- `archimedes-on-the-sphere-and-cylinder-i-14`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-14** (I.14). "The surface of any isosceles cone without the base is equal to a circle whose radius is a mean proportional between the side of the cone and the radius of the circle which is the base of the cone." -/
def c31 : Prop :=
  ∀ (K : Rnd) (c v : E3), K.Valid → v ≠ 0 → sarea K.coneLat = sarea (disc c v √(K.side * K.r))

/-- `archimedes-on-the-sphere-and-cylinder-i-15`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-15** (I.15). "The surface of any isosceles cone has to its base the same ratio as the side of the cone to the radius of the base of the cone." -/
def c32 : Prop :=
  ∀ K : Rnd, K.Valid → sarea K.coneLat = K.side / K.r * sarea K.base

/-- `archimedes-on-the-sphere-and-cylinder-i-16`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-16** (I.16). "If an isosceles cone is cut by a plane parallel to the base, the surface between the parallel planes is equal to a circle whose radius is a mean proportional between the side of the cone between the parallel planes and the line equal to both the radii of the circles in the parallel planes." -/
def c33 : Prop :=
  ∀ (K : Rnd) (l : ℝ) (c v : E3), K.Valid → 0 < l → l < 1 → v ≠ 0 →
    sarea (K.frustLat l) =
      sarea (disc c v √(dist (K.secPt l 0) (K.circ 0) * (K.r + dist (K.secCtr l) (K.secPt l 0))))

/-- `archimedes-on-the-sphere-and-cylinder-i-17`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-17** (I.17). "If there are two isosceles cones, and the surface of the one cone is equal to the base of the other, and the perpendicular drawn from the centre of the base to the side of the cone is equal to the height, the cones will be equal." (As in the proof: the base of `K₁` equals the surface of `K₂`, the perpendicular from the centre of `K₂`'s base to its side equals the height of `K₁`.) -/
def c34 : Prop :=
  ∀ K₁ K₂ : Rnd, K₁.Valid → K₂.Valid → sarea K₁.base = sarea K₂.coneLat → K₁.height = K₂.perp K₂.o →
    vol K₁.cone = vol K₂.cone

/-- `archimedes-on-the-sphere-and-cylinder-i-18`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-18** (I.18). "To any rhombus composed of isosceles cones is equal the cone having its base equal to the surface of one of the cones containing the rhombus, and its height equal to the perpendicular drawn from the vertex of the other cone to one side of the first cone." -/
def c35 : Prop :=
  ∀ (K : Rnd) (t : ℝ) (K' : Rnd), K.Valid → 0 < t → K'.Valid →
    sarea K'.base = sarea K.coneLat → K'.height = K.perp (K.opp t).apex →
    vol (K.cone ∪ (K.opp t).cone) = vol K'.cone

/-- `archimedes-on-the-sphere-and-cylinder-i-19`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-19** (I.19). "If an isosceles cone is cut by a plane parallel to the base, and on the resulting circle a cone is described having as vertex the centre of the base, and the resulting rhombus is taken away from the whole cone, to the remainder will be equal the cone having its base equal to the surface of the cone between the parallel planes, and its height equal to the perpendicular drawn from the centre of the base to one side of the cone." -/
def c36 : Prop :=
  ∀ (K : Rnd) (l : ℝ) (K' : Rnd), K.Valid → 0 < l → l < 1 → K'.Valid →
    sarea K'.base = sarea (K.frustLat l) → K'.height = K.perp K.o →
    vol (K.cone \ (coneOver K.apex (K.secDisc l) ∪ coneOver K.o (K.secDisc l))) = vol K'.cone

/-- `archimedes-on-the-sphere-and-cylinder-i-20`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-20** (I.20). "If one of the cones of a rhombus composed of isosceles cones is cut by a plane parallel to the base, and on the resulting circle a cone is described having the same vertex as the other cone, and the resulting rhombus is taken away from the whole rhombus, to the remainder will be equal the cone having its base equal to the surface of the cone between the parallel planes, and its height equal to the perpendicular drawn from the vertex of the other cone to the side of the first cone." -/
def c37 : Prop :=
  ∀ (K : Rnd) (t l : ℝ) (K' : Rnd), K.Valid → 0 < t → 0 < l → l < 1 → K'.Valid →
    sarea K'.base = sarea (K.frustLat l) → K'.height = K.perp (K.opp t).apex →
    vol ((K.cone ∪ (K.opp t).cone) \
        (coneOver K.apex (K.secDisc l) ∪ coneOver (K.opp t).apex (K.secDisc l))) = vol K'.cone

/-- `archimedes-on-the-sphere-and-cylinder-i-21`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-21** (I.21). "If an even-sided and equilateral polygon is inscribed in a circle, and straight lines are drawn joining the angles of the polygon so as to be parallel to any one of the lines subtending two sides of the polygon, all the joining lines have to the diameter of the circle the same ratio as the line subtending the sides fewer by one than half has to the side of the polygon." (Polygon of `2n` sides, vertex `j` at angle `θ + jπ/n`; diameter from vertex `0` to vertex `n`; the joining lines from vertex `k` to vertex `2n - k`, `1 ≤ k ≤ n - 1`.) -/
def c38 : Prop :=
  ∀ (c : P2) (r θ : ℝ) (n : ℕ), 0 < r → 2 ≤ n →
    (∑ k ∈ Finset.Ico 1 n, dist (rv c r θ (π / n) k) (rv c r θ (π / n) (2 * (n : ℝ) - k))) /
        dist (rv c r θ (π / n) 0) (rv c r θ (π / n) n) =
      dist (rv c r θ (π / n) n) (rv c r θ (π / n) 1) / dist (rv c r θ (π / n) 1) (rv c r θ (π / n) 0)

/-- `archimedes-on-the-sphere-and-cylinder-i-22`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-22** (I.22). "If a polygon is inscribed in a segment of a circle having its sides, apart from the base, equal and even in number, and straight lines are drawn parallel to the base of the segment joining the sides of the polygon, all the lines drawn together with half the base have to the height of the segment the same ratio as the line joined from the diameter of the circle to the side of the polygon has to the side of the polygon." (Vertices `j = -m, ..., m` at angles `θ + jβ`, the base joining the vertices `±m`, `mβ < π`; the diameter through the middle vertex `0`.) -/
def c39 : Prop :=
  ∀ (c : P2) (r θ β : ℝ) (m : ℕ), 0 < r → 1 ≤ m → 0 < β → (m : ℝ) * β < π →
    (∑ j ∈ Finset.Ico 1 m, dist (rv c r θ β j) (rv c r θ β (-(j : ℝ))) +
        dist (rv c r θ β m) (rv c r θ β (-(m : ℝ))) / 2) /
      dist (rv c r θ β 0) (midpoint ℝ (rv c r θ β m) (rv c r θ β (-(m : ℝ)))) =
    dist (onC c r (θ + π)) (rv c r θ β 1) / dist (rv c r θ β 1) (rv c r θ β 0)

/-- `archimedes-on-the-sphere-and-cylinder-i-23`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-23** (I.23). "Let there be a great circle ΑΒΓΔ in a sphere, and let an equilateral polygon be inscribed in it, the number of its sides measured by four ... the whole surface of the figure inscribed in the sphere is less than the surface of the sphere." -/
def c40 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ), Frame u w → 0 < R → 1 ≤ n →
    sarea (rev O u (polyPerim O u w R n)) < sarea (Metric.sphere O R)

/-- `archimedes-on-the-sphere-and-cylinder-i-24`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-24** (I.24). "The surface of the figure inscribed in the sphere is equal to a circle the square of whose radius is equal to the rectangle contained by the side of the figure and the line equal to all the lines joining the sides of the polygon, being parallel to the line subtending two sides of the polygon." -/
def c41 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (c v : E3), Frame u w → 0 < R → 1 ≤ n → v ≠ 0 →
    sarea (rev O u (polyPerim O u w R n)) =
      sarea (disc c v √(dist (vtx O u w R n 0) (vtx O u w R n 1) * chordSum O u w R n))

/-- `archimedes-on-the-sphere-and-cylinder-i-25`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-25** (I.25). "The surface of the figure inscribed in the sphere, contained by the conical surfaces, is less than four times the greatest of the circles in the sphere." -/
def c42 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (v : E3), Frame u w → 0 < R → 1 ≤ n → v ≠ 0 →
    sarea (rev O u (polyPerim O u w R n)) < 4 * sarea (disc O v R)

/-- `archimedes-on-the-sphere-and-cylinder-i-26`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-26** (I.26). "To the figure inscribed in the sphere, contained by the conical surfaces, is equal a cone having as base the circle equal to the surface of the figure inscribed in the sphere, and height equal to the perpendicular drawn from the centre of the sphere to one side of the polygon." -/
def c43 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (K : Rnd), Frame u w → 0 < R → 1 ≤ n → K.Valid →
    sarea K.base = sarea (rev O u (polyPerim O u w R n)) →
    K.height = Metric.infDist O (affineSpan ℝ {vtx O u w R n 0, vtx O u w R n 1} : Set E3) →
    vol (rev O u (polyRegion O u w R n)) = vol K.cone

/-- `archimedes-on-the-sphere-and-cylinder-i-27`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-27** (I.27). "The figure inscribed in the sphere, contained by the conical surfaces, is less than four times the cone having its base equal to the greatest of the circles in the sphere and its height equal to the radius of the sphere." -/
def c44 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (v : E3) (K : Rnd), Frame u w → 0 < R → 1 ≤ n → v ≠ 0 → K.Valid →
    sarea K.base = sarea (disc O v R) → K.height = R →
    vol (rev O u (polyRegion O u w R n)) < 4 * vol K.cone

/-- `archimedes-on-the-sphere-and-cylinder-i-28`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-28** (I.28). "Let there be a great circle ΑΒΓΔ in a sphere, and about it let an equilateral and equiangular polygon be circumscribed, the number of its sides measured by four ... the whole surface of the sphere is less than the surface of the figure circumscribed about it." -/
def c45 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ), Frame u w → 0 < R → 1 ≤ n →
    sarea (Metric.sphere O R) < sarea (rev O u (polyPerim O u w (cr R n) n))

/-- `archimedes-on-the-sphere-and-cylinder-i-29`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-29** (I.29). "To the surface of the figure circumscribed about the sphere is equal a circle the square of whose radius is equal to the rectangle contained by one side of the polygon and the line equal to all the lines joining the angles of the polygon, being parallel to some one of the lines subtending two sides of the polygon." -/
def c46 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (c v : E3), Frame u w → 0 < R → 1 ≤ n → v ≠ 0 →
    sarea (rev O u (polyPerim O u w (cr R n) n)) =
      sarea (disc c v √(dist (vtx O u w (cr R n) n 0) (vtx O u w (cr R n) n 1) * chordSum O u w (cr R n) n))

/-- `archimedes-on-the-sphere-and-cylinder-i-30`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-30** (I.30). "The surface of the figure circumscribed about the sphere is greater than four times the greatest of the circles in the sphere." -/
def c47 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (v : E3), Frame u w → 0 < R → 1 ≤ n → v ≠ 0 →
    4 * sarea (disc O v R) < sarea (rev O u (polyPerim O u w (cr R n) n))

/-- `archimedes-on-the-sphere-and-cylinder-i-31`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-31** (I.31). "To the figure circumscribed about the lesser sphere is equal a cone having as base the circle equal to the surface of the figure, and height equal to the radius of the sphere." -/
def c48 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (K : Rnd), Frame u w → 0 < R → 1 ≤ n → K.Valid →
    sarea K.base = sarea (rev O u (polyPerim O u w (cr R n) n)) → K.height = R →
    vol (rev O u (polyRegion O u w (cr R n) n)) = vol K.cone

/-- `archimedes-on-the-sphere-and-cylinder-i-31-cor`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-31-cor** (porism). "From this it is clear that the figure circumscribed about the lesser sphere is greater than four times the cone having as base the greatest of the circles in the sphere and as height the radius of the sphere." -/
def c49 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ) (v : E3) (K : Rnd), Frame u w → 0 < R → 1 ≤ n → v ≠ 0 → K.Valid →
    sarea K.base = sarea (disc O v R) → K.height = R →
    4 * vol K.cone < vol (rev O u (polyRegion O u w (cr R n) n))

/-- `archimedes-on-the-sphere-and-cylinder-i-32`: States, in its Lean encoding: **archimedes-on-the-sphere-and-cylinder-i-32** (I.32). "If there is a figure inscribed in a sphere and another circumscribed, constructed in the same way as before from similar polygons, the surface of the circumscribed figure has to the surface of the inscribed figure the ratio duplicate of that which the side of the polygon circumscribed about the great circle has to the side of the polygon inscribed in the same circle, and the circumscribed figure itself has to the figure the ratio triplicate of the same ratio." -/
def c50 : Prop :=
  ∀ (O u w : E3) (R : ℝ) (n : ℕ), Frame u w → 0 < R → 1 ≤ n →
    sarea (rev O u (polyPerim O u w (cr R n) n)) =
        (dist (vtx O u w (cr R n) n 0) (vtx O u w (cr R n) n 1) / dist (vtx O u w R n 0) (vtx O u w R n 1)) ^ 2 *
          sarea (rev O u (polyPerim O u w R n)) ∧
      vol (rev O u (polyRegion O u w (cr R n) n)) =
        (dist (vtx O u w (cr R n) n 0) (vtx O u w (cr R n) n 1) / dist (vtx O u w R n 0) (vtx O u w R n 1)) ^ 3 *
          vol (rev O u (polyRegion O u w R n))

theorem c38_true : c38 := by
  intro c r θ n hr hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set x := π / n with hxdef
  have hx0 : 0 < x := div_pos pi_pos hn0
  have hnx : (n : ℝ) * x = π := by rw [hxdef]; field_simp
  have hx2 : x / 2 < π / 2 := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : x ≤ π / 2 := by
      rw [hxdef, div_le_div_iff₀ hn0 two_pos]; nlinarith [pi_pos]
    linarith
  have hsx : 0 < sin (x / 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hcx : 0 < cos (x / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hx2⟩
  have d0n : dist (rv c r θ x 0) (rv c r θ x n) = 2 * r := by
    rw [rv, rv, dist_onC _ _ _ _ hr.le, show (θ + n * x - (θ + 0 * x)) / 2 = π / 2 by rw [hnx]; ring,
      sin_pi_div_two, abs_one, mul_one]
  have dn1 : dist (rv c r θ x n) (rv c r θ x 1) = 2 * r * cos (x / 2) := by
    rw [rv, rv, dist_onC _ _ _ _ hr.le,
      show (θ + 1 * x - (θ + n * x)) / 2 = -(π / 2 - x / 2) by rw [hnx]; ring,
      sin_neg, sin_pi_div_two_sub, abs_neg, abs_of_pos hcx]
  have d10 : dist (rv c r θ x 1) (rv c r θ x 0) = 2 * r * sin (x / 2) := by
    rw [rv, rv, dist_onC _ _ _ _ hr.le, show (θ + 0 * x - (θ + 1 * x)) / 2 = -(x / 2) by ring,
      sin_neg, abs_neg, abs_of_pos hsx]
  have hs : ∑ k ∈ Finset.Ico 1 n, dist (rv c r θ x k) (rv c r θ x (2 * (n : ℝ) - k)) =
      2 * r * ∑ k ∈ Finset.range (n - 1), sin (((k : ℝ) + 1) * x) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk2 : ((k : ℝ) + 1) < n := by
      have : k + 1 < n := by omega
      exact_mod_cast this
    rw [rv, rv, dist_onC _ _ _ _ hr.le,
      show (θ + (2 * (n : ℝ) - ((1 + k : ℕ) : ℝ)) * x - (θ + ((1 + k : ℕ) : ℝ) * x)) / 2 =
        π - ((k : ℝ) + 1) * x by push_cast; rw [← hnx]; ring,
      sin_pi_sub, abs_of_pos]
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← hnx]; exact mul_lt_mul_of_pos_right hk2 hx0
  have ht := tele x (n - 1)
  have hc : (((n - 1 : ℕ) : ℝ) + 1 / 2) * x = π - x / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), ← hnx]; push_cast; ring
  rw [hc, cos_pi_sub] at ht
  rw [hs, d0n, dn1, d10, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * r ^ 2) * ht

theorem c39_true : c39 := by
  intro c r θ β m hr hm hβ hmβ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβπ : β < π := by nlinarith
  have hsx : 0 < sin (β / 2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hcx : 0 < cos (β / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcm : cos ((m : ℝ) * β) < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hmβ.le (by positivity)
    rwa [cos_zero] at this
  have hd1 : dist (onC c r (θ + π)) (rv c r θ β 1) = 2 * r * cos (β / 2) := by
    rw [rv, dist_onC _ _ _ _ hr.le, show (θ + 1 * β - (θ + π)) / 2 = -(π / 2 - β / 2) by ring,
      sin_neg, sin_pi_div_two_sub, abs_neg, abs_of_pos hcx]
  have hd2 : dist (rv c r θ β 1) (rv c r θ β 0) = 2 * r * sin (β / 2) := by
    rw [rv, rv, dist_onC _ _ _ _ hr.le, show (θ + 0 * β - (θ + 1 * β)) / 2 = -(β / 2) by ring,
      sin_neg, abs_neg, abs_of_pos hsx]
  have hjp : ∀ j : ℝ, 0 < j → j ≤ m → 0 < sin (j * β) := fun j hj hjm =>
    sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hbase : ∀ j : ℝ, 0 < j → j ≤ m →
      dist (rv c r θ β j) (rv c r θ β (-j)) = 2 * r * sin (j * β) := by
    intro j hj hjm
    rw [rv, rv, dist_onC _ _ _ _ hr.le, show (θ + -j * β - (θ + j * β)) / 2 = -(j * β) by ring,
      sin_neg, abs_neg, abs_of_pos (hjp j hj hjm)]
  have hh : dist (rv c r θ β 0) (midpoint ℝ (rv c r θ β m) (rv c r θ β (-(m : ℝ)))) =
      r * (1 - cos ((m : ℝ) * β)) := by
    rw [rv, rv, rv, show θ + 0 * β = θ by ring, show θ + -(m : ℝ) * β = θ - m * β by ring]
    exact dist_mid c r θ _ hr.le
  have hs : ∑ j ∈ Finset.Ico 1 m, dist (rv c r θ β j) (rv c r θ β (-(j : ℝ))) =
      2 * r * ∑ k ∈ Finset.range (m - 1), sin (((k : ℝ) + 1) * β) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk2 : ((k : ℝ) + 1) ≤ m := by
      have : k + 1 ≤ m := by omega
      exact_mod_cast this
    rw [hbase _ (by positivity) (by push_cast; linarith)]
    push_cast; ring_nf
  have ht := tele β (m - 1)
  have hc : (((m - 1 : ℕ) : ℝ) + 1 / 2) * β = (m : ℝ) * β - β / 2 := by
    rw [Nat.cast_sub hm]; push_cast; ring
  rw [hc, cos_sub] at ht
  rw [hs, hbase _ (by positivity) le_rfl, hh, hd1, hd2,
    div_eq_div_iff (by nlinarith [mul_pos hr (sub_pos.2 hcm)]) (by positivity)]
  linear_combination (2 * r ^ 2) * ht

theorem c50_true : c50 := by
  intro O u w R n hf hR hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcos : 0 < cos (π / (4 * n)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · have : 0 < π / (4 * n) := by positivity
      linarith [pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) two_pos]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [pi_pos]
  set k := (cos (π / (4 * n)))⁻¹ with hkdef
  have hk : 0 < k := inv_pos.2 hcos
  have hcr : cr R n = k * R := by rw [cr, div_eq_inv_mul]
  have hd := side_pos O u w R n hf hR hn
  rw [hcr, perim_hom, region_hom, rev_hom _ _ _ hk, rev_hom _ _ _ hk, sarea_hom _ _ hk, vol_hom _ _ hk,
    vtx_hom, vtx_hom, dist_hom _ _ _ hk, mul_div_assoc, div_self hd.ne', mul_one]
  exact ⟨rfl, rfl⟩

end OldestOpen.Listed.r3u10
