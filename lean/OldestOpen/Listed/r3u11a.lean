import Mathlib

/-!
Half a of unit r3u11: Archimedes, *On the Sphere and Cylinder* I.33 – II.4.

Conventions.
* Space is `EuclideanSpace ℝ (Fin 3)` (`Ha.E3`). Solids are measured by Lebesgue measure `volume`,
  surfaces by the 2-dimensional Hausdorff measure `μH[2]`. Mathlib's `μH[2]` is not normalised to
  ordinary area (on a flat region it is a fixed constant multiple of area), so a surface is only
  ever compared with `μH[2]` of another set: "a circle of radius ρ" as an area is `μH[2]` of a flat
  disc of radius ρ in space (`Ha.disc`), and "the base of a cone equals X" means `μH[2]` of the
  cone's base disc equals X. Ratios of magnitudes `A : B = a : b` are written `A * b = B * a`.
* An axis is a centre `O` and a unit vector `u`. A point `p` has meridian coordinates
  `Ha.mer O u p = (⟪p - O, u⟫, distance of p from the axis)`; `Ha.rev O u C` is the set of points
  whose meridian coordinates lie in `C ⊆ ℝ × ℝ` (the figure swept out by rotating `C` about the axis).
* Sphere (solid) = `closedBall O r`, its surface = `sphere O r`; a great circle = a flat disc of
  radius `r` through `O`. A segment of the sphere is cut off by a plane perpendicular to the axis
  `u` at signed height `d` (`-r < d < r`) and lies on the side `⟪p - O, u⟫ ≥ d`; its vertex is
  `O + r • u`, its height `r - d`, the height of the remaining segment `r + d`. Every plane meeting
  the sphere has this form for a suitable `u`. Its surface `Ha.cap` is the part of the sphere,
  without the base. "Less than a hemisphere" is `d > 0`.
* A cone (right circular) `Ha.cone C u ρ h`: base disc of centre `C`, radius `ρ`, perpendicular
  to the unit vector `u`, apex `C + h • u`. A cylinder `Ha.cyl` likewise, with top `C + h • u`.
* The figure inscribed in a segment (I.35 ff.): the segment's arc of a great circle subtends the
  angle `α` (0 < α < π) on each side of the axis at the centre, so the base lies at height
  `r cos α`; the inscribed polygon is equilateral with `2n` sides besides the base, its vertices at
  angles `kα/n` (`k = -n, …, n`) on the meridian circle. Its surface is the rotated polygonal line
  (`Ha.polyLine`), the solid figure the rotated polygon (`Ha.polyHull`). The cone on the figure's
  base with apex the centre is the rotated triangle `Ha.coneTri`.
* The figure circumscribed about a sector (I.39–41, sector less than a semicircle, `α < π/2`) is
  that of the similar polygon with parallel sides whose sides touch the circle of radius `r`; its
  vertices lie on the circle of radius `r / cos (α / (2n))` (Archimedes' larger sphere), at the
  same angles.
* Sides, chords and the distance from a vertex to the base circumference are the Euclidean lengths:
  side `2 r sin (α/(2n))`, the `k`-th chord parallel to the base `2 r sin (kα/n)`, the base `2 r sin α`.
* Problems of construction in space (II.1, II.3, II.4) are stated as existence; ruler-and-compass
  constructibility (`Constructible`) is a plane notion and II.1, II.4 need more than ruler and compass.
-/

namespace OldestOpen.Listed.r3u11

open Real MeasureTheory Metric Pointwise

namespace Ha

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Meridian coordinates: height along the axis, distance from the axis. -/
noncomputable def mer (O u : E3) (p : E3) : ℝ × ℝ :=
  (inner ℝ (p - O) u, ‖p - O - inner ℝ (p - O) u • u‖)

/-- The solid or surface swept out by rotating the meridian set `C` about the axis. -/
def rev (O u : E3) (C : Set (ℝ × ℝ)) : Set E3 := mer O u ⁻¹' C

/-- The flat disc of centre `c` and radius `ρ` perpendicular to `n`. -/
def disc (c n : E3) (ρ : ℝ) : Set E3 := {p | inner ℝ (p - c) n = 0 ∧ dist p c ≤ ρ}

/-- Right circular cone: base disc centre `C`, radius `ρ`, ⟂ unit `u`; apex `C + h • u`. -/
def cone (C u : E3) (ρ h : ℝ) : Set E3 :=
  {p | 0 ≤ inner ℝ (p - C) u ∧ inner ℝ (p - C) u ≤ h ∧
    ‖p - C - inner ℝ (p - C) u • u‖ ≤ ρ * (1 - inner ℝ (p - C) u / h)}

/-- Right circular cylinder: base disc centre `C`, radius `ρ`, ⟂ unit `u`, height `h`. -/
def cyl (C u : E3) (ρ h : ℝ) : Set E3 :=
  {p | 0 ≤ inner ℝ (p - C) u ∧ inner ℝ (p - C) u ≤ h ∧ ‖p - C - inner ℝ (p - C) u • u‖ ≤ ρ}

/-- Surface of the cylinder together with its two bases. -/
def cylSurf (C u : E3) (ρ h : ℝ) : Set E3 :=
  {p | 0 ≤ inner ℝ (p - C) u ∧ inner ℝ (p - C) u ≤ h ∧ ‖p - C - inner ℝ (p - C) u • u‖ = ρ} ∪
    disc C u ρ ∪ disc (C + h • u) u ρ

/-- Surface of the segment of the sphere `(O, r)` on the side `⟪p - O, u⟫ ≥ d` (base excluded). -/
def cap (O u : E3) (r d : ℝ) : Set E3 := {p | dist p O = r ∧ d ≤ inner ℝ (p - O) u}

/-- The solid segment of the sphere `(O, r)` on the side `⟪p - O, u⟫ ≥ d`. -/
def seg (O u : E3) (r d : ℝ) : Set E3 := {p | dist p O ≤ r ∧ d ≤ inner ℝ (p - O) u}

/-- The solid sector of the sphere: cone of half-angle `α` about `u` with apex `O`, with its
segment (for `α > π/2`, the segment less the cone). -/
def sector (O u : E3) (r α : ℝ) : Set E3 :=
  {p | dist p O ≤ r ∧ ‖p - O‖ * cos α ≤ inner ℝ (p - O) u}

/-- Vertex `k` of the polygon on the meridian circle of radius `r` (angle `kα/n` from the axis). -/
noncomputable def vtx (r α : ℝ) (n k : ℕ) : ℝ × ℝ := r • (cos (k * α / n), sin (k * α / n))

/-- Its mirror image in the axis. -/
noncomputable def vtxm (r α : ℝ) (n k : ℕ) : ℝ × ℝ := r • (cos (k * α / n), -sin (k * α / n))

/-- The polygonal line (the polygon without its base), in meridian coordinates. -/
def polyLine (r α : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k ∈ Finset.range n, segment ℝ (vtx r α n k) (vtx r α n (k + 1))

/-- The whole polygon (with its base), in meridian coordinates. -/
def polyHull (r α : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  convexHull ℝ (⋃ k ∈ Finset.range (n + 1), ({vtx r α n k, vtxm r α n k} : Set (ℝ × ℝ)))

/-- The triangle whose rotation is the cone with apex the centre on the figure's base. -/
def coneTri (r α : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0 : ℝ × ℝ), r • (cos α, sin α), r • (cos α, -sin α)}

/-- Side of the inscribed polygon. -/
noncomputable def side (r α : ℝ) (n : ℕ) : ℝ := 2 * r * sin (α / (2 * n))

/-- Sum of the chords parallel to the base. -/
noncomputable def parSum (r α : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Ico 1 n, 2 * r * sin (k * α / n)

/-! ### lemmas -/

lemma mer_hom (O u q : E3) {c : ℝ} (hc : 0 ≤ c) :
    mer O u (AffineMap.homothety O c q) = c • mer O u q := by
  have h : AffineMap.homothety O c q - O = c • (q - O) := by
    simp [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  simp only [mer, h, inner_smul_left, Prod.smul_mk, smul_eq_mul, RCLike.conj_to_real]
  congr 1
  rw [mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hc]

lemma rev_smul (O u : E3) (C : Set (ℝ × ℝ)) {c : ℝ} (hc : 0 < c) :
    rev O u (c • C) = AffineMap.homothety O c '' rev O u C := by
  ext p
  simp only [rev, Set.mem_preimage, Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨z, hz, hzp⟩
    refine ⟨AffineMap.homothety O c⁻¹ p, ?_, ?_⟩
    · rw [mer_hom O u p (inv_nonneg.2 hc.le), ← hzp, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      exact hz
    · rw [← AffineMap.comp_apply, ← AffineMap.homothety_mul, mul_inv_cancel₀ hc.ne',
        AffineMap.homothety_one, AffineMap.id_apply]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, (mer_hom O u q hc.le).symm⟩

lemma smul_segment' (c : ℝ) (a b : ℝ × ℝ) : c • segment ℝ a b = segment ℝ (c • a) (c • b) := by
  rw [← convexHull_pair, ← convexHull_pair, ← convexHull_smul, Set.smul_set_insert,
    Set.smul_set_singleton]

lemma vtx_mul (c r α : ℝ) (n k : ℕ) : vtx (c * r) α n k = c • vtx r α n k := by
  simp [vtx, mul_smul]

lemma vtxm_mul (c r α : ℝ) (n k : ℕ) : vtxm (c * r) α n k = c • vtxm r α n k := by
  simp [vtxm, mul_smul]

lemma polyLine_mul (c r α : ℝ) (n : ℕ) : polyLine (c * r) α n = c • polyLine r α n := by
  simp only [polyLine, Set.smul_set_iUnion₂, smul_segment', vtx_mul]

lemma polyHull_mul (c r α : ℝ) (n : ℕ) : polyHull (c * r) α n = c • polyHull r α n := by
  simp only [polyHull, ← convexHull_smul, Set.smul_set_iUnion₂, Set.smul_set_insert,
    Set.smul_set_singleton, vtx_mul, vtxm_mul]

lemma coneTri_mul (c r α : ℝ) : coneTri (c * r) α = c • coneTri r α := by
  simp only [coneTri, ← convexHull_smul, Set.smul_set_insert, Set.smul_set_singleton, smul_zero,
    mul_smul]

lemma coe_nnnorm_rpow (c : ℝ) (hc : 0 ≤ c) (m : ℕ) :
    ((‖c‖₊ ^ (m : ℝ) : NNReal) : ENNReal) = ENNReal.ofReal (c ^ m) := by
  rw [ENNReal.ofReal, ENNReal.coe_inj]; ext
  simp [Real.coe_toNNReal _ (pow_nonneg hc m), abs_of_nonneg hc]

/-- A cone lies in the cylinder on its base. -/
lemma cone_sub_cyl (C u : E3) {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) : cone C u ρ h ⊆ cyl C u ρ h := by
  rintro p ⟨h1, h2, h3⟩
  refine ⟨h1, h2, h3.trans ?_⟩
  have : 0 ≤ inner ℝ (p - C) u / h := div_nonneg h1 hh.le
  nlinarith

lemma cyl_sub_ball (C u : E3) (hu : ‖u‖ = 1) {ρ h : ℝ} (hh : 0 < h) :
    cyl C u ρ h ⊆ closedBall C (ρ + h) := by
  rintro p ⟨h1, h2, h3⟩
  rw [mem_closedBall, dist_eq_norm]
  have e : p - C = (p - C - inner ℝ (p - C) u • u) + inner ℝ (p - C) u • u := by abel
  calc ‖p - C‖ ≤ ‖p - C - inner ℝ (p - C) u • u‖ + ‖inner ℝ (p - C) u • u‖ := by
        conv_lhs => rw [e]
        exact norm_add_le _ _
    _ ≤ ρ + h := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg h1]; linarith

lemma ball_sub_cone (C u : E3) (hu : ‖u‖ = 1) {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) :
    ball (C + (h / 2) • u) (min (h / 4) (ρ / 8)) ⊆ cone C u ρ h := by
  intro p hp
  rw [mem_ball, dist_eq_norm] at hp
  set w := p - (C + (h / 2) • u)
  have hε1 : ‖w‖ < h / 4 := hp.trans_le (min_le_left _ _)
  have hε2 : ‖w‖ < ρ / 8 := hp.trans_le (min_le_right _ _)
  have hpc : p - C = w + (h / 2) • u := by simp only [w]; abel
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have ht : inner ℝ (p - C) u = inner ℝ w u + h / 2 := by
    rw [hpc, inner_add_left, inner_smul_left, huu]; simp
  have hwu : |inner ℝ w u| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w u; rwa [hu, mul_one] at this
  have hrad : p - C - inner ℝ (p - C) u • u = w - inner ℝ w u • u := by
    rw [ht, hpc, add_smul]; abel
  have hr : ‖w - inner ℝ w u • u‖ ≤ 2 * ‖w‖ := by
    calc ‖w - inner ℝ w u • u‖ ≤ ‖w‖ + ‖inner ℝ w u • u‖ := norm_sub_le _ _
      _ ≤ 2 * ‖w‖ := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; linarith
  have hab := abs_le.1 hwu
  refine ⟨by rw [ht]; linarith, by rw [ht]; linarith, ?_⟩
  rw [hrad]
  have hq : inner ℝ (p - C) u / h ≤ 3 / 4 := by
    rw [div_le_iff₀ hh, ht]; linarith
  nlinarith

lemma cone_pos (C u : E3) (hu : ‖u‖ = 1) {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) :
    0 < volume (cone C u ρ h) :=
  (measure_ball_pos volume _ (lt_min (by linarith) (by linarith))).trans_le
    (measure_mono (ball_sub_cone C u hu hρ hh))

lemma cyl_fin (C u : E3) (hu : ‖u‖ = 1) {ρ h : ℝ} (hh : 0 < h) :
    volume (cyl C u ρ h) < ⊤ :=
  (measure_mono (cyl_sub_ball C u hu hh)).trans_lt measure_closedBall_lt_top

/-- Any solid of positive finite volume has a sphere of equal volume. -/
lemma exists_ball (K : Set E3) (h0 : 0 < volume K) (h1 : volume K < ⊤) :
    ∃ (x : E3) (s : ℝ), 0 < s ∧ volume (closedBall x s) = volume K := by
  set c := volume (ball (0 : E3) 1)
  have hc0 : c ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hct : c ≠ ⊤ := measure_ball_lt_top.ne
  set t := (volume K / c).toReal
  have ht : 0 < t := ENNReal.toReal_pos (ENNReal.div_pos_iff.2 ⟨h0.ne', hct⟩).ne'
    (ENNReal.div_lt_top h1.ne hc0).ne
  refine ⟨0, t ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos ht _, ?_⟩
  rw [Measure.addHaar_closedBall volume _ (Real.rpow_pos_of_pos ht _).le, finrank_euclideanSpace_fin,
    Real.rpow_inv_natCast_pow ht.le (by norm_num), ENNReal.ofReal_toReal
    (ENNReal.div_lt_top h1.ne hc0).ne, ENNReal.div_mul_cancel hc0 hct]

end

end Ha

open Ha

/-! ### I.33 -/

/-- `archimedes-on-the-sphere-and-cylinder-i-33`: The surface of any sphere is four times its greatest circle. -/
def c01 : Prop :=
  ∀ (O n : E3) (r : ℝ), 0 < r → n ≠ 0 →
    μH[2] (sphere O r) = 4 * μH[2] (disc O n r)

/-- `archimedes-on-the-sphere-and-cylinder-i-34`: Any sphere is four times the cone whose base equals a great circle of the sphere and whose height is the radius of the sphere. -/
def c02 : Prop :=
  ∀ (O n C u : E3) (r ρ : ℝ), 0 < r → n ≠ 0 → ‖u‖ = 1 → 0 < ρ →
    μH[2] (disc C u ρ) = μH[2] (disc O n r) →
    volume (closedBall O r) = 4 * volume (cone C u ρ r)

/-- `archimedes-on-the-sphere-and-cylinder-i-34-cor`: The cylinder with base a great circle and height the diameter of the sphere is 3/2 of the sphere, and its surface with the bases is 3/2 of the surface of the sphere. -/
def c03 : Prop :=
  ∀ (O C u : E3) (r : ℝ), 0 < r → ‖u‖ = 1 →
    2 * volume (cyl C u r (2 * r)) = 3 * volume (closedBall O r) ∧
    2 * μH[2] (cylSurf C u r (2 * r)) = 3 * μH[2] (sphere O r)

/-- `archimedes-on-the-sphere-and-cylinder-i-35`: The surface of the figure inscribed in a segment of a sphere equals a circle the square of whose radius equals the rectangle of one polygon side and the sum of all parallels to the base plus half the base. -/
def c04 : Prop :=
  ∀ (O u c m : E3) (r α ρ : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π → 0 < n → m ≠ 0 →
    0 ≤ ρ → ρ ^ 2 = side r α n * (parSum r α n + r * sin α) →
    μH[2] (rev O u (polyLine r α n)) = μH[2] (disc c m ρ)

/-- `archimedes-on-the-sphere-and-cylinder-i-36`: The figure inscribed by rotation in a segment of a sphere cut off by a plane not through the centre has a surface less than the surface of the segment. -/
def c05 : Prop :=
  ∀ (O u : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π → α ≠ π / 2 → 0 < n →
    μH[2] (rev O u (polyLine r α n)) < μH[2] (cap O u r (r * cos α))

/-- `archimedes-on-the-sphere-and-cylinder-i-37`: The surface of the figure inscribed in a segment of a sphere is less than the circle whose radius equals the line from the vertex of the segment to the circumference of its base. -/
def c06 : Prop :=
  ∀ (O u q c m : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π → 0 < n → m ≠ 0 →
    dist q O = r → inner ℝ (q - O) u = r * cos α →
    μH[2] (rev O u (polyLine r α n)) < μH[2] (disc c m (dist (O + r • u) q))

/-- `archimedes-on-the-sphere-and-cylinder-i-38`: The figure inscribed in a segment, together with the cone on the same base with apex at the sphere centre, equals a cone with base equal to the figure surface and height the perpendicular from the centre to a polygon side. -/
def c07 : Prop :=
  ∀ (O u C v : E3) (r α ρ : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n →
    ‖v‖ = 1 → 0 < ρ → μH[2] (disc C v ρ) = μH[2] (rev O u (polyLine r α n)) →
    volume (rev O u (polyHull r α n) ∪ rev O u (coneTri r α)) =
      volume (cone C v ρ (r * cos (α / (2 * n))))

/-- `archimedes-on-the-sphere-and-cylinder-i-38-cor`: The cone with base the circle whose radius is the line from segment vertex to base circumference, and height the sphere radius, is greater than the inscribed figure together with the cone. -/
def c08 : Prop :=
  ∀ (O u q C v : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n →
    dist q O = r → inner ℝ (q - O) u = r * cos α → ‖v‖ = 1 →
    volume (rev O u (polyHull r α n) ∪ rev O u (coneTri r α)) <
      volume (cone C v (dist (O + r • u) q) r)

/-- `archimedes-on-the-sphere-and-cylinder-i-39`: For the figure generated by a polygon circumscribed about a sector less than a semicircle, its surface is greater than the surface of the segment of the (smaller) sphere. -/
def c09 : Prop :=
  ∀ (O u : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n →
    μH[2] (cap O u r (r * cos α)) < μH[2] (rev O u (polyLine (r / cos (α / (2 * n))) α n))

/-- `archimedes-on-the-sphere-and-cylinder-i-39-cor`: The surface of the figure circumscribed about the sector equals a circle the square of whose radius equals the rectangle of one side and all the joining lines plus half the base of the polygon. -/
def c10 : Prop :=
  ∀ (O u c m : E3) (r α ρ : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n → m ≠ 0 →
    0 ≤ ρ →
    ρ ^ 2 = side (r / cos (α / (2 * n))) α n *
      (parSum (r / cos (α / (2 * n))) α n + r / cos (α / (2 * n)) * sin α) →
    μH[2] (rev O u (polyLine (r / cos (α / (2 * n))) α n)) = μH[2] (disc c m ρ)

/-- `archimedes-on-the-sphere-and-cylinder-i-40`: The surface of the figure circumscribed about a sector is greater than the circle whose radius equals the line from the vertex of the segment to the circumference of its base. -/
def c11 : Prop :=
  ∀ (O u q c m : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n → m ≠ 0 →
    dist q O = r → inner ℝ (q - O) u = r * cos α →
    μH[2] (disc c m (dist (O + r • u) q)) <
      μH[2] (rev O u (polyLine (r / cos (α / (2 * n))) α n))

/-- `archimedes-on-the-sphere-and-cylinder-i-40-cor1`: For a figure circumscribed about a sector of a sphere (radius r, half-angle α < π/2, 2n equal sides): the perpendicular from the centre to every side falls on that side and equals r; and the solid figure together with the cone on its base with apex the centre has the same volume as a cone of height r whose base disc has the same area as the figure's surface. -/
def c12 : Prop :=
  ∀ (O u : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n →
    -- the perpendicular from the centre to each side of the polygon falls on the side and equals `r`
    (∀ k < n, ∀ f ∈ ({vtx, vtxm} : Set (ℝ → ℝ → ℕ → ℕ → ℝ × ℝ)),
      ∃ t ∈ segment ℝ (f (r / cos (α / (2 * n))) α n k) (f (r / cos (α / (2 * n))) α n (k + 1)),
        t.1 ^ 2 + t.2 ^ 2 = r ^ 2 ∧
        t.1 * ((f (r / cos (α / (2 * n))) α n (k + 1)).1 - (f (r / cos (α / (2 * n))) α n k).1) +
          t.2 * ((f (r / cos (α / (2 * n))) α n (k + 1)).2 - (f (r / cos (α / (2 * n))) α n k).2) = 0) ∧
    ∀ (C v : E3) (ρ : ℝ), ‖v‖ = 1 → 0 < ρ →
    μH[2] (disc C v ρ) = μH[2] (rev O u (polyLine (r / cos (α / (2 * n))) α n)) →
    volume (rev O u (polyHull (r / cos (α / (2 * n))) α n) ∪
        rev O u (coneTri (r / cos (α / (2 * n))) α)) = volume (cone C v ρ r)

/-- `archimedes-on-the-sphere-and-cylinder-i-40-cor2`: The circumscribed figure together with the cone is greater than the cone with base the circle whose radius is the vertex-to-base line of the smaller sphere segment and height the radius. -/
def c13 : Prop :=
  ∀ (O u q C v : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n →
    dist q O = r → inner ℝ (q - O) u = r * cos α → ‖v‖ = 1 →
    volume (cone C v (dist (O + r • u) q) r) <
      volume (rev O u (polyHull (r / cos (α / (2 * n))) α n) ∪
        rev O u (coneTri (r / cos (α / (2 * n))) α))

/-- `archimedes-on-the-sphere-and-cylinder-i-41`: For similar figures circumscribed about and inscribed in a sector, the surfaces are in the duplicate ratio of the polygon sides, and the figures together with their cones in the triplicate ratio. -/
def c14 : Prop :=
  ∀ (O u : E3) (r α : ℝ) (n : ℕ), ‖u‖ = 1 → 0 < r → 0 < α → α < π / 2 → 0 < n →
    μH[2] (rev O u (polyLine (r / cos (α / (2 * n))) α n)) *
        ENNReal.ofReal (side r α n ^ 2) =
      μH[2] (rev O u (polyLine r α n)) *
        ENNReal.ofReal (side (r / cos (α / (2 * n))) α n ^ 2) ∧
    volume (rev O u (polyHull (r / cos (α / (2 * n))) α n) ∪
        rev O u (coneTri (r / cos (α / (2 * n))) α)) * ENNReal.ofReal (side r α n ^ 3) =
      volume (rev O u (polyHull r α n) ∪ rev O u (coneTri r α)) *
        ENNReal.ofReal (side (r / cos (α / (2 * n))) α n ^ 3)

theorem c14_true : c14 := by
  intro O u r α n _ hr hα hα2 hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hβ0 : 0 < α / (2 * n) := by positivity
  have hβ1 : α / (2 * n) < π / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    nlinarith [pi_pos]
  have hcos : 0 < cos (α / (2 * n)) := cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  set k := 1 / cos (α / (2 * n)) with hk
  have hk0 : 0 < k := by positivity
  have hR : r / cos (α / (2 * n)) = k * r := by rw [hk]; ring
  have hside : ∀ m : ℕ, side (k * r) α n ^ m = k ^ m * side r α n ^ m := by
    intro m; simp only [side]; rw [← mul_pow]; ring
  rw [hR, polyLine_mul, polyHull_mul, coneTri_mul, rev_smul _ _ _ hk0, rev_smul _ _ _ hk0,
    rev_smul _ _ _ hk0, ← Set.image_union, hside, hside,
    hausdorffMeasure_homothety_image (by norm_num) _ hk0.ne', Measure.addHaar_image_homothety,
    finrank_euclideanSpace_fin, ENNReal.smul_def, smul_eq_mul,
    ← Nat.cast_ofNat, coe_nnnorm_rpow k hk0.le 2, abs_of_nonneg (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  constructor <;> ring

/-- `archimedes-on-the-sphere-and-cylinder-i-42`: The surface of any segment of a sphere less than a hemisphere equals a circle whose radius equals the line from the vertex of the segment to the circumference of its base circle. -/
def c15 : Prop :=
  ∀ (O u q c m : E3) (r d : ℝ), ‖u‖ = 1 → 0 < r → 0 < d → d < r → m ≠ 0 →
    dist q O = r → inner ℝ (q - O) u = d →
    μH[2] (cap O u r d) = μH[2] (disc c m (dist (O + r • u) q))

/-- `archimedes-on-the-sphere-and-cylinder-i-43`: Likewise for a segment greater than a hemisphere: its surface equals a circle whose radius equals the line from the vertex to the circumference of the base. -/
def c16 : Prop :=
  ∀ (O u q c m : E3) (r d : ℝ), ‖u‖ = 1 → 0 < r → -r < d → d < 0 → m ≠ 0 →
    dist q O = r → inner ℝ (q - O) u = d →
    μH[2] (cap O u r d) = μH[2] (disc c m (dist (O + r • u) q))

/-- `archimedes-on-the-sphere-and-cylinder-i-44`: Any solid sector of a sphere equals a cone whose base equals the surface of the segment of the sphere in the sector and whose height equals the radius of the sphere. -/
def c17 : Prop :=
  ∀ (O u C v : E3) (r α ρ : ℝ), ‖u‖ = 1 → 0 < r → 0 < α → α < π → ‖v‖ = 1 → 0 < ρ →
    μH[2] (disc C v ρ) = μH[2] (cap O u r (r * cos α)) →
    volume (sector O u r α) = volume (cone C v ρ r)

/-- `archimedes-on-the-sphere-and-cylinder-ii-pr`: Given a sphere, find a plane area equal to its surface: four times the greatest circle is such an area. -/
def c18 : Prop :=
  ∀ (O n : E3) (r : ℝ), 0 < r → n ≠ 0 →
    μH[2] (sphere O r) = 4 * μH[2] (disc O n r)

/-- `archimedes-on-the-sphere-and-cylinder-ii-1`: Given a cone or a cylinder, find a sphere equal to the cone or the cylinder. -/
def c19 : Prop :=
  ∀ (C u : E3) (ρ h : ℝ), ‖u‖ = 1 → 0 < ρ → 0 < h →
    (∃ (x : E3) (s : ℝ), 0 < s ∧ volume (closedBall x s) = volume (cone C u ρ h)) ∧
    (∃ (x : E3) (s : ℝ), 0 < s ∧ volume (closedBall x s) = volume (cyl C u ρ h))

theorem c19_true : c19 := by
  intro C u ρ h hu hρ hh
  have hp := cone_pos C u hu hρ hh
  have hf := cyl_fin C u hu (ρ := ρ) hh
  exact ⟨exists_ball _ hp ((measure_mono (cone_sub_cyl C u hρ.le hh)).trans_lt hf),
    exists_ball _ (hp.trans_le (measure_mono (cone_sub_cyl C u hρ.le hh))) hf⟩

/-- `archimedes-on-the-sphere-and-cylinder-ii-2`: Any segment of a sphere equals a cone with the same base and height h such that h : segment height = (radius + height of the other segment) : height of the other segment. -/
def c20 : Prop :=
  ∀ (O u : E3) (r d : ℝ), ‖u‖ = 1 → 0 < r → -r < d → d < r →
    volume (seg O u r d) =
      volume (cone (O + d • u) u √(r ^ 2 - d ^ 2) ((r - d) * (r + (r + d)) / (r + d)))

/-- `archimedes-on-the-sphere-and-cylinder-ii-2-cor`: In general a segment of a sphere has to the cone with the same base and height the ratio (radius + height of the other segment) : height of the other segment. -/
def c21 : Prop :=
  ∀ (O u : E3) (r d : ℝ), ‖u‖ = 1 → 0 < r → -r < d → d < r →
    volume (seg O u r d) * ENNReal.ofReal (r + d) =
      volume (cone (O + d • u) u √(r ^ 2 - d ^ 2) (r - d)) * ENNReal.ofReal (r + (r + d))

/-- `archimedes-on-the-sphere-and-cylinder-ii-2-b`: With the same construction, the cone KBZ is also equal to the segment BAZ of the sphere. -/
def c22 : Prop :=
  ∀ (O u : E3) (r d : ℝ), ‖u‖ = 1 → 0 < r → -r < d → d < r →
    volume {p : E3 | dist p O ≤ r ∧ inner ℝ (p - O) u ≤ d} =
      volume (cone (O + d • u) (-u) √(r ^ 2 - d ^ 2) ((r + d) * (r + (r - d)) / (r - d)))

/-- `archimedes-on-the-sphere-and-cylinder-ii-3`: To cut a given sphere by a plane so that the surfaces of the segments have to one another a given ratio. -/
def c23 : Prop :=
  ∀ (O : E3) (r q : ℝ), 0 < r → 0 < q →
    ∃ (u : E3) (d : ℝ), ‖u‖ = 1 ∧ -r < d ∧ d < r ∧
      μH[2] (cap O u r d) = ENNReal.ofReal q * μH[2] (cap O (-u) r (-d))

/-- `archimedes-on-the-sphere-and-cylinder-ii-4`: For every sphere and every positive ratio q there is a plane meeting the sphere whose two solid segments have volumes in the ratio q. -/
def c24 : Prop :=
  ∀ (O : E3) (r q : ℝ), 0 < r → 0 < q →
    ∃ (u : E3) (d : ℝ), ‖u‖ = 1 ∧ -r < d ∧ d < r ∧
      volume (seg O u r d) = ENNReal.ofReal q * volume (seg O (-u) r (-d))

/-- `archimedes-on-the-sphere-and-cylinder-ii-4-dior`: (1) For some line L, length θ and area A there is no x in (0,L) with (L−x)/θ = A/x²; (2) for every b>0 and 0<θ<b there is x in (0,2b) with (3b−x)/θ = (2b)²/x² (Δ, B, Z in order, ΔB = 2b, BZ = b, ΔX = x). -/
def c25 : Prop :=
  (∃ L θ A : ℝ, 0 < L ∧ 0 < θ ∧ 0 < A ∧
      ¬ ∃ x : ℝ, 0 < x ∧ x < L ∧ (L - x) / θ = A / x ^ 2) ∧
    ∀ b θ : ℝ, 0 < b → 0 < θ → θ < b →
      ∃ x : ℝ, 0 < x ∧ x < 2 * b ∧ (3 * b - x) / θ = (2 * b) ^ 2 / x ^ 2

theorem c25_true : c25 := by
  refine ⟨⟨1, 1, 1, one_pos, one_pos, one_pos, ?_⟩, ?_⟩
  · rintro ⟨x, hx0, hx1, h⟩
    rw [div_one, eq_div_iff (by positivity)] at h
    nlinarith [mul_pos hx0 hx0]
  · intro b θ hb hθ hθb
    have hcont : ContinuousOn (fun x : ℝ => x ^ 2 * (3 * b - x)) (Set.Icc 0 (2 * b)) := by
      fun_prop
    have hmem : 4 * b ^ 2 * θ ∈ Set.Ioo ((fun x : ℝ => x ^ 2 * (3 * b - x)) 0)
        ((fun x : ℝ => x ^ 2 * (3 * b - x)) (2 * b)) := by
      constructor
      · simp; positivity
      · simp only; nlinarith [mul_pos hb hb]
    obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := intermediate_value_Ioo (by linarith) hcont hmem
    refine ⟨x, hx0, hx1, ?_⟩
    simp only at hx
    rw [div_eq_div_iff hθ.ne' (by positivity)]
    nlinarith

end OldestOpen.Listed.r3u11
