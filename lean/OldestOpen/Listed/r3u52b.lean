import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u52, half b: Hero, *Geometrica* 24 and *Stereometrica* I-II

Conventions (beyond the shared rules):
- "Inscribed" (Euclid IV def. 5) circle of a figure: the closed disk lies in the figure and the circle
  meets every side. "Circumscribed" circle of a triangle (IV def. 6): it passes through the three vertices.
- A rectangle `ABCD` has `AB ⟂ AD` and `C = B + D - A`; its region is `{A + s(B - A) + t(D - A) | s, t ∈ [0, 1]}`.
- The height of a triangle on a side is the distance from the opposite vertex to the foot `D` of the
  perpendicular on that side's line.
- A square `PQRS` inscribed in triangle `ABC` on the base `BC`: `P, Q` on segment `BC`, `R` on `CA`, `S` on
  `AB`, `R - Q = S - P`, `QR = PQ`, `QR ⟂ QP`, `P ≠ Q`.
- Solids live in `ℝ × Pt` (height, then the point of the base plane) with Lebesgue measure. A sphere of
  centre `(z₀, c)` and radius `r` is `sball z₀ c r` (Euclidean distance); a cylinder (column, well) is
  `Icc z (z + h) ×ˢ closedBall c r`; the cone or pyramid over a base `B` (at height 0) with apex at height `h`
  above `p` is `coneOver B p h` (all of a section's points at height `z` lie on segments from the apex to
  the base); a prism over `B` is `Icc 0 h ×ˢ B`. The diameter of a sphere of radius `r` is `2r`.
- The surface of a sphere is its Minkowski content: the rate of growth of the volume with the radius
  (derivative of `ρ ↦ vol (sball z₀ c ρ)` at `r`). The lateral surface of a column (frustum of a cone) with
  end radii `r₁, r₂` and height `h` is Archimedes' value (*Sphere and Cylinder* I.16) `π (r₁ + r₂) ℓ` with
  slant `ℓ = √(h² + (r₁ - r₂)²)`. The perimeter of a circle of diameter `d` is `π d`.
- A quarter conch is a quarter of a ball (cut by two perpendicular planes through the centre), a
  hemisphere half a ball.
- "Length, breadth and depth" of a solid: the extents of the least box with edges along the three
  coordinate axes that contains it (the solid lies in the box and touches all six faces).
- Circles on a sphere (in `E3 = EuclideanSpace ℝ (Fin 3)`) are the sections `sect C R Q n` of the spherical
  surface by planes `{x | ⟪x - Q, n⟫ = 0}`; equal circles are those with equal diameters (Euclid III def. 1),
  measured as `Metric.diam`. A plane cuts the sphere when it passes through a point inside it.
- The ellipse with centre `O` and semi-axes `a, b` along orthonormal `e₁, e₂` is the image of the unit disk
  under `x ↦ O + x₀ a e₁ + x₁ b e₂`; its axes are `2a`, `2b`.
- A parabolic segment: the parabola `t ↦ O + t u + t² v` (`u ⟂ v`, both nonzero) and its chord between the
  parameters `t₁ < t₂`, the region being the image of `{t₁ ≤ x ≤ t₂, x² ≤ y ≤ chord}` under the same frame.
  The height of a point above the base `P₁P₂` is its distance from the base line. "The triangle with the
  same base and equal height": a triangle `P₁P₂X` whose height equals the greatest height of the segment.
- A rod (gnomon, tree, column) `AB` stands perpendicular to the ground line at `B` and casts the shadow `BE`
  along it; the sun's rays are parallel: `C - F` is a multiple of `A - E`.
- The side of the regular `n`-gon in a circle of radius `R` is the chord `2R sin(π/n)`.
- Musical ratios: the fourth is `4/3` (sesquitertian), the octave `2/1`. Hero's numbers are positive
  integers; ratios of them are taken in `ℚ`.
- A tetrahedron is the convex hull of four points; a prism "divides into three pyramids" when it is the union
  of three tetrahedra of equal volume meeting pairwise in null sets.
-/

namespace OldestOpen.Listed.r3u52

open OldestOpen.Euclid MeasureTheory Real EuclideanGeometry

namespace Hb

lemma dsq (p q : Pt) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [BookI.Prop39to42Aux.dist_eq', Real.sq_sqrt (by positivity)]

lemma inn (p q : Pt) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma dist_of_sq {p q : Pt} {x : ℝ} (hx : 0 ≤ x) (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = x ^ 2) :
    dist p q = x := by
  rw [← dsq] at h
  exact (pow_left_inj₀ dist_nonneg hx two_ne_zero).1 h

lemma mem_line {A C D : Pt} (h : D ∈ line[ℝ, A, C]) : ∃ t : ℝ, D = A + t • (C - A) := by
  have h' : (D - A) +ᵥ A ∈ line[ℝ, A, C] := by rw [vadd_eq_add, sub_add_cancel]; exact h
  obtain ⟨r, hr⟩ := vadd_left_mem_affineSpan_pair.1 h'
  refine ⟨r, ?_⟩
  rw [vsub_eq_sub] at hr
  rw [hr]; abel

lemma mem_seg {A B T : Pt} (h : T ∈ segment ℝ A B) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ T = A + s • (B - A) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  refine ⟨b, hb, by linarith, ?_⟩
  rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel

/-- Region of the rectangle with corner `A` and adjacent corners `B`, `D`. -/
def rectReg (A B D : Pt) : Set Pt :=
  {X | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, X = A + s • (B - A) + t • (D - A)}

/-- The circle of centre `O` and radius `r` is inscribed in the rectangle `ABCD`. -/
def InscribedRect (A B C D O : Pt) (r : ℝ) : Prop :=
  0 < r ∧ Metric.closedBall O r ⊆ rectReg A B D ∧ (∃ T ∈ segment ℝ A B, dist T O = r) ∧
    (∃ T ∈ segment ℝ B C, dist T O = r) ∧ (∃ T ∈ segment ℝ C D, dist T O = r) ∧
    (∃ T ∈ segment ℝ D A, dist T O = r)

/-- The circle of centre `O` and radius `r` is inscribed in the triangle `ABC`. -/
def InscribedTri (A B C O : Pt) (r : ℝ) : Prop :=
  0 < r ∧ Metric.closedBall O r ⊆ convexHull ℝ {A, B, C} ∧ (∃ T ∈ segment ℝ A B, dist T O = r) ∧
    (∃ T ∈ segment ℝ B C, dist T O = r) ∧ (∃ T ∈ segment ℝ C A, dist T O = r)

lemma sq_le {a b r : ℝ} (hac : 0 < a + r) (h : r ^ 2 = b ^ 2 + a ^ 2) : a ≤ r := by
  have hs : a ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b]
  nlinarith

lemma ball_dir {O : Pt} {r : ℝ} {K : Set Pt} (hr : 0 < r) (hball : Metric.closedBall O r ⊆ K) (n : Pt)
    (hn : n ≠ 0) (k : ℝ) (hK : ∀ Z ∈ K, inner ℝ Z n ≤ k) : inner ℝ O n + r * ‖n‖ ≤ k := by
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hm : O + (r / ‖n‖) • n ∈ Metric.closedBall O r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hnpos), div_mul_cancel₀ r hnpos.ne']
  have h := hK _ (hball hm)
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have e : r / ‖n‖ * ‖n‖ ^ 2 = r * ‖n‖ := by field_simp
  linarith

lemma touch {O T : Pt} {r : ℝ} (n : Pt) (hd : dist T O = r) : inner ℝ T n ≤ inner ℝ O n + r * ‖n‖ := by
  have h := real_inner_le_norm (T - O) n
  rw [inner_sub_left, ← dist_eq_norm, hd] at h
  linarith

lemma area_cball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  rw [area, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le]
  ring

/-- Side of the regular `n`-gon inscribed in a circle of radius `R`. -/
noncomputable def polySide (n : ℕ) (R : ℝ) : ℝ := 2 * R * Real.sin (π / n)

/-! Solids in `ℝ × Pt`. -/

/-- The solid sphere of centre `(z₀, c)` and radius `r`. -/
def sball (z₀ : ℝ) (c : Pt) (r : ℝ) : Set (ℝ × Pt) := {x | (x.1 - z₀) ^ 2 + dist x.2 c ^ 2 ≤ r ^ 2}

/-- The cone (or pyramid) over the base `B` at height 0 with apex at height `h` above `c`. -/
noncomputable def coneOver (B : Set Pt) (c : Pt) (h : ℝ) : Set (ℝ × Pt) :=
  ({x | 0 ≤ x.1} ∩ {x | x.1 < h} ∩ (fun x : ℝ × Pt => c + (1 - x.1 / h)⁻¹ • (x.2 - c)) ⁻¹' B) ∪ {(h, c)}

/-- Lateral surface of a frustum with end radii `r₁, r₂` and height `h` (Archimedes, SC I.16). -/
noncomputable def frustumSurf (r₁ r₂ h : ℝ) : ℝ := π * (r₁ + r₂) * √(h ^ 2 + (r₁ - r₂) ^ 2)

/-- `S` lies in the box `[z₀, z₀ + D] × [p₀₀, p₀₀ + L] × [p₀₁, p₀₁ + B]` and touches its six faces. -/
def fitsBox (S : Set (ℝ × Pt)) (z₀ : ℝ) (p₀ : Pt) (L B D : ℝ) : Prop :=
  S ⊆ {x | z₀ ≤ x.1 ∧ x.1 ≤ z₀ + D ∧ p₀ 0 ≤ x.2 0 ∧ x.2 0 ≤ p₀ 0 + L ∧ p₀ 1 ≤ x.2 1 ∧ x.2 1 ≤ p₀ 1 + B} ∧
    (∃ x ∈ S, x.1 = z₀) ∧ (∃ x ∈ S, x.1 = z₀ + D) ∧ (∃ x ∈ S, x.2 0 = p₀ 0) ∧
    (∃ x ∈ S, x.2 0 = p₀ 0 + L) ∧ (∃ x ∈ S, x.2 1 = p₀ 1) ∧ (∃ x ∈ S, x.2 1 = p₀ 1 + B)

/-- The tetrahedron on four points. -/
def tetra (p : Fin 4 → ℝ × Pt) : Set (ℝ × Pt) := convexHull ℝ (Set.range p)

/-- `K` divides into three tetrahedra (pyramids on triangular bases) of equal volume. -/
def ThreePyramids (K : Set (ℝ × Pt)) : Prop :=
  ∃ p : Fin 3 → Fin 4 → ℝ × Pt, K = (⋃ i, tetra (p i)) ∧
    (∀ i j, i ≠ j → volume (tetra (p i) ∩ tetra (p j)) = 0) ∧ ∀ i, volume (tetra (p i)) = volume (tetra (p 0))

lemma meas_cone (B : Set Pt) (c : Pt) (h : ℝ) (hB : MeasurableSet B) :
    MeasurableSet (coneOver B c h) := by
  unfold coneOver
  refine MeasurableSet.union (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (hB.preimage ?_))
    (measurableSet_singleton _)
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_lt measurable_fst measurable_const
  · fun_prop

lemma section_eq (B : Set Pt) (c : Pt) {h z : ℝ} (hz0 : 0 ≤ z) (hzh : z < h) :
    Prod.mk z ⁻¹' coneOver B c h = AffineMap.homothety c (1 - z / h) '' B := by
  have hk : (1 - z / h) ≠ 0 := by
    have : z / h < 1 := (div_lt_one (by linarith)).mpr hzh
    linarith
  ext p
  simp only [coneOver, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, Set.mem_image, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro (⟨⟨_, _⟩, hp⟩ | hp)
    · exact ⟨_, hp, by simp [smul_smul, hk]⟩
    · exact absurd (congrArg Prod.fst hp) (ne_of_lt hzh)
  · rintro ⟨q, hq, rfl⟩
    left
    refine ⟨⟨hz0, hzh⟩, ?_⟩
    convert hq using 1
    simp [smul_smul, hk]

lemma cone_vol (B : Set Pt) (hB : MeasurableSet B) (c : Pt) (h : ℝ) (hh : 0 < h) :
    3 * volume (coneOver B c h) = volume (Set.Icc (0 : ℝ) h ×ˢ B) := by
  have hsec : ∀ z, volume (Prod.mk z ⁻¹' coneOver B c h) =
      (Set.Ico 0 h).indicator (fun z => ENNReal.ofReal ((1 - z / h) ^ 2) * volume B) z := by
    intro z
    by_cases hz : z ∈ Set.Ico 0 h
    · rw [Set.indicator_of_mem hz, section_eq B c hz.1 hz.2, Measure.addHaar_image_homothety,
        finrank_euclideanSpace_fin, abs_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hz]
      apply measure_mono_null (t := {c}) _ (measure_singleton c)
      intro p hp
      simp only [coneOver, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨h0, h1⟩, _⟩ | hp
      · exact absurd ⟨h0, h1⟩ hz
      · exact Set.mem_singleton_iff.mpr (congrArg Prod.snd hp)
  have hI : ∫⁻ z in Set.Ico 0 h, ENNReal.ofReal ((1 - z / h) ^ 2) = ENNReal.ofReal (h / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
      have hderiv : ∀ x ∈ Set.uIcc 0 h,
          HasDerivAt (fun z => -(h / 3) * (1 - z / h) ^ 3) ((1 - x / h) ^ 2) x := by
        intro x _
        have := ((((hasDerivAt_id x).div_const h).const_sub 1).pow 3).const_mul (-(h / 3))
        convert this using 1
        · funext y; rfl
        · simp only [id, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
          field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by apply Continuous.intervalIntegrable; fun_prop)]
      field_simp; ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self
    · exact ae_of_all _ fun _ => sq_nonneg _
  rw [Measure.volume_eq_prod, Measure.prod_apply (meas_cone B c h hB), Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ico, lintegral_mul_const _ (by fun_prop), hI, Real.volume_Icc,
    sub_zero, ← mul_assoc]
  congr 1
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

lemma lint_eq (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    (hout : ∀ x, ¬ (a ≤ x ∧ x ≤ b) → f x ≤ 0) (hin : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hsupp : (fun x => ENNReal.ofReal (f x)).support ⊆ Set.Icc a b := by
    intro x hx
    by_contra hn
    apply hx
    simp only [ENNReal.ofReal_eq_zero]
    exact hout x (fun h => hn ⟨h.1, h.2⟩)
  rw [← setLIntegral_eq_of_support_subset hsupp, ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => hin x hx.1 hx.2)),
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

lemma sball_meas (z₀ : ℝ) (c : Pt) (r : ℝ) : MeasurableSet (sball z₀ c r) :=
  measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

lemma sball_sec (z₀ : ℝ) (c : Pt) (r z : ℝ) :
    volume (Prod.mk z ⁻¹' sball z₀ c r) = ENNReal.ofReal (π * (r ^ 2 - (z - z₀) ^ 2)) := by
  by_cases hq : 0 ≤ r ^ 2 - (z - z₀) ^ 2
  · have e : Prod.mk z ⁻¹' sball z₀ c r = Metric.closedBall c (√(r ^ 2 - (z - z₀) ^ 2)) := by
      ext p
      simp only [sball, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall]
      rw [Real.le_sqrt dist_nonneg hq]
      constructor <;> intro h <;> linarith
    rw [e, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt hq, ← ENNReal.ofReal_mul hq]
    congr 1; ring
  · have e : Prod.mk z ⁻¹' sball z₀ c r = ∅ := by
      ext p
      simp only [sball, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg (dist p c)]
    rw [e, measure_empty, ENNReal.ofReal_of_nonpos]
    nlinarith [Real.pi_pos]

lemma vol_sball (z₀ : ℝ) (c : Pt) {r : ℝ} (hr : 0 ≤ r) :
    volume (sball z₀ c r) = ENNReal.ofReal (4 / 3 * π * r ^ 3) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (sball_meas z₀ c r)]
  simp_rw [sball_sec]
  have hl := lint_eq (fun z => π * (r ^ 2 - (z - z₀) ^ 2)) (by fun_prop) (z₀ - r) (z₀ + r) (by linarith)
    (by
      intro z hz
      have : r ^ 2 ≤ (z - z₀) ^ 2 := by
        by_cases h1 : z₀ - r ≤ z
        · have h2 : z₀ + r < z := by
            by_contra h2
            exact hz ⟨h1, not_lt.1 h2⟩
          nlinarith
        · nlinarith [not_le.1 h1]
      nlinarith [Real.pi_pos])
    (by
      intro z h1 h2
      exact mul_nonneg pi_pos.le (by nlinarith))
  beta_reduce at hl
  rw [hl]
  congr 1
  have hd : ∀ x ∈ Set.uIcc (z₀ - r) (z₀ + r),
      HasDerivAt (fun x => π * (r ^ 2 * x - (x - z₀) ^ 3 / 3)) (π * (r ^ 2 - (x - z₀) ^ 2)) x := by
    intro x _
    have := (((hasDerivAt_id x).const_mul (r ^ 2)).sub
      ((((hasDerivAt_id x).sub_const z₀).pow 3).div_const 3)).const_mul π
    convert this using 1
    · funext y; rfl
    · simp only [id, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma sball_toReal (z₀ : ℝ) (c : Pt) {r : ℝ} (hr : 0 ≤ r) :
    (volume (sball z₀ c r)).toReal = 4 / 3 * π * r ^ 3 := by
  rw [vol_sball z₀ c hr, ENNReal.toReal_ofReal (by positivity)]

lemma cyl_vol (z₁ : ℝ) (c : Pt) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    (volume (Set.Icc z₁ (z₁ + h) ×ˢ Metric.closedBall c r)).toReal = h * (π * r ^ 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal pi_pos.le]
  ring

lemma prism_vol (B : Set Pt) {h : ℝ} :
    volume (Set.Icc (0 : ℝ) h ×ˢ B) = ENNReal.ofReal h * volume B := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]

lemma pi_ne : π ≠ 22 / 7 := by
  have := Real.pi_lt_d4; intro h; rw [h] at this; norm_num at this

/-! Spheres in space. -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane through `Q` with normal `n`. -/
def plane (Q n : E3) : Set E3 := {x | inner ℝ (x - Q) n = 0}

/-- The section of the spherical surface (centre `C`, radius `R`) by the plane through `Q` normal to `n`. -/
def sect (C : E3) (R : ℝ) (Q n : E3) : Set E3 := {x | dist x C = R} ∩ plane Q n

/-- The foot of the perpendicular from `C` to the plane. -/
noncomputable def foot (C Q n : E3) : E3 := C + (inner ℝ (Q - C) n / inner ℝ n n) • n

lemma pyth (C P n x : E3) (k : ℝ) (hk : P - C = k • n) (hx : inner ℝ (x - P) n = 0) :
    dist x C ^ 2 = dist x P ^ 2 + dist P C ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, show x - C = (x - P) + (P - C) by abel, norm_add_sq_real,
    hk, real_inner_smul_right, hx]
  ring

lemma foot_mem {C Q n : E3} (hn : n ≠ 0) : foot C Q n ∈ plane Q n := by
  simp only [plane, foot, Set.mem_ofPred_eq]
  have hnn : inner ℝ n n ≠ 0 := inner_self_ne_zero.2 hn
  rw [show C + (inner ℝ (Q - C) n / inner ℝ n n) • n - Q = (inner ℝ (Q - C) n / inner ℝ n n) • n - (Q - C) by
    abel, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hnn, sub_self]

lemma circ_of_plane {C Q n : E3} (hn : n ≠ 0) (x : E3) (hx : x ∈ plane Q n) :
    dist x C ^ 2 = dist x (foot C Q n) ^ 2 + dist (foot C Q n) C ^ 2 := by
  apply pyth C (foot C Q n) n x (inner ℝ (Q - C) n / inner ℝ n n) (by simp [foot])
  have hP := foot_mem (C := C) (Q := Q) hn
  simp only [plane, Set.mem_ofPred_eq] at hx hP
  rw [show x - foot C Q n = (x - Q) - (foot C Q n - Q) by abel, inner_sub_left, hx, hP, sub_zero]

lemma sect_eq {C Q n : E3} {R : ℝ} (hn : n ≠ 0) (hR : 0 ≤ R) (hd : dist (foot C Q n) C ≤ R) :
    sect C R Q n = {x | x ∈ plane Q n ∧ dist x (foot C Q n) = √(R ^ 2 - dist (foot C Q n) C ^ 2)} := by
  ext x
  simp only [sect, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have := circ_of_plane (C := C) hn x h2
    rw [h1] at this
    rw [show R ^ 2 - dist (foot C Q n) C ^ 2 = dist x (foot C Q n) ^ 2 by linarith, Real.sqrt_sq dist_nonneg]
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    have := circ_of_plane (C := C) hn x h2
    rw [h1, Real.sq_sqrt (by nlinarith [dist_nonneg (x := foot C Q n) (y := C)])] at this
    exact (pow_left_inj₀ dist_nonneg hR two_ne_zero).1 (by linarith)

lemma circ_facts {Q n P w : E3} {ρ : ℝ} (hP : P ∈ plane Q n) (hw : ‖w‖ = 1) (hwn : inner ℝ w n = 0)
    (hρ : 0 ≤ ρ) :
    Metric.diam {x | x ∈ plane Q n ∧ dist x P = ρ} = 2 * ρ ∧
      (0 < ρ → ({x | x ∈ plane Q n ∧ dist x P = ρ} : Set E3).Nontrivial) := by
  simp only [plane, Set.mem_ofPred_eq] at hP
  have m : ∀ s : ℝ, |s| = ρ → P + s • w ∈ {x | x ∈ plane Q n ∧ dist x P = ρ} := by
    intro s hs
    refine ⟨?_, ?_⟩
    · simp only [plane, Set.mem_ofPred_eq]
      rw [show P + s • w - Q = (P - Q) + s • w by abel, inner_add_left, real_inner_smul_left, hP, hwn]; ring
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hw, Real.norm_eq_abs, hs, mul_one]
  have m1 := m ρ (abs_of_nonneg hρ)
  have m2 := m (-ρ) (by rw [abs_neg, abs_of_nonneg hρ])
  have hdist : dist (P + ρ • w) (P + (-ρ) • w) = 2 * ρ := by
    rw [dist_eq_norm, show P + ρ • w - (P + (-ρ) • w) = (2 * ρ) • w by module, norm_smul, hw,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_one]
  refine ⟨le_antisymm ?_ ?_, fun hρ' => ⟨_, m1, _, m2, ?_⟩⟩
  · apply Metric.diam_le_of_forall_dist_le (by linarith)
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩
    calc dist x y ≤ dist x P + dist P y := dist_triangle _ _ _
      _ = 2 * ρ := by rw [dist_comm P y, hx, hy]; ring
  · have hb : Bornology.IsBounded {x | x ∈ plane Q n ∧ dist x P = ρ} :=
      Metric.isBounded_closedBall.subset (fun x hx => by
        rw [Metric.mem_closedBall]; exact le_of_eq hx.2)
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem hb m1 m2
  · intro h
    have : dist (P + ρ • w) (P + (-ρ) • w) = 0 := by rw [h, dist_self]
    rw [hdist] at this
    linarith

lemma perp_unit (n : E3) (hn : n ≠ 0) : ∃ w : E3, ‖w‖ = 1 ∧ inner ℝ w n = 0 := by
  haveI : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have h2 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 2) hn
  have hne : (ℝ ∙ n)ᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h2; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · rw [real_inner_smul_left, real_inner_comm, hw, mul_zero]

/-- The first and second unit vectors of space. -/
noncomputable abbrev e0 : E3 := EuclideanSpace.single 0 1
noncomputable abbrev e1 : E3 := EuclideanSpace.single 1 1

lemma spec (C : E3) {R a : ℝ} (hR : 0 < R) (ha : a ^ 2 < R ^ 2) :
    Metric.diam (sect C R (C + a • e0) e0) = 2 * √(R ^ 2 - a ^ 2) ∧ (sect C R (C + a • e0) e0).Nontrivial := by
  have hn : e0 ≠ 0 := by
    intro h; have := congrArg (fun x : E3 => x 0) h; simp at this
  have hfoot : foot C (C + a • e0) e0 = C + a • e0 := by
    simp [foot, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hdC : dist (C + a • e0) C ^ 2 = a ^ 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul]; simp
  have hd : dist (foot C (C + a • e0) e0) C ≤ R := by
    rw [hfoot]
    by_contra h
    push Not at h
    nlinarith [dist_nonneg (x := C + a • e0) (y := C)]
  rw [sect_eq hn hR.le hd, hfoot, hdC]
  have hρ : 0 < √(R ^ 2 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hP : C + a • e0 ∈ plane (C + a • e0) e0 := by simp [plane]
  have hw : ‖e1‖ = 1 := by simp
  have hwn : inner ℝ e1 e0 = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp
  obtain ⟨h1, h2⟩ := circ_facts hP hw hwn hρ.le
  exact ⟨h1, h2 hρ⟩

lemma infDist_plane (x Q n : E3) (hn : n ≠ 0) :
    Metric.infDist x (plane Q n) = |inner ℝ (x - Q) n| / ‖n‖ := by
  have hnpos : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hnn : inner ℝ n n = ‖n‖ ^ 2 := real_inner_self_eq_norm_sq n
  have hy : x - (inner ℝ (x - Q) n / ‖n‖ ^ 2) • n ∈ plane Q n := by
    simp only [plane, Set.mem_ofPred_eq]
    rw [show x - (inner ℝ (x - Q) n / ‖n‖ ^ 2) • n - Q = (x - Q) - (inner ℝ (x - Q) n / ‖n‖ ^ 2) • n by abel,
      inner_sub_left, real_inner_smul_left, hnn, div_mul_cancel₀ _ (by positivity), sub_self]
  apply le_antisymm
  · calc Metric.infDist x (plane Q n) ≤ dist x (x - (inner ℝ (x - Q) n / ‖n‖ ^ 2) • n) :=
          Metric.infDist_le_dist_of_mem hy
      _ = |inner ℝ (x - Q) n| / ‖n‖ := by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos (by positivity : (0 : ℝ) < ‖n‖ ^ 2)]
          field_simp
  · rw [Metric.le_infDist ⟨_, hy⟩]
    intro y hy'
    rw [div_le_iff₀ hnpos]
    simp only [plane, Set.mem_ofPred_eq] at hy'
    rw [show x - Q = (x - y) + (y - Q) by abel, inner_add_left, hy', add_zero, dist_eq_norm]
    exact abs_real_inner_le_norm _ _

/-! Plane regions. -/

/-- The standard parabolic segment between the parameters `t₁ ≤ t₂`. -/
def stdSeg (t₁ t₂ : ℝ) : Set Pt := {x | t₁ ≤ x 0 ∧ x 0 ≤ t₂ ∧ x 0 ^ 2 ≤ x 1 ∧ x 1 ≤ (t₁ + t₂) * x 0 - t₁ * t₂}

/-- The point of parameter `t` of the parabola `t ↦ O + t u + t² v`. -/
def parPt (O u v : Pt) (t : ℝ) : Pt := O + t • u + t ^ 2 • v

/-- The height of `Y` above the line `P₁P₂`. -/
noncomputable def hgt (P₁ P₂ Y : Pt) : ℝ := |BookI.Prop39to42Aux.cross (P₂ - P₁) (Y - P₁)| / dist P₁ P₂

/-- The ellipse with centre `O` and semi-axes `a`, `b` along `e₁`, `e₂`. -/
noncomputable def ellipse (O e₁ e₂ : Pt) (a b : ℝ) : Set Pt :=
  BookI.Prop39to42Aux.aff O (a • e₁) (b • e₂) '' Metric.closedBall 0 1

lemma area_std (t₁ t₂ : ℝ) (h : t₁ ≤ t₂) : area (stdSeg t₁ t₂) = (t₂ - t₁) ^ 3 / 6 := by
  set S' : Set (ℝ × ℝ) := {p | t₁ ≤ p.1 ∧ p.1 ≤ t₂ ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ (t₁ + t₂) * p.1 - t₁ * t₂} with hS'd
  have hS' : MeasurableSet S' :=
    (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_le measurable_fst
      measurable_const).inter ((measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))))
  have hmp := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : stdSeg t₁ t₂ = (⇑MeasurableEquiv.finTwoArrow ∘ (WithLp.ofLp : Pt → Fin 2 → ℝ)) ⁻¹' S' := by
    ext x; exact Iff.rfl
  rw [area, hpre, hmp.measure_preimage hS'.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hS']
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S') = ENNReal.ofReal ((x - t₁) * (t₂ - x)) := by
    intro x
    by_cases hx : t₁ ≤ x ∧ x ≤ t₂
    · have e : Prod.mk x ⁻¹' S' = Set.Icc (x ^ 2) ((t₁ + t₂) * x - t₁ * t₂) := by
        ext y; simp [S', hx.1, hx.2]
      rw [e, Real.volume_Icc]; congr 1; ring
    · have e : Prod.mk x ⁻¹' S' = ∅ := by
        ext y; simp only [S', Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; tauto
      rw [e, measure_empty, ENNReal.ofReal_of_nonpos]
      by_cases h1 : t₁ ≤ x
      · have h2 : t₂ < x := by by_contra h2; exact hx ⟨h1, not_lt.1 h2⟩
        nlinarith
      · nlinarith [not_le.1 h1]
  simp_rw [hsec]
  have hl := lint_eq (fun x => (x - t₁) * (t₂ - x)) (by fun_prop) t₁ t₂ h
    (by
      intro x hx
      by_cases h1 : t₁ ≤ x
      · have h2 : t₂ < x := by by_contra h2; exact hx ⟨h1, not_lt.1 h2⟩
        nlinarith
      · nlinarith [not_le.1 h1])
    (by intro x h1 h2; nlinarith)
  beta_reduce at hl
  rw [hl]
  have hd : ∀ x ∈ Set.uIcc t₁ t₂, HasDerivAt (fun x => -((x - t₁) ^ 3 / 3) + (t₂ - t₁) / 2 * (x - t₁) ^ 2)
      ((x - t₁) * (t₂ - x)) x := by
    intro x _
    have h1 := (((hasDerivAt_id x).sub_const t₁).pow 3).div_const 3
    have h2 := (((hasDerivAt_id x).sub_const t₁).pow 2).const_mul ((t₂ - t₁) / 2)
    convert h1.neg.add h2 using 1
    · funext y; rfl
    · simp only [id, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop),
    ENNReal.toReal_ofReal (by nlinarith [pow_nonneg (sub_nonneg.2 h) 3])]
  ring

end Hb


/-- hero-geometrica-24-19 (Hero, *Geometrica* 24.19): "Let there be a rectangle with length 4 feet and side
3 feet, and let a circle be inscribed in it; to find its diameter. It will be found as large as the side of
the rectangle, i.e. 3 feet." Stated: every rectangle with sides 4 and 3 has an inscribed circle, and every
inscribed circle has diameter 3. -/
def c32 : Prop :=
  ∀ A B C D : Pt, inner ℝ (B - A) (D - A) = 0 → C = B + D - A → dist A B = 4 → dist A D = 3 →
    (∃ O r, Hb.InscribedRect A B C D O r) ∧ ∀ O r, Hb.InscribedRect A B C D O r → 2 * r = 3

theorem c32_false : ¬ c32 := by
  intro h
  have hA : inner ℝ ((!₂[4, 0] : Pt) - 0) (!₂[0, 3] - 0) = 0 := by rw [Hb.inn]; simp
  have hC : (!₂[4, 3] : Pt) = !₂[4, 0] + !₂[0, 3] - 0 := by ext i; fin_cases i <;> simp
  have h4 : dist (0 : Pt) !₂[4, 0] = 4 := Hb.dist_of_sq (by norm_num) (by simp)
  have h3 : dist (0 : Pt) !₂[0, 3] = 3 := Hb.dist_of_sq (by norm_num) (by simp)
  obtain ⟨⟨O, r, hr, hball, ⟨T1, hT1, hd1⟩, ⟨T2, hT2, hd2⟩, ⟨T3, hT3, hd3⟩, ⟨T4, hT4, hd4⟩⟩, -⟩ :=
    h _ _ _ _ hA hC h4 h3
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = r ^ 2 → ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      O 0 + x = 4 * s ∧ O 1 + y = 3 * t := by
    intro x y hxy
    have hm : O + !₂[x, y] ∈ Metric.closedBall O r := by
      rw [Metric.mem_closedBall, Hb.dist_of_sq hr.le (by simp; linarith)]
    obtain ⟨s, hs, t, ht, he⟩ := hball hm
    refine ⟨s, t, hs.1, hs.2, ht.1, ht.2, ?_, ?_⟩
    · have := congrArg (fun X : Pt => X 0) he; simp at this; linarith
    · have := congrArg (fun X : Pt => X 1) he; simp at this; linarith
  obtain ⟨s1, -, -, hs1, -, -, e1, -⟩ := key r 0 (by ring)
  obtain ⟨s2, -, hs2, -, -, -, e2, -⟩ := key (-r) 0 (by ring)
  obtain ⟨-, t3, -, -, -, ht3, -, e3⟩ := key 0 r (by ring)
  obtain ⟨-, t4, -, -, ht4, -, -, e4⟩ := key 0 (-r) (by ring)
  obtain ⟨a1, -, -, rfl⟩ := Hb.mem_seg hT1
  obtain ⟨a2, -, -, rfl⟩ := Hb.mem_seg hT2
  obtain ⟨a3, -, -, rfl⟩ := Hb.mem_seg hT3
  obtain ⟨a4, -, -, rfl⟩ := Hb.mem_seg hT4
  have q1 := Hb.dsq (0 + a1 • (!₂[4, 0] - 0)) O
  have q2 := Hb.dsq (!₂[4, 0] + a2 • (!₂[4, 3] - !₂[4, 0])) O
  have q3 := Hb.dsq (!₂[4, 3] + a3 • (!₂[0, 3] - !₂[4, 3])) O
  have q4 := Hb.dsq (!₂[0, 3] + a4 • (0 - !₂[0, 3])) O
  have c11 : (0 + a1 • (!₂[4, 0] - 0) : Pt) 1 = 0 := by simp
  have c20 : (!₂[4, 0] + a2 • (!₂[4, 3] - !₂[4, 0]) : Pt) 0 = 4 := by simp
  have c31 : (!₂[4, 3] + a3 • (!₂[0, 3] - !₂[4, 3]) : Pt) 1 = 3 := by simp
  have c40 : (!₂[0, 3] + a4 • (0 - !₂[0, 3]) : Pt) 0 = 0 := by simp
  rw [hd1, c11] at q1; rw [hd2, c20] at q2; rw [hd3, c31] at q3; rw [hd4, c40] at q4
  generalize (0 + a1 • (!₂[4, 0] - 0) : Pt) 0 = w1 at q1
  generalize (!₂[4, 0] + a2 • (!₂[4, 3] - !₂[4, 0]) : Pt) 1 = w2 at q2
  generalize (!₂[4, 3] + a3 • (!₂[0, 3] - !₂[4, 3]) : Pt) 0 = w3 at q3
  generalize (!₂[0, 3] + a4 • (0 - !₂[0, 3]) : Pt) 1 = w4 at q4
  generalize O 0 = o0 at *
  generalize O 1 = o1 at *
  have y1 : o1 ≤ r := Hb.sq_le (b := w1 - o0) (by linarith only [e4, ht4, hr]) (by linear_combination q1)
  have y2 : 3 - o1 ≤ r := Hb.sq_le (b := w3 - o0) (by linarith only [e3, ht3, hr]) (by linear_combination q3)
  have x1 : 4 - o0 ≤ r := Hb.sq_le (b := w2 - o1) (by linarith only [e1, hs1, hr]) (by linear_combination q2)
  have x2 : o0 ≤ r := Hb.sq_le (b := w4 - o1) (by linarith only [e2, hs2, hr]) (by linear_combination q4)
  linarith only [y1, y2, x1, x2, e1, e2, e3, e4, hs1, hs2, ht3, ht4]

/-- hero-geometrica-24-22 (Hero, *Geometrica* 24.22): "Let ABΓ be a right-angled triangle, and let BΔ be
drawn perpendicular. AΓ × ΓΔ = ΓB², ΓA × AΔ = AB²." (The Greek and its OCR are damaged; the two
rectangles are read as in *Elements* VI.8 and the editor's corrections of `ΓA`, `AB`.) Stated: in a triangle
right-angled at `B`, with `D` the foot of the perpendicular from `B` on `AC`, `AC·CD = CB²` and `CA·AD = AB²`. -/
def c33 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ B → inner ℝ (A - B) (C - B) = 0 → D ∈ line[ℝ, A, C] →
    inner ℝ (B - D) (C - A) = 0 → dist A C * dist C D = dist C B ^ 2 ∧ dist C A * dist A D = dist A B ^ 2

theorem c33_true : c33 := by
  intro A B C D hAB hCB hr hD hp
  obtain ⟨t, rfl⟩ := Hb.mem_line hD
  rw [Hb.inn] at hr hp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hr
  have hab : 0 < dist A B := dist_pos.2 hAB
  have hAC : dist A C ^ 2 = dist A B ^ 2 + dist C B ^ 2 := by
    rw [Hb.dsq, Hb.dsq, Hb.dsq]; linear_combination (-2) * hr
  have ht : t * dist A C ^ 2 = dist A B ^ 2 := by
    rw [Hb.dsq, Hb.dsq]; linear_combination (-1) * hp - hr
  have hpos : 0 < dist A C ^ 2 := by rw [hAC]; positivity
  have hCD : dist C (A + t • (C - A)) = |1 - t| * dist A C := by
    rw [dist_eq_norm, show C - (A + t • (C - A)) = (1 - t) • (C - A) by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
  have hAD : dist A (A + t • (C - A)) = |t| * dist A C := by
    rw [dist_eq_norm, show A - (A + t • (C - A)) = -(t • (C - A)) by abel, norm_neg, norm_smul,
      Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
  have ht0 : 0 ≤ t := by nlinarith [sq_nonneg (dist A B)]
  have ht1 : 0 ≤ 1 - t := by nlinarith [sq_nonneg (dist C B)]
  constructor
  · rw [hCD, abs_of_nonneg ht1]; linear_combination hAC - ht
  · rw [dist_comm C A, hAD, abs_of_nonneg ht0]; linear_combination ht

/-- hero-geometrica-24-25 (Hero, *Geometrica* 24.25): "For any triangle with an inscribed square the same
method also holds: base × height, base + height, the area [the product] divided by it; so much will the
sides be." Stated: a square inscribed in a triangle on its base `BC` has side `BC·h / (BC + h)`, `h` the
height `AD` on `BC`. -/
def c34 : Prop :=
  ∀ A B C D P Q R S : Pt, AffineIndependent ℝ ![A, B, C] → D ∈ line[ℝ, B, C] → inner ℝ (A - D) (C - B) = 0 →
    P ∈ segment ℝ B C → Q ∈ segment ℝ B C → R ∈ segment ℝ C A → S ∈ segment ℝ A B → P ≠ Q →
    R - Q = S - P → dist Q R = dist P Q → inner ℝ (R - Q) (P - Q) = 0 →
    dist P Q = dist B C * dist A D / (dist B C + dist A D)

theorem c34_true : c34 := by
  intro A B C D P Q R S hT hD hAD hP hQ hR hS hPQ hRQ hsq hperp
  obtain ⟨t, rfl⟩ := Hb.mem_line hD
  obtain ⟨p, hp0, hp1, rfl⟩ := Hb.mem_seg hP
  obtain ⟨q, hq0, hq1, rfl⟩ := Hb.mem_seg hQ
  obtain ⟨ρ, hρ0, hρ1, rfl⟩ := Hb.mem_seg hR
  obtain ⟨σ, hσ0, hσ1, rfl⟩ := Hb.mem_seg hS
  have hdet := BookI.Prop43to46Aux.affInd_iff.1 hT
  simp only [BookI.Prop43to46Aux.det2, PiLp.sub_apply] at hdet
  have e0 := congrArg (fun X : Pt => X 0) hRQ
  have e1 := congrArg (fun X : Pt => X 1) hRQ
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  have hm : (1 - σ - ρ) * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) = 0 := by
    linear_combination (C 1 - B 1) * e0 - (C 0 - B 0) * e1
  have hm' : 1 - σ - ρ = 0 := (mul_eq_zero.1 hm).resolve_right hdet
  have hk0 : (1 - ρ - q + p) * (C 0 - B 0) = 0 := by linear_combination e0 + (A 0 - B 0) * hm'
  have hk1 : (1 - ρ - q + p) * (C 1 - B 1) = 0 := by linear_combination e1 + (A 1 - B 1) * hm'
  have hk : 1 - ρ - q + p = 0 := by
    by_contra hk
    have h0 : C 0 - B 0 = 0 := (mul_eq_zero.1 hk0).resolve_left hk
    have h1 : C 1 - B 1 = 0 := (mul_eq_zero.1 hk1).resolve_left hk
    apply hdet; linear_combination (A 1 - B 1) * h0 - (A 0 - B 0) * h1
  have hq : q = p + σ := by linarith
  have hρ' : ρ = 1 - σ := by linarith
  subst hq hρ'
  have hN : (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 ≠ 0 := by
    intro h0; apply hdet
    have h0' : C 0 - B 0 = 0 := by nlinarith [sq_nonneg (C 0 - B 0), sq_nonneg (C 1 - B 1)]
    have h1' : C 1 - B 1 = 0 := by nlinarith [sq_nonneg (C 0 - B 0), sq_nonneg (C 1 - B 1)]
    linear_combination (A 1 - B 1) * h0' - (A 0 - B 0) * h1'
  have hσ : σ ≠ 0 := by rintro rfl; apply hPQ; simp
  rw [Hb.inn] at hAD hperp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hAD hperp
  have h1 : σ * ((1 - σ) * ((A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1)) -
      p * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2)) = 0 := by linear_combination (-1) * hperp
  have h2 := (mul_eq_zero.1 h1).resolve_left hσ
  have hpt : p = (1 - σ) * t := by
    have : (p - (1 - σ) * t) * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) = 0 := by
      linear_combination (-1) * h2 + (1 - σ) * hAD
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hN)
  subst hpt
  have hb : 0 < dist B C := by
    have : dist B C ^ 2 ≠ 0 := by rw [Hb.dsq]; intro h; apply hN; linear_combination h
    exact lt_of_le_of_ne dist_nonneg (fun h => this (by rw [← h]; ring))
  have hs1 : dist (B + ((1 - σ) * t) • (C - B)) (B + ((1 - σ) * t + σ) • (C - B)) = σ * dist B C := by
    rw [dist_eq_norm, show B + ((1 - σ) * t) • (C - B) - (B + ((1 - σ) * t + σ) • (C - B)) = (-σ) • (C - B) by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hσ0, ← dist_eq_norm, dist_comm]
  have hs2 : dist (B + ((1 - σ) * t + σ) • (C - B)) (C + (1 - σ) • (A - C)) =
      (1 - σ) * dist A (B + t • (C - B)) := by
    rw [dist_comm, dist_eq_norm, show C + (1 - σ) • (A - C) - (B + ((1 - σ) * t + σ) • (C - B)) =
      (1 - σ) • (A - (B + t • (C - B))) by
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), ← dist_eq_norm]
  rw [hs1, hs2] at hsq
  rw [hs1, eq_div_iff (by linarith [dist_nonneg (x := A) (y := B + t • (C - B))])]
  linear_combination (-dist B C) * hsq

/-- hero-geometrica-24-26-rule (Hero, *Geometrica* 24.26-27): "Let there be a right-angled triangle with
perpendicular 6 feet, base 8 feet, hypotenuse 10 feet, and let a circle be inscribed; to find its diameter.
I do thus: perpendicular + base = 14 feet, 14 − 10 of the hypotenuse = 4 feet; let the diameter of the circle
be 4 feet. Also in another way to find the diameter of the circle so inscribed: the area of the triangle is
24 feet, 4 × 24 = 96 feet; add the 3 sides of the triangle, together 24 feet; 1/24 × 96 = 4 feet."
Stated for every right triangle (right angle at `C`): the inscribed circle's diameter is the sum of the legs
less the hypotenuse, and is four times the area divided by the sum of the sides. -/
def c35 : Prop :=
  ∀ A B C O : Pt, ∀ r : ℝ, A ≠ C → B ≠ C → inner ℝ (A - C) (B - C) = 0 → Hb.InscribedTri A B C O r →
    2 * r = dist C A + dist C B - dist A B ∧
      2 * r = 4 * area (convexHull ℝ {A, B, C}) / (dist A B + dist B C + dist C A)

theorem c35_true : c35 := by
  intro A B C O r hAC hBC hr ⟨hr0, hball, ⟨T1, hT1, hd1⟩, ⟨T2, hT2, hd2⟩, ⟨T3, hT3, hd3⟩⟩
  obtain ⟨u, rfl⟩ : ∃ u, A = C + u := ⟨A - C, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, B = C + v := ⟨B - C, by abel⟩
  simp only [add_sub_cancel_left] at hr
  have hu : u ≠ 0 := by rintro rfl; exact hAC (add_zero C)
  have hv : v ≠ 0 := by rintro rfl; exact hBC (add_zero C)
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact hr
  have hull : ∀ (n : Pt) (k : ℝ), inner ℝ (C + u) n ≤ k → inner ℝ (C + v) n ≤ k → inner ℝ C n ≤ k →
      ∀ Z ∈ convexHull ℝ {C + u, C + v, C}, inner ℝ Z n ≤ k := by
    intro n k h1 h2 h3 Z hZ
    have hconv : Convex ℝ {Z : Pt | inner ℝ Z n ≤ k} := by
      intro x hx y hy α β hα hβ hαβ
      simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at *
      have hk : k = α * k + β * k := by rw [← add_mul, hαβ, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx hα, mul_le_mul_of_nonneg_left hy hβ]
    have hsub : ({C + u, C + v, C} : Set Pt) ⊆ {Z | inner ℝ Z n ≤ k} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    exact convexHull_min hsub hconv hZ
  have nu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have nv : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- the side `BC`
  have b1 := Hb.ball_dir hr0 hball (-u) (neg_ne_zero.2 hu) (-inner ℝ C u) (hull _ _
    (by rw [inner_add_left, inner_neg_right, inner_neg_right]; linarith [real_inner_self_nonneg (x := u)])
    (by rw [inner_add_left, inner_neg_right, inner_neg_right, hvu]; linarith)
    (by rw [inner_neg_right]))
  obtain ⟨s2, -, -, rfl⟩ := Hb.mem_seg hT2
  have t1 := Hb.touch (-u) hd2
  rw [show C + v + s2 • (C - (C + v)) = C + (1 - s2) • v by
    simp only [sub_add_cancel_left, smul_neg, sub_smul, one_smul]; abel] at t1
  rw [inner_add_left, inner_neg_right, inner_neg_right, real_inner_smul_left, hvu] at t1
  rw [inner_neg_right, norm_neg] at b1 t1
  -- the side `CA`
  have b2 := Hb.ball_dir hr0 hball (-v) (neg_ne_zero.2 hv) (-inner ℝ C v) (hull _ _
    (by rw [inner_add_left, inner_neg_right, inner_neg_right, hr]; linarith)
    (by rw [inner_add_left, inner_neg_right, inner_neg_right]; linarith [real_inner_self_nonneg (x := v)])
    (by rw [inner_neg_right]))
  obtain ⟨s3, -, -, rfl⟩ := Hb.mem_seg hT3
  have t2 := Hb.touch (-v) hd3
  rw [show C + s3 • (C + u - C) = C + s3 • u by rw [add_sub_cancel_left]] at t2
  rw [inner_add_left, inner_neg_right, inner_neg_right, real_inner_smul_left, hr] at t2
  rw [inner_neg_right, norm_neg] at b2 t2
  -- the hypotenuse
  obtain ⟨N, hN⟩ : ∃ N : Pt, N = ‖v‖ ^ 2 • u + ‖u‖ ^ 2 • v := ⟨_, rfl⟩
  have huN : inner ℝ u N = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hr]; ring
  have hvN : inner ℝ v N = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hvu]; ring
  have hN0 : N ≠ 0 := by
    rintro rfl; rw [inner_zero_right] at huN; nlinarith [pow_pos nu 2, pow_pos nv 2]
  have b3 := Hb.ball_dir hr0 hball N hN0 (inner ℝ C N + ‖u‖ ^ 2 * ‖v‖ ^ 2) (hull _ _
    (by rw [inner_add_left, huN])
    (by rw [inner_add_left, hvN])
    (by nlinarith [pow_pos nu 2, pow_pos nv 2]))
  obtain ⟨s1, -, -, rfl⟩ := Hb.mem_seg hT1
  have t3 := Hb.touch N hd1
  rw [show C + u + s1 • (C + v - (C + u)) = C + u + s1 • (v - u) by
    rw [add_sub_add_left_eq_sub]] at t3
  rw [inner_add_left, inner_add_left, real_inner_smul_left, inner_sub_left, huN, hvN] at t3
  have hON : inner ℝ O N = ‖v‖ ^ 2 * inner ℝ O u + ‖u‖ ^ 2 * inner ℝ O v := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hCN : inner ℝ C N = ‖v‖ ^ 2 * inner ℝ C u + ‖u‖ ^ 2 * inner ℝ C v := by
    rw [hN, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hc2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by rw [norm_sub_sq_real, hr]; ring
  have hNN : ‖N‖ = ‖u‖ * ‖v‖ * ‖u - v‖ := by
    have hsq : ‖N‖ ^ 2 = (‖u‖ * ‖v‖ * ‖u - v‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hN]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hN, huN, hvN, mul_pow, mul_pow, hc2]
      ring
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  -- the relation `r (a + b + c) = a b`
  have X : inner ℝ O u - inner ℝ C u = r * ‖u‖ := by linarith
  have Y : inner ℝ O v - inner ℝ C v = r * ‖v‖ := by linarith
  have Z : inner ℝ O N + r * ‖N‖ = inner ℝ C N + ‖u‖ ^ 2 * ‖v‖ ^ 2 := by linarith
  rw [hON, hCN, hNN] at Z
  have hrel : r * (‖u‖ + ‖v‖ + ‖u - v‖) = ‖u‖ * ‖v‖ := by
    have : ‖u‖ * ‖v‖ * (r * (‖u‖ + ‖v‖ + ‖u - v‖) - ‖u‖ * ‖v‖) = 0 := by
      linear_combination Z - ‖v‖ ^ 2 * X - ‖u‖ ^ 2 * Y
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  have dA : dist C (C + u) = ‖u‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  have dB : dist C (C + v) = ‖v‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  have dAB : dist (C + u) (C + v) = ‖u - v‖ := by rw [dist_eq_norm, add_sub_add_left_eq_sub]
  have hpos : 0 < ‖u‖ + ‖v‖ + ‖u - v‖ := by positivity
  -- the area
  rw [Hb.inn] at hr
  have n2u : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by rw [← dist_zero_right, Hb.dsq]; simp
  have n2v : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [← dist_zero_right, Hb.dsq]; simp
  have hdet : BookI.Prop43to46Aux.det2 (C + v - (C + u)) (C - (C + u)) ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    simp only [BookI.Prop43to46Aux.det2, PiLp.sub_apply, PiLp.add_apply]
    rw [mul_pow, n2u, n2v]
    linear_combination (-(u 0 * v 0 + u 1 * v 1)) * hr
  have hdet' : |BookI.Prop43to46Aux.det2 (C + v - (C + u)) (C - (C + u))| = ‖u‖ * ‖v‖ := by
    rw [← Real.sqrt_sq_eq_abs, hdet, Real.sqrt_sq (by positivity)]
  have hai : AffineIndependent ℝ ![C + u, C + v, C] := by
    rw [BookI.Prop43to46Aux.affInd_iff]
    intro h0; rw [h0, abs_zero] at hdet'; nlinarith [mul_pos nu nv]
  rw [BookI.Prop43to46Aux.area_tri hai, hdet', dA, dB, dAB, dist_comm (C + v) C, dB]
  constructor
  · apply mul_right_cancel₀ hpos.ne'
    linear_combination 2 * hrel + hc2
  · rw [eq_div_iff (by linarith)]
    linear_combination 2 * hrel

/-- hero-geometrica-24-28 (Hero, *Geometrica* 24.28): "If a triangle is right-angled and a circle is
circumscribed about it, how large will its diameter be? As large as the hypotenuse of the triangle." -/
def c36 : Prop :=
  ∀ A B C O : Pt, ∀ R : ℝ, A ≠ C → B ≠ C → inner ℝ (A - C) (B - C) = 0 → dist O A = R → dist O B = R →
    dist O C = R → 2 * R = dist A B

theorem c36_true : c36 := by
  intro A B C O R hAC hBC hr hA hB hC
  have hR : 0 ≤ R := hA ▸ dist_nonneg
  rw [Hb.inn] at hr
  simp only [PiLp.sub_apply] at hr
  have qA : R ^ 2 = (O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 := by rw [← hA, Hb.dsq]
  have qB : R ^ 2 = (O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2 := by rw [← hB, Hb.dsq]
  have qC : R ^ 2 = (O 0 - C 0) ^ 2 + (O 1 - C 1) ^ 2 := by rw [← hC, Hb.dsq]
  have ha : 0 < (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := by rw [← Hb.dsq]; exact pow_pos (dist_pos.2 hAC) 2
  have hb : 0 < (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := by rw [← Hb.dsq]; exact pow_pos (dist_pos.2 hBC) 2
  have hcr : ((A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0)) ^ 2 =
      ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) * ((B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2) := by
    linear_combination (-((A 0 - C 0) * (B 0 - C 0) + (A 1 - C 1) * (B 1 - C 1))) * hr
  have hcr0 : (A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0) ≠ 0 := by
    intro h; rw [h] at hcr; nlinarith [mul_pos ha hb]
  have hea : (2 * O 0 - A 0 - B 0) * (A 0 - C 0) + (2 * O 1 - A 1 - B 1) * (A 1 - C 1) = 0 := by
    linear_combination qA - qC - hr
  have heb : (2 * O 0 - A 0 - B 0) * (B 0 - C 0) + (2 * O 1 - A 1 - B 1) * (B 1 - C 1) = 0 := by
    linear_combination qB - qC - hr
  have he0 : 2 * O 0 - A 0 - B 0 = 0 := by
    have : (2 * O 0 - A 0 - B 0) * ((A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0)) = 0 := by
      linear_combination (B 1 - C 1) * hea - (A 1 - C 1) * heb
    exact (mul_eq_zero.1 this).resolve_right hcr0
  have he1 : 2 * O 1 - A 1 - B 1 = 0 := by
    have : (2 * O 1 - A 1 - B 1) * ((A 0 - C 0) * (B 1 - C 1) - (A 1 - C 1) * (B 0 - C 0)) = 0 := by
      linear_combination (A 0 - C 0) * heb - (B 0 - C 0) * hea
    exact (mul_eq_zero.1 this).resolve_right hcr0
  have key : (2 * R) ^ 2 = dist A B ^ 2 := by
    rw [Hb.dsq]
    linear_combination 4 * qC + 4 * hr + (2 * (A 0 - C 0 + B 0 - C 0) + (2 * O 0 - A 0 - B 0)) * he0 +
      (2 * (A 1 - C 1 + B 1 - C 1) + (2 * O 1 - A 1 - B 1)) * he1
  exact (pow_left_inj₀ (by positivity) dist_nonneg two_ne_zero).1 key

/-- hero-geometrica-24-29-rule (Hero, *Geometrica* 24.30-36): "An isosceles triangle with legs of 15 feet each
and base 18 feet, and let a circle be circumscribed; to find its diameter. I do thus: the first leg times
itself ... it is clear that the height of the triangle is 12 feet ...; [24.34] an acute-angled triangle,
smaller leg 13, greater 15, base 14, a circle circumscribed: the smaller leg × the greater, 195; the height
of the triangle is 12; 195 : 12 = 16 1/4 feet; so much the diameter of the circle; [24.36] likewise for the
obtuse triangle 10, 9, 17: 10 × 17 = 170, the height is 8, 170 : 8 = 21 1/4." Stated: in every triangle the
diameter of the circumscribed circle is the product of two sides divided by the height on the third side. -/
def c37 : Prop :=
  ∀ A B C O D : Pt, ∀ R : ℝ, AffineIndependent ℝ ![A, B, C] → dist O A = R → dist O B = R → dist O C = R →
    D ∈ line[ℝ, A, B] → inner ℝ (C - D) (B - A) = 0 → 2 * R = dist C A * dist C B / dist C D

set_option maxHeartbeats 4000000 in
theorem c37_true : c37 := by
  intro A B C O D R hT hA hB hC hD hp
  obtain ⟨t, rfl⟩ := Hb.mem_line hD
  have hdet := BookI.Prop43to46Aux.affInd_iff.1 hT
  simp only [BookI.Prop43to46Aux.det2, PiLp.sub_apply] at hdet
  have hR : 0 ≤ R := hA ▸ dist_nonneg
  have qA : R ^ 2 = (O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 := by rw [← hA, Hb.dsq]
  have qB : R ^ 2 = (O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2 := by rw [← hB, Hb.dsq]
  have qC : R ^ 2 = (O 0 - C 0) ^ 2 + (O 1 - C 1) ^ 2 := by rw [← hC, Hb.dsq]
  rw [Hb.inn] at hp
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp
  set X := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) with hX
  set U := (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 with hU
  have h2 : dist C (A + t • (B - A)) ^ 2 * U = X ^ 2 := by
    rw [Hb.dsq]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((C 0 - (A 0 + t * (B 0 - A 0))) * (B 0 - A 0) +
      (C 1 - (A 1 + t * (B 1 - A 1))) * (B 1 - A 1)) * hp
  have h4 : 4 * R ^ 2 * X ^ 2 = U * ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) := by
    linear_combination 4 * X ^ 2 * qA +
      ((2 * ((O 0 - A 0) * (B 0 - A 0) + (O 1 - A 1) * (B 1 - A 1)) + U) *
          ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) -
        2 * ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) *
          (2 * ((O 0 - A 0) * (C 0 - A 0) + (O 1 - A 1) * (C 1 - A 1)))) * (qB - qA) +
      ((2 * ((O 0 - A 0) * (C 0 - A 0) + (O 1 - A 1) * (C 1 - A 1)) + ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2)) * U -
        2 * ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) * U) * (qC - qA)
  have hU0 : U ≠ 0 := by
    intro h0
    have h0' : B 0 - A 0 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
    have h1' : B 1 - A 1 = 0 := by nlinarith [sq_nonneg (B 0 - A 0), sq_nonneg (B 1 - A 1)]
    apply hdet; rw [hX, h0', h1']; ring
  have hh : (2 * R * dist C (A + t • (B - A))) ^ 2 = (dist C A * dist C B) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Hb.dsq C A, Hb.dsq C B]
    apply mul_right_cancel₀ hU0
    linear_combination 4 * R ^ 2 * h2 + h4
  have hne : dist C (A + t • (B - A)) ≠ 0 := by
    intro h0; rw [h0] at h2; apply hdet; nlinarith
  rw [eq_div_iff hne]
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hh

/-- hero-stereometrica-i-1-c (Hero, *Stereometrica* I 1.1): "Archimedes in the *On the Sphere and Cylinder*
shows that the cylinder having its base equal to the greatest of the circles in the sphere and its height
equal to the diameter of the sphere is one and a half times the sphere." -/
def c38 : Prop :=
  ∀ (z₀ z₁ : ℝ) (c c' : Pt) (r : ℝ), 0 < r →
    (volume (Set.Icc z₁ (z₁ + 2 * r) ×ˢ Metric.closedBall c' r)).toReal =
      3 / 2 * (volume (Hb.sball z₀ c r)).toReal

theorem c38_true : c38 := by
  intro z₀ z₁ c c' r hr
  rw [Hb.cyl_vol z₁ c' hr.le (by linarith), Hb.sball_toReal z₀ c hr.le]; ring

/-- hero-stereometrica-i-1-2 (Hero, *Stereometrica* I 1.2): "By the same ratio it is shown that 11 cubes on
the diameter of the sphere are equal to 21 spheres; so one must cube the 10 — it is 1000 — and take
eleven twenty-firsts of these; and so much becomes the solid of the sphere." -/
def c39 : Prop :=
  ∀ (z₀ : ℝ) (c : Pt) (r : ℝ), 0 < r → 11 * (2 * r) ^ 3 = 21 * (volume (Hb.sball z₀ c r)).toReal

theorem c39_false : ¬ c39 := by
  intro h
  have := h 0 0 1 one_pos
  rw [Hb.sball_toReal 0 0 zero_le_one] at this
  exact Hb.pi_ne (by linarith)

/-- hero-stereometrica-i-4-c (Hero, *Stereometrica* I 4.2): "I made the results four times for this reason:
Archimedes shows that the surface of the sphere is four times one greatest circle." Surfaces are measured as the
actual regions, by the 2-dimensional Hausdorff measure (its normalizing constant cancels in the ratio); a greatest
circle is the section of the ball by a plane through the centre. -/
def c40 : Prop :=
  ∀ (c n : Hb.E3) (r : ℝ), 0 < r → ‖n‖ = 1 →
    (Measure.hausdorffMeasure 2 (Metric.sphere c r)).toReal =
      4 * (Measure.hausdorffMeasure 2 {p ∈ Metric.closedBall c r | inner ℝ (p - c) n = 0}).toReal

/-- hero-stereometrica-i-10a (Hero, *Stereometrica* I 10): "If a sphere is cut, the section becomes a
circle." -/
def c41 : Prop :=
  ∀ (C : Hb.E3) (R : ℝ) (Q n : Hb.E3), 0 < R → n ≠ 0 → (∃ y ∈ Hb.plane Q n, dist y C < R) →
    ∃ P ∈ Hb.plane Q n, ∃ ρ > 0, Hb.sect C R Q n = {x | x ∈ Hb.plane Q n ∧ dist x P = ρ}

theorem c41_true : c41 := by
  intro C R Q n hR hn ⟨y, hy, hyC⟩
  have h1 := Hb.circ_of_plane (C := C) hn y hy
  have hd2 : dist (Hb.foot C Q n) C ^ 2 < R ^ 2 := by
    nlinarith [sq_nonneg (dist y (Hb.foot C Q n)), dist_nonneg (x := y) (y := C)]
  have hd : dist (Hb.foot C Q n) C < R := lt_of_pow_lt_pow_left₀ 2 hR.le hd2
  exact ⟨Hb.foot C Q n, Hb.foot_mem hn, _, Real.sqrt_pos.2 (by linarith), Hb.sect_eq hn hR.le hd.le⟩

/-- hero-stereometrica-i-10b (Hero, *Stereometrica* I 10): "Of the circles in the sphere some cut the sphere
through the middle, others not; those cutting through the middle are called greatest and are all equal to
one another, while those not through the middle are not all equal to all, but some to some." -/
def c42 : Prop :=
  ∀ (C : Hb.E3) (R : ℝ), 0 < R →
    (∀ n₁ n₂ : Hb.E3, n₁ ≠ 0 → n₂ ≠ 0 →
      Metric.diam (Hb.sect C R C n₁) = Metric.diam (Hb.sect C R C n₂)) ∧
    (∃ Q₁ n₁ Q₂ n₂ : Hb.E3, n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ C ∉ Hb.plane Q₁ n₁ ∧ C ∉ Hb.plane Q₂ n₂ ∧
      (Hb.sect C R Q₁ n₁).Nontrivial ∧ (Hb.sect C R Q₂ n₂).Nontrivial ∧
      Metric.diam (Hb.sect C R Q₁ n₁) ≠ Metric.diam (Hb.sect C R Q₂ n₂)) ∧
    (∃ Q₁ n₁ Q₂ n₂ : Hb.E3, n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ C ∉ Hb.plane Q₁ n₁ ∧ C ∉ Hb.plane Q₂ n₂ ∧
      Hb.plane Q₁ n₁ ≠ Hb.plane Q₂ n₂ ∧
      (Hb.sect C R Q₁ n₁).Nontrivial ∧ (Hb.sect C R Q₂ n₂).Nontrivial ∧
      Metric.diam (Hb.sect C R Q₁ n₁) = Metric.diam (Hb.sect C R Q₂ n₂))

theorem c42_true : c42 := by
  intro C R hR
  have hn : Hb.e0 ≠ 0 := by
    intro h; have := congrArg (fun x : Hb.E3 => x 0) h; simp at this
  have notin : ∀ a : ℝ, a ≠ 0 → C ∉ Hb.plane (C + a • Hb.e0) Hb.e0 := by
    intro a ha h
    simp only [Hb.plane, Set.mem_ofPred_eq, sub_add_cancel_left, inner_neg_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left] at h
    simp at h; exact ha h
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ n : Hb.E3, n ≠ 0 → Metric.diam (Hb.sect C R C n) = 2 * R := by
      intro n hn
      obtain ⟨w, hw, hwn⟩ := Hb.perp_unit n hn
      have e : Hb.sect C R C n = {x | x ∈ Hb.plane C n ∧ dist x C = R} := by
        ext x; simp only [Hb.sect, Set.mem_inter_iff, Set.mem_ofPred_eq]; exact and_comm
      rw [e]
      exact (Hb.circ_facts (by simp [Hb.plane]) hw hwn hR.le).1
    intro n₁ n₂ h₁ h₂
    rw [key n₁ h₁, key n₂ h₂]
  · obtain ⟨d1, t1⟩ := Hb.spec C (a := R / 2) hR (by nlinarith)
    obtain ⟨d2, t2⟩ := Hb.spec C (a := R / 3) hR (by nlinarith)
    refine ⟨_, _, _, _, hn, hn, notin _ (by positivity), notin _ (by positivity), t1, t2, ?_⟩
    rw [d1, d2]
    intro h
    have h' : √(R ^ 2 - (R / 2) ^ 2) = √(R ^ 2 - (R / 3) ^ 2) := by linarith
    rw [Real.sqrt_inj (by nlinarith) (by nlinarith)] at h'
    nlinarith
  · obtain ⟨d1, t1⟩ := Hb.spec C (a := R / 2) hR (by nlinarith)
    obtain ⟨d2, t2⟩ := Hb.spec C (a := -(R / 2)) hR (by nlinarith)
    refine ⟨_, _, _, _, hn, hn, notin _ (by positivity), notin _ (by
      intro h; linarith [neg_eq_zero.1 h, hR]), ?_, t1, t2, ?_⟩
    · intro h
      have m : C + (R / 2) • Hb.e0 ∈ Hb.plane (C + (R / 2) • Hb.e0) Hb.e0 := by simp [Hb.plane]
      rw [h] at m
      simp only [Hb.plane, Set.mem_ofPred_eq, add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left,
        EuclideanSpace.inner_single_left] at m
      simp at m; linarith
    · rw [d1, d2, neg_sq]

/-- hero-stereometrica-i-10c (Hero, *Stereometrica* I 10): "And further, of the circles in the sphere those
that are at right angles to the axis are parallel to one another; and parallel are those that always have the
same distance between them, neither greater nor less." Stated: two circles of the sphere whose planes are
perpendicular to one line (the axis, direction `a`) keep the same distance: every point of each is at one and
the same distance from the plane of the other. -/
def c43 : Prop :=
  ∀ (C a Q₁ Q₂ : Hb.E3) (R : ℝ), 0 < R → a ≠ 0 → (Hb.sect C R Q₁ a).Nontrivial →
    (Hb.sect C R Q₂ a).Nontrivial → ∃ δ : ℝ, (∀ x ∈ Hb.sect C R Q₁ a, Metric.infDist x (Hb.plane Q₂ a) = δ) ∧
      ∀ y ∈ Hb.sect C R Q₂ a, Metric.infDist y (Hb.plane Q₁ a) = δ

theorem c43_true : c43 := by
  intro C a Q₁ Q₂ R _ ha _ _
  refine ⟨|inner ℝ (Q₁ - Q₂) a| / ‖a‖, ?_, ?_⟩
  · rintro x ⟨-, hx⟩
    rw [Hb.infDist_plane x Q₂ a ha]
    simp only [Hb.plane, Set.mem_ofPred_eq] at hx
    rw [show x - Q₂ = (x - Q₁) + (Q₁ - Q₂) by abel, inner_add_left, hx, zero_add]
  · rintro y ⟨-, hy⟩
    rw [Hb.infDist_plane y Q₁ a ha]
    simp only [Hb.plane, Set.mem_ofPred_eq] at hy
    rw [show y - Q₁ = (y - Q₂) - (Q₁ - Q₂) by abel, inner_sub_left, hy, zero_sub, abs_neg]

/-- hero-stereometrica-i-13-c (Hero, *Stereometrica* I 13.2): "...for it has been shown in Euclid's
*Elements* that every cone is a third part of the cylinder having the same base and equal height." -/
def c44 : Prop :=
  ∀ (c p : Pt) (r h : ℝ), 0 < r → 0 < h →
    3 * volume (Hb.coneOver (Metric.closedBall c r) p h) = volume (Set.Icc (0 : ℝ) h ×ˢ Metric.closedBall c r)

theorem c44_true : c44 := fun _ p _ h _ hh =>
  Hb.cone_vol _ Metric.isClosed_closedBall.measurableSet p h hh

/-- hero-stereometrica-i-20-c (Hero, *Stereometrica* I 20.2): "You will find its surface thus: make the
diameter three and a seventh times, since the perimeter is three times and a seventh the diameter." -/
def c45 : Prop := ∀ d : ℝ, 0 < d → π * d = (3 + 1 / 7) * d

theorem c45_false : ¬ c45 := by
  intro h
  have := h 1 one_pos
  exact Hb.pi_ne (by linarith)

/-- hero-stereometrica-i-21-r (Hero, *Stereometrica* I 21.2): "If you wish to measure the surface, take the
circles of the base and of the top, and having added them take the half; this times the length; and so much
will the surface of the column be." The circles are read as their perimeters (the preceding cylinder rule
multiplies the perimeter by the axis), the length as the column's height. The surface is the actual lateral
surface of the frustum (end radii `r₁`, `r₂`, axis `u`, height `H`), its area `π/4` times Mathlib's unnormalized
2-dimensional Hausdorff measure (the normalization that gives Lebesgue area on planes); a circle's perimeter is
`2πr`. -/
def c46 : Prop :=
  ∀ (o u : Hb.E3) (r₁ r₂ H : ℝ), 0 < r₁ → 0 < r₂ → 0 < H → ‖u‖ = 1 →
    π / 4 * (Measure.hausdorffMeasure 2 {p : Hb.E3 | 0 ≤ inner ℝ (p - o) u ∧ inner ℝ (p - o) u ≤ H ∧
        ‖(p - o) - inner ℝ (p - o) u • u‖ = r₁ + (r₂ - r₁) * inner ℝ (p - o) u / H}).toReal =
      (2 * π * r₁ + 2 * π * r₂) / 2 * H

/-- hero-stereometrica-i-29a (Hero, *Stereometrica* I 29): "The plinth is composed of these numbers 6, 8, 9,
12: the 8 to the 6 in sesquitertian ratio, in which is the harmony of the fourth; the 9 to the 6 in double
ratio, in which is that of the octave." (The scribe's 9; the editor suspects a lacuna, 9 : 6 being the
fifth and 12 : 6 the octave.) -/
def c47 : Prop := (8 : ℚ) / 6 = 4 / 3 ∧ (9 : ℚ) / 6 = 2

theorem c47_false : ¬ c47 := by
  rintro ⟨-, h⟩; norm_num at h

/-- hero-stereometrica-i-29b (Hero, *Stereometrica* I 29): "...it tests all the proportions too: the
arithmetic is in 6 and 9 and 12; for by what the middle exceeds the first, three, it is exceeded by the
last." -/
def c48 : Prop := (9 : ℤ) - 6 = 3 ∧ (12 : ℤ) - 9 = 3

theorem c48_true : c48 := by norm_num [c48]

/-- hero-stereometrica-i-29c (Hero, *Stereometrica* I 29): "the geometric is that of the four: for the ratio
that 8 has to 6, this 12 has to 9, and the ratio is sesquitertian." (The harmonic test that follows breaks
off and is not stated.) -/
def c49 : Prop := (8 : ℚ) / 6 = 12 / 9 ∧ (8 : ℚ) / 6 = 4 / 3

theorem c49_true : c49 := by norm_num [c49]

/-- hero-stereometrica-i-41-r (Hero, *Stereometrica* I 41.4): "Of a segment of a sphere ... multiply all
through one another, and of the result take in general the half and the 1/42, since of every sphere the half
and 1/42 part of the cube of the diameter is equal to the sphere." The segment rule ("multiply all") does not
say which lines; the stated clause is the reason given for it. -/
def c50 : Prop :=
  ∀ (z₀ : ℝ) (c : Pt) (r : ℝ), 0 < r → (volume (Hb.sball z₀ c r)).toReal = (1 / 2 + 1 / 42) * (2 * r) ^ 3

theorem c50_false : ¬ c50 := by
  intro h
  have := h 0 0 1 one_pos
  rw [Hb.sball_toReal 0 0 zero_le_one] at this
  exact Hb.pi_ne (by linarith)

/-- The width of a solid along a direction `e`: the spread of `⟪p, e⟫` over its points. -/
private noncomputable def wid (K : Set Hb.E3) (e : Hb.E3) : ℝ :=
  sSup ((fun p => inner ℝ p e) '' K) - sInf ((fun p => inner ℝ p e) '' K)

/-- hero-stereometrica-i-47 (Hero, *Stereometrica* I 47): "Of a pool and a well and openings of vaults and
walls and stones and bricks and beams and figures of any kind whatever, if you learn the length and the
breadth and the depth or the height, and wish to know how many keramia it holds or how many solid feet it
makes, do thus: multiply the length by the breadth and the result by the depth or the height; and so many
keramia or solid feet there will be." Stated for any solid (bounded, measurable, with interior points), its
length, breadth and depth being its widths along any three perpendicular directions. -/
def c51 : Prop :=
  ∀ (K : Set Hb.E3) (e : OrthonormalBasis (Fin 3) ℝ Hb.E3), MeasurableSet K → Bornology.IsBounded K →
    (interior K).Nonempty → (volume K).toReal = wid K (e 0) * wid K (e 1) * wid K (e 2)

/-- hero-stereometrica-ii-3 (Hero, *Stereometrica* II 3): "Of a pool and a well and a cup and a column and
walls and stones and bricks and beams, whatever the figure, if someone states the length and the breadth and
the depth or the height and someone asks how many keramia it holds or how many solid feet it makes, we will
find thus: I multiply the length by the breadth and the result by the depth or the height; and so many
keramia or solid feet there will be." Stated as c51. -/
def c55 : Prop :=
  ∀ (K : Set Hb.E3) (e : OrthonormalBasis (Fin 3) ℝ Hb.E3), MeasurableSet K → Bornology.IsBounded K →
    (interior K).Nonempty → (volume K).toReal = wid K (e 0) * wid K (e 1) * wid K (e 2)

private lemma wid_two (K : Set Hb.E3) (hK : K ⊆ Metric.closedBall 0 1) (e : Hb.E3) (he : ‖e‖ = 1)
    (h1 : e ∈ K) (h2 : -e ∈ K) : wid K e = 2 := by
  have hs : sSup ((fun p => inner ℝ p e) '' K) = 1 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨e, h1, by simp [real_inner_self_eq_norm_sq, he]⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp1 := hK hp
    rw [Metric.mem_closedBall, dist_zero_right] at hp1
    calc inner ℝ p e ≤ ‖p‖ * ‖e‖ := real_inner_le_norm p e
      _ ≤ 1 := by rw [he, mul_one]; exact hp1
  have hi : sInf ((fun p => inner ℝ p e) '' K) = -1 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨-e, h2, by simp [inner_neg_left, real_inner_self_eq_norm_sq, he]⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp1 := hK hp
    rw [Metric.mem_closedBall, dist_zero_right] at hp1
    have := neg_le_of_abs_le ((abs_real_inner_le_norm p e).trans (show ‖p‖ * ‖e‖ ≤ 1 by rw [he, mul_one]; exact hp1))
    simpa using this
  simp only [wid, hs, hi]; norm_num

/-- The ball and the ball less a smaller concentric ball have the same widths (2 along every axis) but
different volumes. -/
lemma Hb.well_counter : ¬ ∀ (K : Set Hb.E3) (e : OrthonormalBasis (Fin 3) ℝ Hb.E3), MeasurableSet K →
    Bornology.IsBounded K → (interior K).Nonempty →
    (volume K).toReal = wid K (e 0) * wid K (e 1) * wid K (e 2) := by
  intro h
  set e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hn : ∀ i, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  have mK1 : ∀ i, e i ∈ Metric.closedBall (0 : Hb.E3) 1 ∧ -e i ∈ Metric.closedBall (0 : Hb.E3) 1 := fun i => by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_neg, hn, le_refl, and_self]
  have mK2 : ∀ i, e i ∈ Metric.closedBall (0 : Hb.E3) 1 \ Metric.ball 0 (1 / 2) ∧
      -e i ∈ Metric.closedBall (0 : Hb.E3) 1 \ Metric.ball 0 (1 / 2) := fun i => by
    simp only [Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, norm_neg, hn, not_lt]
    norm_num
  have w1 : ∀ i, wid (Metric.closedBall (0 : Hb.E3) 1) (e i) = 2 := fun i =>
    wid_two _ subset_rfl _ (hn i) (mK1 i).1 (mK1 i).2
  have w2 : ∀ i, wid (Metric.closedBall (0 : Hb.E3) 1 \ Metric.ball 0 (1 / 2)) (e i) = 2 := fun i =>
    wid_two _ Set.diff_subset _ (hn i) (mK2 i).1 (mK2 i).2
  have v1 := h (Metric.closedBall 0 1) e measurableSet_closedBall Metric.isBounded_closedBall
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
  have hint : (interior (Metric.closedBall (0 : Hb.E3) 1 \ Metric.ball 0 (1 / 2))).Nonempty := by
    refine ⟨(3 / 4 : ℝ) • e 0, interior_maximal ?_ Metric.isOpen_ball
      (Metric.mem_ball_self (show (0 : ℝ) < 1 / 8 by norm_num))⟩
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hx0 : ‖(3 / 4 : ℝ) • e 0‖ = 3 / 4 := by rw [norm_smul, hn]; norm_num
    have t1 := norm_sub_norm_le y ((3 / 4 : ℝ) • e 0)
    have t2 := norm_sub_norm_le ((3 / 4 : ℝ) • e 0) y
    rw [norm_sub_rev] at t2
    simp only [Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
    constructor <;> linarith
  have v2 := h (Metric.closedBall 0 1 \ Metric.ball 0 (1 / 2)) e
    (measurableSet_closedBall.diff measurableSet_ball) (Metric.isBounded_closedBall.subset Set.diff_subset) hint
  rw [w1, w1, w1] at v1
  rw [w2, w2, w2] at v2
  have hsub : Metric.ball (0 : Hb.E3) (1 / 2) ⊆ Metric.closedBall 0 1 :=
    (Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall
  have hU := measure_union (μ := volume) (Set.disjoint_sdiff_left :
    Disjoint (Metric.closedBall (0 : Hb.E3) 1 \ Metric.ball 0 (1 / 2)) (Metric.ball 0 (1 / 2))) measurableSet_ball
  rw [Set.diff_union_of_subset hsub] at hU
  have hU' := congrArg ENNReal.toReal hU
  rw [ENNReal.toReal_add ((measure_mono Set.diff_subset).trans_lt measure_closedBall_lt_top).ne
    measure_ball_lt_top.ne] at hU'
  have hpos : 0 < (volume (Metric.ball (0 : Hb.E3) (1 / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  linarith

theorem c51_false : ¬ c51 := Hb.well_counter

theorem c55_false : ¬ c55 := Hb.well_counter

/-- hero-stereometrica-i-85 (Hero, *Stereometrica* I 85): "To find the solid of the space of a quarter conch.
Do thus: cube the diameter; this eleven times; of which the 1/84 gives the feet. If of a hemisphere, by the
same method by 42; it gives the feet. If of a sphere, of which the 1/21 gives the feet." -/
def c52 : Prop :=
  ∀ (z₀ : ℝ) (c : Pt) (r : ℝ), 0 < r →
    (volume (Hb.sball z₀ c r ∩ {x | z₀ ≤ x.1 ∧ c 0 ≤ x.2 0})).toReal = 11 * (2 * r) ^ 3 / 84 ∧
    (volume (Hb.sball z₀ c r ∩ {x | z₀ ≤ x.1})).toReal = 11 * (2 * r) ^ 3 / 42 ∧
    (volume (Hb.sball z₀ c r)).toReal = 11 * (2 * r) ^ 3 / 21

theorem c52_false : ¬ c52 := by
  intro h
  have := (h 0 0 1 one_pos).2.2
  rw [Hb.sball_toReal 0 0 zero_le_one] at this
  exact Hb.pi_ne (by linarith)

/-- hero-stereometrica-i-92-c (Hero, *Stereometrica* I 92): "We will measure an ellipse whose greater axis is
16 feet, the smaller 12 feet. Since in the *Conoids* Archimedes shows that the rectangle under the axes is
equal in square to the square on the diameter of a circle equal to the ellipse ..." -/
def c53 : Prop :=
  ∀ (O e₁ e₂ : Pt) (a b : ℝ), ‖e₁‖ = 1 → ‖e₂‖ = 1 → inner ℝ e₁ e₂ = 0 → 0 < a → 0 < b →
    ∀ (O' : Pt) (D : ℝ), 0 < D → area (Metric.closedBall O' (D / 2)) = area (Hb.ellipse O e₁ e₂ a b) →
      (2 * a) * (2 * b) = D ^ 2

theorem c53_true : c53 := by
  intro O e₁ e₂ a b h1 h2 h12 ha hb O' D hD h
  rw [Hb.ellipse, BookI.Prop39to42Aux.area_aff_image, BookI.Prop39to42Aux.cross_smul_left,
    BookI.Prop39to42Aux.cross_smul_right, Hb.area_cball _ (by linarith), Hb.area_cball _ zero_le_one] at h
  have n1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := Hb.dsq e₁ 0; rw [dist_zero_right, h1] at this; simp at this; linarith
  have n2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have := Hb.dsq e₂ 0; rw [dist_zero_right, h2] at this; simp at this; linarith
  rw [Hb.inn] at h12
  have hc : |BookI.Prop39to42Aux.cross e₁ e₂| = 1 := by
    have hsq : BookI.Prop39to42Aux.cross e₁ e₂ ^ 2 = 1 := by
      simp only [BookI.Prop39to42Aux.cross]
      linear_combination (e₂ 0 ^ 2 + e₂ 1 ^ 2) * n1 + n2 - (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * h12
    exact (pow_left_inj₀ (abs_nonneg _) zero_le_one two_ne_zero).1 (by rw [sq_abs, hsq]; norm_num)
  rw [abs_mul, abs_mul, hc, abs_of_pos ha, abs_of_pos hb] at h
  have hp := pi_pos
  nlinarith

/-- hero-stereometrica-i-93-c (Hero, *Stereometrica* I 93): "Archimedes proved in the *Method*, as was said
before, that every segment contained by a straight line and a section of a right-angled cone, that is a
parabola, is four-thirds of the triangle having the same base as it and equal height." -/
def c54 : Prop :=
  ∀ (O u v : Pt) (t₁ t₂ : ℝ), u ≠ 0 → v ≠ 0 → inner ℝ u v = 0 → t₁ < t₂ → ∀ X : Pt,
    (∀ Y ∈ BookI.Prop39to42Aux.aff O u v '' Hb.stdSeg t₁ t₂,
      Hb.hgt (Hb.parPt O u v t₁) (Hb.parPt O u v t₂) Y ≤ Hb.hgt (Hb.parPt O u v t₁) (Hb.parPt O u v t₂) X) →
    (∃ Y ∈ BookI.Prop39to42Aux.aff O u v '' Hb.stdSeg t₁ t₂,
      Hb.hgt (Hb.parPt O u v t₁) (Hb.parPt O u v t₂) Y = Hb.hgt (Hb.parPt O u v t₁) (Hb.parPt O u v t₂) X) →
    area (BookI.Prop39to42Aux.aff O u v '' Hb.stdSeg t₁ t₂) =
      4 / 3 * area (convexHull ℝ {Hb.parPt O u v t₁, Hb.parPt O u v t₂, X})

theorem c54_true : c54 := by
  intro O u v t₁ t₂ hu hv huv ht X hmax ⟨Y₀, hY₀, hY₀X⟩
  set cr := BookI.Prop39to42Aux.cross u v with hcr
  have hcr0 : cr ≠ 0 := by
    rw [Hb.inn] at huv
    have nu : 0 < u 0 ^ 2 + u 1 ^ 2 := by
      have := Hb.dsq u 0; simp only [PiLp.zero_apply, sub_zero] at this
      rw [← this]; exact pow_pos (dist_pos.2 hu) 2
    have nv : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      have := Hb.dsq v 0; simp only [PiLp.zero_apply, sub_zero] at this
      rw [← this]; exact pow_pos (dist_pos.2 hv) 2
    intro h0
    have : cr ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [hcr, BookI.Prop39to42Aux.cross]
      linear_combination (-(u 0 * v 0 + u 1 * v 1)) * huv
    rw [h0] at this; nlinarith [mul_pos nu nv]
  set Δ := t₂ - t₁ with hΔ
  have hΔ0 : 0 < Δ := by linarith
  have hc : ∀ x : Pt, BookI.Prop39to42Aux.cross (Hb.parPt O u v t₂ - Hb.parPt O u v t₁)
      (BookI.Prop39to42Aux.aff O u v x - Hb.parPt O u v t₁) = Δ * (x 1 - ((t₁ + t₂) * x 0 - t₁ * t₂)) * cr := by
    intro x
    simp only [hcr, hΔ, BookI.Prop39to42Aux.cross, BookI.Prop39to42Aux.aff_apply, Hb.parPt, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  set m := (t₁ + t₂) / 2 with hm
  have hmid : BookI.Prop39to42Aux.aff O u v !₂[m, m ^ 2] ∈ BookI.Prop39to42Aux.aff O u v '' Hb.stdSeg t₁ t₂ :=
    ⟨_, ⟨by simp; linarith, by simp; linarith, by simp, by simp; nlinarith⟩, rfl⟩
  have cmid : |BookI.Prop39to42Aux.cross (Hb.parPt O u v t₂ - Hb.parPt O u v t₁)
      (BookI.Prop39to42Aux.aff O u v !₂[m, m ^ 2] - Hb.parPt O u v t₁)| = Δ ^ 3 / 4 * |cr| := by
    have ev0 : (!₂[m, m ^ 2] : Pt) 0 = m := by simp
    have ev1 : (!₂[m, m ^ 2] : Pt) 1 = m ^ 2 := by simp
    rw [hc, ev0, ev1, abs_mul, abs_mul, abs_of_pos hΔ0, show m ^ 2 - ((t₁ + t₂) * m - t₁ * t₂) = -(Δ ^ 2 / 4) by
      rw [hm, hΔ]; ring, abs_neg, abs_of_nonneg (by positivity)]
    ring
  have cle : ∀ Y ∈ BookI.Prop39to42Aux.aff O u v '' Hb.stdSeg t₁ t₂,
      |BookI.Prop39to42Aux.cross (Hb.parPt O u v t₂ - Hb.parPt O u v t₁) (Y - Hb.parPt O u v t₁)| ≤
        Δ ^ 3 / 4 * |cr| := by
    rintro _ ⟨x, ⟨h1, h2, h3, h4⟩, rfl⟩
    rw [hc, abs_mul, abs_mul, abs_of_pos hΔ0]
    have : |x 1 - ((t₁ + t₂) * x 0 - t₁ * t₂)| ≤ Δ ^ 2 / 4 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0 - m)]
    calc Δ * |x 1 - ((t₁ + t₂) * x 0 - t₁ * t₂)| * |cr| ≤ Δ * (Δ ^ 2 / 4) * |cr| := by gcongr
      _ = Δ ^ 3 / 4 * |cr| := by ring
  have hd : 0 < dist (Hb.parPt O u v t₁) (Hb.parPt O u v t₂) := by
    apply dist_pos.2
    intro h0
    have h1 := cmid
    rw [h0, sub_self] at h1
    have hz : ∀ w : Pt, BookI.Prop39to42Aux.cross 0 w = 0 := by
      intro w; simp [BookI.Prop39to42Aux.cross]
    rw [hz, abs_zero] at h1
    have : 0 < Δ ^ 3 / 4 * |cr| := by positivity
    linarith
  have hX1 := hmax _ hmid
  simp only [Hb.hgt] at hX1 hY₀X
  rw [div_le_div_iff_of_pos_right hd, cmid] at hX1
  rw [div_left_inj₀ hd.ne'] at hY₀X
  have hX : |BookI.Prop39to42Aux.cross (Hb.parPt O u v t₂ - Hb.parPt O u v t₁) (X - Hb.parPt O u v t₁)| =
      Δ ^ 3 / 4 * |cr| := le_antisymm (hY₀X ▸ cle _ hY₀) hX1
  have hdet : BookI.Prop43to46Aux.det2 (Hb.parPt O u v t₂ - Hb.parPt O u v t₁) (X - Hb.parPt O u v t₁) =
      BookI.Prop39to42Aux.cross (Hb.parPt O u v t₂ - Hb.parPt O u v t₁) (X - Hb.parPt O u v t₁) := rfl
  have hai : AffineIndependent ℝ ![Hb.parPt O u v t₁, Hb.parPt O u v t₂, X] := by
    rw [BookI.Prop43to46Aux.affInd_iff, hdet]
    intro h0; rw [h0, abs_zero] at hX
    have : 0 < Δ ^ 3 / 4 * |cr| := by positivity
    linarith
  rw [BookI.Prop43to46Aux.area_tri hai, hdet, hX, BookI.Prop39to42Aux.area_aff_image, Hb.area_std t₁ t₂ ht.le]
  ring

/-- hero-stereometrica-ii-27-c (Hero, *Stereometrica* II 27.2): "As here the rod has a certain ratio to its
own shadow, so also the tree to its own shadow, and the column." -/
def c56 : Prop :=
  ∀ A B E C D F : Pt, B ≠ E → D ≠ F → A ≠ B → C ≠ D → D ∈ line[ℝ, B, E] → F ∈ line[ℝ, B, E] →
    inner ℝ (A - B) (E - B) = 0 → inner ℝ (C - D) (F - D) = 0 → (∃ k : ℝ, C - F = k • (A - E)) →
    dist A B / dist B E = dist C D / dist D F

theorem c56_true : c56 := by
  intro A B E C D F hBE hDF hAB hCD hD hF hA hC ⟨k, hk⟩
  obtain ⟨d, rfl⟩ := Hb.mem_line hD
  obtain ⟨f, rfl⟩ := Hb.mem_line hF
  have hC' : C = B + f • (E - B) + k • (A - E) := by rw [← hk]; abel
  subst hC'
  rw [Hb.inn] at hA hC
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hA hC
  have hG : (E 0 - B 0) ^ 2 + (E 1 - B 1) ^ 2 ≠ 0 := by
    intro h; apply hBE
    have h0 : E 0 - B 0 = 0 := by nlinarith [sq_nonneg (E 0 - B 0), sq_nonneg (E 1 - B 1)]
    have h1 : E 1 - B 1 = 0 := by nlinarith [sq_nonneg (E 0 - B 0), sq_nonneg (E 1 - B 1)]
    ext i; fin_cases i <;> simp <;> linarith
  have hfd : f - d ≠ 0 := by
    intro h; apply hDF; rw [sub_eq_zero.1 h]
  have h1 : (f - d) * ((f - d - k) * ((E 0 - B 0) ^ 2 + (E 1 - B 1) ^ 2)) = 0 := by
    linear_combination hC - (f - d) * k * hA
  have hk' : k = f - d := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hfd
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · exact absurd h hG
  subst hk'
  rw [show dist (B + f • (E - B) + (f - d) • (A - E)) (B + d • (E - B)) = |f - d| * dist A B by
      rw [dist_eq_norm, show B + f • (E - B) + (f - d) • (A - E) - (B + d • (E - B)) = (f - d) • (A - B) by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        norm_smul, Real.norm_eq_abs, ← dist_eq_norm],
    show dist (B + d • (E - B)) (B + f • (E - B)) = |f - d| * dist B E by
      rw [dist_comm, dist_eq_norm, show B + f • (E - B) - (B + d • (E - B)) = (f - d) • (E - B) by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]]
  rw [mul_div_mul_left _ _ (abs_ne_zero.2 hfd)]

/-- hero-stereometrica-ii-34-c (Hero, *Stereometrica* II 34): "...together 20 feet; these by themselves 400;
and again by the 20, 8000; and it became a cube; of which the half, 4000; and again of these the 1/21,
190 1/2 1/3 1/7 [sic]; together 4190 ... feet. So much will the sphere be, as Apollonius has it in the third
book of the *Logistica*." Stated: the worked problem's answer, the (solid) sphere of diameter 20 is
4190 1/3 1/7 feet (190 1/3 1/7 being the scribe's figure for 4000/21). -/
def c57 : Prop := ∀ c : Hb.E3, (volume (Metric.closedBall c 10)).toReal = 4190 + 1 / 3 + 1 / 7

theorem c57_false : ¬ c57 := by
  intro h
  have := h 0
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)] at this
  exact Hb.pi_ne (by linarith)

/-! Prisms and pyramids in space (c58). -/

private def tet3 (a b c d : Hb.E3) : Set Hb.E3 := convexHull ℝ {a, b, c, d}
private def pri3 (a b c w : Hb.E3) : Set Hb.E3 := convexHull ℝ {a, b, c, a + w, b + w, c + w}
private def ppd3 (a u v w : Hb.E3) : Set Hb.E3 :=
  convexHull ℝ {a, a + u, a + v, a + u + v, a + w, a + u + w, a + v + w, a + u + v + w}

/-- A triangular prism splits into three tetrahedra of equal volume meeting in null sets. -/
private def prismSplit : Prop :=
  ∀ a b c w : Hb.E3, AffineIndependent ℝ ![a, b, c, a + w] →
    tet3 a b c (a + w) ∪ tet3 b c (a + w) (b + w) ∪ tet3 c (a + w) (b + w) (c + w) = pri3 a b c w ∧
    (volume (tet3 a b c (a + w) ∩ tet3 b c (a + w) (b + w))).toReal = 0 ∧
    (volume (tet3 a b c (a + w) ∩ tet3 c (a + w) (b + w) (c + w))).toReal = 0 ∧
    (volume (tet3 b c (a + w) (b + w) ∩ tet3 c (a + w) (b + w) (c + w))).toReal = 0 ∧
    (volume (tet3 a b c (a + w))).toReal = (volume (tet3 b c (a + w) (b + w))).toReal ∧
    (volume (tet3 b c (a + w) (b + w))).toReal = (volume (tet3 c (a + w) (b + w) (c + w))).toReal

/-- A triangular prism is triple the pyramid on the same base with equal height. -/
private def prismTriple : Prop :=
  ∀ a b c w p : Hb.E3, AffineIndependent ℝ ![a, b, c, a + w] →
    Metric.infDist p (affineSpan ℝ {a, b, c}) = Metric.infDist (a + w) (affineSpan ℝ {a, b, c}) →
    (volume (pri3 a b c w)).toReal = 3 * (volume (tet3 a b c p)).toReal

/-- hero-stereometrica-ii-57-c (Hero, *Stereometrica* II 57.3): "Why the third? Because every solid prism is
divided into three pyramids ... having triangular bases; and we have made it as a solid parallelepiped, and
the solid parallelepiped has two prisms, and each prism is triple its own pyramid ...; Euclid proved it in
the twelfth [book]." Stated in space `E3`, for prisms upright or oblique: every triangular prism is the
union of three tetrahedra of equal volume meeting in null sets; a parallelepiped is the union of two equal
triangular prisms meeting in a null set; each triangular prism is three times the pyramid with the same base and
equal height; hence the pyramid on a parallelogram base is a third of the parallelepiped on it with equal
height. -/
def c58 : Prop :=
  prismSplit ∧
  (∀ a u v w : Hb.E3, AffineIndependent ℝ ![a, a + u, a + v, a + w] →
    pri3 a (a + u) (a + v) w ∪ pri3 (a + u) (a + u + v) (a + v) w = ppd3 a u v w ∧
    (volume (pri3 a (a + u) (a + v) w ∩ pri3 (a + u) (a + u + v) (a + v) w)).toReal = 0 ∧
    (volume (pri3 a (a + u) (a + v) w)).toReal = (volume (pri3 (a + u) (a + u + v) (a + v) w)).toReal) ∧
  prismTriple ∧
  (∀ a u v w p : Hb.E3, AffineIndependent ℝ ![a, a + u, a + v, a + w] →
    Metric.infDist p (affineSpan ℝ {a, a + u, a + v}) =
      Metric.infDist (a + w) (affineSpan ℝ {a, a + u, a + v}) →
    (volume (convexHull ℝ {a, a + u, a + v, a + u + v, p})).toReal = 1 / 3 * (volume (ppd3 a u v w)).toReal)

/-- hero-stereometrica-ii-60-r (Hero, *Stereometrica* II 60.6): "If the pyramid has an obtuse-angled triangle
as base, multiply the area of the obtuse-angled triangle by the perpendicular and take the third, and you
will have the solid of the pyramid; likewise also if it is acute-angled." -/
def c59 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    ((π / 2 < ∠ b a c ∨ π / 2 < ∠ a b c ∨ π / 2 < ∠ a c b) ∨
      (∠ b a c < π / 2 ∧ ∠ a b c < π / 2 ∧ ∠ a c b < π / 2)) →
    ∀ (p : Pt) (h : ℝ), 0 < h →
      (volume (Hb.coneOver (convexHull ℝ {a, b, c}) p h)).toReal = area (convexHull ℝ {a, b, c}) * h / 3

theorem c59_true : c59 := by
  intro a b c _ _ p h hh
  have hB : MeasurableSet (convexHull ℝ ({a, b, c} : Set Pt)) :=
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed.measurableSet
  have hv := Hb.cone_vol _ hB p h hh
  rw [Hb.prism_vol] at hv
  have hv' := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le] at hv'
  rw [area]
  simp only [ENNReal.toReal_ofNat] at hv'
  linarith

/-- hero-stereometrica-ii-63-c (Hero, *Stereometrica* II 63.5): "The diameter can also be found without
circumscribing the circle. For since the [side] of the pentagon is equal in square to those of the hexagon and
of the decagon, the half of the side — I mean the half of the 12 — makes 6; these by themselves 36 feet; and
the 12 by themselves 144; from these take away the 36; remainder 108, whose square root is 10 1/3 1/15 feet.
So much will the side of the hexagon be; so much is the radius, for it is one [with it]." Stated: (Elements
XIII.10) in every circle the square on the pentagon's side equals the squares on the hexagon's and the
decagon's sides; and for a pentagon of side 12 the hexagon's side is the radius and its square is
`12² − 6²`. (The approximate root 10 1/3 1/15 is not stated.) -/
def c60 : Prop :=
  (∀ R : ℝ, 0 < R → Hb.polySide 5 R ^ 2 = Hb.polySide 6 R ^ 2 + Hb.polySide 10 R ^ 2) ∧
    ∀ R : ℝ, 0 < R → Hb.polySide 5 R = 12 → Hb.polySide 6 R = R ∧ R ^ 2 = 12 ^ 2 - (12 / 2) ^ 2

theorem c60_false : ¬ c60 := by
  rintro ⟨-, h⟩
  have hs : 0 < Real.sin (π / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨-, h2⟩ := h (6 / Real.sin (π / 5)) (by positivity) (by
    simp only [Hb.polySide, Nat.cast_ofNat]; rw [mul_assoc, div_mul_cancel₀ _ hs.ne']; norm_num)
  have e5 : Real.sin (π / 5) ^ 2 = 1 - ((1 + √5) / 4) ^ 2 := by rw [Real.sin_sq, Real.cos_pi_div_five]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_eq_iff (by positivity)] at h2
  have hq : √5 = 7 / 3 := by linear_combination (2 / 27) * h2 + 8 * e5 - (1 / 2) * h5
  rw [hq] at h5; norm_num at h5

/-- The prism over the base `B` (at height 0) whose top, at height `h`, is `B` shifted by `s`. -/
private def oblPrism (B : Set Pt) (s : Pt) (h : ℝ) : Set (ℝ × Pt) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ h ∧ x.2 - (x.1 / h) • s ∈ B}

/-- hero-stereometrica-ii-67 (Hero, *Stereometrica* II 67): "It has been shown in the twelfth of the
*Elements* that every prism having a triangular base is divided into three equal pyramids; whence it is
clear that every pyramid is a third part of the prism having the same base and equal height. And from these
it is clear that every pyramid standing on any figure whatever is a third part of the solid parallelepiped
having the same base and equal height." Stated for prisms upright or oblique (`oblPrism B s h`: the base `B`
at height 0 slid along to `B + s` at height `h`); "any figure" is a rectilineal figure, a finite union of
triangles with disjoint interiors; for such a base the "parallelepiped with the same base" is the prism on it. -/
def c61 : Prop :=
  (∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → ∀ (s : Pt) (h : ℝ), 0 < h →
    Hb.ThreePyramids (oblPrism (convexHull ℝ {a, b, c}) s h)) ∧
  (∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → ∀ (p s : Pt) (h : ℝ), 0 < h →
    3 * volume (Hb.coneOver (convexHull ℝ {a, b, c}) p h) = volume (oblPrism (convexHull ℝ {a, b, c}) s h)) ∧
  (∀ (n : ℕ) (a b c : Fin n → Pt), (∀ i, AffineIndependent ℝ ![a i, b i, c i]) →
    (Pairwise fun i j => Disjoint (interior (convexHull ℝ {a i, b i, c i}))
      (interior (convexHull ℝ {a j, b j, c j}))) →
    ∀ (p s : Pt) (h : ℝ), 0 < h →
      3 * volume (Hb.coneOver (⋃ i, convexHull ℝ {a i, b i, c i}) p h) =
        volume (oblPrism (⋃ i, convexHull ℝ {a i, b i, c i}) s h))

end OldestOpen.Listed.r3u52
