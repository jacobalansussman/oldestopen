import OldestOpen.Euclid.Basic

/-!
# Archimedes, *Quadrature of the Parabola*, Propositions 17–24

Everything lives in the Euclidean plane `Pt` of `OldestOpen.Euclid.Basic`; area is Lebesgue measure (`area`).

## Conventions

* **Parabola** ("section of a right-angled cone", ὀρθογωνίου κώνου τομά). A `Parabola` is a Euclidean motion
  `frame : Pt ≃ᵃⁱ[ℝ] Pt` together with a number `a > 0`; its points are `pt x = frame (x, a x²)` for `x : ℝ`.
  So a parabola is, up to a rigid motion, the curve `y = a x²`; every parabola in the plane is of this form.
* **Diameter**. The diameters of the section are the lines parallel to its axis; their common direction is
  `diameter`, the image under the motion of the `y`-direction. "The line through `M` parallel to the diameter" is
  `AffineSubspace.mk' M P.diameter`.
* **Segment** (τμᾶμα) cut off by the chord joining `pt s` and `pt t` (`s < t`):
  - its **arc** is `pt '' [s, t]`;
  - its **base** (βάσις) is the straight line through `pt s` and `pt t` (`base s t`);
  - the segment itself, as a plane figure, is `region s t`: the closed region bounded by the chord and the arc, i.e.
    the image under the motion of `{(x, y) | s ≤ x ≤ t, a x² ≤ y ≤ chord(x)}`, where `chord` is the line through
    `(s, a s²)` and `(t, a t²)`.
* **Height and vertex**, as Archimedes defines them at the end of Prop. 17: the *height* (ὕψος) is the greatest
  perpendicular from the curve to the base, `height s t = sup { perp Q (base s t) | Q ∈ arc }`, where
  `perp Q L = Metric.infDist Q L` is the length of the perpendicular from `Q` to the line `L`; the *vertex*
  (κορυφά) is a point of the arc from which that greatest perpendicular is drawn (`IsVertex`).
* A **triangle with the same base as the segment and equal height** is `convexHull ℝ {pt s, pt t, X}` for a point
  `X` whose perpendicular to the base equals the height; it is **inscribed** when `X` also lies on the arc.
* "Magnitudes"/"areas" in Props. 22–23 are real numbers; "each four times the next" is `A i = 4 * A (i + 1)`.
-/

namespace OldestOpen.Archimedes.QP

open OldestOpen.Euclid MeasureTheory Set

noncomputable section

/-- The point with coordinates `(x, y)`. -/
noncomputable def xy (x y : ℝ) : Pt := !₂[x, y]

@[simp] lemma xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] lemma xy_one (x y : ℝ) : xy x y 1 = y := rfl

/-- Length of the perpendicular from `Q` to the line `L`. -/
noncomputable def perp (Q : Pt) (L : AffineSubspace ℝ Pt) : ℝ := Metric.infDist Q (L : Set Pt)

/-- A parabola: a rigid motion of the curve `y = a x²` with `a > 0`. -/
structure Parabola where
  frame : Pt ≃ᵃⁱ[ℝ] Pt
  a : ℝ
  ha : 0 < a

namespace Parabola

variable (P : Parabola)

/-- The point of the parabola with parameter `x`, i.e. the image of `(x, a x²)`. -/
noncomputable def pt (x : ℝ) : Pt := P.frame (xy x (P.a * x ^ 2))

/-- The parabola as a set of points. -/
def curve : Set Pt := range P.pt

/-- The direction of the diameters (the axis direction). -/
noncomputable def diameter : Submodule ℝ Pt := Submodule.span ℝ {P.frame.linearIsometryEquiv (xy 0 1)}

/-- The arc of the parabola cut off by the chord from `pt s` to `pt t`. -/
def arc (s t : ℝ) : Set Pt := P.pt '' Icc s t

/-- The base of the segment: the straight line through `pt s` and `pt t`. -/
noncomputable def base (s t : ℝ) : AffineSubspace ℝ Pt := line[ℝ, P.pt s, P.pt t]

/-- The segment cut off by the chord from `pt s` to `pt t`, as a closed plane region bounded by chord and arc. -/
def region (s t : ℝ) : Set Pt :=
  P.frame '' {q : Pt | q 0 ∈ Icc s t ∧ P.a * q 0 ^ 2 ≤ q 1 ∧ q 1 ≤ P.a * (s + t) * q 0 - P.a * s * t}

/-- The height of the segment: the greatest perpendicular from the arc to the base. -/
noncomputable def height (s t : ℝ) : ℝ := sSup ((fun Q => perp Q (P.base s t)) '' P.arc s t)

/-- `V` is a vertex of the segment: a point of the arc from which the greatest perpendicular to the base is drawn. -/
def IsVertex (s t : ℝ) (V : Pt) : Prop :=
  V ∈ P.arc s t ∧ ∀ Q ∈ P.arc s t, perp Q (P.base s t) ≤ perp V (P.base s t)

end Parabola

/-! ## The statements -/

/-- `archimedes-quadrature-of-the-parabola-17`: For every parabola, every chord from parameter s to t (s < t), and every point X whose perpendicular distance to the base line equals the segment's height, the area of the segment equals 4/3 of the area of triangle (pt s, pt t, X). -/
def Prop17 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (X : Pt), s < t → perp X (P.base s t) = P.height s t →
    area (P.region s t) = 4 / 3 * area (convexHull ℝ {P.pt s, P.pt t, X})

/-- `archimedes-quadrature-of-the-parabola-18`: For every parabola and chord s < t, any point Q of the parabola lying on the line through the midpoint of the chord parallel to the axis is a vertex of the segment: it lies on the arc and its perpendicular distance to the base is at least that of every other point of the arc. -/
def Prop18 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (Q : Pt), s < t → Q ∈ P.curve →
    Q ∈ AffineSubspace.mk' (midpoint ℝ (P.pt s) (P.pt t)) P.diameter → P.IsVertex s t Q

/-- `archimedes-quadrature-of-the-parabola-19`: For every parabola and chord s < t, with D the midpoint of the chord and E the midpoint of either half (between D and an end of the chord): if Q is the point of the parabola on the line through D parallel to the axis and Q' the point of the parabola on the line through E parallel to the axis, then DQ = 4/3 EQ'. -/
def Prop19 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (Q Q' E : Pt), s < t →
    E = midpoint ℝ (P.pt s) (midpoint ℝ (P.pt s) (P.pt t)) ∨
      E = midpoint ℝ (P.pt t) (midpoint ℝ (P.pt s) (P.pt t)) →
    Q ∈ P.curve → Q ∈ AffineSubspace.mk' (midpoint ℝ (P.pt s) (P.pt t)) P.diameter →
    Q' ∈ P.curve → Q' ∈ AffineSubspace.mk' E P.diameter →
    dist (midpoint ℝ (P.pt s) (P.pt t)) Q = 4 / 3 * dist E Q'

/-- `archimedes-quadrature-of-the-parabola-20`: For every parabola and chord s < t, if X is a point of the arc whose perpendicular distance to the base equals the segment's height, then the area of triangle (pt s, pt t, X) is greater than half the area of the segment. -/
def Prop20 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (X : Pt), s < t → X ∈ P.arc s t → perp X (P.base s t) = P.height s t →
    area (convexHull ℝ {P.pt s, P.pt t, X}) > area (P.region s t) / 2

/-- `archimedes-quadrature-of-the-parabola-20-cor`: For every parabola, chord s < t and every eps > 0 there are points s = r0 < r1 < ... < rn = t such that the areas of the segments cut off by the chords from pt r_i to pt r_(i+1) add up to less than eps. -/
def Prop20Cor : Prop :=
  ∀ (P : Parabola) (s t ε : ℝ), s < t → 0 < ε →
    ∃ (n : ℕ) (r : ℕ → ℝ), r 0 = s ∧ r n = t ∧ (∀ i < n, r i < r (i + 1)) ∧
      ∑ i ∈ Finset.range n, area (P.region (r i) (r (i + 1))) < ε

/-- `archimedes-quadrature-of-the-parabola-21`: For every parabola and chord s < t: if pt r is a point of the arc whose distance to the base equals the height, and pt w is likewise the apex of the same-base, same-height inscribed triangle in one of the two remaining segments (on chord s-r or chord r-t), then the area of triangle (pt s, pt t, pt r) is 8 times the area of that smaller triangle. -/
def Prop21 : Prop :=
  ∀ (P : Parabola) (s t r w : ℝ), s < t → r ∈ Icc s t → perp (P.pt r) (P.base s t) = P.height s t →
    (w ∈ Icc s r → perp (P.pt w) (P.base s r) = P.height s r →
      area (convexHull ℝ {P.pt s, P.pt t, P.pt r}) = 8 * area (convexHull ℝ {P.pt s, P.pt r, P.pt w})) ∧
    (w ∈ Icc r t → perp (P.pt w) (P.base r t) = P.height r t →
      area (convexHull ℝ {P.pt s, P.pt t, P.pt r}) = 8 * area (convexHull ℝ {P.pt r, P.pt t, P.pt w}))

/-- `archimedes-quadrature-of-the-parabola-22`: For every parabola and chord s < t, every point X at the segment's height from the base, and every finite sequence A0, ..., An of reals with A0 = area of triangle (pt s, pt t, X) and A_i = 4 A_(i+1): the sum A0 + ... + An is less than the area of the segment. -/
def Prop22 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (X : Pt) (n : ℕ) (A : ℕ → ℝ), s < t → perp X (P.base s t) = P.height s t →
    A 0 = area (convexHull ℝ {P.pt s, P.pt t, X}) → (∀ i < n, A i = 4 * A (i + 1)) →
    ∑ i ∈ Finset.range (n + 1), A i < area (P.region s t)

/-- `archimedes-quadrature-of-the-parabola-23`: For every finite sequence of reals A0, ..., An with A_i = 4 A_(i+1) for i < n: A0 + ... + An + An/3 = 4/3 A0. -/
def Prop23 : Prop :=
  ∀ (n : ℕ) (A : ℕ → ℝ), (∀ i < n, A i = 4 * A (i + 1)) →
    ∑ i ∈ Finset.range (n + 1), A i + A n / 3 = 4 / 3 * A 0

/-- `archimedes-quadrature-of-the-parabola-24`: For every parabola, every chord from parameter s to t (s < t), and every point X whose perpendicular distance to the base line equals the segment's height, the area of the segment equals 4/3 of the area of triangle (pt s, pt t, X). -/
def Prop24 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (X : Pt), s < t → perp X (P.base s t) = P.height s t →
    area (P.region s t) = 4 / 3 * area (convexHull ℝ {P.pt s, P.pt t, X})

/-! ## Plane lemmas -/

/-- Twice the signed area of the triangle `A B C`. -/
def cross (A B C : Pt) : ℝ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

lemma dist_eq2 (p q : Pt) : dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> simp [h0, h1]

/-- Distance from a point to a line, by the cross product. -/
lemma infDist_line (B C X : Pt) (h : B ≠ C) :
    Metric.infDist X (line[ℝ, B, C] : Set Pt) = |cross B C X| / dist B C := by
  have hN : 0 < (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by
    by_contra hc
    replace hc := not_lt.mp hc
    have h0 : (C 0 - B 0) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (C 1 - B 1)]) (sq_nonneg _)
    have h1 : (C 1 - B 1) ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (C 0 - B 0)]) (sq_nonneg _)
    have h0' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    exact h (pt_ext (by linarith) (by linarith))
  have hN' := hN.ne'
  have hD : dist B C = √((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) := by
    rw [dist_eq2]; congr 1; ring
  have hDpos : 0 < √((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) := Real.sqrt_pos.2 hN
  rw [hD]
  apply le_antisymm
  · refine (Metric.infDist_le_dist_of_mem (AffineMap.lineMap_mem_affineSpan_pair
      (((C 0 - B 0) * (X 0 - B 0) + (C 1 - B 1) * (X 1 - B 1)) / ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2))
      B C)).trans (le_of_eq ?_)
    rw [dist_eq2, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_div' _ hN.le]
    congr 1
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross]
    field_simp
    ring
  · rw [Metric.le_infDist ⟨B, left_mem_affineSpan_pair ℝ B C⟩]
    intro y hy
    have hv : y -ᵥ B ∈ (line[ℝ, B, C]).direction :=
      AffineSubspace.vsub_mem_direction hy (left_mem_affineSpan_pair ℝ B C)
    rw [direction_affineSpan, mem_vectorSpan_pair_rev] at hv
    obtain ⟨r, hr⟩ := hv
    have hy0 : y 0 = B 0 + r * (C 0 - B 0) := by
      have := congrArg (· 0) hr; simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hy1 : y 1 = B 1 + r * (C 1 - B 1) := by
      have := congrArg (· 1) hr; simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    rw [div_le_iff₀ hDpos, dist_eq2, ← Real.sqrt_mul (by positivity), hy0, hy1]
    apply Real.abs_le_sqrt
    simp only [cross]
    nlinarith [sq_nonneg ((C 0 - B 0) * (X 0 - (B 0 + r * (C 0 - B 0))) +
      (C 1 - B 1) * (X 1 - (B 1 + r * (C 1 - B 1))))]

/-- The coordinate map `Pt → ℝ × ℝ`, which preserves Lebesgue measure. -/
def E (p : Pt) : ℝ × ℝ := (p 0, p 1)

lemma mpE : MeasurePreserving E volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma meas_cc (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1} := by
  apply IsClosed.measurableSet
  exact IsClosed.inter (isClosed_Icc.preimage continuous_fst)
    (IsClosed.inter (isClosed_le (hf.comp continuous_fst) continuous_snd)
      (isClosed_le continuous_snd (hg.comp continuous_fst)))

/-- Area of the closed region between two continuous graphs. -/
lemma vol_cc (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1} =
      ENNReal.ofReal (∫ x in a..b, (g x - f x)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (meas_cc f g hf hg a b)]
  have hfib : ∀ x, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1}) =
      (Icc a b).indicator (fun x => ENNReal.ofReal (g x - f x)) x := by
    intro x
    by_cases hx : x ∈ Icc a b
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1} = Icc (f x) (g x) := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, mem_Icc]
        exact ⟨fun h => h.2, fun h => ⟨mem_Icc.1 hx, h⟩⟩
      rw [this, Real.volume_Icc]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc a b ∧ f p.1 ≤ p.2 ∧ p.2 ≤ g p.1} = ∅ := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hx h.1
      rw [this, measure_empty]
  rw [lintegral_congr (fun x => hfib x), lintegral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hg.sub hf).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simp only [Pi.zero_apply]
    linarith [hfg x hx]

lemma integral_quad (c0 c1 c2 s t : ℝ) :
    ∫ x in s..t, (c0 + c1 * x + c2 * x ^ 2) =
      c0 * (t - s) + c1 * (t ^ 2 - s ^ 2) / 2 + c2 * (t ^ 3 - s ^ 3) / 3 := by
  have hF : ∀ x ∈ uIcc s t, HasDerivAt (fun x => c0 * x + c1 / 2 * x ^ 2 + c2 / 3 * x ^ 3)
      (c0 + c1 * x + c2 * x ^ 2) x := by
    intro x _
    have h := (((hasDerivAt_id x).const_mul c0).add ((hasDerivAt_pow 2 x).const_mul (c1 / 2))).add
      ((hasDerivAt_pow 3 x).const_mul (c2 / 3))
    convert h using 1
    · funext y; simp only [Pi.add_apply, id]
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x : ℝ => c0 + c1 * x + c2 * x ^ 2).intervalIntegrable _ _)]
  ring

/-- Area of a triangle, by the cross product. -/
lemma area_tri (A B C : Pt) : area (convexHull ℝ {A, B, C}) = |cross A B C| / 2 := by
  let lin : Pt →L[ℝ] Pt :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (B - A) + (EuclideanSpace.proj (1 : Fin 2)).smulRight (C - A)
  have hlin : ∀ x : Pt, lin x = x 0 • (B - A) + x 1 • (C - A) := by intro x; simp [lin]
  let g : Pt →ᵃ[ℝ] Pt := ⟨fun x => lin x + A, (lin : Pt →ₗ[ℝ] Pt), by
    intro p v; simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; abel⟩
  have hT : convexHull ℝ {A, B, C} = g '' convexHull ℝ {0, xy 1 0, xy 0 1} := by
    rw [AffineMap.image_convexHull]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton]
    congr 2
    · simp [g]
    · simp [g, hlin, xy]
    · simp [g, hlin, xy]
  have hT0 : convexHull ℝ {(0 : Pt), xy 1 0, xy 0 1} =
      E ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ (fun _ => (0 : ℝ)) p.1 ≤ p.2 ∧ p.2 ≤ (fun x => 1 - x) p.1} := by
    ext q
    simp only [mem_preimage, mem_ofPred_eq, E, mem_Icc]
    constructor
    · intro hq
      have hconv : Convex ℝ {q : Pt | (0 ≤ q 0 ∧ q 0 ≤ 1) ∧ 0 ≤ q 1 ∧ q 1 ≤ 1 - q 0} := by
        intro x hx y hy c d hc hd hcd
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
      have hsub : ({0, xy 1 0, xy 0 1} : Set Pt) ⊆
          {q : Pt | (0 ≤ q 0 ∧ q 0 ≤ 1) ∧ 0 ≤ q 1 ∧ q 1 ≤ 1 - q 0} := by
        intro p hp
        simp only [mem_insert_iff, mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> norm_num
      exact convexHull_min hsub hconv hq
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      have := (convex_convexHull ℝ ({0, xy 1 0, xy 0 1} : Set Pt)).sum_mem (t := Finset.univ)
        (w := ![1 - q 0 - q 1, q 0, q 1]) (z := ![0, xy 1 0, xy 0 1])
        (by intro i _; fin_cases i <;> simp <;> linarith)
        (by simp [Fin.sum_univ_three]; ring)
        (by intro i _; fin_cases i <;> apply subset_convexHull <;> simp)
      convert this using 1
      ext i; fin_cases i <;> simp [Fin.sum_univ_three]
  have hvol0 : volume (convexHull ℝ {(0 : Pt), xy 1 0, xy 0 1}) = ENNReal.ofReal (1 / 2) := by
    rw [hT0, mpE.measure_preimage (meas_cc _ _ continuous_const (by fun_prop) 0 1).nullMeasurableSet,
      vol_cc _ _ continuous_const (by fun_prop) zero_le_one (by intro x hx; show (0:ℝ) ≤ 1 - x; linarith [hx.2])]
    congr 1
    have := integral_quad 1 (-1) 0 0 1
    rw [intervalIntegral.integral_congr (g := fun x => 1 + -1 * x + 0 * x ^ 2) (fun x _ => by simp only; ring),
      this]
    norm_num
  have hdet : LinearMap.det (lin : Pt →ₗ[ℝ] Pt) = cross A B C := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hlin, cross]
    ring
  unfold area
  rw [hT]
  have himg : (g : Pt → Pt) '' convexHull ℝ {0, xy 1 0, xy 0 1} =
      (fun x => x + A) '' ((lin : Pt →ₗ[ℝ] Pt) '' convexHull ℝ {0, xy 1 0, xy 0 1}) := by
    rw [Set.image_image]; rfl
  rw [himg, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap, hvol0, hdet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by norm_num)]
  ring

lemma area_tri_dist (B C X : Pt) (h : B ≠ C) :
    area (convexHull ℝ {B, C, X}) = dist B C * Metric.infDist X (line[ℝ, B, C] : Set Pt) / 2 := by
  rw [area_tri, infDist_line B C X h]
  have : 0 < dist B C := dist_pos.2 h
  field_simp

/-- A rigid motion preserves area. -/
lemma area_image_frame (f : Pt ≃ᵃⁱ[ℝ] Pt) (S : Set Pt) : area (f '' S) = area S := by
  have hf : ∀ x, f x = f.linearIsometryEquiv x + f 0 := by
    intro x
    have := f.map_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this]; abel
  have : (f : Pt → Pt) = (fun x => x + f 0) ∘ f.linearIsometryEquiv := funext hf
  unfold area
  rw [this, Set.image_comp, Set.image_add_right, measure_preimage_add_right,
    LinearIsometryEquiv.image_eq_preimage_symm,
    f.linearIsometryEquiv.symm.measurePreserving.measure_preimage_emb
      f.linearIsometryEquiv.symm.toHomeomorph.measurableEmbedding]

lemma midpoint_xy (a b c d : ℝ) : midpoint ℝ (xy a b) (xy c d) = xy ((a + c) / 2) ((b + d) / 2) := by
  apply pt_ext <;> simp [midpoint_eq_smul_add] <;> ring

lemma dist_xy (a b c d : ℝ) : dist (xy a b) (xy c d) = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [dist_eq2]; simp

/-! ## The parabola in its frame -/

namespace Parabola

variable (P : Parabola)

lemma base_eq (s t : ℝ) :
    (P.base s t : Set Pt) = P.frame '' (line[ℝ, xy s (P.a * s ^ 2), xy t (P.a * t ^ 2)] : Set Pt) := by
  show ((line[ℝ, P.frame.toAffineMap (xy s (P.a * s ^ 2)), P.frame.toAffineMap (xy t (P.a * t ^ 2))] :
    AffineSubspace ℝ Pt) : Set Pt) = (P.frame.toAffineMap : Pt → Pt) '' _
  rw [← Set.image_pair, ← AffineSubspace.map_span, AffineSubspace.coe_map]

lemma pt_ne {s t : ℝ} (h : s ≠ t) : P.pt s ≠ P.pt t := by
  intro he
  have := congrArg (· 0) (P.frame.injective he)
  simp at this
  exact h this

lemma perp_pt {s t : ℝ} (hst : s < t) (x : ℝ) :
    perp (P.pt x) (P.base s t) = P.a * (t - s) * |(x - s) * (t - x)| / dist (P.pt s) (P.pt t) := by
  have hne : xy s (P.a * s ^ 2) ≠ xy t (P.a * t ^ 2) := by
    intro he; have := congrArg (· 0) he; simp at this; linarith
  rw [perp, base_eq, pt, Metric.infDist_image P.frame.isometry, infDist_line _ _ _ hne, pt, pt,
    P.frame.dist_map]
  congr 1
  rw [show cross (xy s (P.a * s ^ 2)) (xy t (P.a * t ^ 2)) (xy x (P.a * x ^ 2)) =
      -(P.a * (t - s)) * ((x - s) * (t - x)) by simp [cross]; ring, abs_mul, abs_neg,
    abs_of_pos (mul_pos P.ha (by linarith))]

lemma isGreatest_perp {s t : ℝ} (hst : s < t) :
    IsGreatest ((fun x => perp (P.pt x) (P.base s t)) '' Icc s t)
      (P.a * (t - s) ^ 3 / (4 * dist (P.pt s) (P.pt t))) := by
  have hK : 0 < dist (P.pt s) (P.pt t) := dist_pos.2 (P.pt_ne hst.ne)
  have hpos : 0 ≤ P.a * (t - s) := (mul_pos P.ha (by linarith)).le
  constructor
  · refine ⟨(s + t) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only
    rw [perp_pt P hst, abs_of_nonneg (by nlinarith), div_eq_div_iff hK.ne' (mul_pos four_pos hK).ne']
    ring
  · rintro y ⟨x, hx, rfl⟩
    simp only
    rw [perp_pt P hst, abs_of_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))]
    have key : (x - s) * (t - x) ≤ (t - s) ^ 2 / 4 := by nlinarith [sq_nonneg (x - (s + t) / 2)]
    calc P.a * (t - s) * ((x - s) * (t - x)) / dist (P.pt s) (P.pt t)
        ≤ P.a * (t - s) * ((t - s) ^ 2 / 4) / dist (P.pt s) (P.pt t) := by gcongr
      _ = P.a * (t - s) ^ 3 / (4 * dist (P.pt s) (P.pt t)) := by
          rw [div_eq_div_iff hK.ne' (mul_pos four_pos hK).ne']; ring

lemma height_eq {s t : ℝ} (hst : s < t) :
    P.height s t = P.a * (t - s) ^ 3 / (4 * dist (P.pt s) (P.pt t)) := by
  rw [height, arc, Set.image_image]
  exact (P.isGreatest_perp hst).csSup_eq

lemma tri_area {s t : ℝ} (hst : s < t) (X : Pt) (hX : perp X (P.base s t) = P.height s t) :
    area (convexHull ℝ {P.pt s, P.pt t, X}) = P.a * (t - s) ^ 3 / 8 := by
  have hK : 0 < dist (P.pt s) (P.pt t) := dist_pos.2 (P.pt_ne hst.ne)
  rw [area_tri_dist _ _ _ (P.pt_ne hst.ne)]
  change dist (P.pt s) (P.pt t) * perp X (P.base s t) / 2 = _
  rw [hX, P.height_eq hst]
  field_simp; ring

lemma region_area {s t : ℝ} (hst : s ≤ t) : area (P.region s t) = P.a * (t - s) ^ 3 / 6 := by
  rw [region, area_image_frame]
  unfold area
  have hset : {q : Pt | q 0 ∈ Icc s t ∧ P.a * q 0 ^ 2 ≤ q 1 ∧ q 1 ≤ P.a * (s + t) * q 0 - P.a * s * t} =
      E ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc s t ∧ (fun x => P.a * x ^ 2) p.1 ≤ p.2 ∧
        p.2 ≤ (fun x => P.a * (s + t) * x - P.a * s * t) p.1} := rfl
  have hv := vol_cc (fun x => P.a * x ^ 2) (fun x => P.a * (s + t) * x - P.a * s * t) (by fun_prop)
    (by fun_prop) hst (by
      intro x hx; show P.a * x ^ 2 ≤ P.a * (s + t) * x - P.a * s * t
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)) P.ha.le])
  rw [hset, mpE.measure_preimage (meas_cc (fun x => P.a * x ^ 2) (fun x => P.a * (s + t) * x - P.a * s * t)
    (by fun_prop) (by fun_prop) s t).nullMeasurableSet, hv]
  rw [intervalIntegral.integral_congr (g := fun x => -(P.a * s * t) + P.a * (s + t) * x + (-P.a) * x ^ 2)
    (fun x _ => by simp only; ring), integral_quad, ENNReal.toReal_ofReal]
  · ring
  · nlinarith [pow_nonneg (sub_nonneg.2 hst) 3, P.ha, mul_nonneg P.ha.le (pow_nonneg (sub_nonneg.2 hst) 3)]

lemma mem_diam (p q : Pt) : P.frame p ∈ AffineSubspace.mk' (P.frame q) P.diameter ↔ p 0 = q 0 := by
  rw [AffineSubspace.mem_mk', ← P.frame.map_vsub, diameter, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← LinearIsometryEquiv.map_smul] at hc
    have := congrArg (· 0) (P.frame.linearIsometryEquiv.injective hc)
    simp [xy] at this
    linarith
  · intro h
    refine ⟨p 1 - q 1, ?_⟩
    rw [← LinearIsometryEquiv.map_smul]
    congr 1
    apply pt_ext <;> simp [h]

lemma frame_midpoint (p q : Pt) : midpoint ℝ (P.frame p) (P.frame q) = P.frame (midpoint ℝ p q) :=
  (AffineMap.map_midpoint P.frame.toAffineMap p q).symm

lemma midpoint_pt (s t : ℝ) :
    midpoint ℝ (P.pt s) (P.pt t) = P.frame (xy ((s + t) / 2) ((P.a * s ^ 2 + P.a * t ^ 2) / 2)) := by
  rw [pt, pt, ← midpoint_xy, frame_midpoint]

/-- The point of the parabola on the diameter through `frame q` has parameter `q 0`. -/
lemma curve_diam {Q : Pt} (q : Pt) (hQ : Q ∈ P.curve) (hd : Q ∈ AffineSubspace.mk' (P.frame q) P.diameter) :
    Q = P.pt (q 0) := by
  obtain ⟨x, rfl⟩ := hQ
  rw [pt, mem_diam] at hd
  simp only at hd
  rw [pt, pt]
  simp only [xy_zero] at hd
  rw [hd]

lemma vertex_param {s t r : ℝ} (hst : s < t) (hr : r ∈ Icc s t)
    (h : perp (P.pt r) (P.base s t) = P.height s t) : r = (s + t) / 2 := by
  have hK : 0 < dist (P.pt s) (P.pt t) := dist_pos.2 (P.pt_ne hst.ne)
  have hc : 0 < P.a * (t - s) / dist (P.pt s) (P.pt t) := div_pos (mul_pos P.ha (by linarith)) hK
  rw [perp_pt P hst, P.height_eq hst, abs_of_nonneg (mul_nonneg (by linarith [hr.1]) (by linarith [hr.2]))] at h
  have h' : P.a * (t - s) / dist (P.pt s) (P.pt t) * ((r - s) * (t - r)) =
      P.a * (t - s) / dist (P.pt s) (P.pt t) * ((t - s) ^ 2 / 4) := by
    rw [div_mul_eq_mul_div, h, div_mul_eq_mul_div, div_eq_div_iff (mul_pos four_pos hK).ne' hK.ne']; ring
  have h2 := mul_left_cancel₀ hc.ne' h'
  have h3 : (r - (s + t) / 2) ^ 2 = 0 := by linear_combination -h2
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
  linarith

end Parabola

/-! ## The proofs -/

theorem Prop17_true : Prop17 := by
  intro P s t X hst hX
  rw [P.region_area hst.le, P.tri_area hst X hX]
  ring

theorem Prop24_true : Prop24 := Prop17_true

theorem Prop18_true : Prop18 := by
  intro P s t Q hst hQ hd
  rw [P.midpoint_pt] at hd
  have hQ' := P.curve_diam _ hQ hd
  simp only [xy_zero] at hQ'
  subst hQ'
  have hm : (s + t) / 2 ∈ Icc s t := ⟨by linarith, by linarith⟩
  refine ⟨⟨_, hm, rfl⟩, ?_⟩
  rintro R ⟨y, hy, rfl⟩
  have hg := P.isGreatest_perp hst
  have h1 := hg.2 ⟨y, hy, rfl⟩
  simp only at h1
  have h2 : perp (P.pt ((s + t) / 2)) (P.base s t) = P.a * (t - s) ^ 3 / (4 * dist (P.pt s) (P.pt t)) := by
    have hK : 0 < dist (P.pt s) (P.pt t) := dist_pos.2 (P.pt_ne hst.ne)
    rw [Parabola.perp_pt P hst, abs_of_nonneg (by nlinarith), div_eq_div_iff hK.ne' (mul_pos four_pos hK).ne']
    ring
  linarith

theorem Prop19_true : Prop19 := by
  intro P s t Q Q' E' hst hE hQ hdQ hQ' hdQ'
  rw [P.midpoint_pt] at hdQ ⊢
  have hQe := P.curve_diam _ hQ hdQ
  simp only [xy_zero] at hQe
  subst hQe
  have ha := P.ha
  have hD : dist (P.frame (xy ((s + t) / 2) ((P.a * s ^ 2 + P.a * t ^ 2) / 2))) (P.pt ((s + t) / 2)) =
      P.a * (t - s) ^ 2 / 4 := by
    rw [Parabola.pt, P.frame.dist_map, dist_xy,
      show ((s + t) / 2 - (s + t) / 2) ^ 2 + ((P.a * s ^ 2 + P.a * t ^ 2) / 2 - P.a * ((s + t) / 2) ^ 2) ^ 2 =
        (P.a * (t - s) ^ 2 / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hD]
  rcases hE with rfl | rfl
  · rw [P.midpoint_pt, Parabola.pt, P.frame_midpoint, midpoint_xy] at hdQ' ⊢
    have hQe := P.curve_diam _ hQ' hdQ'
    simp only [xy_zero] at hQe
    subst hQe
    rw [Parabola.pt, P.frame.dist_map, dist_xy,
      show ((s + (s + t) / 2) / 2 - (s + (s + t) / 2) / 2) ^ 2 +
        ((P.a * s ^ 2 + (P.a * s ^ 2 + P.a * t ^ 2) / 2) / 2 - P.a * ((s + (s + t) / 2) / 2) ^ 2) ^ 2 =
        (3 * P.a * (t - s) ^ 2 / 16) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  · rw [P.midpoint_pt, Parabola.pt, P.frame_midpoint, midpoint_xy] at hdQ' ⊢
    have hQe := P.curve_diam _ hQ' hdQ'
    simp only [xy_zero] at hQe
    subst hQe
    rw [Parabola.pt, P.frame.dist_map, dist_xy,
      show ((t + (s + t) / 2) / 2 - (t + (s + t) / 2) / 2) ^ 2 +
        ((P.a * t ^ 2 + (P.a * s ^ 2 + P.a * t ^ 2) / 2) / 2 - P.a * ((t + (s + t) / 2) / 2) ^ 2) ^ 2 =
        (3 * P.a * (t - s) ^ 2 / 16) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring

theorem Prop20_true : Prop20 := by
  intro P s t X hst _ hX
  rw [P.region_area hst.le, P.tri_area hst X hX]
  have : 0 < P.a * (t - s) ^ 3 := mul_pos P.ha (pow_pos (by linarith) 3)
  linarith

theorem Prop20Cor_true : Prop20Cor := by
  intro P s t ε hst hε
  set c := P.a * (t - s) ^ 3 / 6 with hc
  have hcpos : 0 < c := by have := P.ha; have : 0 < (t - s) ^ 3 := pow_pos (by linarith) 3; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (c / ε)
  have hnpos : (0 : ℝ) < n := lt_trans (div_pos hcpos hε) hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast hnpos
    exact_mod_cast this
  have hstep : 0 < (t - s) / n := div_pos (by linarith) hnpos
  refine ⟨n, fun i => s + i * ((t - s) / n), by simp, by field_simp; ring, ?_, ?_⟩
  · intro i _; push_cast; nlinarith
  · have hterm : ∀ i ∈ Finset.range n,
        area (P.region (s + (i : ℕ) * ((t - s) / n)) (s + ((i + 1 : ℕ) : ℝ) * ((t - s) / n))) =
          P.a * ((t - s) / n) ^ 3 / 6 := by
      intro i _
      rw [P.region_area (by push_cast; nlinarith)]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : (n : ℝ) * (P.a * ((t - s) / n) ^ 3 / 6) = c / (n * n) := by
      rw [hc]; field_simp
    rw [h1]
    calc c / (n * n) ≤ c / n := div_le_div_of_nonneg_left hcpos.le hnpos (by nlinarith)
      _ < ε := by rw [div_lt_iff₀ hnpos]; rw [div_lt_iff₀ hε] at hn; linarith

theorem Prop21_true : Prop21 := by
  intro P s t r w hst hr hrh
  have hrm := P.vertex_param hst hr hrh
  have hT := P.tri_area hst (P.pt r) hrh
  refine ⟨fun hw hwh => ?_, fun hw hwh => ?_⟩
  · have hsr : s < r := by rw [hrm]; linarith
    rw [hT, P.tri_area hsr (P.pt w) hwh, hrm]
    ring
  · have hrt : r < t := by rw [hrm]; linarith
    rw [hT, P.tri_area hrt (P.pt w) hwh, hrm]
    ring

theorem Prop23_true : Prop23 := by
  intro n
  induction n with
  | zero => intro A _; simp; ring
  | succ k ih =>
    intro A hA
    have h := ih A (fun i hi => hA i (by omega))
    have hk := hA k (by omega)
    rw [Finset.sum_range_succ]
    linarith

theorem Prop22_true : Prop22 := by
  intro P s t X n A hst hX hA0 hA
  have hsum := Prop23_true n A hA
  have hT := P.tri_area hst X hX
  have hpos : ∀ i ≤ n, 0 < A i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0, hT]; have := P.ha; have : 0 < (t - s) ^ 3 := pow_pos (by linarith) 3; positivity
    | succ k ih =>
      intro hk
      have := hA k (by omega)
      have := ih (by omega)
      linarith
  have hn := hpos n le_rfl
  rw [P.region_area hst.le]
  rw [hA0, hT] at hsum
  linarith

end

end OldestOpen.Archimedes.QP
