import Mathlib
import OldestOpen.Euclid.BookI

/-!
Euclid, Elements XI.20 - XI.39 and XII.1 - XII.2 (claims c01-c25 of unit r3u02, half a).

Conventions (R15: the definitions used are stated here and in `Ha`):
* Space is `EuclideanSpace ℝ (Fin 3)` (`Ha.E3`); the plane is `OldestOpen.Euclid.Pt`.
* Straight lines from one point "not in the same surface" (XI def. 11): their direction vectors `x y z` admit no
  vanishing combination except the trivial one (`Ha.NC`). A solid angle contained by three plane angles is a vertex
  `D` with three points `A B C`, `Ha.NC (A - D) (B - D) (C - D)`; its plane angles are `∠ADB`, `∠BDC`, `∠ADC`.
  A solid angle of `n` plane angles (XI.21) is a vertex with `n` points taken in order round it, each plane angle
  neither zero nor straight, and each face plane leaving the other edges strictly on one side (a convex solid
  angle, the one Euclid's proof treats; R8).
* Equal solid angles (XI.26) are, as in Euclid's proof, solid angles whose three plane angles are equal in order.
* A parallelepipedal solid is `Ha.ppd A u v w`: vertex `A`, non-coplanar edges `u v w` (XI.24 shows a solid
  contained by parallel planes is of this form). Its base is the face on `u, v` (`Ha.base`), its height the
  distance of the vertex `A + w` from the plane of the base (`Ha.height`).
* Volume is Lebesgue measure (`Ha.vol`). The area of a plane figure in space is its 2-dimensional Hausdorff
  measure (`Ha.sarea`); this differs from area by a fixed factor, so equalities and ratios of such areas are those
  of area. In the plane, `OldestOpen.Euclid.area`.
* Similar parallelepipeds (XI def. 9: contained by similar planes equal in multitude; VI def. 1 for the faces):
  corresponding edges in one ratio `k` and the angles between corresponding edges equal (`Ha.SimPpd`). A solid
  "described on" a straight line has that line as the edge `u` corresponding to the given solid's edge `u`.
* A prism (XI def. 13) on a triangle `P Q R` with lateral edge `w` is the convex hull of the triangle and its
  translate by `w` (`Ha.prism`).
* A plane through three points is `Ha.plane3`.
* Constructions in space (XI.23, 26, 27) assert only that the points exist (there is no compass in space). The
  lemma to XI.23 is a plane construction and uses `Constructible`.
* Ratios of magnitudes are quotients of positive reals.
-/

namespace OldestOpen.Listed.r3u02

open EuclideanGeometry InnerProductGeometry MeasureTheory OldestOpen.Euclid Real
open scoped Pointwise

namespace Ha

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Three straight lines (as vectors from a common point) not in the same surface. -/
def NC (x y z : E3) : Prop := ∀ a b c : ℝ, a • x + b • y + c • z = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- The parallelepipedal solid with vertex `A` and edges `u v w`. -/
noncomputable def ppd (A u v w : E3) : Set E3 := A +ᵥ parallelepiped ℝ ![u, v, w]

/-- Its base: the parallelogram on `u, v` at `A`. -/
noncomputable def base (A u v : E3) : Set E3 := A +ᵥ parallelepiped ℝ ![u, v]

/-- Volume of a solid. -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- Area of a plane figure in space (2-dimensional Hausdorff measure). -/
noncomputable def sarea (s : Set E3) : ℝ := (μH[2] s).toReal

/-- The plane through `p`, `q`, `r`. -/
def plane3 (p q r : E3) : Set E3 := {x | ∃ a b : ℝ, x = p + a • (q - p) + b • (r - p)}

/-- Height of `ppd A u v w` over its base on `u, v`. -/
noncomputable def height (A u v w : E3) : ℝ := Metric.infDist (A + w) (plane3 A (A + u) (A + v))

/-- Similar parallelepipeds, edges `u v w` corresponding to `u' v' w'`. -/
def SimPpd (u v w u' v' w' : E3) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ‖u'‖ = k * ‖u‖ ∧ ‖v'‖ = k * ‖v‖ ∧ ‖w'‖ = k * ‖w‖ ∧
    InnerProductGeometry.angle u v = InnerProductGeometry.angle u' v' ∧ InnerProductGeometry.angle v w = InnerProductGeometry.angle v' w' ∧ InnerProductGeometry.angle u w = InnerProductGeometry.angle u' w'

/-- The prism on the triangle `P Q R` with lateral edge `w`. -/
def prism (P Q R w : E3) : Set E3 := convexHull ℝ {P, Q, R, P + w, Q + w, R + w}

/-- Plane cross product component (for orientation in the plane). -/
noncomputable def det2 (a b : Pt) : ℝ := a 0 * b 1 - a 1 * b 0

/-- A convex polygon with vertices `P 0, ..., P (n-1)` in order: every other vertex strictly on one side of each
side (the same side for all sides). -/
def ConvexPoly {n : ℕ} (P : Fin n → Pt) : Prop :=
  (∀ i j, j ≠ i → j ≠ finRotate n i → 0 < det2 (P (finRotate n i) - P i) (P j - P i)) ∨
  (∀ i j, j ≠ i → j ≠ finRotate n i → det2 (P (finRotate n i) - P i) (P j - P i) < 0)

/-- Similar polygons (VI def. 1): angles equal in order, and sides about them proportional. -/
def SimPoly {n : ℕ} (P Q : Fin n → Pt) : Prop :=
  ∃ k : ℝ, 0 < k ∧ (∀ i, dist (Q i) (Q (finRotate n i)) = k * dist (P i) (P (finRotate n i))) ∧
    ∀ i, ∠ (P ((finRotate n).symm i)) (P i) (P (finRotate n i)) =
      ∠ (Q ((finRotate n).symm i)) (Q i) (Q (finRotate n i))

lemma NC.ne0 {x y z : E3} (h : NC x y z) : x ≠ 0 := by
  intro hx; have := h 1 0 0 (by simp [hx]); norm_num at this

lemma NC.ne1 {x y z : E3} (h : NC x y z) : y ≠ 0 := by
  intro hy; have := h 0 1 0 (by simp [hy]); norm_num at this

lemma NC.swap12 {x y z : E3} (h : NC x y z) : NC y x z := by
  intro a b c hc
  obtain ⟨h1, h2, h3⟩ := h b a c (by rw [← hc]; abel)
  exact ⟨h2, h1, h3⟩

lemma NC.swap23 {x y z : E3} (h : NC x y z) : NC x z y := by
  intro a b c hc
  obtain ⟨h1, h2, h3⟩ := h a c b (by rw [← hc]; abel)
  exact ⟨h1, h3, h2⟩

/-- Strict triangle inequality for the angles of three lines not in one plane. -/
lemma core (x y z : E3) (h : NC x y z) : InnerProductGeometry.angle x z < InnerProductGeometry.angle x y + InnerProductGeometry.angle y z := by
  have hy : y ≠ 0 := h.ne1
  refine lt_of_le_of_ne (angle_le_angle_add_angle x y z) ?_
  intro heq
  rcases (angle_eq_angle_add_angle_iff hy).1 heq with hpi | hspan
  · obtain ⟨-, r, -, hzr⟩ := angle_eq_pi_iff.1 hpi
    have := h r 0 (-1) (by rw [hzr]; simp)
    norm_num at this
  · rw [Submodule.mem_span_pair] at hspan
    obtain ⟨a, b, hab⟩ := hspan
    have := h (a : ℝ) (-1) (b : ℝ) (by rw [← hab, NNReal.smul_def, NNReal.smul_def]; module)
    norm_num at this

/-- Determinant of three vectors. -/
noncomputable def det3 (u v w : E3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - v 0 * (u 1 * w 2 - u 2 * w 1) + w 0 * (u 1 * v 2 - u 2 * v 1)

lemma inner3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma vol_ppd (A u v w : E3) : vol (ppd A u v w) = |det3 u v w| := by
  unfold vol ppd
  rw [measure_vadd, ← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume,
    Measure.addHaar_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _)]
  congr 1
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, det3]
  ring

lemma det3_sq (u v w : E3) : det3 u v w ^ 2 =
    inner ℝ u u * (inner ℝ v v * inner ℝ w w - inner ℝ v w ^ 2)
    - inner ℝ u v * (inner ℝ u v * inner ℝ w w - inner ℝ v w * inner ℝ u w)
    + inner ℝ u w * (inner ℝ u v * inner ℝ v w - inner ℝ v v * inner ℝ u w) := by
  simp only [inner3, det3]; ring

lemma det3_sq_angles (u v w : E3) : det3 u v w ^ 2 = (‖u‖ * ‖v‖ * ‖w‖) ^ 2 *
    (1 - cos (InnerProductGeometry.angle u v) ^ 2 - cos (InnerProductGeometry.angle v w) ^ 2 - cos (InnerProductGeometry.angle u w) ^ 2
      + 2 * cos (InnerProductGeometry.angle u v) * cos (InnerProductGeometry.angle v w) * cos (InnerProductGeometry.angle u w)) := by
  rw [det3_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← cos_angle_mul_norm_mul_norm u v, ← cos_angle_mul_norm_mul_norm v w,
    ← cos_angle_mul_norm_mul_norm u w]
  ring

lemma det3_ne_zero {u v w : E3} (h : NC u v w) : det3 u v w ≠ 0 := by
  intro h0
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![u 0, v 0, w 0], ![u 1, v 1, w 1], ![u 2, v 2, w 2]]
  have hM : M.det = 0 := by
    rw [← h0, Matrix.det_fin_three]
    simp [M, det3]
    try ring
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  have e : c 0 • u + c 1 • v + c 2 • w = 0 := by
    ext i
    have := congrFun hc i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this ⊢ <;>
      linear_combination this
  obtain ⟨h1, h2, h3⟩ := h _ _ _ e
  exact hc0 (funext fun i => by fin_cases i <;> simp [h1, h2, h3])

lemma vol_pos (A : E3) {u v w : E3} (h : NC u v w) : 0 < vol (ppd A u v w) := by
  rw [vol_ppd]; exact abs_pos.2 (det3_ne_zero h)

lemma vol_sim (A B : E3) {u v w u' v' w' : E3} {k : ℝ} (hk : 0 < k) (hu : ‖u'‖ = k * ‖u‖)
    (hv : ‖v'‖ = k * ‖v‖) (hw : ‖w'‖ = k * ‖w‖) (h1 : InnerProductGeometry.angle u v = InnerProductGeometry.angle u' v')
    (h2 : InnerProductGeometry.angle v w = InnerProductGeometry.angle v' w') (h3 : InnerProductGeometry.angle u w = InnerProductGeometry.angle u' w') :
    vol (ppd B u' v' w') = k ^ 3 * vol (ppd A u v w) := by
  rw [vol_ppd, vol_ppd]
  have e : det3 u' v' w' ^ 2 = (k ^ 3 * |det3 u v w|) ^ 2 := by
    rw [mul_pow, sq_abs, det3_sq_angles, det3_sq_angles, hu, hv, hw, ← h1, ← h2, ← h3]; ring
  exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 (by rw [sq_abs]; exact e)

lemma par_symm (u v w y : E3) (h : y ∈ parallelepiped ℝ ![u, v, w]) :
    (u + v + w) - y ∈ parallelepiped ℝ ![u, v, w] := by
  rw [mem_parallelepiped_iff] at h ⊢
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨1 - t, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
  · have := ht.2 i
    simp only [Pi.one_apply] at this
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply]; linarith
  · have := ht.1 i
    simp only [Pi.zero_apply] at this
    simp only [Pi.sub_apply, Pi.one_apply]; linarith
  · simp [Fin.sum_univ_three, sub_smul]; try module

lemma exists_iso (x y : E3) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (f : E3 ≃ₗᵢ[ℝ] E3) (c : ℝ), 0 < c ∧ f x = c • y := by
  have hc : 0 < ‖x‖ / ‖y‖ := div_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
  have hn : ‖x‖ = ‖(‖x‖ / ‖y‖) • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
  exact ⟨Submodule.reflection (ℝ ∙ (x - (‖x‖ / ‖y‖) • y))ᗮ, _, hc, Submodule.reflection_sub hn⟩

/-- A chord: the base of an isosceles angle. -/
lemma chord (A B C : Pt) (r : ℝ) (hr : dist B A = r) (hc : dist B C = r) :
    dist A C = 2 * r * Real.sin (∠ A B C / 2) := by
  have h := EuclideanGeometry.law_cos A B C
  rw [dist_comm A B, hr, dist_comm C B, hc] at h
  have hs : 0 ≤ Real.sin (∠ A B C / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by have := EuclideanGeometry.angle_nonneg A B C; linarith)
    (by have := EuclideanGeometry.angle_le_pi A B C; have := EuclideanGeometry.angle_nonneg A B C; linarith)
  have hcos : Real.cos (∠ A B C) = 1 - 2 * Real.sin (∠ A B C / 2) ^ 2 := by
    have h1 := Real.cos_sq_add_sin_sq (∠ A B C / 2)
    have h2 := Real.cos_two_mul (∠ A B C / 2)
    rw [show 2 * (∠ A B C / 2) = ∠ A B C by ring] at h2
    linarith
  have hr0 : 0 ≤ r := hr ▸ dist_nonneg
  have : dist A C ^ 2 = (2 * r * Real.sin (∠ A B C / 2)) ^ 2 := by rw [sq, h, hcos]; ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).1 this

lemma sin_tri {a b c : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π) (hc : 0 < c)
    (hc' : c < π) (h : a < b + c) : Real.sin (a / 2) < Real.sin (b / 2) + Real.sin (c / 2) := by
  have sx : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sy : 0 < Real.sin (c / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have cx : 0 < Real.cos (b / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  by_cases hxy : b / 2 + c / 2 ≤ π / 2
  · have h1 : Real.sin (a / 2) < Real.sin (b / 2 + c / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hxy (by linarith)
    rw [Real.sin_add] at h1
    have e1 : Real.sin (b / 2) * Real.cos (c / 2) ≤ Real.sin (b / 2) := by
      nlinarith [Real.cos_le_one (c / 2)]
    have e2 : Real.cos (b / 2) * Real.sin (c / 2) ≤ Real.sin (c / 2) := by
      nlinarith [Real.cos_le_one (b / 2)]
    linarith
  · have h1 : Real.cos (b / 2) < Real.sin (c / 2) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h2 : 1 ≤ Real.sin (b / 2) + Real.cos (b / 2) := by
      nlinarith [Real.sin_sq_add_cos_sq (b / 2), mul_pos sx cx]
    have h3 := Real.sin_le_one (a / 2)
    linarith

lemma norm_eq_one (x : E3) (h : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1) : ‖x‖ = 1 := by
  have : ‖x‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner3]; linear_combination h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this

lemma angle_unit (x y : E3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ π)
    (h : inner ℝ x y = Real.cos t) : InnerProductGeometry.angle x y = t := by
  unfold InnerProductGeometry.angle
  rw [hx, hy, h, mul_one, div_one, Real.arccos_cos ht0 ht]

lemma dsq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma midc (X Y : Pt) (i : Fin 2) : (midpoint ℝ X Y) i = (X i + Y i) / 2 := by
  rw [midpoint_eq_smul_add]; simp; ring

end Ha

open Ha

/-- euclid-elements-xi-20. "If a solid angle be contained by three plane angles, any two, taken together in any
manner, are greater than the remaining one." -/
def c01 : Prop :=
  ∀ D A B C : E3, NC (A - D) (B - D) (C - D) →
    ∠ A D B + ∠ B D C > ∠ A D C ∧ ∠ A D B + ∠ A D C > ∠ B D C ∧ ∠ B D C + ∠ A D C > ∠ A D B

theorem c01_true : c01 := by
  intro D A B C h
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  have e1 := core _ _ _ h
  have e2 := core _ _ _ h.swap12
  have e3 := core _ _ _ h.swap23
  have c1 := InnerProductGeometry.angle_comm (B - D) (A - D)
  have c2 := InnerProductGeometry.angle_comm (C - D) (B - D)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- euclid-elements-xi-21. "Any solid angle is contained by plane angles less than four right angles." -/
def c02 : Prop :=
  ∀ (n : ℕ) (D : E3) (P : Fin n → E3), 3 ≤ n →
    (∀ i, 0 < ∠ (P i) D (P (finRotate n i)) ∧ ∠ (P i) D (P (finRotate n i)) < π) →
    (∀ i, ∃ ν : E3, inner ℝ ν (P i - D) = 0 ∧ inner ℝ ν (P (finRotate n i) - D) = 0 ∧
      ∀ j, j ≠ i → j ≠ finRotate n i → 0 < inner ℝ ν (P j - D)) →
    ∑ i, ∠ (P i) D (P (finRotate n i)) < 2 * π

/-- euclid-elements-xi-22. "If there be three plane angles of which two, taken together in any manner, are greater
than the remaining one, and they are contained by equal straight lines, it is possible to construct a triangle out
of the straight lines joining the extremities of the equal straight lines." -/
def c03 : Prop := ∀ (O₁ A₁ B₁ O₂ A₂ B₂ O₃ A₃ B₃ : Pt) (r : ℝ), 0 < r →
  dist O₁ A₁ = r → dist O₁ B₁ = r → dist O₂ A₂ = r → dist O₂ B₂ = r → dist O₃ A₃ = r → dist O₃ B₃ = r →
  0 < ∠ A₁ O₁ B₁ → ∠ A₁ O₁ B₁ < Real.pi → 0 < ∠ A₂ O₂ B₂ → ∠ A₂ O₂ B₂ < Real.pi →
  0 < ∠ A₃ O₃ B₃ → ∠ A₃ O₃ B₃ < Real.pi →
  ∠ A₁ O₁ B₁ + ∠ A₂ O₂ B₂ > ∠ A₃ O₃ B₃ → ∠ A₂ O₂ B₂ + ∠ A₃ O₃ B₃ > ∠ A₁ O₁ B₁ →
  ∠ A₃ O₃ B₃ + ∠ A₁ O₁ B₁ > ∠ A₂ O₂ B₂ →
  ∃ X Y Z : Pt,
    (∀ p ∈ ({X, Y, Z} : Set Pt), Constructible {O₁, A₁, B₁, O₂, A₂, B₂, O₃, A₃, B₃} p) ∧
    AffineIndependent ℝ ![X, Y, Z] ∧
    dist X Y = dist A₁ B₁ ∧ dist Y Z = dist A₂ B₂ ∧ dist Z X = dist A₃ B₃

theorem c03_true : c03 := by
  intro O₁ A₁ B₁ O₂ A₂ B₂ O₃ A₃ B₃ r hr d1 d2 d3 d4 d5 d6 a0 a1 b0 b1 g0 g1 h1 h2 h3
  have ca := chord A₁ O₁ B₁ r d1 d2
  have cb := chord A₂ O₂ B₂ r d3 d4
  have cg := chord A₃ O₃ B₃ r d5 d6
  have s1 := sin_tri g0 g1 a0 a1 b0 b1 h1
  have s2 := sin_tri a0 a1 b0 b1 g0 g1 h2
  have s3 := sin_tri b0 b1 g0 g1 a0 a1 h3
  have i1 : dist A₁ B₁ < dist A₃ B₃ + dist A₂ B₂ := by rw [ca, cb, cg]; nlinarith
  have i2 : dist A₃ B₃ < dist A₁ B₁ + dist A₂ B₂ := by rw [ca, cb, cg]; nlinarith
  have i3 : dist A₂ B₂ < dist A₁ B₁ + dist A₃ B₃ := by rw [ca, cb, cg]; nlinarith
  have hne : A₁ ≠ B₁ := by
    intro h; rw [h, dist_self] at i2 i3; linarith
  set S : Set Pt := {O₁, A₁, B₁, O₂, A₂, B₂, O₃, A₃, B₃}
  have cA1 : Constructible S A₁ := .base (by simp [S])
  have cB1 : Constructible S B₁ := .base (by simp [S])
  obtain ⟨Z, hZ, hZA, hZB⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_third_vertex
    (S := S) (P := A₁) (Q := B₁) (U₁ := A₃) (V₁ := B₃) (U₃ := A₂) (V₃ := B₂) cA1 cB1
    (.base (by simp [S])) (.base (by simp [S])) (.base (by simp [S])) (.base (by simp [S])) hne i1 i2 i3
  refine ⟨A₁, B₁, Z, ?_, ?_, rfl, by rw [dist_comm, hZB], by rw [hZA]⟩
  · intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact cA1
    · exact cB1
    · exact hZ
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with w | w | w
  · have := w.dist_add_dist
    rw [dist_comm B₁ Z, hZB, dist_comm A₁ Z, hZA] at this; linarith
  · have := w.dist_add_dist
    rw [dist_comm B₁ Z, hZB, hZA, dist_comm B₁ A₁] at this; linarith
  · have := w.dist_add_dist
    rw [hZA, hZB] at this; linarith

/-- euclid-elements-xi-23. "To construct a solid angle out of three plane angles two of which, taken together in
any manner, are greater than the remaining one: thus the three angles must be less than four right angles." -/
def c04 : Prop :=
  ∀ α β γ : ℝ, 0 < α → α < π → 0 < β → β < π → 0 < γ → γ < π →
    α < β + γ → β < α + γ → γ < α + β → α + β + γ < 2 * π →
    ∃ D A B C : E3, NC (A - D) (B - D) (C - D) ∧ ∠ A D B = α ∧ ∠ B D C = β ∧ ∠ A D C = γ

theorem c04_true : c04 := by
  intro α β γ hα hα' hβ hβ' hγ hγ' h1 h2 h3 h4
  have sα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα hα'
  have sγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ hγ'
  have hP : Real.cos (α + γ) < Real.cos β := by
    by_cases hs : α + γ ≤ π
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ.le hs h2
    · have e : Real.cos (α + γ) = Real.cos (2 * π - (α + γ)) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      rw [e]; exact Real.cos_lt_cos_of_nonneg_of_le_pi hβ.le (by linarith) (by linarith)
  have hQ : Real.cos β < Real.cos (α - γ) := by
    by_cases hs : γ ≤ α
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hβ'.le (by linarith)
    · rw [show α - γ = -(γ - α) by ring, Real.cos_neg]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) hβ'.le (by linarith)
  rw [Real.cos_add] at hP
  rw [Real.cos_sub] at hQ
  obtain ⟨y, hy⟩ : ∃ y, y = (Real.cos β - Real.cos α * Real.cos γ) / Real.sin α := ⟨_, rfl⟩
  have hyα : y * Real.sin α = Real.cos β - Real.cos α * Real.cos γ := by
    rw [hy]; field_simp
  have key : y ^ 2 < Real.sin γ ^ 2 := by
    have hPQ := mul_pos (sub_pos.2 hP) (sub_pos.2 hQ)
    have iden : (Real.sin γ * Real.sin α) ^ 2 - (Real.cos β - Real.cos α * Real.cos γ) ^ 2 =
        (Real.cos β - (Real.cos α * Real.cos γ - Real.sin α * Real.sin γ)) *
          (Real.cos α * Real.cos γ + Real.sin α * Real.sin γ - Real.cos β) := by ring
    have m : (y * Real.sin α) ^ 2 < (Real.sin γ * Real.sin α) ^ 2 := by rw [hyα]; linarith
    rw [mul_pow, mul_pow] at m
    exact lt_of_mul_lt_mul_right m (by positivity)
  obtain ⟨z, hz⟩ : ∃ z, z = Real.sqrt (Real.sin γ ^ 2 - y ^ 2) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; exact Real.sqrt_pos.2 (by linarith)
  have hz2 : z ^ 2 = Real.sin γ ^ 2 - y ^ 2 := by rw [hz]; exact Real.sq_sqrt (by linarith)
  refine ⟨0, WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![Real.cos α, Real.sin α, 0],
    WithLp.toLp 2 ![Real.cos γ, y, z], ?_, ?_, ?_, ?_⟩
  · simp only [sub_zero]
    intro a b c h
    have hc2 : c * z = 0 := by simpa using congrArg (fun v : E3 => v 2) h
    have hc : c = 0 := (mul_eq_zero.1 hc2).resolve_right hz0.ne'
    subst hc
    have hb2 : b * Real.sin α = 0 := by simpa using congrArg (fun v : E3 => v 1) h
    have hb : b = 0 := (mul_eq_zero.1 hb2).resolve_right sα.ne'
    subst hb
    have ha : a = 0 := by simpa using congrArg (fun v : E3 => v 0) h
    exact ⟨ha, rfl, rfl⟩
  · simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero]
    refine angle_unit _ _ (norm_eq_one _ (by simp)) (norm_eq_one _ ?_) α hα.le hα'.le ?_
    · simp; try linear_combination Real.cos_sq_add_sin_sq α
    · rw [inner3]; simp
  · simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero]
    refine angle_unit _ _ (norm_eq_one _ ?_) (norm_eq_one _ ?_) β hβ.le hβ'.le ?_
    · simp; try linear_combination Real.cos_sq_add_sin_sq α
    · simp; try linear_combination hz2 + Real.cos_sq_add_sin_sq γ
    · rw [inner3]; simp; linear_combination hyα
  · simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero]
    refine angle_unit _ _ (norm_eq_one _ (by simp)) (norm_eq_one _ ?_) γ hγ.le hγ'.le ?_
    · simp; try linear_combination hz2 + Real.cos_sq_add_sin_sq γ
    · rw [inner3]; simp

/-- euclid-elements-xi-23-lemma. "But how it is possible to take the square on XR equal to that by which the square
on AB is greater than the square on LX, we shall show thus. Let the straight lines AB, LX be set out, and let AB be
the greater; let the semicircle ABC be described on AB ..." -/
def c05 : Prop :=
  ∀ (S : Set Pt) (A B L X : Pt), Constructible S A → Constructible S B → Constructible S L →
    Constructible S X → L ≠ X → dist L X < dist A B →
    ∃ R : Pt, Constructible S R ∧ dist X R ^ 2 = dist A B ^ 2 - dist L X ^ 2

theorem c05_true : c05 := by
  intro S A B L X hA hB hL hX hLX hlt
  have hLX0 : 0 < dist L X := dist_pos.2 hLX
  have hAB : A ≠ B := by intro h; rw [h, dist_self] at hlt; linarith
  set M := midpoint ℝ A B with hMdef
  have hM : Constructible S M :=
    OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_midpoint hA hB hAB
  have hAM : dist A M = dist A B / 2 := by
    rw [hMdef, dist_left_midpoint]; norm_num; ring
  have hMA : dist M A = dist A B / 2 := by rw [dist_comm, hAM]
  have hAM' : A ≠ M := by
    intro h
    have h0 : dist A M = 0 := by rw [h]; exact dist_self M
    have := dist_pos.2 hAB; linarith
  obtain ⟨K, hK, hKA, hKM⟩ :=
    OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_third_vertex hA hM hL hX hM hA hAM'
      (by rw [hAM, hMA]; linarith) (by rw [hAM]; linarith) (by rw [hAM, hMA]; linarith)
  have hKB : dist K B ^ 2 = dist A B ^ 2 - dist L X ^ 2 := by
    rw [← hKA]
    have e : dist K M ^ 2 = dist M A ^ 2 := by rw [hKM]
    rw [dsq, dsq, hMdef, midc, midc] at e
    rw [dsq, dsq, dsq]
    linear_combination 2 * e
  obtain ⟨R, hR, hXR⟩ := OldestOpen.Euclid.BookI.Prop20to23Aux.constructible_transfer hX hK hB
  exact ⟨R, hR, by rw [hXR, hKB]⟩

/-- euclid-elements-xi-24. "If a solid be contained by parallel planes, the opposite planes in it are equal and
parallelogrammic." (The planes are `⟪nₘ, x⟫ = cₘ` and `⟪nₘ, x⟫ = dₘ`; `V i j k` is the corner on the `i`-th plane
of the first pair, the `j`-th of the second, the `k`-th of the third.) -/
def c06 : Prop :=
  ∀ (n₁ n₂ n₃ : E3) (c₁ d₁ c₂ d₂ c₃ d₃ : ℝ),
    (∀ e : E3, inner ℝ n₁ e = 0 → inner ℝ n₂ e = 0 → inner ℝ n₃ e = 0 → e = 0) →
    c₁ ≠ d₁ → c₂ ≠ d₂ → c₃ ≠ d₃ →
    ∀ V : Fin 2 → Fin 2 → Fin 2 → E3,
      (∀ i j k, inner ℝ n₁ (V i j k) = ![c₁, d₁] i ∧ inner ℝ n₂ (V i j k) = ![c₂, d₂] j ∧
        inner ℝ n₃ (V i j k) = ![c₃, d₃] k) →
      ∀ i j k i' j' k',
        V 1 j k - V 0 j k = V 1 j' k' - V 0 j' k' ∧ V i 1 k - V i 0 k = V i' 1 k' - V i' 0 k' ∧
          V i j 1 - V i j 0 = V i' j' 1 - V i' j' 0

theorem c06_true : c06 := by
  intro n₁ n₂ n₃ c₁ d₁ c₂ d₂ c₃ d₃ hn _ _ _ V hV i j k i' j' k'
  have hV1 : ∀ i j k, inner ℝ n₁ (V i j k) = ![c₁, d₁] i := fun i j k => (hV i j k).1
  have hV2 : ∀ i j k, inner ℝ n₂ (V i j k) = ![c₂, d₂] j := fun i j k => (hV i j k).2.1
  have hV3 : ∀ i j k, inner ℝ n₃ (V i j k) = ![c₃, d₃] k := fun i j k => (hV i j k).2.2
  have key : ∀ p q r s : E3, inner ℝ n₁ (p - q - (r - s)) = 0 → inner ℝ n₂ (p - q - (r - s)) = 0 →
      inner ℝ n₃ (p - q - (r - s)) = 0 → p - q = r - s :=
    fun p q r s h1 h2 h3 => sub_eq_zero.1 (hn _ h1 h2 h3)
  refine ⟨key _ _ _ _ ?_ ?_ ?_, key _ _ _ _ ?_ ?_ ?_, key _ _ _ _ ?_ ?_ ?_⟩ <;>
    simp [inner_sub_right, hV1, hV2, hV3]

/-- euclid-elements-xi-25. "If a parallelepipedal solid be cut by a plane which is parallel to the opposite planes,
then, as the base is to the base, so will the solid be to the solid." -/
def c07 : Prop :=
  ∀ (A u v w : E3) (t : ℝ), NC u v w → 0 < t → t < 1 →
    vol (ppd A (t • u) v w) / vol (ppd (A + t • u) ((1 - t) • u) v w) =
      sarea (base A (t • u) v) / sarea (base (A + t • u) ((1 - t) • u) v)

/-- euclid-elements-xi-26. "On a given straight line, and at a given point on it, to construct a solid angle equal
to a given solid angle." -/
def c08 : Prop :=
  ∀ A B D E F C : E3, A ≠ B → NC (E - D) (F - D) (C - D) →
    ∃ K L : E3, NC (B - A) (K - A) (L - A) ∧ ∠ B A K = ∠ E D F ∧ ∠ B A L = ∠ E D C ∧ ∠ K A L = ∠ F D C

theorem c08_true : c08 := by
  intro A B D E F C hAB h
  obtain ⟨f, c, hc, hf⟩ := exists_iso (E - D) (B - A) h.ne0 (sub_ne_zero.2 hAB.symm)
  have hB : B - A = c⁻¹ • f (E - D) := by rw [hf, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  refine ⟨A + f (F - D), A + f (C - D), ?_, ?_, ?_, ?_⟩
  · intro a b d hz
    simp only [add_sub_cancel_left, hB] at hz
    have h0 : (a * c⁻¹) • (E - D) + b • (F - D) + d • (C - D) = 0 := by
      apply f.injective
      rw [map_add, map_add, map_smul, map_smul, map_smul, mul_smul, map_zero]; exact hz
    obtain ⟨h1, h2, h3⟩ := h _ _ _ h0
    exact ⟨(mul_eq_zero.1 h1).resolve_right (inv_ne_zero hc.ne'), h2, h3⟩
  · simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left, hB]
    rw [angle_smul_left_of_pos _ _ (inv_pos.2 hc)]
    exact f.toLinearIsometry.angle_map _ _
  · simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left, hB]
    rw [angle_smul_left_of_pos _ _ (inv_pos.2 hc)]
    exact f.toLinearIsometry.angle_map _ _
  · simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left]
    exact f.toLinearIsometry.angle_map _ _

/-- euclid-elements-xi-27. "From a given straight line to describe a parallelepipedal solid similar and similarly
situated to a given parallelepipedal solid." (The given solid has edges `u v w`; the new one is on `AB` as the edge
corresponding to `u`.) -/
def c09 : Prop :=
  ∀ A B u v w : E3, A ≠ B → NC u v w → ∃ v' w' : E3, NC (B - A) v' w' ∧ SimPpd u v w (B - A) v' w'

theorem c09_true : c09 := by
  intro A B u v w hAB h
  obtain ⟨f, c, hc, hf⟩ := exists_iso u (B - A) h.ne0 (sub_ne_zero.2 hAB.symm)
  have hB : B - A = c⁻¹ • f u := by rw [hf, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  have nrm : ∀ x : E3, ‖c⁻¹ • f x‖ = c⁻¹ * ‖x‖ := fun x => by
    rw [norm_smul, f.norm_map, Real.norm_eq_abs, abs_of_pos hci]
  have ang : ∀ x y : E3, InnerProductGeometry.angle (c⁻¹ • f x) (c⁻¹ • f y) = InnerProductGeometry.angle x y := fun x y => by
    rw [angle_smul_left_of_pos _ _ hci, angle_smul_right_of_pos _ _ hci]
    exact f.toLinearIsometry.angle_map _ _
  refine ⟨c⁻¹ • f v, c⁻¹ • f w, ?_, c⁻¹, hci, ?_, nrm v, nrm w, ?_, (ang v w).symm, ?_⟩
  · intro a b d hz
    rw [hB] at hz
    have h0 : (a * c⁻¹) • u + (b * c⁻¹) • v + (d * c⁻¹) • w = 0 := by
      apply f.injective
      rw [map_add, map_add, map_smul, map_smul, map_smul, mul_smul, mul_smul, mul_smul, map_zero]
      exact hz
    obtain ⟨h1, h2, h3⟩ := h _ _ _ h0
    have hc' : c⁻¹ ≠ 0 := hci.ne'
    exact ⟨(mul_eq_zero.1 h1).resolve_right hc', (mul_eq_zero.1 h2).resolve_right hc',
      (mul_eq_zero.1 h3).resolve_right hc'⟩
  · rw [hB, nrm]
  · rw [hB, ang]
  · rw [hB, ang]

/-- euclid-elements-xi-28. "If a parallelepipedal solid be cut by a plane through the diagonals of the opposite
planes, the solid will be bisected by the plane." (The plane through the diagonals `A, A + u + v` and
`A + w, A + w + u + v` is `⟪n, x - A⟫ = 0` with `n ≠ 0` normal to `u + v` and `w`.) -/
def c10 : Prop :=
  ∀ A u v w n : E3, NC u v w → n ≠ 0 → inner ℝ n (u + v) = 0 → inner ℝ n w = 0 →
    vol (ppd A u v w ∩ {x | 0 ≤ inner ℝ n (x - A)}) = vol (ppd A u v w ∩ {x | inner ℝ n (x - A) ≤ 0})

theorem c10_true : c10 := by
  intro A u v w n _ _ hn1 hn2
  obtain ⟨c, hc⟩ : ∃ c : E3, c = A + A + (u + v + w) := ⟨_, rfl⟩
  have hinv : ∀ x, inner ℝ n ((c - x) - A) = - inner ℝ n (x - A) := by
    intro x
    have : (c - x) - A = (u + v) + w - (x - A) := by rw [hc]; abel
    rw [this, inner_sub_right, inner_add_right, hn1, hn2]; ring
  have hP : ∀ x, x ∈ ppd A u v w → c - x ∈ ppd A u v w := by
    intro x hx
    simp only [ppd, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx ⊢
    have e : -A + (c - x) = u + v + w - (-A + x) := by rw [hc]; abel
    rw [e]; exact par_symm u v w _ hx
  have hset : ppd A u v w ∩ {x | inner ℝ n (x - A) ≤ 0} =
      c +ᵥ ((-LinearMap.id : E3 →ₗ[ℝ] E3) '' (ppd A u v w ∩ {x | 0 ≤ inner ℝ n (x - A)})) := by
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, LinearMap.neg_apply, LinearMap.id_apply]
    constructor
    · intro hx
      have h2 : inner ℝ n (x - A) ≤ 0 := hx.2
      refine ⟨-(c - x), ⟨c - x, ⟨hP x hx.1, ?_⟩, rfl⟩, by abel⟩
      show 0 ≤ inner ℝ n ((c - x) - A)
      rw [hinv]; linarith
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have h2 : 0 ≤ inner ℝ n (z - A) := hz.2
      refine ⟨by rw [← sub_eq_add_neg]; exact hP z hz.1, ?_⟩
      show inner ℝ n (c + -z - A) ≤ 0
      rw [← sub_eq_add_neg, hinv]; linarith
  have hdet : |LinearMap.det (-LinearMap.id : E3 →ₗ[ℝ] E3)| = 1 := by
    rw [← neg_one_smul ℝ (LinearMap.id : E3 →ₗ[ℝ] E3), LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin]
    norm_num
  unfold vol
  rw [hset, measure_vadd, Measure.addHaar_image_linearMap, hdet, ENNReal.ofReal_one, one_mul]

/-- euclid-elements-xi-29. "Parallelepipedal solids which are on the same base and of the same height, and in which
the extremities of the sides which stand up are on the same straight lines, are equal to one another." -/
def c11 : Prop :=
  ∀ (A u v w : E3) (s : ℝ), NC u v w → vol (ppd A u v w) = vol (ppd A u v (w + s • u))

theorem c11_true : c11 := by
  intro A u v w s _
  rw [vol_ppd, vol_ppd]; congr 1; simp [det3]; ring

/-- euclid-elements-xi-30. "Parallelepipedal solids which are on the same base and of the same height, and in which
the extremities of the sides which stand up are not on the same straight lines, are equal to one another." -/
def c12 : Prop :=
  ∀ A u v w w' : E3, NC u v w → NC u v w' → height A u v w = height A u v w' →
    (∀ t : ℝ, w' ≠ w + t • u ∧ w' ≠ w + t • v) → vol (ppd A u v w) = vol (ppd A u v w')

private lemma r3a_G_pos (u v w : E3) (h : NC u v w) :
    0 < (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  have hd := det3_ne_zero h
  have e : det3 u v w = (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 +
    (u 0 * v 1 - u 1 * v 0) * w 2 := by simp only [det3]; ring
  generalize u 1 * v 2 - u 2 * v 1 = a at e ⊢
  generalize u 2 * v 0 - u 0 * v 2 = b at e ⊢
  generalize u 0 * v 1 - u 1 * v 0 = c at e ⊢
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2 + c ^ 2) with h0 | h0
  · exfalso; apply hd
    have a0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have a1 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have a2 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    rw [e, a0, a1, a2]; ring
  · exact h0

private lemma r3a_height (A u v w : E3) (h : NC u v w) :
    height A u v w = |det3 u v w| /
      √((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2) := by
  set n0 := u 1 * v 2 - u 2 * v 1 with hn0
  set n1 := u 2 * v 0 - u 0 * v 2 with hn1
  set n2 := u 0 * v 1 - u 1 * v 0 with hn2
  set G := n0 ^ 2 + n1 ^ 2 + n2 ^ 2 with hG
  have hd := det3_ne_zero h
  have hdn : det3 u v w = n0 * w 0 + n1 * w 1 + n2 * w 2 := by simp only [det3, n0, n1, n2]; ring
  have hG0 : 0 < G := r3a_G_pos u v w h
  have hN : 0 < √G := Real.sqrt_pos.2 hG0
  have nsq : ∀ y : E3, ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    intro y; rw [← real_inner_self_eq_norm_sq, inner3]; ring
  have hmem : ∀ x, x ∈ plane3 A (A + u) (A + v) ↔ ∃ a b : ℝ, x = A + a • u + b • v := by
    intro x; simp only [plane3, Set.mem_setOf_eq, add_sub_cancel_left]
  have hdist : ∀ a b : ℝ, dist (A + w) (A + a • u + b • v) = ‖w - a • u - b • v‖ := by
    intro a b; rw [dist_eq_norm]; congr 1; abel
  have key : ∀ a b : ℝ, |det3 u v w| ≤ √G * ‖w - a • u - b • v‖ := by
    intro a b
    set y := w - a • u - b • v with hy
    have e : det3 u v w = n0 * y 0 + n1 * y 1 + n2 * y 2 := by
      simp only [hy, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hdn, n0, n1, n2]; ring
    have : |det3 u v w| ≤ √(G * ‖y‖ ^ 2) := by
      apply Real.abs_le_sqrt
      rw [nsq, e]
      nlinarith [sq_nonneg (n0 * y 1 - n1 * y 0), sq_nonneg (n0 * y 2 - n2 * y 0),
        sq_nonneg (n1 * y 2 - n2 * y 1)]
    rwa [Real.sqrt_mul hG0.le, Real.sqrt_sq (norm_nonneg _)] at this
  set uu := u 0 * u 0 + u 1 * u 1 + u 2 * u 2
  set vv := v 0 * v 0 + v 1 * v 1 + v 2 * v 2
  set uv := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  set wu := w 0 * u 0 + w 1 * u 1 + w 2 * u 2
  set wv := w 0 * v 0 + w 1 * v 1 + w 2 * v 2
  have hGl : G = uu * vv - uv ^ 2 := by simp only [hG, n0, n1, n2, uu, vv, uv]; ring
  set α := (wu * vv - wv * uv) / G
  set β := (wv * uu - wu * uv) / G
  have hy0 : ‖w - α • u - β • v‖ = |det3 u v w| / √G := by
    have comp : ∀ i : Fin 3, (w - α • u - β • v) i = det3 u v w / G * ![n0, n1, n2] i := by
      intro i
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, α, β]
      field_simp
      rw [hdn, hGl]
      fin_cases i <;> simp [n0, n1, n2, uu, vv, uv, wu, wv] <;> ring
    have hs : ‖w - α • u - β • v‖ ^ 2 = (|det3 u v w| / √G) ^ 2 := by
      rw [nsq, comp 0, comp 1, comp 2, div_pow, sq_abs, Real.sq_sqrt hG0.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      field_simp
      exact hG.symm
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hs
  unfold height
  apply le_antisymm
  · rw [← hy0, ← hdist]
    exact Metric.infDist_le_dist_of_mem ((hmem _).2 ⟨α, β, rfl⟩)
  · rw [Metric.le_infDist ⟨A, (hmem _).2 ⟨0, 0, by simp⟩⟩]
    intro x hx
    obtain ⟨a, b, rfl⟩ := (hmem x).1 hx
    rw [hdist, div_le_iff₀ hN, mul_comm]
    exact key a b

theorem c12_true : c12 := by
  intro A u v w w' h h' hh _
  rw [vol_ppd, vol_ppd]
  rw [r3a_height _ _ _ _ h, r3a_height _ _ _ _ h'] at hh
  have hpos := Real.sqrt_pos.2 (r3a_G_pos u v w h)
  exact (div_left_inj₀ hpos.ne').1 hh

/-- euclid-elements-xi-31. "Parallelepipedal solids which are on equal bases and of the same height are equal to
one another." -/
def c13 : Prop :=
  ∀ A u v w B u' v' w' : E3, NC u v w → NC u' v' w' →
    sarea (base A u v) = sarea (base B u' v') → height A u v w = height B u' v' w' →
    vol (ppd A u v w) = vol (ppd B u' v' w')

/-- euclid-elements-xi-32. "Parallelepipedal solids which are of the same height are to one another as their
bases." -/
def c14 : Prop :=
  ∀ A u v w B u' v' w' : E3, NC u v w → NC u' v' w' → height A u v w = height B u' v' w' →
    vol (ppd A u v w) / vol (ppd B u' v' w') = sarea (base A u v) / sarea (base B u' v')

/-- euclid-elements-xi-33. "Similar parallelepipedal solids are to one another in the triplicate ratio of their
corresponding sides." -/
def c15 : Prop :=
  ∀ A u v w B u' v' w' : E3, NC u v w → NC u' v' w' → SimPpd u v w u' v' w' →
    vol (ppd A u v w) / vol (ppd B u' v' w') = (‖u‖ / ‖u'‖) ^ 3

theorem c15_true : c15 := by
  intro A u v w B u' v' w' h _ hs
  obtain ⟨k, hk, hu, hv, hw, h1, h2, h3⟩ := hs
  have e := vol_sim A B hk hu hv hw h1 h2 h3
  have hp := vol_pos A h
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 h.ne0
  rw [e, hu, div_pow, div_eq_div_iff (mul_pos (pow_pos hk 3) hp).ne' (pow_pos (mul_pos hk hu0) 3).ne']
  ring

/-- euclid-elements-xi-33-por. "From this it is manifest that, if four straight lines be proportional, as the first
is to the fourth, so will a parallelepipedal solid on the first be to the similar and similarly described
parallelepipedal solid on the second, inasmuch as the first has to the fourth the ratio triplicate of that which it
has to the second." -/
def c16 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = b / c → b / c = c / d →
    ∀ A u v w B u' v' w' : E3, NC u v w → NC u' v' w' → SimPpd u v w u' v' w' → ‖u‖ = a → ‖u'‖ = b →
      a / d = (a / b) ^ 3 ∧ a / d = vol (ppd A u v w) / vol (ppd B u' v' w')

theorem c16_true : c16 := by
  intro a b c d ha hb hc hd h1 h2 A u v w B u' v' w' h h' hs hu hu'
  rw [div_eq_div_iff hb.ne' hc.ne'] at h1
  rw [div_eq_div_iff hc.ne' hd.ne'] at h2
  have key : b ^ 3 = a ^ 2 * d := by
    have : b * b ^ 3 = b * (a ^ 2 * d) := by linear_combination (-(a * c + b ^ 2)) * h1 - a ^ 2 * h2
    exact mul_left_cancel₀ hb.ne' this
  have first : a / d = (a / b) ^ 3 := by
    rw [div_pow, div_eq_div_iff hd.ne' (by positivity), key]; ring
  refine ⟨first, ?_⟩
  rw [first, c15_true A u v w B u' v' w' h h' hs, hu, hu']

/-- euclid-elements-xi-34. "In equal parallelepipedal solids the bases are reciprocally proportional to the
heights; and those parallelepipedal solids in which the bases are reciprocally proportional to the heights are
equal." -/
def c17 : Prop :=
  ∀ A u v w B u' v' w' : E3, NC u v w → NC u' v' w' →
    (vol (ppd A u v w) = vol (ppd B u' v' w') →
      sarea (base A u v) / sarea (base B u' v') = height B u' v' w' / height A u v w) ∧
    (sarea (base A u v) / sarea (base B u' v') = height B u' v' w' / height A u v w →
      vol (ppd A u v w) = vol (ppd B u' v' w'))

/-- euclid-elements-xi-35. "If there be two equal plane angles, and on their vertices there be set up elevated
straight lines containing equal angles with the original straight lines respectively, if on the elevated straight
lines points be taken at random and perpendiculars be drawn from them to the planes in which the original angles
are, and if from the points so arising in the planes straight lines be joined to the vertices of the original
angles, they will contain, with the elevated straight lines, equal angles." -/
def c18 : Prop :=
  ∀ A B C G L D E F M N : E3, NC (B - A) (C - A) (G - A) → NC (E - D) (F - D) (M - D) →
    ∠ B A C = ∠ E D F → ∠ G A B = ∠ M D E → ∠ G A C = ∠ M D F →
    L ∈ plane3 A B C → inner ℝ (G - L) (B - A) = 0 → inner ℝ (G - L) (C - A) = 0 →
    N ∈ plane3 D E F → inner ℝ (M - N) (E - D) = 0 → inner ℝ (M - N) (F - D) = 0 →
    ∠ G A L = ∠ M D N

/-- euclid-elements-xi-35-por. "From this it is manifest that, if there be two equal plane angles, and if there be
set up on them elevated straight lines which are equal and contain equal angles with the original straight lines
respectively, the perpendiculars drawn from their extremities to the planes in which are the original angles are
equal to one another." -/
def c19 : Prop :=
  ∀ A B C G L D E F M N : E3, NC (B - A) (C - A) (G - A) → NC (E - D) (F - D) (M - D) →
    ∠ B A C = ∠ E D F → ∠ G A B = ∠ M D E → ∠ G A C = ∠ M D F → dist A G = dist D M →
    L ∈ plane3 A B C → inner ℝ (G - L) (B - A) = 0 → inner ℝ (G - L) (C - A) = 0 →
    N ∈ plane3 D E F → inner ℝ (M - N) (E - D) = 0 → inner ℝ (M - N) (F - D) = 0 →
    dist G L = dist M N

/-- euclid-elements-xi-36. "If three straight lines be proportional, the parallelepipedal solid formed out of the
three is equal to the parallelepipedal solid on the mean which is equilateral, but equiangular with the aforesaid
solid." -/
def c20 : Prop :=
  ∀ A u v w B u' v' w' : E3, NC u v w → NC u' v' w' → ‖u‖ / ‖v‖ = ‖v‖ / ‖w‖ →
    ‖u'‖ = ‖v‖ → ‖v'‖ = ‖v‖ → ‖w'‖ = ‖v‖ →
    InnerProductGeometry.angle u v = InnerProductGeometry.angle u' v' → InnerProductGeometry.angle v w = InnerProductGeometry.angle v' w' → InnerProductGeometry.angle u w = InnerProductGeometry.angle u' w' →
    vol (ppd A u v w) = vol (ppd B u' v' w')

theorem c20_true : c20 := by
  intro A u v w B u' v' w' h _ hr hu hv hw h1 h2 h3
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h.ne1
  have hw0 : ‖w‖ ≠ 0 := by
    intro h0; have hw' := norm_eq_zero.1 h0
    have := h 0 0 1 (by simp [hw']); norm_num at this
  rw [div_eq_div_iff hv0 hw0] at hr
  rw [vol_ppd, vol_ppd, ← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, det3_sq_angles,
    det3_sq_angles, hu, hv, hw, ← h1, ← h2, ← h3]
  have : (‖u‖ * ‖v‖ * ‖w‖) ^ 2 = (‖v‖ * ‖v‖ * ‖v‖) ^ 2 := by
    rw [show ‖u‖ * ‖v‖ * ‖w‖ = ‖v‖ * (‖u‖ * ‖w‖) by ring, hr]; ring
  rw [this]

/-- euclid-elements-xi-37. "If four straight lines be proportional, the parallelepipedal solids on them which are
similar and similarly described will also be proportional; and, if the parallelepipedal solids on them which are
similar and similarly described be proportional, the straight lines themselves will also be proportional." -/
def c21 : Prop :=
  ∀ A₁ u₁ v₁ w₁ A₂ u₂ v₂ w₂ A₃ u₃ v₃ w₃ A₄ u₄ v₄ w₄ : E3,
    NC u₁ v₁ w₁ → NC u₂ v₂ w₂ → NC u₃ v₃ w₃ → NC u₄ v₄ w₄ →
    SimPpd u₁ v₁ w₁ u₂ v₂ w₂ → SimPpd u₃ v₃ w₃ u₄ v₄ w₄ →
    (‖u₁‖ / ‖u₂‖ = ‖u₃‖ / ‖u₄‖ ↔
      vol (ppd A₁ u₁ v₁ w₁) / vol (ppd A₂ u₂ v₂ w₂) = vol (ppd A₃ u₃ v₃ w₃) / vol (ppd A₄ u₄ v₄ w₄))

theorem c21_true : c21 := by
  intro A₁ u₁ v₁ w₁ A₂ u₂ v₂ w₂ A₃ u₃ v₃ w₃ A₄ u₄ v₄ w₄ h1 h2 h3 h4 s12 s34
  rw [c15_true _ _ _ _ _ _ _ _ h1 h2 s12, c15_true _ _ _ _ _ _ _ _ h3 h4 s34]
  exact ⟨fun h => by rw [h],
    fun h => (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 h⟩

/-- euclid-elements-xi-38. "If the sides of the opposite planes of a cube be bisected, and planes be carried
through the points of section, the common section of the planes and the diameter of the cube bisect one another."
(Cube with vertex `A` and edges `u v w`; the opposite faces are those on `u, v` at `A` and at `A + w`; the planes
pass through the midpoints of the sides parallel to `u`, resp. to `v`; `S`, `U` are where their common section
meets the two faces; the diameter is `A`, `A + u + v + w`.) -/
def c22 : Prop :=
  ∀ A u v w : E3, 0 < ‖u‖ → ‖v‖ = ‖u‖ → ‖w‖ = ‖u‖ →
    inner ℝ u v = 0 → inner ℝ u w = 0 → inner ℝ v w = 0 →
    ∀ S U : E3,
      S ∈ plane3 (A + (1 / 2 : ℝ) • u) (A + (1 / 2 : ℝ) • u + v) (A + (1 / 2 : ℝ) • u + w) →
      S ∈ plane3 (A + (1 / 2 : ℝ) • v) (A + (1 / 2 : ℝ) • v + u) (A + (1 / 2 : ℝ) • v + w) →
      S ∈ plane3 A (A + u) (A + v) →
      U ∈ plane3 (A + (1 / 2 : ℝ) • u) (A + (1 / 2 : ℝ) • u + v) (A + (1 / 2 : ℝ) • u + w) →
      U ∈ plane3 (A + (1 / 2 : ℝ) • v) (A + (1 / 2 : ℝ) • v + u) (A + (1 / 2 : ℝ) • v + w) →
      U ∈ plane3 (A + w) (A + w + u) (A + w + v) →
      midpoint ℝ S U = midpoint ℝ A (A + u + v + w)

theorem c22_true : c22 := by
  intro A u v w hu hv hw huv huw hvw S U hS1 hS2 hS3 hU1 hU2 hU3
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm]; exact hvw
  have hp : 0 < ‖u‖ ^ 2 := by positivity
  obtain ⟨a1, b1, e1⟩ := hS1
  obtain ⟨a2, b2, e2⟩ := hS2
  obtain ⟨a3, b3, e3⟩ := hS3
  obtain ⟨a4, b4, e4⟩ := hU1
  obtain ⟨a5, b5, e5⟩ := hU2
  obtain ⟨a6, b6, e6⟩ := hU3
  have f1 : S - A = (1 / 2 : ℝ) • u + a1 • v + b1 • w := by rw [e1]; module
  have f2 : S - A = (1 / 2 : ℝ) • v + a2 • u + b2 • w := by rw [e2]; module
  have f3 : S - A = a3 • u + b3 • v := by rw [e3]; module
  have f4 : U - A = (1 / 2 : ℝ) • u + a4 • v + b4 • w := by rw [e4]; module
  have f5 : U - A = (1 / 2 : ℝ) • v + a5 • u + b5 • w := by rw [e5]; module
  have f6 : U - A = w + a6 • u + b6 • v := by rw [e6]; module
  have g13 := congrArg (fun z => inner ℝ z w) (f1.symm.trans f3)
  have g12 := congrArg (fun z => inner ℝ z v) (f1.symm.trans f2)
  have g45 := congrArg (fun z => inner ℝ z v) (f4.symm.trans f5)
  have g46 := congrArg (fun z => inner ℝ z w) (f4.symm.trans f6)
  simp only [inner_add_left, real_inner_smul_left, huv, huw, hvw, hwv,
    real_inner_self_eq_norm_sq, hv, hw] at g13 g12 g45 g46
  have hb1 : b1 = 0 := by
    have : b1 * ‖u‖ ^ 2 = 0 := by linear_combination g13
    exact (mul_eq_zero.1 this).resolve_right hp.ne'
  have ha1 : a1 = 1 / 2 := by
    have : (a1 - 1 / 2) * ‖u‖ ^ 2 = 0 := by linear_combination g12
    linarith [(mul_eq_zero.1 this).resolve_right hp.ne']
  have ha4 : a4 = 1 / 2 := by
    have : (a4 - 1 / 2) * ‖u‖ ^ 2 = 0 := by linear_combination g45
    linarith [(mul_eq_zero.1 this).resolve_right hp.ne']
  have hb4 : b4 = 1 := by
    have : (b4 - 1) * ‖u‖ ^ 2 = 0 := by linear_combination g46
    linarith [(mul_eq_zero.1 this).resolve_right hp.ne']
  have hS : S = A + ((1 / 2 : ℝ) • u + a1 • v + b1 • w) := by rw [← f1]; abel
  have hU : U = A + ((1 / 2 : ℝ) • u + a4 • v + b4 • w) := by rw [← f4]; abel
  rw [hS, hU, ha1, hb1, ha4, hb4, midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
  module

/-- euclid-elements-xi-39. "If there be two prisms of equal height, and one have a parallelogram as base and the
other a triangle, and if the parallelogram be double of the triangle, the prisms will be equal." (The first prism,
on the triangle `P Q R` with lateral edge `w`, stands on its parallelogram face `P, Q, Q + w, P + w`; its height is
the distance of the opposite edge from that face's plane.) -/
def c23 : Prop :=
  ∀ P Q R w P' Q' R' w' : E3, NC (Q - P) (R - P) w → NC (Q' - P') (R' - P') w' →
    Metric.infDist R (plane3 P Q (P + w)) = Metric.infDist (P' + w') (plane3 P' Q' R') →
    sarea (convexHull ℝ {P, Q, Q + w, P + w}) = 2 * sarea (convexHull ℝ {P', Q', R'}) →
    vol (prism P Q R w) = vol (prism P' Q' R' w')

/-- euclid-elements-xii-1. "Similar polygons inscribed in circles are to one another as the squares on the
diameters." -/
def c24 : Prop :=
  ∀ (n : ℕ) (P Q : Fin n → Pt) (O O' : Pt) (r r' : ℝ), 3 ≤ n → 0 < r → 0 < r' →
    (∀ i, dist (P i) O = r) → (∀ i, dist (Q i) O' = r') →
    ConvexPoly P → ConvexPoly Q → SimPoly P Q →
    area (convexHull ℝ (Set.range P)) / area (convexHull ℝ (Set.range Q)) = (2 * r) ^ 2 / (2 * r') ^ 2

/-- euclid-elements-xii-2. "Circles are to one another as the squares on the diameters." -/
def c25 : Prop :=
  ∀ (O O' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
    area (Metric.closedBall O r) / area (Metric.closedBall O' r') = (2 * r) ^ 2 / (2 * r') ^ 2

theorem c25_true : c25 := by
  intro O O' r r' hr hr'
  have hb : ∀ (P : Pt) (s : ℝ), 0 < s →
      area (Metric.closedBall P s) = s ^ 2 * (volume (Metric.ball (0 : Pt) 1)).toReal := by
    intro P s hs
    unfold area
    rw [Measure.addHaar_closedBall _ _ hs.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have h0 : 0 < (volume (Metric.ball (0 : Pt) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  rw [hb O r hr, hb O' r' hr', div_eq_div_iff (mul_pos (pow_pos hr' 2) h0).ne' (by positivity)]
  ring

end OldestOpen.Listed.r3u02
