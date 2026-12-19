import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Archimedes.QuadratureParabola

/-!
# r3u12, half b: Archimedes, *On Conoids and Spheroids* (preface, definitions, Props. 1–11)

Conventions (not fixed by the rules):
* Space is `EuclideanSpace ℝ (Fin 3)` (`Hb.E3`); the volume of a solid is its Lebesgue measure (`Hb.vol`). The area of a
  plane region lying in space is its 2-dimensional Hausdorff measure `μH[2]`; it enters only in ratios, so its
  normalisation does not matter. Plane figures (c37–c42) are in the plane `Pt` of `Euclid/Basic.lean` with `area`.
* A plane is `{p | ⟪p, n⟫ = c}` with `n ≠ 0`.
* An *ellipse in space* ("section of an acute-angled cone"; a circle included, as the text says "circle or ...") is
  `{O + cos θ • u + sin θ • v}` with `u, v` linearly independent; `O` is its centre; the plane region it bounds is
  `{O + x • u + y • v | x² + y² ≤ 1}`. When `u ⊥ v` these are its axes ("diameters").
* A *cone* (as in Apollonius, possibly oblique) has apex `A` and base circle with centre `B`, radius `r > 0`, in the
  plane spanned by an orthonormal pair `e₁, e₂`, with `A` off that plane. Its *sides* are the segments from `A` to
  the points of the base circle; its (one-nappe) surface is the union of the rays from `A` through them.
  A *cylinder* has a base circle as above and a direction `w` off the base plane; its sides are the segments from
  the circle points `X` to `X + w`; its axis is the line through `B` in direction `w`; its surface is the union of
  the full lines through the circle points in direction `w`.
* A *segment of a cone* (ἀπότμαμα κώνου, elliptic base) is `convexHull (insert A R)` for an ellipse region `R` and an
  apex `A` off its plane; a *frustum of a cylinder* (τόμος) is the prism `{X + t • w | X ∈ R, 0 ≤ t ≤ 1}` over an
  ellipse region `R`, `w` off its plane. (Every elliptic cone and cylinder has circular sections, so these are exactly
  the figures the definitions (c30, c31) cut off from cones and cylinders.)
* *Spheroid* (centre `C`, unit axis `e`, half-axis `a`, half-diameter `b`, `a ≠ b`):
  `x²/a² + ρ²/b² ≤ 1`, with `x = ⟪p - C, e⟫` and `ρ` the distance from the axis line. Its axis is `2a`, its diameter
  `2b` (the definitions in the preface). *Right-angled conoid* (vertex `V`, unit axis `e`, parameter `ℓ > 0`):
  `ρ² ≤ ℓ x`. *Obtuse-angled conoid* (vertex `V`, unit axis `e`, `α, β > 0`; the apex of the enveloping cone is
  `V - α • e`): `x ≥ 0 ∧ ρ² ≤ (β/α)² (x² + 2 α x)`. The surfaces are the same with `=`.
* Segments: a plane `⟪p, n⟫ = c` cuts the figure; the segment on the side `⟪p, n⟫ ≤ c` has as base the section, as
  vertex a point of the figure where `⟪·, n⟫` is least (there the tangent plane is parallel to the cutting plane), and
  as axis the segment from the vertex to the centre of the base (the line joining the two vertices of a spheroid
  passes through that centre, as Archimedes proves).
* c38, c39 use the parabola, segment, base, height and area of `OldestOpen.Archimedes.QP` (Quadrature of the
  Parabola). The *diameter* of a segment (the line bisecting the chords parallel to the base) is, by *Quadr. Parab.*
  1, the line from the midpoint of the base parallel to the axis, up to the section; its length is what is compared.
* c37 uses the same conic and tangent conventions as `r2u02` (affine images of circle, parabola, hyperbola branch;
  a line touches when it meets the section and does not fall within it).
-/

open MeasureTheory Real
open OldestOpen.Euclid (Pt area)
open scoped MeasureTheory

namespace OldestOpen.Listed.r3u12

namespace Hb

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid. -/
noncomputable def vol (A : Set E3) : ℝ := (volume A).toReal

/-- Area of a plane region in space (2-dimensional Hausdorff measure). -/
noncomputable def area3 (A : Set E3) : ℝ := (μH[2] A).toReal

/-- The plane `⟪p, n⟫ = c`. -/
def plane (n : E3) (c : ℝ) : Set E3 := {p | inner ℝ p n = c}

/-- Ellipse (circle included) with centre `O` and conjugate half-diameters `u`, `v`. -/
def ellCurve (O u v : E3) : Set E3 := {X | ∃ θ : ℝ, X = O + Real.cos θ • u + Real.sin θ • v}

/-- The plane region bounded by `ellCurve O u v`. -/
def ellRegion (O u v : E3) : Set E3 := {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ x ^ 2 + y ^ 2 ≤ 1}

/-- The plane through `O` spanned by `u`, `v`. -/
def span2 (O u v : E3) : Set E3 := {X | ∃ x y : ℝ, X = O + x • u + y • v}

/-- `K` is an ellipse or circle with centre `O`. -/
def IsEllC (K : Set E3) (O : E3) : Prop :=
  ∃ u v : E3, LinearIndependent ℝ ![u, v] ∧ K = ellCurve O u v

/-- Point of the circle with centre `B`, radius `r`, in the plane of the orthonormal pair `e₁, e₂`. -/
noncomputable def circ (B : E3) (r : ℝ) (e₁ e₂ : E3) (θ : ℝ) : E3 :=
  B + (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂

/-- Orthonormal pair. -/
def Orth2 (e₁ e₂ : E3) : Prop := ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0

/-- Cone data: apex `A`, base circle `(B, r, e₁, e₂)`, apex off the base plane. -/
def ConeData (A B : E3) (r : ℝ) (e₁ e₂ : E3) : Prop :=
  Orth2 e₁ e₂ ∧ 0 < r ∧ LinearIndependent ℝ ![e₁, e₂, A - B]

/-- The (one-nappe) surface of a cone: rays from the apex through the base circle. -/
def coneSurf (A B : E3) (r : ℝ) (e₁ e₂ : E3) : Set E3 :=
  {X | ∃ θ t : ℝ, 0 ≤ t ∧ X = A + t • (circ B r e₁ e₂ θ - A)}

/-- The lateral surface of a cone: union of its sides. -/
def coneSides (A B : E3) (r : ℝ) (e₁ e₂ : E3) : Set E3 :=
  {X | ∃ θ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ X = A + t • (circ B r e₁ e₂ θ - A)}

/-- Cylinder data: base circle `(B, r, e₁, e₂)`, direction `w` off the base plane. -/
def CylData (B : E3) (r : ℝ) (e₁ e₂ w : E3) : Prop :=
  Orth2 e₁ e₂ ∧ 0 < r ∧ LinearIndependent ℝ ![e₁, e₂, w]

/-- The lateral surface of a cylinder: union of its sides. -/
def cylSides (B : E3) (r : ℝ) (e₁ e₂ w : E3) : Set E3 :=
  {X | ∃ θ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ X = circ B r e₁ e₂ θ + t • w}

/-- The (unbounded) surface of a cylinder. -/
def cylSurf (B : E3) (r : ℝ) (e₁ e₂ w : E3) : Set E3 :=
  {X | ∃ θ t : ℝ, X = circ B r e₁ e₂ θ + t • w}

/-- Axial coordinate `⟪p - C, e⟫`. -/
noncomputable def ax (C e p : E3) : ℝ := inner ℝ (p - C) e

/-- Squared distance from the axis line through `C` in the unit direction `e`. -/
noncomputable def rho2 (C e p : E3) : ℝ := ‖(p - C) - (ax C e p) • e‖ ^ 2

/-- Solid spheroid. -/
def spheroid (C e : E3) (a b : ℝ) : Set E3 := {p | ax C e p ^ 2 / a ^ 2 + rho2 C e p / b ^ 2 ≤ 1}

/-- Surface of the spheroid. -/
def spheroidSurf (C e : E3) (a b : ℝ) : Set E3 := {p | ax C e p ^ 2 / a ^ 2 + rho2 C e p / b ^ 2 = 1}

/-- Spheroid data. -/
def IsSpheroid (e : E3) (a b : ℝ) : Prop := ‖e‖ = 1 ∧ 0 < a ∧ 0 < b ∧ a ≠ b

/-- Solid right-angled conoid. -/
def paraboloid (V e : E3) (ℓ : ℝ) : Set E3 := {p | rho2 V e p ≤ ℓ * ax V e p}

/-- Surface of the right-angled conoid. -/
def paraboloidSurf (V e : E3) (ℓ : ℝ) : Set E3 := {p | rho2 V e p = ℓ * ax V e p}

/-- Solid obtuse-angled conoid. -/
def hyperboloid (V e : E3) (α β : ℝ) : Set E3 :=
  {p | 0 ≤ ax V e p ∧ rho2 V e p ≤ (β / α) ^ 2 * (ax V e p ^ 2 + 2 * α * ax V e p)}

/-- Surface of the obtuse-angled conoid. -/
def hyperboloidSurf (V e : E3) (α β : ℝ) : Set E3 :=
  {p | 0 ≤ ax V e p ∧ rho2 V e p = (β / α) ^ 2 * (ax V e p ^ 2 + 2 * α * ax V e p)}

/-- Parabola in space: vertex `W`, axis `e`, transverse direction `f`, parameter `ℓ`. -/
def parab3 (W e f : E3) (ℓ : ℝ) : Set E3 := {X | ∃ x y : ℝ, X = W + x • e + y • f ∧ y ^ 2 = ℓ * x}

/-- Hyperbola (one branch) in space: vertex `W`, axis `e`, transverse direction `f`, half-axes `α`, `β`. -/
def hyp3 (W e f : E3) (α β : ℝ) : Set E3 :=
  {X | ∃ x y : ℝ, X = W + x • e + y • f ∧ 0 ≤ x ∧ y ^ 2 = (β / α) ^ 2 * (x ^ 2 + 2 * α * x)}

/-- Ellipse in space: centre `O`, half-axis `a` along `e`, half-axis `b` along `f`. -/
def ell3 (O e f : E3) (a b : ℝ) : Set E3 :=
  {X | ∃ x y : ℝ, X = O + x • e + y • f ∧ x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1}

/-- Two figures are similar spheroids, both right-angled conoids, or similar obtuse-angled conoids. -/
def SimilarFigures (F₁ F₂ : Set E3) : Prop :=
  (∃ C₁ e₁ a₁ b₁ C₂ e₂ a₂ b₂, IsSpheroid e₁ a₁ b₁ ∧ IsSpheroid e₂ a₂ b₂ ∧ F₁ = spheroid C₁ e₁ a₁ b₁ ∧
      F₂ = spheroid C₂ e₂ a₂ b₂ ∧ a₁ / b₁ = a₂ / b₂) ∨
  (∃ V₁ e₁ ℓ₁ V₂ e₂ ℓ₂, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ 0 < ℓ₁ ∧ 0 < ℓ₂ ∧ F₁ = paraboloid V₁ e₁ ℓ₁ ∧
      F₂ = paraboloid V₂ e₂ ℓ₂) ∨
  (∃ V₁ e₁ α₁ β₁ V₂ e₂ α₂ β₂, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ 0 < α₁ ∧ 0 < β₁ ∧ 0 < α₂ ∧ 0 < β₂ ∧
      F₁ = hyperboloid V₁ e₁ α₁ β₁ ∧ F₂ = hyperboloid V₂ e₂ α₂ β₂ ∧ β₁ / α₁ = β₂ / α₂)

/-- `S` is the segment of the figure `F` cut off on the side `⟪p, n⟫ ≤ c`, bounded, with base the ellipse region
with centre `O` and axes `u` (greater) and `v` (lesser), and vertex `T`. -/
def SegOf (F : Set E3) (n : E3) (c : ℝ) (S : Set E3) (O u v T : E3) : Prop :=
  n ≠ 0 ∧ S = F ∩ {p | inner ℝ p n ≤ c} ∧ Bornology.IsBounded S ∧ F ∩ plane n c = ellRegion O u v ∧
    u ≠ 0 ∧ v ≠ 0 ∧ inner ℝ u v = 0 ∧ ‖v‖ ≤ ‖u‖ ∧ T ∈ F ∧ ∀ p ∈ F, inner ℝ T n ≤ inner ℝ p n

/-- Ellipse region in the plane `Pt`: a rigid motion of `(x/a)² + (y/b)² ≤ 1`. -/
def ellP (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ) : Set Pt := f '' {q : Pt | (q 0 / a) ^ 2 + (q 1 / b) ^ 2 ≤ 1}

/-! Conics in the plane (c37), as in `r2u02`. -/

def parabola (O u v : Pt) : Set Pt := {X | ∃ t : ℝ, X = O + t • u + t ^ 2 • v}

def parabolaWithin (O u v : Pt) : Set Pt := {X | ∃ t s : ℝ, X = O + t • u + s • v ∧ t ^ 2 < s}

/-- The line through `B` in direction `τ` touches the section `K` (region `I` within it) at `B`. -/
def Touches (K I : Set Pt) (B τ : Pt) : Prop := B ∈ K ∧ τ ≠ 0 ∧ ∀ s : ℝ, B + s • τ ∉ I

/-- `K` is a section of a cone and `I` the region within it. -/
def ConicSection (K I : Set Pt) : Prop :=
  ∃ O u v : Pt, LinearIndependent ℝ ![u, v] ∧
    ((K = {X | ∃ θ : ℝ, X = O + Real.cos θ • u + Real.sin θ • v} ∧
        I = {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ x ^ 2 + y ^ 2 < 1}) ∨
      (K = parabola O u v ∧ I = parabolaWithin O u v) ∨
      (K = {X | ∃ t : ℝ, 0 < t ∧ X = O + t • u + t⁻¹ • v} ∧
        I = {X | ∃ x y : ℝ, X = O + x • u + y • v ∧ 0 < x ∧ 1 < x * y}))

/-! Arithmetic lemmas. -/

lemma sum_lin (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_sq (n : ℕ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_app (n : ℕ) (a h : ℝ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * h * (a + ((i : ℝ) + 1) * h) =
      a * h * (n * (n + 1) / 2) + h ^ 2 * (n * (n + 1) * (2 * n + 1) / 6) := by
  rw [← sum_lin, ← sum_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma ratio_sum {n : ℕ} (A B C D : Fin n → ℝ) (I : Finset (Fin n)) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (hC : ∀ i ∈ I, 0 < C i) (hD : ∀ i ∈ I, 0 < D i) (hI : I.Nonempty) (hAB : ∀ i j, A i / A j = B i / B j)
    (hCD : ∀ i ∈ I, A i / C i = B i / D i) :
    (∑ i, A i) / (∑ i ∈ I, C i) = (∑ i, B i) / (∑ i ∈ I, D i) := by
  obtain ⟨i₀, hi₀⟩ := hI
  set k := A i₀ / B i₀ with hk
  have hk0 : k ≠ 0 := (div_pos (hA i₀) (hB i₀)).ne'
  have hAk : ∀ i, A i = k * B i := by
    intro i
    have h := hAB i i₀
    have h1 := (hA i₀).ne'; have h2 := (hB i₀).ne'
    rw [hk]; field_simp at h ⊢; linarith
  have hCk : ∀ i ∈ I, C i = k * D i := by
    intro i hi
    have h := hCD i hi
    have h1 := (hC i hi).ne'; have h2 := (hD i hi).ne'; have h3 := (hB i).ne'
    rw [hAk i] at h
    field_simp at h
    linarith
  rw [Finset.sum_congr rfl (fun i _ => hAk i), Finset.sum_congr rfl hCk, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_div_mul_left _ _ hk0]

/-- Lebesgue measure of a rigidly moved ellipse region in the plane. -/
lemma area_ellP (f : Pt ≃ᵃⁱ[ℝ] Pt) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : area (ellP f a b) = π * a * b := by
  rw [ellP, OldestOpen.Archimedes.QP.area_image_frame]
  let L : Pt →ₗ[ℝ] Pt :=
    { toFun := fun q => !₂[q 0 / a, q 1 / b]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_div_assoc] }
  have hset : {q : Pt | (q 0 / a) ^ 2 + (q 1 / b) ^ 2 ≤ 1} = L ⁻¹' Metric.closedBall 0 1 := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_preimage, mem_closedBall_zero_iff, L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_two]
    simp [div_pow, sq_abs]
  have hdet : LinearMap.det L = (a * b)⁻¹ := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L]
    field_simp
  have hdet0 : LinearMap.det L ≠ 0 := by rw [hdet]; exact inv_ne_zero (mul_pos ha hb).ne'
  rw [hset, area, Measure.addHaar_preimage_linearMap _ hdet0, hdet, inv_inv,
    EuclideanSpace.volume_closedBall_fin_two]
  rw [abs_of_pos (mul_pos ha hb)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_pos ha hb).le, ENNReal.toReal_ofReal pi_pos.le]
  ring

lemma area_ball (Q : Pt) {r : ℝ} (hr : 0 < r) : area (Metric.closedBall Q r) = π * r ^ 2 := by
  rw [area, EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal pi_pos.le]
  ring

end Hb

open Hb

/-! ## Preface -/

/-- `archimedes-on-conoids-and-spheroids-pr-sphero`: As the record says: Announced: a spheroid cut through the centre (perpendicular or oblique) gives halves twice the cone (cone-segment) on same base and axis; off-centre segments have ratios (half axis + other segment's axis) : other segment's axis. -/
def c26 : Prop :=
  ∀ (C e : E3) (a b : ℝ), IsSpheroid e a b →
  ∀ (n : E3) (c : ℝ) (V₁ V₂ M : E3), n ≠ 0 →
    V₁ ∈ spheroidSurf C e a b → V₂ ∈ spheroidSurf C e a b →
    (∀ p ∈ spheroid C e a b, inner ℝ V₁ n ≤ inner ℝ p n ∧ inner ℝ p n ≤ inner ℝ V₂ n) →
    inner ℝ V₁ n < c → c < inner ℝ V₂ n → M ∈ segment ℝ V₁ V₂ → inner ℝ M n = c →
    let S₁ := spheroid C e a b ∩ {p | inner ℝ p n ≤ c}
    let S₂ := spheroid C e a b ∩ {p | c ≤ inner ℝ p n}
    let K₁ := convexHull ℝ (insert V₁ (spheroid C e a b ∩ plane n c))
    let K₂ := convexHull ℝ (insert V₂ (spheroid C e a b ∩ plane n c))
    (C ∈ plane n c → vol S₁ = 2 * vol K₁ ∧ vol S₂ = 2 * vol K₂) ∧
    (C ∉ plane n c →
      vol S₁ / vol K₁ = (dist V₁ V₂ / 2 + dist M V₂) / dist M V₂ ∧
      vol S₂ / vol K₂ = (dist V₁ V₂ / 2 + dist V₁ M) / dist V₁ M)

/-- `archimedes-on-conoids-and-spheroids-pr-similar-solids`: Similar spheroids are as the cubes of their axes; segments similar in the preface sense (similar figures, similar bases, equal axis angles, axes as base diameters) are as the cubes of their axes. -/
def c27 : Prop :=
  (∀ (C₁ e₁ : E3) (a₁ b₁ : ℝ) (C₂ e₂ : E3) (a₂ b₂ : ℝ), IsSpheroid e₁ a₁ b₁ → IsSpheroid e₂ a₂ b₂ →
    2 * a₁ / (2 * b₁) = 2 * a₂ / (2 * b₂) →
    vol (spheroid C₁ e₁ a₁ b₁) / vol (spheroid C₂ e₂ a₂ b₂) = (2 * a₁ / (2 * a₂)) ^ 3) ∧
  (∀ (F₁ F₂ S₁ S₂ : Set E3) (n₁ n₂ O₁ u₁ v₁ T₁ O₂ u₂ v₂ T₂ : E3) (c₁ c₂ : ℝ), SimilarFigures F₁ F₂ →
    SegOf F₁ n₁ c₁ S₁ O₁ u₁ v₁ T₁ → SegOf F₂ n₂ c₂ S₂ O₂ u₂ v₂ T₂ →
    ‖u₁‖ / ‖v₁‖ = ‖u₂‖ / ‖v₂‖ →
    InnerProductGeometry.angle (O₁ - T₁) u₁ = InnerProductGeometry.angle (O₂ - T₂) u₂ →
    InnerProductGeometry.angle (O₁ - T₁) v₁ = InnerProductGeometry.angle (O₂ - T₂) v₂ →
    dist T₁ O₁ / dist T₂ O₂ = ‖u₁‖ / ‖u₂‖ →
    vol S₁ / vol S₂ = (dist T₁ O₁ / dist T₂ O₂) ^ 3)

/-- `archimedes-on-conoids-and-spheroids-pr-equal-sphero`: Two spheroids have equal volume if and only if the squares on their diameters are reciprocally proportional to their axes: (2b1)^2/(2b2)^2 = 2a2/2a1. -/
def c28 : Prop :=
  ∀ (C₁ e₁ : E3) (a₁ b₁ : ℝ) (C₂ e₂ : E3) (a₂ b₂ : ℝ), IsSpheroid e₁ a₁ b₁ → IsSpheroid e₂ a₂ b₂ →
    (vol (spheroid C₁ e₁ a₁ b₁) = vol (spheroid C₂ e₂ a₂ b₂) ↔
      (2 * b₁) ^ 2 / (2 * b₂) ^ 2 = 2 * a₂ / (2 * a₁))

/-- `archimedes-on-conoids-and-spheroids-pr-problem`: For any given cone (circular base, possibly oblique), cylinder piece, or ball and any plane direction, a plane parallel to it cuts from any spheroid (when the solid is smaller) or conoid a segment of equal volume. -/
def c29 : Prop :=
  ∀ (K : Set E3),
    ((∃ (A O u v : E3), inner ℝ u v = 0 ∧ ‖u‖ = ‖v‖ ∧ LinearIndependent ℝ ![u, v, A - O] ∧
        K = convexHull ℝ (insert A (ellRegion O u v))) ∨
      (∃ (O u v w : E3), inner ℝ u v = 0 ∧ ‖u‖ = ‖v‖ ∧ LinearIndependent ℝ ![u, v, w] ∧
        K = {X | ∃ Y ∈ ellRegion O u v, ∃ t ∈ Set.Icc (0 : ℝ) 1, X = Y + t • w}) ∨
      (∃ (O : E3) (r : ℝ), 0 < r ∧ K = Metric.closedBall O r)) →
    ∀ (n : E3), n ≠ 0 →
      (∀ (C e : E3) (a b : ℝ), IsSpheroid e a b → vol K < vol (spheroid C e a b) →
        ∃ c : ℝ, vol (spheroid C e a b ∩ {p | inner ℝ p n ≤ c}) = vol K) ∧
      (∀ (V e : E3) (ℓ : ℝ), ‖e‖ = 1 → 0 < ℓ →
        (∀ c, Bornology.IsBounded (paraboloid V e ℓ ∩ {p | inner ℝ p n ≤ c})) →
        ∃ c : ℝ, vol (paraboloid V e ℓ ∩ {p | inner ℝ p n ≤ c}) = vol K) ∧
      (∀ (V e : E3) (α β : ℝ), ‖e‖ = 1 → 0 < α → 0 < β →
        (∀ c, Bornology.IsBounded (hyperboloid V e α β ∩ {p | inner ℝ p n ≤ c})) →
        ∃ c : ℝ, vol (hyperboloid V e α β ∩ {p | inner ℝ p n ≤ c}) = vol K)

/-! ## Definitions (ὅροι) -/

/-- `archimedes-on-conoids-and-spheroids-def-cone-section`: As the record says: If a cone is cut by a plane meeting all its sides, the section is a circle or an ellipse (acute-angled cone section). -/
def c30 : Prop :=
  ∀ (A B : E3) (r : ℝ) (e₁ e₂ n : E3) (c : ℝ), ConeData A B r e₁ e₂ → n ≠ 0 → A ∉ plane n c →
    (∀ θ : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1, A + t • (circ B r e₁ e₂ θ - A) ∈ plane n c) →
    ∃ O : E3, IsEllC (plane n c ∩ coneSides A B r e₁ e₂) O

/-- `archimedes-on-conoids-and-spheroids-def-cyl-section`: As the record says: If a cylinder is cut by two parallel planes meeting all its sides, the sections are circles or equal and similar ellipses, whose centres lie on the cylinder's axis. -/
def c31 : Prop :=
  ∀ (B : E3) (r : ℝ) (e₁ e₂ w n : E3) (c₁ c₂ : ℝ), CylData B r e₁ e₂ w → n ≠ 0 → c₁ ≠ c₂ →
    (∀ θ : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1, circ B r e₁ e₂ θ + t • w ∈ plane n c₁) →
    (∀ θ : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1, circ B r e₁ e₂ θ + t • w ∈ plane n c₂) →
    ∃ O₁ O₂ : E3, IsEllC (plane n c₁ ∩ cylSides B r e₁ e₂ w) O₁ ∧ IsEllC (plane n c₂ ∩ cylSides B r e₁ e₂ w) O₂ ∧
      (∃ g : E3 ≃ᵃⁱ[ℝ] E3, g '' (plane n c₁ ∩ cylSides B r e₁ e₂ w) = plane n c₂ ∩ cylSides B r e₁ e₂ w) ∧
      (∃ s : ℝ, O₁ = B + s • w) ∧ (∃ s : ℝ, O₂ = B + s • w)

/-! ## Lemma and Props. 1–2 -/

/-- `archimedes-on-conoids-and-spheroids-lemma`: For n >= 2 and h > 0: n(nh) < 2(h + 2h + ... + nh) and n(nh) > 2(h + 2h + ... + (n-1)h). -/
def c32 : Prop :=
  ∀ (n : ℕ) (h : ℝ), 2 ≤ n → 0 < h →
    n * (n * h) < 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * h ∧
    n * (n * h) > 2 * ∑ i ∈ Finset.range (n - 1), ((i : ℝ) + 1) * h

theorem c32_true : c32 := by
  intro n h hn hh
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1, ← Finset.sum_mul, ← Finset.sum_mul, sum_lin, sum_lin]
  push_cast
  constructor <;> nlinarith [hh, sq_nonneg (m : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- `archimedes-on-conoids-and-spheroids-1`: If positive A_i, B_i (i < n) satisfy A_i/A_j = B_i/B_j for all i, j, and for i in a nonempty index set I, A_i/C_i = B_i/D_i, then (sum of all A)/(sum over I of C) = (sum of all B)/(sum over I of D). -/
def c33 : Prop :=
  ∀ (n : ℕ) (A B C D : Fin n → ℝ) (I : Finset (Fin n)), (∀ i, 0 < A i) → (∀ i, 0 < B i) →
    (∀ i ∈ I, 0 < C i) → (∀ i ∈ I, 0 < D i) → I.Nonempty →
    (∀ i j, A i / A j = B i / B j) → (∀ i ∈ I, A i / C i = B i / D i) →
    (∑ i, A i) / (∑ i ∈ I, C i) = (∑ i, B i) / (∑ i ∈ I, D i)

theorem c33_true : c33 := fun _ A B C D I hA hB hC hD hI hAB hCD => ratio_sum A B C D I hA hB hC hD hI hAB hCD

/-- `archimedes-on-conoids-and-spheroids-1-cor`: With n >= 2 and the same hypotheses for all but the last index: (sum of all A)/(sum of C over all but the last) = (sum of all B)/(sum of D over all but the last). -/
def c34 : Prop :=
  ∀ (n : ℕ) (A B C D : Fin n → ℝ), 2 ≤ n → (∀ i, 0 < A i) → (∀ i, 0 < B i) →
    (∀ i : Fin n, (i : ℕ) + 1 < n → 0 < C i) → (∀ i : Fin n, (i : ℕ) + 1 < n → 0 < D i) →
    (∀ i j, A i / A j = B i / B j) → (∀ i : Fin n, (i : ℕ) + 1 < n → A i / C i = B i / D i) →
    (∑ i, A i) / (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 < n), C i) =
      (∑ i, B i) / (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 < n), D i)

theorem c34_true : c34 := by
  intro n A B C D hn hA hB hC hD hAB hCD
  exact ratio_sum A B C D _ hA hB (fun i hi => hC i (Finset.mem_filter.1 hi).2)
    (fun i hi => hD i (Finset.mem_filter.1 hi).2) ⟨⟨0, by omega⟩, by simp; omega⟩ hAB
    (fun i hi => hCD i (Finset.mem_filter.1 hi).2)

/-- `archimedes-on-conoids-and-spheroids-2`: For n >= 2, a, h > 0, b = nh, with applied areas kh(a+kh): n·b(a+b) divided by the sum over k = 1..n is less than (b+a)/(b/3+a/2), and divided by the sum over k = 1..n-1 is greater. -/
def c35 : Prop :=
  ∀ (n : ℕ) (a h : ℝ), 2 ≤ n → 0 < a → 0 < h →
    n * ((n * h) * (a + n * h)) / ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * h * (a + ((i : ℝ) + 1) * h) <
        (n * h + a) / (n * h / 3 + a / 2) ∧
    n * ((n * h) * (a + n * h)) / ∑ i ∈ Finset.range (n - 1), ((i : ℝ) + 1) * h * (a + ((i : ℝ) + 1) * h) >
        (n * h + a) / (n * h / 3 + a / 2)

theorem c35_true : c35 := by
  intro n a h hn ha hh
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1, sum_app, sum_app]
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    have : ((m + 2) * h + a) * (a * h * ((m + 2) * (m + 2 + 1) / 2) +
        h ^ 2 * ((m + 2) * (m + 2 + 1) * (2 * (m + 2) + 1) / 6)) -
        (m + 2) * ((m + 2) * h * (a + (m + 2) * h)) * ((m + 2) * h / 3 + a / 2) =
        ((m + 2) * h + a) * (a * h * (m + 2) / 2 + h ^ 2 * (3 * (m + 2) ^ 2 + (m + 2)) / 6) := by ring
    rw [this]; positivity
  · rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
    have : (m + 2) * ((m + 2) * h * (a + (m + 2) * h)) * ((m + 2) * h / 3 + a / 2) -
        ((m + 2) * h + a) * (a * h * ((m + 1) * (m + 1 + 1) / 2) +
          h ^ 2 * ((m + 1) * (m + 1 + 1) * (2 * (m + 1) + 1) / 6)) =
        ((m + 2) * h + a) * (a * h * (m + 2) / 2 + h ^ 2 * (3 * (m + 2) ^ 2 - (m + 2)) / 6) := by ring
    rw [this]
    have : 0 < 3 * ((m : ℝ) + 2) ^ 2 - (m + 2) := by nlinarith
    positivity

/-- `archimedes-on-conoids-and-spheroids-2-spirals`: For n >= 2, h > 0: n(nh)^2 < 3(h^2 + (2h)^2 + ... + (nh)^2) and n(nh)^2 > 3(h^2 + ... + ((n-1)h)^2). -/
def c36 : Prop :=
  ∀ (n : ℕ) (h : ℝ), 2 ≤ n → 0 < h →
    n * (n * h) ^ 2 < 3 * ∑ i ∈ Finset.range n, (((i : ℝ) + 1) * h) ^ 2 ∧
    n * (n * h) ^ 2 > 3 * ∑ i ∈ Finset.range (n - 1), (((i : ℝ) + 1) * h) ^ 2

theorem c36_true : c36 := by
  intro n h hn hh
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have hs : ∀ k, ∑ i ∈ Finset.range k, (((i : ℝ) + 1) * h) ^ 2 = h ^ 2 * (k * (k + 1) * (2 * k + 1) / 6) := by
    intro k; rw [← sum_sq, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e1, hs, hs]
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hh2 : 0 < h ^ 2 := by positivity
  constructor <;> nlinarith [mul_pos hh2 (by positivity : (0 : ℝ) < m + 2),
    mul_nonneg hh2.le (mul_nonneg hm hm), mul_nonneg hh2.le hm]

/-! ## Prop. 3 -/

/-- `archimedes-on-conoids-and-spheroids-3a`: For a conic (ellipse or circle, parabola, or one hyperbola branch), two tangents from a point and chords parallel to them meeting at a point, the rectangles under the chord segments are as the squares on the tangents. -/
def c37 : Prop :=
  ∀ K I : Set Pt, ConicSection K I →
  ∀ T P Q A₁ A₂ B₁ B₂ X : Pt, P ≠ Q → T ≠ P → T ≠ Q → Touches K I P (T - P) → Touches K I Q (T - Q) →
    A₁ ∈ K → A₂ ∈ K → A₁ ≠ A₂ → (∃ k : ℝ, A₂ - A₁ = k • (P - T)) →
    B₁ ∈ K → B₂ ∈ K → B₁ ≠ B₂ → (∃ k : ℝ, B₂ - B₁ = k • (Q - T)) →
    Sbtw ℝ A₁ X A₂ → Sbtw ℝ B₁ X B₂ →
    dist X A₁ * dist X A₂ / (dist X B₁ * dist X B₂) = dist T P ^ 2 / dist T Q ^ 2

open OldestOpen.Archimedes.QP in
/-- `archimedes-on-conoids-and-spheroids-3b`: As the record says: If two segments of the same parabola have equal diameters, the segments are equal, and so are the triangles inscribed in them with the same base and height. -/
def c38 : Prop :=
  ∀ (P : Parabola) (s t s' t' : ℝ) (Q Q' : Pt), s < t → s' < t' →
    Q ∈ P.curve → Q ∈ AffineSubspace.mk' (midpoint ℝ (P.pt s) (P.pt t)) P.diameter →
    Q' ∈ P.curve → Q' ∈ AffineSubspace.mk' (midpoint ℝ (P.pt s') (P.pt t')) P.diameter →
    dist (midpoint ℝ (P.pt s) (P.pt t)) Q = dist (midpoint ℝ (P.pt s') (P.pt t')) Q' →
    area (P.region s t) = area (P.region s' t') ∧
    ∀ X X' : Pt, X ∈ P.arc s t → perp X (P.base s t) = P.height s t →
      X' ∈ P.arc s' t' → perp X' (P.base s' t') = P.height s' t' →
      area (convexHull ℝ {P.pt s, P.pt t, X}) = area (convexHull ℝ {P.pt s', P.pt t', X'})

open OldestOpen.Archimedes.QP in
private lemma diam_len (P : Parabola) {s t : ℝ} {Q : Pt} (hQ : Q ∈ P.curve)
    (hd : Q ∈ AffineSubspace.mk' (midpoint ℝ (P.pt s) (P.pt t)) P.diameter) :
    dist (midpoint ℝ (P.pt s) (P.pt t)) Q = P.a * (t - s) ^ 2 / 4 := by
  rw [P.midpoint_pt] at hd ⊢
  have hQe := P.curve_diam _ hQ hd
  simp only [xy_zero] at hQe
  subst hQe
  have ha := P.ha
  rw [Parabola.pt, P.frame.dist_map, dist_xy,
    show ((s + t) / 2 - (s + t) / 2) ^ 2 + ((P.a * s ^ 2 + P.a * t ^ 2) / 2 - P.a * ((s + t) / 2) ^ 2) ^ 2 =
      (P.a * (t - s) ^ 2 / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem c38_true : c38 := by
  intro P s t s' t' Q Q' hst hst' hQ hd hQ' hd' heq
  rw [diam_len P hQ hd, diam_len P hQ' hd'] at heq
  have ha := P.ha
  have h2 : (t - s) ^ 2 = (t' - s') ^ 2 := by
    have := mul_left_cancel₀ (div_pos ha four_pos).ne' (show P.a / 4 * (t - s) ^ 2 = P.a / 4 * (t' - s') ^ 2 by
      linear_combination heq)
    exact this
  have h1 : t - s = t' - s' := by
    have := (sq_eq_sq₀ (by linarith) (by linarith)).1 h2
    exact this
  refine ⟨?_, fun X X' _ hX _ hX' => ?_⟩
  · rw [P.region_area hst.le, P.region_area hst'.le, h1]
  · rw [P.tri_area hst X hX, P.tri_area hst' X' hX', h1]

open OldestOpen.Archimedes.QP in
/-- `archimedes-on-conoids-and-spheroids-3-quad`: As the record says: A parabolic segment is 4/3 of the inscribed triangle with the same base and height. -/
def c39 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (X : Pt), s < t → X ∈ P.arc s t → perp X (P.base s t) = P.height s t →
    area (P.region s t) = 4 / 3 * area (convexHull ℝ {P.pt s, P.pt t, X})

theorem c39_true : c39 := fun P s t X hst _ hX => OldestOpen.Archimedes.QP.Prop17_true P s t X hst hX

/-! ## Props. 4–6: area of the ellipse -/

/-- `archimedes-on-conoids-and-spheroids-4`: For an ellipse with half-axes a > b > 0 in any position and any circle of radius a, area(ellipse)/area(circle) = 2b/2a. -/
def c40 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ) (Q : Pt), 0 < b → b < a →
    area (ellP f a b) / area (Metric.closedBall Q a) = 2 * b / (2 * a)

theorem c40_true : c40 := by
  intro f a b Q hb hab
  have ha : 0 < a := hb.trans hab
  rw [area_ellP f ha hb, area_ball Q ha]
  field_simp

/-- `archimedes-on-conoids-and-spheroids-5`: For an ellipse with half-axes a > b > 0 and any circle of radius r > 0, area(ellipse)/area(circle) = (2a)(2b)/(2r)^2. -/
def c41 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ) (Q : Pt) (r : ℝ), 0 < b → b < a → 0 < r →
    area (ellP f a b) / area (Metric.closedBall Q r) = (2 * a) * (2 * b) / (2 * r) ^ 2

theorem c41_true : c41 := by
  intro f a b Q r hb hab hr
  have ha : 0 < a := hb.trans hab
  rw [area_ellP f ha hb, area_ball Q hr]
  field_simp

/-- `archimedes-on-conoids-and-spheroids-6`: For two ellipses with half-axes a1 > b1 > 0 and a2 > b2 > 0, area1/area2 = (2a1)(2b1)/((2a2)(2b2)). -/
def c42 : Prop :=
  ∀ (f₁ : Pt ≃ᵃⁱ[ℝ] Pt) (a₁ b₁ : ℝ) (f₂ : Pt ≃ᵃⁱ[ℝ] Pt) (a₂ b₂ : ℝ), 0 < b₁ → b₁ < a₁ → 0 < b₂ → b₂ < a₂ →
    area (ellP f₁ a₁ b₁) / area (ellP f₂ a₂ b₂) = (2 * a₁) * (2 * b₁) / ((2 * a₂) * (2 * b₂))

theorem c42_true : c42 := by
  intro f₁ a₁ b₁ f₂ a₂ b₂ hb₁ h₁ hb₂ h₂
  rw [area_ellP f₁ (hb₁.trans h₁) hb₁, area_ellP f₂ (hb₂.trans h₂) hb₂]
  have := (hb₂.trans h₂).ne'
  field_simp

/-! ## Props. 7–9: cones and cylinders through an ellipse -/

/-- `archimedes-on-conoids-and-spheroids-7`: As the record says: Given an ellipse and a line raised perpendicular to its plane from its centre, a cone can be found with vertex at the line's end on whose surface the ellipse lies. -/
def c43 : Prop :=
  ∀ (O u v A : E3), u ≠ 0 → v ≠ 0 → inner ℝ u v = 0 → ‖v‖ < ‖u‖ → A ≠ O →
    inner ℝ (A - O) u = 0 → inner ℝ (A - O) v = 0 →
    ∃ (B : E3) (r : ℝ) (e₁ e₂ : E3), ConeData A B r e₁ e₂ ∧ ellCurve O u v ⊆ coneSurf A B r e₁ e₂

/-- `archimedes-on-conoids-and-spheroids-8`: For any ellipse and any point off its plane lying in the plane perpendicular to the ellipse through either axis, but not on the perpendicular at the centre, there is a circular (possibly oblique) cone with that apex whose surface contains the ellipse. -/
def c44 : Prop :=
  ∀ (O u v A : E3), u ≠ 0 → v ≠ 0 → inner ℝ u v = 0 → ‖v‖ < ‖u‖ →
    A ∉ span2 O u v →
    ((inner ℝ (A - O) v = 0 ∧ inner ℝ (A - O) u ≠ 0) ∨ (inner ℝ (A - O) u = 0 ∧ inner ℝ (A - O) v ≠ 0)) →
    ∃ (B : E3) (r : ℝ) (e₁ e₂ : E3), ConeData A B r e₁ e₂ ∧ ellCurve O u v ⊆ coneSurf A B r e₁ e₂

/-- `archimedes-on-conoids-and-spheroids-9`: For any ellipse and any oblique line from its centre in the plane perpendicular to the ellipse through either axis, there is a circular cylinder with axis on that line whose surface contains the ellipse. -/
def c45 : Prop :=
  ∀ (O u v A : E3), u ≠ 0 → v ≠ 0 → inner ℝ u v = 0 → ‖v‖ < ‖u‖ →
    A ∉ span2 O u v →
    ((inner ℝ (A - O) v = 0 ∧ inner ℝ (A - O) u ≠ 0) ∨ (inner ℝ (A - O) u = 0 ∧ inner ℝ (A - O) v ≠ 0)) →
    ∃ (B : E3) (r : ℝ) (e₁ e₂ w : E3), CylData B r e₁ e₂ w ∧ (∃ s : ℝ, B = O + s • (A - O)) ∧
      (∃ k : ℝ, w = k • (A - O)) ∧ ellCurve O u v ⊆ cylSurf B r e₁ e₂ w

/-! ## Prop. 10 -/

/-- `archimedes-on-conoids-and-spheroids-10a`: Two clauses: two cones on circular bases are as the product of the ratio of base areas and the ratio of heights; two cone segments on non-circular elliptic bases likewise. -/
def c46 : Prop :=
  (∀ (A₁ O₁ u₁ v₁ A₂ O₂ u₂ v₂ : E3),
    inner ℝ u₁ v₁ = 0 → ‖u₁‖ = ‖v₁‖ → inner ℝ u₂ v₂ = 0 → ‖u₂‖ = ‖v₂‖ →
    LinearIndependent ℝ ![u₁, v₁, A₁ - O₁] → LinearIndependent ℝ ![u₂, v₂, A₂ - O₂] →
    vol (convexHull ℝ (insert A₁ (ellRegion O₁ u₁ v₁))) / vol (convexHull ℝ (insert A₂ (ellRegion O₂ u₂ v₂))) =
      area3 (ellRegion O₁ u₁ v₁) / area3 (ellRegion O₂ u₂ v₂) *
        (Metric.infDist A₁ (span2 O₁ u₁ v₁) / Metric.infDist A₂ (span2 O₂ u₂ v₂))) ∧
  (∀ (A₁ O₁ u₁ v₁ A₂ O₂ u₂ v₂ : E3),
    inner ℝ u₁ v₁ = 0 → ‖v₁‖ < ‖u₁‖ → inner ℝ u₂ v₂ = 0 → ‖v₂‖ < ‖u₂‖ →
    LinearIndependent ℝ ![u₁, v₁, A₁ - O₁] → LinearIndependent ℝ ![u₂, v₂, A₂ - O₂] →
    vol (convexHull ℝ (insert A₁ (ellRegion O₁ u₁ v₁))) / vol (convexHull ℝ (insert A₂ (ellRegion O₂ u₂ v₂))) =
      area3 (ellRegion O₁ u₁ v₁) / area3 (ellRegion O₂ u₂ v₂) *
        (Metric.infDist A₁ (span2 O₁ u₁ v₁) / Metric.infDist A₂ (span2 O₂ u₂ v₂)))

/-- `archimedes-on-conoids-and-spheroids-10b`: As the record says: Every frustum (tomos) of a cylinder is three times the segment of a cone with the same base and equal height, by the same proof as for cylinder and cone. -/
def c47 : Prop :=
  ∀ (O u v w A : E3), LinearIndependent ℝ ![u, v, w] → A ∉ span2 O u v →
    Metric.infDist A (span2 O u v) = Metric.infDist (O + w) (span2 O u v) →
    vol {X | ∃ Y ∈ ellRegion O u v, ∃ t ∈ Set.Icc (0 : ℝ) 1, X = Y + t • w} =
      3 * vol (convexHull ℝ (insert A (ellRegion O u v)))

/-! ## Prop. 11: plane sections of the conoids and spheroids -/

/-- `archimedes-on-conoids-and-spheroids-11a`: As the record says: A paraboloid cut through or parallel to the axis gives the generating parabola (with given diameter); cut perpendicular to the axis it gives a circle centred on the axis. -/
def c48 : Prop :=
  ∀ (V e : E3) (ℓ : ℝ), ‖e‖ = 1 → 0 < ℓ →
    (∀ (n : E3) (c : ℝ), n ≠ 0 → inner ℝ n e = 0 →
      ∃ W f : E3, ‖f‖ = 1 ∧ inner ℝ f e = 0 ∧
        paraboloidSurf V e ℓ ∩ plane n c = parab3 W e f ℓ ∧
        {X | ∃ x : ℝ, X = W + x • e} = plane n c ∩ {X | ∃ s t : ℝ, X = V + s • e + t • n}) ∧
    (∀ c : ℝ, inner ℝ V e < c →
      ∃ (O : E3) (r : ℝ), 0 < r ∧ (∃ s : ℝ, O = V + s • e) ∧
        paraboloidSurf V e ℓ ∩ plane e c = plane e c ∩ Metric.sphere O r)

/-- `archimedes-on-conoids-and-spheroids-11b`: As the record says: A hyperboloid cut through the axis, parallel to it, or through the vertex of the enveloping cone gives a hyperbola: the same, similar, or not similar respectively; perpendicular to the axis a circle. -/
def c49 : Prop :=
  ∀ (V e : E3) (α β : ℝ), ‖e‖ = 1 → 0 < α → 0 < β →
    (∀ n : E3, n ≠ 0 → inner ℝ n e = 0 →
      ∃ f : E3, ‖f‖ = 1 ∧ inner ℝ f e = 0 ∧
        hyperboloidSurf V e α β ∩ plane n (inner ℝ V n) = hyp3 V e f α β) ∧
    (∀ (n : E3) (c : ℝ), n ≠ 0 → inner ℝ n e = 0 →
      ∃ (W f : E3) (α' β' : ℝ), ‖f‖ = 1 ∧ inner ℝ f e = 0 ∧ 0 < α' ∧ 0 < β' ∧ β' / α' = β / α ∧
        hyperboloidSurf V e α β ∩ plane n c = hyp3 W e f α' β' ∧
        {X | ∃ x : ℝ, X = W + x • e} = plane n c ∩ {X | ∃ s t : ℝ, X = V + s • e + t • n}) ∧
    (∀ n : E3, ‖n‖ = 1 → inner ℝ n e ≠ 0 → |inner ℝ n e| < β / Real.sqrt (α ^ 2 + β ^ 2) →
      ∃ (W e' f : E3) (α' β' : ℝ), Orth2 e' f ∧ 0 < α' ∧ 0 < β' ∧ β' / α' ≠ β / α ∧
        hyperboloidSurf V e α β ∩ plane n (inner ℝ (V - α • e) n) = hyp3 W e' f α' β' ∧
        {X | ∃ x : ℝ, X = W + x • e'} =
          plane n (inner ℝ (V - α • e) n) ∩ {X | ∃ s t : ℝ, X = V + s • e + t • n}) ∧
    (∀ c : ℝ, inner ℝ V e < c →
      ∃ (O : E3) (r : ℝ), 0 < r ∧ (∃ s : ℝ, O = V + s • e) ∧
        hyperboloidSurf V e α β ∩ plane e c = plane e c ∩ Metric.sphere O r)

/-- `archimedes-on-conoids-and-spheroids-11c`: As the record says: A spheroid cut through or parallel to the axis gives an ellipse, the generating one or a similar one; cut perpendicular to the axis, a circle centred on the axis. -/
def c50 : Prop :=
  ∀ (C e : E3) (a b : ℝ), IsSpheroid e a b →
    (∀ n : E3, n ≠ 0 → inner ℝ n e = 0 →
      ∃ f : E3, ‖f‖ = 1 ∧ inner ℝ f e = 0 ∧ spheroidSurf C e a b ∩ plane n (inner ℝ C n) = ell3 C e f a b) ∧
    (∀ (n : E3) (c : ℝ), ‖n‖ = 1 → inner ℝ n e = 0 → |c - inner ℝ C n| < b →
      ∃ (O f : E3) (a' b' : ℝ), ‖f‖ = 1 ∧ inner ℝ f e = 0 ∧ 0 < a' ∧ 0 < b' ∧ a' / b' = a / b ∧
        spheroidSurf C e a b ∩ plane n c = ell3 O e f a' b' ∧
        {X | ∃ x : ℝ, X = O + x • e} = plane n c ∩ {X | ∃ s t : ℝ, X = C + s • e + t • n}) ∧
    (∀ c : ℝ, |c - inner ℝ C e| < a →
      ∃ (O : E3) (r : ℝ), 0 < r ∧ (∃ s : ℝ, O = C + s • e) ∧
        spheroidSurf C e a b ∩ plane e c = plane e c ∩ Metric.sphere O r)

end OldestOpen.Listed.r3u12
