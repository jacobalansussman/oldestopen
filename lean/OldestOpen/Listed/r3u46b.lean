import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Hero, *Definitiones* (Heiberg's German), unit r3u46, half b

Conventions (beyond the shared rules):
* Plane figures live in `Pt` (`OldestOpen.Euclid`); solids in `Hb.E3 := EuclideanSpace ℝ (Fin 3)` with Lebesgue
  volume.
* A circle of radius `r` has circumference `2 π r`; the circle as a figure is the disk `Metric.closedBall O r`.
* A similarity of a space is a map multiplying all distances by one factor `k > 0`.
* Postulates and common notions that Hero repeats from *Elements* I are stated exactly as in
  `OldestOpen.Euclid.BookI` (same magnitudes, same readings), and proved by the theorems there.
* Commensurable magnitudes (Hero, Def. 128 = *Elements* X def. 1): measured by one common measure, i.e. both are
  whole multiples of one positive magnitude.
* Kinds of triangles (Elements I defs. 20-21): equilateral (three equal sides), isosceles (two sides alone equal),
  scalene (three unequal sides); right-angled (an angle equal to `π/2`), obtuse-angled (an angle greater than `π/2`),
  acute-angled (all three angles less than `π/2`).
-/

namespace OldestOpen.Listed.r3u46

open OldestOpen.Euclid EuclideanGeometry Real MeasureTheory
open scoped Pointwise

namespace Hb

/-- Euclidean space of solids. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A face of a convex solid `K`: an exposed subset spanning a plane. -/
def IsFace (K F : Set E3) : Prop :=
  IsExposed ℝ K F ∧ Module.finrank ℝ (affineSpan ℝ F).direction = 2

/-- A regular (equilateral and equiangular) polygon: the hull of `n ≥ 3` distinct points on a circle, taken
cyclically with equal consecutive sides. -/
def IsRegularPolygon (F : Set E3) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ ∃ p : ℕ → E3, (∀ i, p (i + n) = p i) ∧ Set.InjOn p (Set.Iio n) ∧
    F = convexHull ℝ (p '' Set.Iio n) ∧ (∃ c : E3, ∃ r : ℝ, 0 < r ∧ ∀ i, dist (p i) c = r) ∧
    ∀ i, dist (p i) (p (i + 1)) = dist (p 0) (p 1)

/-- A solid enclosed by equal and similar figures (read as a regular solid): a convex polyhedron with interior
whose faces are congruent regular polygons, the same number meeting at every vertex. -/
def IsRegularSolid (K : Set E3) : Prop :=
  (∃ V : Finset E3, K = convexHull ℝ (V : Set E3)) ∧ (interior K).Nonempty ∧
    (∀ F, IsFace K F → IsRegularPolygon F) ∧
    (∀ F G, IsFace K F → IsFace K G → ∃ f : E3 ≃ᵢ E3, f '' F = G) ∧
    ∃ m : ℕ, ∀ v ∈ Set.extremePoints ℝ K, Set.ncard {F | IsFace K F ∧ v ∈ F} = m

/-- Number of faces. -/
noncomputable def faceCount (K : Set E3) : ℕ := Set.ncard {F | IsFace K F}

/-- A solid rectilinear figure: a nonempty finite union of tetrahedra. -/
def SolidFig (X : Set E3) : Prop :=
  ∃ L : List (Fin 4 → E3), L ≠ [] ∧ (∀ t ∈ L, AffineIndependent ℝ t) ∧ X = ⋃ t ∈ L, convexHull ℝ (Set.range t)

/-- Closed triangle of a vertex triple. -/
def hull3 (t : Pt × Pt × Pt) : Set Pt := convexHull ℝ {t.1, t.2.1, t.2.2}

/-- Commensurable magnitudes: both whole multiples of one positive magnitude. -/
def Commens (a b : ℝ) : Prop := ∃ u : ℝ, 0 < u ∧ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a = m * u ∧ b = n * u

/-- Kinds of triangles. -/
def Equi (a b c : Pt) : Prop := dist a b = dist b c ∧ dist b c = dist c a
def Iso (a b c : Pt) : Prop :=
  ¬ Equi a b c ∧ (dist a b = dist b c ∨ dist b c = dist c a ∨ dist c a = dist a b)
def Scal (a b c : Pt) : Prop := dist a b ≠ dist b c ∧ dist b c ≠ dist c a ∧ dist c a ≠ dist a b
def RightT (a b c : Pt) : Prop := ∠ c a b = π / 2 ∨ ∠ a b c = π / 2 ∨ ∠ b c a = π / 2
def Obt (a b c : Pt) : Prop := π / 2 < ∠ c a b ∨ π / 2 < ∠ a b c ∨ π / 2 < ∠ b c a
def Acu (a b c : Pt) : Prop := ∠ c a b < π / 2 ∧ ∠ a b c < π / 2 ∧ ∠ b c a < π / 2
def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

lemma area_ball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = π * r ^ 2 := by
  unfold area
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

lemma area_cball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  exact area_ball O hr

lemma dist_hom (c : Pt) {k : ℝ} (hk : 0 ≤ k) (u v : Pt) : dist (c + k • u) (c + k • v) = k * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hk]

lemma inner2 (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; try simp [mul_comm]

lemma dist_sq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs]

lemma dist_eq_iff (x y z w : Pt) :
    dist x y = dist z w ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  rw [← dist_sq x y, ← dist_sq z w]; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).symm

lemma ang_right {a b c : Pt} (h : inner ℝ (a - b) (c - b) = 0) : ∠ a b c = π / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simpa using h

lemma ang_acute {a b c : Pt} (h : 0 < inner ℝ (a - b) (c - b)) : ∠ a b c < π / 2 := by
  have ha : a - b ≠ 0 := by rintro h0; rw [h0, inner_zero_left] at h; exact lt_irrefl _ h
  have hc : c - b ≠ 0 := by rintro h0; rw [h0, inner_zero_right] at h; exact lt_irrefl _ h
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [Real.arccos_lt_pi_div_two, vsub_eq_sub, vsub_eq_sub]
  exact div_pos h (mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hc))

lemma ang_obtuse {a b c : Pt} (h : inner ℝ (a - b) (c - b) < 0) : π / 2 < ∠ a b c := by
  have ha : a - b ≠ 0 := by rintro h0; rw [h0, inner_zero_left] at h; exact lt_irrefl _ h
  have hc : c - b ≠ 0 := by rintro h0; rw [h0, inner_zero_right] at h; exact lt_irrefl _ h
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [Real.pi_div_two_lt_arccos, vsub_eq_sub, vsub_eq_sub]
  exact div_neg_of_neg_of_pos h (mul_pos (norm_pos_iff.2 ha) (norm_pos_iff.2 hc))

lemma not_col {a b c : Pt} (h : Tri a b c) : ¬ Collinear ℝ ({a, b, c} : Set Pt) :=
  affineIndependent_iff_not_collinear_set.mp h

lemma angles {a b c : Pt} (h : Tri a b c) :
    0 < ∠ c a b ∧ 0 < ∠ a b c ∧ 0 < ∠ b c a ∧ ∠ a b c + ∠ b c a + ∠ c a b = π := by
  have hc := not_col h
  have e1 : ({c, a, b} : Set Pt) = {a, b, c} := by ext; simp; tauto
  have e2 : ({b, c, a} : Set Pt) = {a, b, c} := by ext; simp; tauto
  have hab : b ≠ a := by
    rintro rfl; exact hc (collinear_pair ℝ b c |>.subset (by intro x; simp))
  refine ⟨angle_pos_of_not_collinear (by rwa [e1]), angle_pos_of_not_collinear hc,
    angle_pos_of_not_collinear (by rwa [e2]), angle_add_angle_add_angle_eq_pi c hab⟩

end Hb

open Hb

/-! ### Statements -/

/-- hero-definitions-102 (Def. 102). "The pentagon of which the dodecahedron is formed is equal to three triangles,
(two straight lines being drawn from one vertex) under two sides each." The words in angle brackets are the editor's
supplement of a gap; the sense (a fan of two diagonals from one vertex) is the only one the remaining words allow.

For every regular pentagon `P 0, ..., P 4` (vertices `O + r (cos (θ + 2πk/5), sin (θ + 2πk/5))`), the pentagon's
area equals the sum of the areas of the triangles `P0 P1 P2`, `P0 P2 P3`, `P0 P3 P4`. -/
def c26 : Prop :=
  ∀ (O : Pt) (r θ : ℝ), 0 < r →
    let P : ℕ → Pt := fun k => O + r • !₂[Real.cos (θ + 2 * π * k / 5), Real.sin (θ + 2 * π * k / 5)]
    area (convexHull ℝ {P 0, P 1, P 2, P 3, P 4}) =
      area (convexHull ℝ {P 0, P 1, P 2}) + area (convexHull ℝ {P 0, P 2, P 3}) +
        area (convexHull ℝ {P 0, P 3, P 4})

/-- hero-definitions-103 (Def. 103). "There are only these five bodies enclosed by equal and similar figures,
which were later, as is known, called the Platonic bodies by the Greeks."

Read (R8) as the classification of the regular solids: every convex solid with congruent regular faces, the same
number at each vertex, has 4, 6, 8, 12 or 20 faces, and two such solids with the same number of faces are similar. -/
def c27 : Prop :=
  (∀ K : Set E3, IsRegularSolid K → faceCount K ∈ ({4, 6, 8, 12, 20} : Set ℕ)) ∧
  ∀ K K' : Set E3, IsRegularSolid K → IsRegularSolid K' → faceCount K = faceCount K' →
    ∃ f : E3 → E3, ∃ k : ℝ, 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' K = K'

/-- hero-definitions-116 (Def. 116). "In Euclid VI (25) the problem is set, given two rectilinear figures, to
construct one similar to the one and equal to the other. And there we solve it by finding a mean proportional, but
for solids by two mean terms."

Plane: for any two rectilinear figures (unions of triangles) there is a rectilinear figure with vertices constructible
from their vertices, similar to the first and of area equal to the second. Solids: for solid rectilinear figures
`X`, `Y` and any length `a > 0` (a side of `X`), with `b` such that `a : b = vol X : vol Y`, there are two mean
proportionals `x`, `y` (`a : x = x : y = y : b`), and `X` scaled by `x / a` has the volume of `Y`. -/
def c30 : Prop :=
  (∀ L M : List (Pt × Pt × Pt), L ≠ [] → M ≠ [] →
    (∀ t ∈ L, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]) → (∀ t ∈ M, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]) →
    ∃ N : List (Pt × Pt × Pt), N ≠ [] ∧ (∀ t ∈ N, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]) ∧
      (∀ t ∈ N, ∀ p ∈ ({t.1, t.2.1, t.2.2} : Set Pt),
        Constructible {q | ∃ s ∈ L ++ M, q = s.1 ∨ q = s.2.1 ∨ q = s.2.2} p) ∧
      (∃ f : Pt → Pt, ∃ k : ℝ, 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧
        (⋃ t ∈ N, hull3 t) = f '' ⋃ t ∈ L, hull3 t) ∧
      area (⋃ t ∈ N, hull3 t) = area (⋃ t ∈ M, hull3 t)) ∧
  (∀ X Y : Set E3, SolidFig X → SolidFig Y → ∀ a : ℝ, 0 < a →
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ a / x = x / y ∧ x / y = y / (a * volume.real Y / volume.real X) ∧
      volume.real ((x / a) • X) = volume.real Y)

/-- hero-definitions-118 (Def. 118). "And every circle is similar to every circle in form; for the generation of
the circle is one and the form one." (What follows, on similar segments, is a definition.)

Any two circles (disks) are similar: some similarity of the plane carries the one onto the other. -/
def c31 : Prop :=
  ∀ (c c' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
    ∃ f : Pt → Pt, ∃ k : ℝ, 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧
      f '' Metric.closedBall c r = Metric.closedBall c' r'

/-- hero-definitions-120 (Def. 120). "... when a perpendicular is drawn to the diameter of the circle at its end
... the right angle cannot be measured without remainder by this angle, which is called horn-like, because the
horn-like is smaller than every rectilinear angle."

The circle has centre `O` and passes through `A`; the perpendicular to the diameter at `A` is the tangent. Every
rectilinear angle at `A` between the tangent and a straight line `AP` on the circle's side (`⟪P - A, O - A⟫ > 0`)
exceeds the horn angle: the line `AP` passes inside the circle right after `A`. ("Cannot measure the right angle"
is drawn from this and adds no further mathematical claim here.) -/
def c32 : Prop :=
  ∀ O A P : Pt, O ≠ A → 0 < inner ℝ (P - A) (O - A) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → dist (A + t • (P - A)) O < dist A O

/-- hero-definitions-129 (Def. 129). "This presupposed, it can be proved that there are infinitely many straight
lines commensurable with the given straight line." -/
def c33 : Prop := ∀ a : ℝ, 0 < a → Set.Infinite {b : ℝ | 0 < b ∧ Commens a b}

/-- hero-definitions-133-2a (133, 2). "In every triangle the two sides in every combination are greater than the
remaining one." (*Elements* I.20, as stated in `OldestOpen.Euclid.BookI`.) -/
def c34 : Prop := OldestOpen.Euclid.BookI.Prop20

/-- hero-definitions-133-2b (133, 2). "In every right-angled triangle the squares of the two sides enclosing the
right angle are equal to the square of the hypotenuse." (*Elements* I.47, as in `OldestOpen.Euclid.BookI`: the areas
of the squares.) -/
def c35 : Prop := OldestOpen.Euclid.BookI.Prop47

/-- hero-definitions-133-2c (133, 2). "In every circle the circumference is 3 1/7 times the diameter." -/
def c36 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r → 2 * π * r = (3 + 1 / 7) * (2 * r)

/-- hero-definitions-133-2d (133, 2). "In area, diameter × circumference equals the area of 4 circles." -/
def c37 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → (2 * r) * (2 * π * r) = 4 * area (Metric.closedBall O r)

/-- hero-definitions-post4 (134, 1). "And that all right angles are equal to one another." (*Elements* I
Postulate 4, as in `OldestOpen.Euclid.BookI`.) -/
def c38 : Prop := OldestOpen.Euclid.BookI.Post4

/-- hero-definitions-post6 (134, 1). "And two straight lines cannot enclose a space." (Stated as *Elements* I
Common Notion 9 in `OldestOpen.Euclid.BookI`.) -/
def c39 : Prop := OldestOpen.Euclid.BookI.CommonNotion9

/-- hero-definitions-ax1 (134, 2). "What is equal to the same is also equal among itself." -/
def c40 : Prop := OldestOpen.Euclid.BookI.CommonNotion1

/-- hero-definitions-ax2. "And if equal is added to equal, the sums are equal." -/
def c41 : Prop := OldestOpen.Euclid.BookI.CommonNotion2

/-- hero-definitions-ax3. "And if equal is subtracted from equal, the remainders are equal." -/
def c42 : Prop := OldestOpen.Euclid.BookI.CommonNotion3

/-- hero-definitions-ax4. "And if equal is added to unequal, the sums are unequal." -/
def c43 : Prop := OldestOpen.Euclid.BookI.CommonNotion4

/-- hero-definitions-ax5. "And if equal is subtracted from unequal, the remainders are unequal." The five ways of
subtracting of `BookI.CommonNotion3`, with the wholes unequal and the parts taken equal. -/
def c44 : Prop :=
  (∀ A B C D E F : Pt, Sbtw ℝ A B C → Sbtw ℝ D E F →
    dist A C ≠ dist D F → dist A B = dist D E → dist B C ≠ dist E F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt), BookI.SumOfLines L₁ → BookI.SumOfLines L₂ → BookI.SumOfLines M₁ →
    BookI.SumOfLines M₂ → BookI.sumLength (L₁ ++ L₂) ≠ BookI.sumLength (M₁ ++ M₂) →
    BookI.sumLength L₁ = BookI.sumLength M₁ → BookI.sumLength L₂ ≠ BookI.sumLength M₂) ∧
  (∀ A B C X D E F Y : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A X C →
    AffineIndependent ℝ ![D, E, F] → Sbtw ℝ D Y F →
    ∠ A B C ≠ ∠ D E F → ∠ A B X = ∠ D E Y → ∠ X B C ≠ ∠ Y E F) ∧
  (∀ L₁ L₂ M₁ M₂ : List (Pt × Pt × Pt), BookI.SumOfAngles L₁ → BookI.SumOfAngles L₂ → BookI.SumOfAngles M₁ →
    BookI.SumOfAngles M₂ → BookI.sumAngle (L₁ ++ L₂) ≠ BookI.sumAngle (M₁ ++ M₂) →
    BookI.sumAngle L₁ = BookI.sumAngle M₁ → BookI.sumAngle L₂ ≠ BookI.sumAngle M₂) ∧
  (∀ S₁ R₁ S₂ R₂ : Set Pt, BookI.RectilinealFigure S₁ → BookI.RectilinealFigure R₁ →
    BookI.RectilinealFigure S₂ → BookI.RectilinealFigure R₂ → area (S₁ ∩ R₁) = 0 → area (S₂ ∩ R₂) = 0 →
    area (S₁ ∪ R₁) ≠ area (S₂ ∪ R₂) → area S₁ = area S₂ → area R₁ ≠ area R₂)

/-- hero-definitions-ax6. "And what is double the same is equal among itself." -/
def c45 : Prop := OldestOpen.Euclid.BookI.CommonNotion5

/-- hero-definitions-ax7. "And what is half of the same is equal among itself." -/
def c46 : Prop := OldestOpen.Euclid.BookI.CommonNotion6

/-- hero-definitions-ax8. "And the whole is greater than a part." -/
def c47 : Prop := OldestOpen.Euclid.BookI.CommonNotion8

/-- hero-definitions-ax9. "And two straight lines cannot enclose a space." -/
def c48 : Prop := OldestOpen.Euclid.BookI.CommonNotion9

/-- hero-definitions-136-7a (136, 7). "... e.g.: if in triangles that have two equal angles the sides opposite the
equal angles are not equal, the whole is equal to a part [Eucl. I 6]; but that is impossible; therefore in triangles
that have two angles equal the sides opposite the equal angles are also equal." The conclusion (*Elements* I.6, as
in `OldestOpen.Euclid.BookI`); the absurd consequence of the reductio asserts nothing. -/
def c49 : Prop := OldestOpen.Euclid.BookI.Prop06

/-- hero-definitions-136-26 (136, 26). "There are seven kinds of triangles: the equilateral simple, the isosceles
either right-angled or obtuse-angled or acute-angled, and the scalene likewise."

Every triangle is equilateral, isosceles or scalene; every triangle is exactly one of right, obtuse, acute; the
equilateral is always acute (hence one kind); and each of the seven kinds occurs. -/
def c50 : Prop :=
  (∀ a b c : Pt, Tri a b c → Equi a b c ∨ Iso a b c ∨ Scal a b c) ∧
  (∀ a b c : Pt, Tri a b c → (RightT a b c ∨ Obt a b c ∨ Acu a b c) ∧ ¬ (RightT a b c ∧ Obt a b c) ∧
    ¬ (RightT a b c ∧ Acu a b c) ∧ ¬ (Obt a b c ∧ Acu a b c)) ∧
  (∀ a b c : Pt, Tri a b c → Equi a b c → Acu a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Equi a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Iso a b c ∧ RightT a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Iso a b c ∧ Obt a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Iso a b c ∧ Acu a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Scal a b c ∧ RightT a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Scal a b c ∧ Obt a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Scal a b c ∧ Acu a b c)

/-! ### Resolutions -/

theorem c31_true : c31 := by
  intro c c' r r' hr hr'
  have hk : 0 < r' / r := div_pos hr' hr
  refine ⟨fun x => c' + (r' / r) • (x - c), r' / r, hk, fun x y => ?_, ?_⟩
  · simp only
    rw [dist_hom c' hk.le, dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  · ext y
    simp only [Set.mem_image, Metric.mem_closedBall]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := dist_hom c' hk.le (x - c) 0
      rw [smul_zero, add_zero, dist_eq_norm (x - c) 0, sub_zero, ← dist_eq_norm] at this
      rw [this]
      calc r' / r * dist x c ≤ r' / r * r := mul_le_mul_of_nonneg_left hx hk.le
        _ = r' := by field_simp
    · intro hy
      refine ⟨c + (r / r') • (y - c'), ?_, ?_⟩
      · have := dist_hom c (div_pos hr hr').le (y - c') 0
        rw [smul_zero, add_zero, dist_eq_norm (y - c') 0, sub_zero, ← dist_eq_norm] at this
        rw [this]
        calc r / r' * dist y c' ≤ r / r' * r' := mul_le_mul_of_nonneg_left hy (div_pos hr hr').le
          _ = r := by field_simp
      · rw [add_sub_cancel_left, smul_smul, div_mul_div_comm, mul_comm r' r, div_self (by positivity),
          one_smul, add_sub_cancel]

theorem c32_true : c32 := by
  intro O A P hOA hpos
  set v := P - A
  have hv : v ≠ 0 := by rintro h0; rw [h0, inner_zero_left] at hpos; exact lt_irrefl _ hpos
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  refine ⟨2 * inner ℝ v (O - A) / ‖v‖ ^ 2, by positivity, fun t ht htε => ?_⟩
  have key : dist (A + t • v) O ^ 2 < dist A O ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show A + t • v - O = (A - O) + t • v by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hi : inner ℝ (A - O) v = - inner ℝ v (O - A) := by
      rw [real_inner_comm, show A - O = -(O - A) by abel, inner_neg_right]
    rw [hi]
    have : t * ‖v‖ ^ 2 < 2 * inner ℝ v (O - A) := by
      rwa [lt_div_iff₀ hn] at htε
    nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith [dist_nonneg (x := A + t • v) (y := O), dist_nonneg (x := A) (y := O)]

theorem c33_true : c33 := by
  intro a ha
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n : ℝ) + 1) * a) ?_ ?_
  · intro n m h
    have := mul_right_cancel₀ ha.ne' h
    exact_mod_cast (by linarith : (n : ℝ) = m)
  · intro n
    refine ⟨by positivity, a, ha, 1, n + 1, one_pos, Nat.succ_pos n, by simp, by push_cast; ring⟩

theorem c34_true : c34 := OldestOpen.Euclid.BookI.Prop20_true

theorem c35_true : c35 := OldestOpen.Euclid.BookI.Prop47_true

theorem c36_false : ¬ c36 := by
  intro h
  have h1 := h 0 1 one_pos
  have := Real.pi_lt_d6
  norm_num at h1 this
  linarith

theorem c37_true : c37 := by
  intro O r hr; rw [area_cball O hr.le]; ring

theorem c38_true : c38 := OldestOpen.Euclid.BookI.Post4_true

theorem c39_true : c39 := OldestOpen.Euclid.BookI.CommonNotion9_true

theorem c40_true : c40 := OldestOpen.Euclid.BookI.CommonNotion1_true

theorem c41_true : c41 := OldestOpen.Euclid.BookI.CommonNotion2_true

theorem c42_true : c42 := OldestOpen.Euclid.BookI.CommonNotion3_true

theorem c43_true : c43 := OldestOpen.Euclid.BookI.CommonNotion4_true

theorem c44_true : c44 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := OldestOpen.Euclid.BookI.CommonNotion2_true
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D E F s1 s2 hne heq h; exact hne (h1 A B C D E F s1 s2 heq h)
  · intro L₁ L₂ M₁ M₂ a b c d hne heq h; exact hne (h2 L₁ L₂ M₁ M₂ a b c d heq h)
  · intro A B C X D E F Y a b c d hne heq h; exact hne (h3 A B C X D E F Y a b c d heq h)
  · intro L₁ L₂ M₁ M₂ a b c d hne heq h; exact hne (h4 L₁ L₂ M₁ M₂ a b c d heq h)
  · intro S₁ R₁ S₂ R₂ a b c d i1 i2 hne heq h; exact hne (h5 S₁ R₁ S₂ R₂ a b c d i1 i2 heq h)

theorem c45_true : c45 := OldestOpen.Euclid.BookI.CommonNotion5_true

theorem c46_true : c46 := OldestOpen.Euclid.BookI.CommonNotion6_true

theorem c47_true : c47 := OldestOpen.Euclid.BookI.CommonNotion8_true

theorem c48_true : c48 := OldestOpen.Euclid.BookI.CommonNotion9_true

theorem c49_true : c49 := OldestOpen.Euclid.BookI.Prop06_true

theorem c50_true : c50 := by
  have tri : ∀ a b c : Pt, OldestOpen.Euclid.BookI.Prop43to46Aux.det2 (b - a) (c - a) ≠ 0 → Tri a b c :=
    fun a b c h => OldestOpen.Euclid.BookI.Prop43to46Aux.affInd_iff.2 h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c _
    by_cases he : Equi a b c
    · exact Or.inl he
    by_cases hi : dist a b = dist b c ∨ dist b c = dist c a ∨ dist c a = dist a b
    · exact Or.inr (Or.inl ⟨he, hi⟩)
    · push Not at hi; exact Or.inr (Or.inr hi)
  · intro a b c h
    obtain ⟨p1, p2, p3, hs⟩ := angles h
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hR : RightT a b c
      · exact Or.inl hR
      by_cases hO : Obt a b c
      · exact Or.inr (Or.inl hO)
      unfold RightT at hR; unfold Obt at hO
      push Not at hR hO
      exact Or.inr (Or.inr ⟨lt_of_le_of_ne hO.1 hR.1, lt_of_le_of_ne hO.2.1 hR.2.1,
        lt_of_le_of_ne hO.2.2 hR.2.2⟩)
    · rintro ⟨hR, hO⟩
      rcases hR with h' | h' | h' <;> rcases hO with h'' | h'' | h'' <;> linarith
    · rintro ⟨hR, k1, k2, k3⟩
      rcases hR with h' | h' | h' <;> linarith
    · rintro ⟨hO, k1, k2, k3⟩
      rcases hO with h' | h' | h' <;> linarith
  · intro a b c h ⟨e1, e2⟩
    obtain ⟨p1, p2, p3, hs⟩ := angles h
    have q1 : ∠ a b c = ∠ a c b :=
      angle_eq_angle_of_dist_eq (by rw [e1, e2, dist_comm])
    have q2 : ∠ b a c = ∠ b c a :=
      angle_eq_angle_of_dist_eq (by rw [dist_comm, e1])
    rw [angle_comm a c b] at q1
    rw [angle_comm b a c] at q2
    have := Real.pi_pos
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3p : 0 < Real.sqrt 3 := by positivity
    refine ⟨!₂[0, 0], !₂[2, 0], !₂[1, Real.sqrt 3], tri _ _ _ ?_, ?_⟩
    · simp [OldestOpen.Euclid.BookI.Prop43to46Aux.det2]; try exact h3p.ne'
    · simp only [Equi, dist_eq_iff]; simp [h3]; norm_num
  · refine ⟨!₂[0, 0], !₂[1, 0], !₂[0, 1], tri _ _ _ ?_, ?_, ?_⟩
    · simp [OldestOpen.Euclid.BookI.Prop43to46Aux.det2]
    · simp only [Iso, Equi, dist_eq_iff]; norm_num
    · left; apply ang_right; rw [inner2]; simp
  · refine ⟨!₂[-2, 0], !₂[2, 0], !₂[0, 1], tri _ _ _ ?_, ?_, ?_⟩
    · simp [OldestOpen.Euclid.BookI.Prop43to46Aux.det2]
    · simp only [Iso, Equi, dist_eq_iff]; norm_num
    · right; right; apply ang_obtuse; rw [inner2]; norm_num
  · refine ⟨!₂[-1, 0], !₂[1, 0], !₂[0, 3], tri _ _ _ ?_, ?_, ?_, ?_, ?_⟩
    · simp [OldestOpen.Euclid.BookI.Prop43to46Aux.det2]
    · simp only [Iso, Equi, dist_eq_iff]; norm_num
    all_goals (apply ang_acute; rw [inner2]; norm_num)
  · refine ⟨!₂[0, 0], !₂[3, 0], !₂[0, 4], tri _ _ _ ?_, ?_, ?_⟩
    · simp [OldestOpen.Euclid.BookI.Prop43to46Aux.det2]
    · simp only [Scal, ne_eq, dist_eq_iff]; norm_num
    · left; apply ang_right; rw [inner2]; simp
  · refine ⟨!₂[0, 0], !₂[4, 0], !₂[1, 1], tri _ _ _ ?_, ?_, ?_⟩
    · simp [OldestOpen.Euclid.BookI.Prop43to46Aux.det2]
    · simp only [Scal, ne_eq, dist_eq_iff]; norm_num
    · right; right; apply ang_obtuse; rw [inner2]; norm_num
  · refine ⟨!₂[0, 0], !₂[4, 0], !₂[1, 3], tri _ _ _ ?_, ?_, ?_, ?_, ?_⟩
    · simp [OldestOpen.Euclid.BookI.Prop43to46Aux.det2]
    · simp only [Scal, ne_eq, dist_eq_iff]; norm_num
    all_goals (apply ang_acute; rw [inner2]; norm_num)

end OldestOpen.Listed.r3u46
