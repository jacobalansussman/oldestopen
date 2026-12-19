import Mathlib
import OldestOpen.Euclid.BookI

/-!
Euclid, *Elements* V.24–25 and VI.1–20 (unit r2u06, half a).

Conventions.
* Plane geometry is in the plane `Pt` of `OldestOpen.Euclid.Basic`; `∠` is the unoriented angle, `area` is
  Lebesgue measure, `Constructible S p` is straightedge-and-compass constructibility from the given points `S`.
* Magnitudes and "straight lines" taken as magnitudes are positive reals; a ratio is the real quotient.
* A straight line cut at a point is `Sbtw`; a triangle is three affinely independent points.
* "Similar" triangles (Def. VI.1: angles severally equal and the sides about the equal angles proportional) are
  Mathlib's `Similar` of the vertex triples (all corresponding distances in one ratio), which for triangles is the
  same thing. Similar rectilinear figures are figures `X` and `f '' X` where `f` multiplies all distances by one
  positive factor `k` (a similarity of the plane); the corresponding sides are `PQ` and `f P f Q`.
* The parallelogram `ABCD` has vertices in that order, `A - B = D - C`.
* "The rectangle contained by `a`, `d`" is any rectangle `PQRS` (`PQ = RS`, right angles at `P`, `Q`) with
  `PQ = a`, `PS = d`; "the square on `b`" is any square on a segment of length `b`; equality is equality of area.
* "Height" of a triangle `ABC` on base `BC` (or of a parallelogram `ABCD`) is the distance from `A` to the line
  `BC` (`Metric.infDist`).
* A polygon (VI.20) is given by its vertices `P 0, …, P (n-1)` (`n ≥ 3`), assumed convex (Euclid's figures are
  convex), so its region is their convex hull; it is divided into the triangles `P 0, P i, P (i+1)` by the diagonals from `P 0`.
-/

namespace OldestOpen.Listed.r2u06

open EuclideanGeometry Real Affine OldestOpen.Euclid OldestOpen.Euclid.BookI
open OldestOpen.Euclid.BookI.Prop43to46Aux
open scoped Pointwise

/-! ## Statements -/

/-- euclid-elements-v-24 (Heiberg V.24): "If a first have to a second the same ratio as a third to a fourth,
and also a fifth have to the second the same ratio as a sixth to the fourth, the first and fifth added together
will have to the second the same ratio as the third and sixth to the fourth." -/
def c01 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = c / d → e / b = f / d → (a + e) / b = (c + f) / d

/-- euclid-elements-v-25 (Heiberg V.25): "If four magnitudes be proportional, the greatest and the least are
greater than the remaining two." The four magnitudes `a : b = c : d` are listed as `![a, b, c, d]`; the greatest is
the term `i` exceeding all others, the least the term `j` below all others. -/
def c02 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d →
    ∀ i j : Fin 4, (∀ k, k ≠ i → ![a, b, c, d] k < ![a, b, c, d] i) →
      (∀ k, k ≠ j → ![a, b, c, d] j < ![a, b, c, d] k) →
      a + b + c + d - (![a, b, c, d] i + ![a, b, c, d] j) < ![a, b, c, d] i + ![a, b, c, d] j

/-- euclid-elements-vi-1 (Heiberg VI.1): "Triangles and parallelograms which are under the same height are to one
another as their bases." Triangles `ABC`, `DEF` on bases `BC`, `EF`; parallelograms `ABCD`, `EFGH` on bases
`BC`, `FG`; the height is the distance of the opposite vertex from the line of the base. -/
def c03 : Prop :=
  (∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    Metric.infDist A (line[ℝ, B, C] : Set Pt) = Metric.infDist D (line[ℝ, E, F] : Set Pt) →
    area (convexHull ℝ {A, B, C}) / area (convexHull ℝ {D, E, F}) = dist B C / dist E F) ∧
  (∀ A B C D E F G H : Pt, AffineIndependent ℝ ![A, B, C] → A - B = D - C →
    AffineIndependent ℝ ![E, F, G] → E - F = H - G →
    Metric.infDist A (line[ℝ, B, C] : Set Pt) = Metric.infDist E (line[ℝ, F, G] : Set Pt) →
    area (convexHull ℝ {A, B, C, D}) / area (convexHull ℝ {E, F, G, H}) = dist B C / dist F G)

/-- euclid-elements-vi-2 (Heiberg VI.2): "If a straight line be drawn parallel to one of the sides of a
triangle, it will cut the sides of the triangle proportionally; and, if the sides of the triangle be cut
proportionally, the line joining the points of section will be parallel to the remaining side of the triangle."
Triangle `ABC`, `D` on side `AB`, `E` on side `AC`; `BD : DA = CE : EA`. -/
def c04 : Prop :=
  ∀ A B C D E : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A D B → Sbtw ℝ A E C →
    (line[ℝ, D, E] ∥ line[ℝ, B, C] ↔ dist B D / dist D A = dist C E / dist E A)

/-- euclid-elements-vi-3 (Heiberg VI.3): "If an angle of a triangle be bisected and the straight line cutting the
angle cut the base also, the segments of the base will have the same ratio as the remaining sides of the triangle;
and, if the segments of the base have the same ratio as the remaining sides of the triangle, the straight line
joined from the vertex to the point of section will bisect the angle of the triangle."
Triangle `ABC`, `D` on the base `BC`: `∠BAD = ∠DAC ↔ BD : DC = BA : AC`. -/
def c05 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ B D C →
    (∠ B A D = ∠ D A C ↔ dist B D / dist D C = dist B A / dist A C)

/-- euclid-elements-vi-4 (Heiberg VI.4): "In equiangular triangles the sides about the equal angles are
proportional, and those are corresponding sides which subtend the equal angles." Triangles `ABC`, `DEF` with
equal angles at `A, D`, at `B, E`, at `C, F`; the sides about each pair of equal angles are proportional. -/
def c06 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ B A C = ∠ E D F → ∠ A B C = ∠ D E F → ∠ B C A = ∠ E F D →
    dist A B / dist A C = dist D E / dist D F ∧ dist B A / dist B C = dist E D / dist E F ∧
      dist C A / dist C B = dist F D / dist F E

/-- euclid-elements-vi-5 (Heiberg VI.5): "If two triangles have their sides proportional, the triangles will be
equiangular and will have those angles equal which the corresponding sides subtend." -/
def c07 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B / dist D E = dist B C / dist E F → dist B C / dist E F = dist C A / dist F D →
    ∠ A B C = ∠ D E F ∧ ∠ B C A = ∠ E F D ∧ ∠ C A B = ∠ F D E

/-- euclid-elements-vi-6 (Heiberg VI.6): "If two triangles have one angle equal to one angle and the sides about
the equal angles proportional, the triangles will be equiangular and will have those angles equal which the
corresponding sides subtend." -/
def c08 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ B A C = ∠ E D F → dist B A / dist A C = dist E D / dist D F →
    ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-- euclid-elements-vi-7 (Heiberg VI.7): "If two triangles have one angle equal to one angle, the sides about
other angles proportional, and the remaining angles either both less or both not less than a right angle, the
triangles will be equiangular and will have those angles equal, the sides about which are proportional."
Equal angles at `A`, `D`; sides about `B`, `E` proportional; remaining angles at `C`, `F`. -/
def c09 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ B A C = ∠ E D F → dist A B / dist B C = dist D E / dist E F →
    ((∠ A C B < π / 2 ∧ ∠ D F E < π / 2) ∨ (π / 2 ≤ ∠ A C B ∧ π / 2 ≤ ∠ D F E)) →
    ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-- euclid-elements-vi-8 (Heiberg VI.8): "If in a right-angled triangle a perpendicular be drawn from the right
angle to the base, the triangles adjoining the perpendicular are similar both to the whole and to one another."
Right angle at `A`, `D` the foot on `BC` (`AD ⊥ BC`). -/
def c10 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C = π / 2 → D ∈ line[ℝ, B, C] →
    inner ℝ (A - D) (C - B) = 0 →
    Similar ![D, B, A] ![A, B, C] ∧ Similar ![D, A, C] ![A, B, C] ∧ Similar ![D, B, A] ![D, A, C]

/-- euclid-elements-vi-8-por (Heiberg VI.8, porism): "From this it is clear that, if in a right-angled triangle
a perpendicular be drawn from the right angle to the base, the straight line so drawn is a mean proportional
between the segments of the base; and further, between the base and either of the segments, the side adjoining
the segment is a mean proportional." -/
def c11 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C = π / 2 → D ∈ line[ℝ, B, C] →
    inner ℝ (A - D) (C - B) = 0 →
    dist B D / dist D A = dist D A / dist D C ∧ dist C B / dist B A = dist B A / dist B D ∧
      dist B C / dist C A = dist C A / dist C D

/-- euclid-elements-vi-9 (Heiberg VI.9): "From a given straight line to cut off a prescribed part." The part is
the `n`-th part (`n ≥ 2`) of the given line `AB`, cut off from `A`. -/
def c12 : Prop :=
  ∀ (A B : Pt) (n : ℕ), A ≠ B → 2 ≤ n →
    ∃ C : Pt, Constructible {A, B} C ∧ Sbtw ℝ A C B ∧ dist A C = dist A B / n

/-- euclid-elements-vi-10 (Heiberg VI.10): "To cut a given uncut straight line similarly to a given cut straight
line." The uncut line `AB`; the cut line `PQ`, cut at the points `D i`. -/
def c13 : Prop :=
  ∀ (A B P Q : Pt) (m : ℕ) (D : Fin m → Pt), A ≠ B → P ≠ Q → (∀ i, Sbtw ℝ P (D i) Q) →
    ∃ F : Fin m → Pt, ∀ i, Constructible ({A, B, P, Q} ∪ Set.range D) (F i) ∧ Sbtw ℝ A (F i) B ∧
      dist A (F i) / dist A B = dist P (D i) / dist P Q

/-- euclid-elements-vi-11 (Heiberg VI.11): "To two given straight lines to find a third proportional." -/
def c14 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D →
    ∃ X Y : Pt, Constructible {A, B, C, D} X ∧ Constructible {A, B, C, D} Y ∧ X ≠ Y ∧
      dist A B / dist C D = dist C D / dist X Y

/-- euclid-elements-vi-12 (Heiberg VI.12): "To three given straight lines to find a fourth proportional." -/
def c15 : Prop :=
  ∀ A B C D E F : Pt, A ≠ B → C ≠ D → E ≠ F →
    ∃ X Y : Pt, Constructible {A, B, C, D, E, F} X ∧ Constructible {A, B, C, D, E, F} Y ∧ X ≠ Y ∧
      dist A B / dist C D = dist E F / dist X Y

/-- euclid-elements-vi-13 (Heiberg VI.13): "To two given straight lines to find a mean proportional." -/
def c16 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D →
    ∃ X Y : Pt, Constructible {A, B, C, D} X ∧ Constructible {A, B, C, D} Y ∧ X ≠ Y ∧
      dist A B / dist X Y = dist X Y / dist C D

/-- euclid-elements-vi-14 (Heiberg VI.14): "In equal and equiangular parallelograms the sides about the equal
angles are reciprocally proportional; and equiangular parallelograms in which the sides about the equal angles
are reciprocally proportional are equal." Parallelograms `ABCD`, `EFGH` with `∠ABC = ∠EFG` (so all four angles
agree); reciprocally: `BA : FE = FG : BC`. -/
def c17 : Prop :=
  ∀ A B C D E F G H : Pt, AffineIndependent ℝ ![A, B, C] → A - B = D - C →
    AffineIndependent ℝ ![E, F, G] → E - F = H - G → ∠ A B C = ∠ E F G →
    (area (convexHull ℝ {A, B, C, D}) = area (convexHull ℝ {E, F, G, H}) ↔
      dist B A / dist F E = dist F G / dist B C)

/-- euclid-elements-vi-15 (Heiberg VI.15): "In equal triangles which have one angle equal to one angle the sides
about the equal angles are reciprocally proportional; and those triangles which have one angle equal to one angle,
and in which the sides about the equal angles are reciprocally proportional, are equal." -/
def c18 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ B A C = ∠ E D F →
    (area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, E, F}) ↔
      dist A B / dist D E = dist D F / dist A C)

/-- euclid-elements-vi-16 (Heiberg VI.16): "If four straight lines be proportional, the rectangle contained by
the extremes is equal to the rectangle contained by the means; and, if the rectangle contained by the extremes be
equal to the rectangle contained by the means, the four straight lines will be proportional." -/
def c19 : Prop :=
  ∀ (a b c d : ℝ) (P Q R S P' Q' R' S' : Pt), 0 < a → 0 < b → 0 < c → 0 < d →
    (dist P Q = dist R S ∧ ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ dist P Q = a ∧ dist P S = d) →
    (dist P' Q' = dist R' S' ∧ ∠ S' P' Q' = π / 2 ∧ ∠ P' Q' R' = π / 2 ∧ dist P' Q' = b ∧ dist P' S' = c) →
    (a / b = c / d ↔ area (convexHull ℝ {P, Q, R, S}) = area (convexHull ℝ {P', Q', R', S'}))

/-- euclid-elements-vi-17 (Heiberg VI.17): "If three straight lines be proportional, the rectangle contained by
the extremes is equal to the square on the mean; and, if the rectangle contained by the extremes be equal to the
square on the mean, the three straight lines will be proportional." -/
def c20 : Prop :=
  ∀ (a b c : ℝ) (P Q R S X X' Y' Y : Pt), 0 < a → 0 < b → 0 < c →
    (dist P Q = dist R S ∧ ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2 ∧ dist P Q = a ∧ dist P S = c) →
    (dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2 ∧ dist X Y = b) →
    (a / b = b / c ↔ area (convexHull ℝ {P, Q, R, S}) = area (convexHull ℝ {X, X', Y', Y}))

/-- euclid-elements-vi-18 (Heiberg VI.18): "On a given straight line to describe a rectilineal figure similar and
similarly situated to a given rectilineal figure." The given figure has vertices `P 0, …, P (n-1)`; the new one
has vertices `Q i`, constructible, with the side `P 0 P 1` corresponding to the given line `XY`, and is the image
of the given one under a similarity `f` of the plane. -/
def c21 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Pt) (X Y : Pt), 3 ≤ n → P 0 ≠ P 1 → X ≠ Y →
    ∃ Q : ℕ → Pt, (∀ i < n, Constructible ({X, Y} ∪ P '' Set.Iio n) (Q i)) ∧ Q 0 = X ∧ Q 1 = Y ∧
      ∃ (f : Pt → Pt) (k : ℝ), 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ ∀ i < n, Q i = f (P i)

/-- euclid-elements-vi-19 (Heiberg VI.19): "Similar triangles are to one another in the duplicate ratio of the
corresponding sides." -/
def c22 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → Similar ![A, B, C] ![D, E, F] →
    area (convexHull ℝ {A, B, C}) / area (convexHull ℝ {D, E, F}) = (dist B C / dist E F) ^ 2

/-- euclid-elements-vi-19-por (Heiberg VI.19, porism): "From this it is manifest that, if three straight lines be
proportional, as the first is to the third, so is the figure described on the first to that which is similar and
similarly described on the second." The figure `X` on the first line `a`; the similar figure `f '' X` on the second
`b`, so `f` multiplies lengths by `b / a`. -/
def c23 : Prop :=
  ∀ (a b c : ℝ) (X : Set Pt) (f : Pt → Pt), 0 < a → 0 < b → 0 < c → a / b = b / c →
    RectilinealFigure X → (∀ x y, dist (f x) (f y) = b / a * dist x y) →
    a / c = area X / area (f '' X)

/-- euclid-elements-vi-20 (Heiberg VI.20): "Similar polygons are divided into similar triangles, and into
triangles equal in number and in the same ratio as the wholes, and the polygon has to the polygon a ratio
duplicate of that which the corresponding side has to the corresponding side." The polygon `P 0 … P (n-1)` and
its image `f ∘ P` under a similarity `f`; the triangles are `P 0, P i, P (i+1)` (`1 ≤ i`, `i + 1 < n`), `n - 2`
of them in each. The polygon is convex (each side's line leaves all other vertices strictly on one side), so its
region is the convex hull of its vertices (rule R11). -/
def c24 : Prop :=
  ∀ (n : ℕ) (P : ℕ → Pt) (f : Pt → Pt) (k : ℝ), 3 ≤ n → 0 < k → (∀ x y, dist (f x) (f y) = k * dist x y) →
    (∀ i, 1 ≤ i → i + 1 < n → AffineIndependent ℝ ![P 0, P i, P (i + 1)]) →
    (∀ i < n, P i ≠ P ((i + 1) % n) ∧ ∀ j < n, ∀ l < n, j ≠ i → j ≠ (i + 1) % n → l ≠ i → l ≠ (i + 1) % n →
      (line[ℝ, P i, P ((i + 1) % n)]).SSameSide (P j) (P l)) →
    (∀ i, 1 ≤ i → i + 1 < n →
      Similar ![f (P 0), f (P i), f (P (i + 1))] ![P 0, P i, P (i + 1)] ∧
      area (convexHull ℝ {f (P 0), f (P i), f (P (i + 1))}) / area (convexHull ℝ {P 0, P i, P (i + 1)}) =
        area (convexHull ℝ ((f ∘ P) '' Set.Iio n)) / area (convexHull ℝ (P '' Set.Iio n))) ∧
    area (convexHull ℝ ((f ∘ P) '' Set.Iio n)) / area (convexHull ℝ (P '' Set.Iio n)) =
      (dist (f (P 0)) (f (P 1)) / dist (P 0) (P 1)) ^ 2

/-- euclid-elements-vi-20-por1 (Heiberg VI.20, porism 1): "Similarly it can be proved in the case of similar
quadrilaterals also that they are in the duplicate ratio of the corresponding sides. And it was also proved in the
case of triangles; therefore also, generally, similar rectilineal figures are to one another in the duplicate
ratio of the corresponding sides." -/
def c25 : Prop :=
  ∀ (X : Set Pt) (f : Pt → Pt) (k : ℝ) (P Q : Pt), RectilinealFigure X → 0 < k →
    (∀ x y, dist (f x) (f y) = k * dist x y) → P ≠ Q →
    area (f '' X) / area X = (dist (f P) (f Q) / dist P Q) ^ 2

/-! ## Helpers -/

private lemma ai_ne {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := h.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simp_all
  · have := h.injective.ne (show (1 : Fin 3) ≠ 2 by decide); simp_all
  · have := h.injective.ne (show (0 : Fin 3) ≠ 2 by decide); simp_all

private lemma ncol {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : ¬ Collinear ℝ {a, b, c} :=
  affineIndependent_iff_not_collinear_set.1 h

private lemma sbtw_param {A D B : Pt} (h : Sbtw ℝ A D B) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ D = A + s • (B - A) := by
  obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, hDA, hDB⟩ := h
  refine ⟨s, lt_of_le_of_ne hs0 ?_, lt_of_le_of_ne hs1 ?_, ?_⟩
  · rintro rfl; apply hDA; simp
  · rintro rfl; apply hDB; simp
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

private lemma sbtw_of_param {A B : Pt} {s : ℝ} (hAB : A ≠ B) (h0 : 0 < s) (h1 : s < 1) :
    Sbtw ℝ A (A + s • (B - A)) B := by
  refine ⟨⟨s, ⟨h0.le, h1.le⟩, ?_⟩, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  · intro h
    have : s • (B - A) = 0 := by
      have e : s • (B - A) = (A + s • (B - A)) - A := by module
      rw [e, h, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · exact h0.ne' h'
    · exact hAB (sub_eq_zero.1 h').symm
  · intro h
    have : (1 - s) • (B - A) = 0 := by
      have e : (1 - s) • (B - A) = B - (A + s • (B - A)) := by module
      rw [e, h, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · linarith [sub_eq_zero.1 h']
    · exact hAB (sub_eq_zero.1 h').symm

private lemma dist_param_left (A B : Pt) (s : ℝ) : dist A (A + s • (B - A)) = |s| * dist A B := by
  rw [dist_eq_norm, dist_eq_norm, show A - (A + s • (B - A)) = s • (A - B) by module, norm_smul,
    Real.norm_eq_abs]

private lemma dist_param_right (A B : Pt) (s : ℝ) : dist (A + s • (B - A)) B = |1 - s| * dist A B := by
  rw [dist_eq_norm, dist_eq_norm, show A + s • (B - A) - B = (1 - s) • (A - B) by module, norm_smul,
    Real.norm_eq_abs]

private lemma sq_inj {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

private lemma pos_of_sq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = y) (hy : 0 < y) : 0 < x := by
  rcases hx.lt_or_eq with h' | h'
  · exact h'
  · rw [← h'] at h; simp at h; linarith

/-- Area of a triangle through the angle at `B`. -/
private lemma area_tri_sin (A B C : Pt) :
    area (convexHull ℝ {A, B, C}) =
      dist A B * dist C B * Real.sin (∠ A B C) * area Prop39to42Aux.T0 := by
  rw [Prop39to42Aux.area_tri, EuclideanGeometry.angle, dist_eq_norm, dist_eq_norm,
    show A -ᵥ B = A - B from rfl, show C -ᵥ B = C - B from rfl, norm_mul_sin]
  rfl

private lemma T0_pos : 0 < area Prop39to42Aux.T0 := Prop39to42Aux.area_T0_pos

private lemma sin_pos_of_ai {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : 0 < Real.sin (∠ A B C) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact (Prop16to19Aux.angles_pos h).2.1
  · rcases (angle_le_pi A B C).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (collinear_of_angle_eq_pi h') (ncol h)

/-! ## V.24, V.25 -/

theorem c01_true : c01 := by
  intro a b c d e f _ hb _ hd _ _ h1 h2
  rw [add_div, add_div, h1, h2]

theorem c02_true : c02 := by
  intro a b c d ha hb hc hd hp i j hi hj
  have hx : a * d = b * c := by rw [div_eq_div_iff hb.ne' hd.ne'] at hp; linarith
  fin_cases i <;> fin_cases j <;> simp [Fin.forall_fin_succ] at hi hj ⊢ <;>
    nlinarith [mul_pos ha hb, mul_pos ha hc, mul_pos ha hd, mul_pos hb hc, mul_pos hb hd, mul_pos hc hd]

/-! ## VI.1 -/

private lemma infDist_line (A B C : Pt) (h : B ≠ C) :
    Metric.infDist A (line[ℝ, B, C] : Set Pt) * dist B C = |det2 (C - B) (A - B)| := by
  have hq := nsq_pos h
  set q := (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 with hqdef
  have hN : dist B C ^ 2 = q := by rw [dist_sq2]; rw [hqdef]; ring
  have hNp : 0 < dist B C := dist_pos.2 h
  have hdet : det2 (C - B) (A - B) = (C 0 - B 0) * (A 1 - B 1) - (C 1 - B 1) * (A 0 - B 0) := by
    simp [det2]
  apply le_antisymm
  · set m := (A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1)
    have hF : B + (m / q) • (C - B) ∈ (line[ℝ, B, C] : Set Pt) := mem_line_iff.2 ⟨_, rfl⟩
    have h1 := Metric.infDist_le_dist_of_mem (x := A) hF
    have h2 : dist A (B + (m / q) • (C - B)) * dist B C = |det2 (C - B) (A - B)| := by
      apply sq_inj (by positivity) (abs_nonneg _)
      rw [mul_pow, dist_sq2, hN, sq_abs, hdet]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp
      ring
    nlinarith
  · have hne : (line[ℝ, B, C] : Set Pt).Nonempty := ⟨B, left_mem_affineSpan_pair ℝ B C⟩
    have : |det2 (C - B) (A - B)| / dist B C ≤ Metric.infDist A (line[ℝ, B, C] : Set Pt) := by
      rw [Metric.le_infDist hne]
      intro y hy
      obtain ⟨r, rfl⟩ := mem_line_iff.1 hy
      rw [div_le_iff₀ hNp]
      have hsq : |det2 (C - B) (A - B)| ^ 2 ≤ (dist A (B + r • (C - B)) * dist B C) ^ 2 := by
        rw [mul_pow, dist_sq2, hN, sq_abs, hdet, hqdef]
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        nlinarith [sq_nonneg ((C 0 - B 0) * (A 0 - (B 0 + r * (C 0 - B 0))) +
          (C 1 - B 1) * (A 1 - (B 1 + r * (C 1 - B 1))))]
      exact (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg dist_nonneg dist_nonneg) two_ne_zero).1 hsq
    rw [div_le_iff₀ hNp] at this
    exact this

private lemma cross_det (A B C : Pt) :
    |Prop39to42Aux.cross (A - B) (C - B)| = |det2 (C - B) (A - B)| := by
  rw [show Prop39to42Aux.cross (A - B) (C - B) = -det2 (C - B) (A - B) by
    simp [Prop39to42Aux.cross, det2]; ring, abs_neg]

private lemma area_tri_h (A B C : Pt) (h : B ≠ C) :
    area (convexHull ℝ {A, B, C}) =
      Metric.infDist A (line[ℝ, B, C] : Set Pt) * dist B C * area Prop39to42Aux.T0 := by
  rw [Prop39to42Aux.area_tri, cross_det, infDist_line A B C h]

private lemma area_para_h (A B C D : Pt) (h : B ≠ C) (hD : A - B = D - C) :
    area (convexHull ℝ {A, B, C, D}) =
      2 * (Metric.infDist A (line[ℝ, B, C] : Set Pt) * dist B C * area Prop39to42Aux.T0) := by
  have : D = A + C - B := by rw [show D = (D - C) + C by abel, ← hD]; abel
  subst this
  rw [Prop39to42Aux.area_para, cross_det, infDist_line A B C h]

private lemma h_pos {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < Metric.infDist A (line[ℝ, B, C] : Set Pt) := by
  have hBC := (ai_ne h).2.1
  have e := infDist_line A B C hBC
  have hc := Prop39to42Aux.cross_ne_zero_of_ai h
  have : 0 < |det2 (C - B) (A - B)| := by
    rw [← cross_det]; exact abs_pos.2 hc
  have hd : 0 < dist B C := dist_pos.2 hBC
  rw [← e] at this
  by_contra hc; push_neg at hc
  nlinarith [Metric.infDist_nonneg (x := A) (s := (line[ℝ, B, C] : Set Pt))]

theorem c03_true : c03 := by
  have hT := T0_pos
  constructor
  · intro A B C D E F h1 h2 hh
    have hBC := (ai_ne h1).2.1
    have hEF := (ai_ne h2).2.1
    rw [area_tri_h A B C hBC, area_tri_h D E F hEF, hh]
    have := h_pos h2
    have := dist_pos.2 hEF
    field_simp
  · intro A B C D E F G H h1 hD h2 hH hh
    have hBC := (ai_ne h1).2.1
    have hFG := (ai_ne h2).2.1
    rw [area_para_h A B C D hBC hD, area_para_h E F G H hFG hH, hh]
    have := h_pos h2
    have := dist_pos.2 hFG
    field_simp

/-! ## VI.2, VI.3 -/

theorem c04_true : c04 := by
  intro A B C D E h hD hE
  obtain ⟨s, hs0, hs1, rfl⟩ := sbtw_param hD
  obtain ⟨t, ht0, ht1, rfl⟩ := sbtw_param hE
  have hdet := affInd_iff.1 h
  obtain ⟨hAB, -, hAC⟩ := ai_ne h
  have dAB := dist_pos.2 hAB
  have dAC := dist_pos.2 hAC
  rw [dist_comm B, dist_param_right, dist_comm _ A, dist_param_left, dist_comm C, dist_param_right,
    dist_comm _ A, dist_param_left, abs_of_pos hs0, abs_of_pos ht0, abs_of_pos (by linarith : 0 < 1 - s),
    abs_of_pos (by linarith : 0 < 1 - t)]
  have key : (1 - s) * dist A B / (s * dist A B) = (1 - t) * dist A C / (t * dist A C) ↔ s = t := by
    rw [mul_div_mul_right _ _ dAB.ne', mul_div_mul_right _ _ dAC.ne', div_eq_div_iff hs0.ne' ht0.ne']
    constructor <;> intro h <;> [nlinarith; (subst h; ring)]
  rw [key]
  constructor
  · intro hp
    have hd := par_det hp
    have : (t - s) * det2 (B - A) (C - A) = 0 := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hd ⊢
      linear_combination hd
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hdet
  · rintro rfl
    rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
      show A + s • (B - A) -ᵥ (A + s • (C - A)) = s • (B -ᵥ C) by simp [vsub_eq_sub]; module,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 s hs0.ne')]

theorem c05_true : c05 := by
  intro A B C D h hD
  obtain ⟨t, ht0, ht1, rfl⟩ := sbtw_param hD
  obtain ⟨hAB, hBC, hAC⟩ := ai_ne h
  set u : Pt := B - A with hu
  set w : Pt := C - A with hw
  have hd : B + t • (C - B) - A = (1 - t) • u + t • w := by rw [hu, hw]; module
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hAC.symm)
  have hD0 : B + t • (C - B) ≠ A := by
    intro e; apply ncol h
    have : A ∈ line[ℝ, B, C] := e ▸ mem_line_iff.2 ⟨t, rfl⟩
    exact collinear_insert_of_mem_affineSpan_pair this
  have hd0 : 0 < ‖(1 - t) • u + t • w‖ := by rw [← hd]; exact norm_pos_iff.2 (sub_ne_zero.2 hD0)
  -- the angle `BAC` is not zero, so `⟪u, w⟫ < ‖u‖ ‖w‖`
  have hlt : inner ℝ u w < ‖u‖ * ‖w‖ := by
    have hpos := (Prop16to19Aux.angles_pos h).1
    have hc : Real.cos (∠ B A C) < 1 := by
      rcases (Real.cos_le_one (∠ B A C)).lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have := Real.injOn_cos ⟨angle_nonneg B A C, angle_le_pi B A C⟩ ⟨le_refl 0, pi_pos.le⟩
          (h'.trans Real.cos_zero.symm)
        linarith
    rw [EuclideanGeometry.angle, InnerProductGeometry.cos_angle] at hc
    rw [div_lt_one (mul_pos (norm_pos_iff.2 (vsub_ne_zero.2 hAB.symm))
      (norm_pos_iff.2 (vsub_ne_zero.2 hAC.symm)))] at hc
    exact hc
  have e1 : ∠ B A (B + t • (C - B)) = InnerProductGeometry.angle u ((1 - t) • u + t • w) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hd]
  have e2 : ∠ (B + t • (C - B)) A C = InnerProductGeometry.angle ((1 - t) • u + t • w) w := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, hd]
  rw [e1, e2, ← (Real.injOn_cos.eq_iff ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩ ⟨InnerProductGeometry.angle_nonneg _ _,
    InnerProductGeometry.angle_le_pi _ _⟩), InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_left, inner_smul_left,
    inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm w u]
  simp only [conj_trivial]
  rw [dist_param_left, dist_param_right, abs_of_pos ht0, abs_of_pos (by linarith : 0 < 1 - t),
    dist_eq_norm B A, ← hu, dist_comm A C, dist_eq_norm C A, ← hw]
  have dBC := dist_pos.2 hBC
  rw [← real_inner_comm u w] at hlt
  rw [mul_div_mul_right _ _ dBC.ne', div_eq_div_iff (mul_pos hu0 hd0).ne' (mul_pos hd0 hw0).ne',
    div_eq_div_iff (by linarith) hw0.ne']
  constructor
  · intro e
    have : (‖u‖ * ‖w‖ - inner ℝ w u) * ((1 - t) * ‖u‖ - t * ‖w‖) * ‖(1 - t) • u + t • w‖ = 0 := by
      linear_combination e
    rcases mul_eq_zero.1 this with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · linarith
    · linarith
  · intro e
    linear_combination (-(‖u‖ * ‖w‖ - inner ℝ w u)) * ‖(1 - t) • u + t • w‖ * e

/-! ## VI.4 – VI.7 -/

theorem c06_true : c06 := by
  intro A B C D E F h1 h2 _ hB hC
  have hs := similar_of_angle_angle (ncol h1) hB hC
  obtain ⟨r, hr, hd⟩ := similar_iff_exists_pos_dist_eq.1 hs
  have hAB := hd 0 1; have hAC := hd 0 2; have hBC := hd 1 2
  simp at hAB hAC hBC
  obtain ⟨n1, n2, n3⟩ := ai_ne h2
  have d1 := dist_pos.2 n1; have d2 := dist_pos.2 n2; have d3 := dist_pos.2 n3
  rw [dist_comm B A, dist_comm C A, dist_comm C B, dist_comm E D, dist_comm F D, dist_comm F E, hAB, hAC, hBC]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem c07_true : c07 := by
  intro A B C D E F h1 h2 r1 r2
  obtain ⟨n1, n2, n3⟩ := ai_ne h2
  obtain ⟨m1, m2, m3⟩ := ai_ne h1
  have d1 := dist_pos.2 n1; have d2 := dist_pos.2 n2; have d3 := dist_pos.2 n3
  have hs : Similar ![A, B, C] ![D, E, F] := by
    apply similar_of_dist_mul_eq_dist_mul_eq (dist_pos.2 m1).ne' d1.ne'
    · rw [div_eq_div_iff d1.ne' d2.ne'] at r1; linarith
    · rw [div_eq_div_iff d2.ne' (by rw [dist_comm]; exact d3.ne' : dist F D ≠ 0)] at r2
      rw [div_eq_div_iff d1.ne' d2.ne'] at r1
      have hBC := dist_pos.2 m2
      have : dist B C * (dist A B * dist F D - dist C A * dist D E) = 0 := by
        linear_combination (dist A B) * r2 + (dist C A) * r1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
  exact hs.angle_eq_all

theorem c08_true : c08 := by
  intro A B C D E F h1 h2 hA hr
  obtain ⟨m1, m2, m3⟩ := ai_ne h1
  obtain ⟨n1, n2, n3⟩ := ai_ne h2
  have hs : Similar ![B, A, C] ![E, D, F] := by
    have c1 : ¬ Collinear ℝ ({B, A, C} : Set Pt) := by rw [Set.insert_comm]; exact ncol h1
    have c2 : ¬ Collinear ℝ ({E, D, F} : Set Pt) := by rw [Set.insert_comm]; exact ncol h2
    apply similar_of_side_angle_side c1 c2 hA
    rw [div_eq_div_iff (dist_pos.2 m3).ne' (dist_pos.2 n3).ne'] at hr
    linarith
  obtain ⟨-, h2', h3'⟩ := hs.angle_eq_all
  exact ⟨by rw [angle_comm, h3', angle_comm], h2'⟩

theorem c09_true : c09 := by
  intro A B C D E F h1 h2 hA hr hcase
  obtain ⟨m1, m2, m3⟩ := ai_ne h1
  obtain ⟨n1, n2, n3⟩ := ai_ne h2
  have s1 := law_sin A C B
  have s2 := law_sin D F E
  have hsin : Real.sin (∠ A C B) = Real.sin (∠ D F E) := by
    have dCB : 0 < dist C B := by rw [dist_comm]; exact dist_pos.2 m2
    have dFE : 0 < dist F E := by rw [dist_comm]; exact dist_pos.2 n2
    rw [dist_comm B A] at s1; rw [dist_comm E D] at s2
    rw [div_eq_div_iff (dist_pos.2 m2).ne' (dist_pos.2 n2).ne', dist_comm B C, dist_comm E F] at hr
    have e1 : Real.sin (∠ A C B) = Real.sin (∠ B A C) * dist A B / dist C B := by
      field_simp; linarith
    have e2 : Real.sin (∠ D F E) = Real.sin (∠ E D F) * dist D E / dist F E := by
      field_simp; linarith
    rw [e1, e2, hA, div_eq_div_iff dCB.ne' dFE.ne']
    linear_combination Real.sin (∠ E D F) * hr
  have hC : ∠ A C B = ∠ D F E := by
    rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · exact Real.injOn_sin ⟨by linarith [angle_nonneg A C B, pi_pos], c1.le⟩
        ⟨by linarith [angle_nonneg D F E, pi_pos], c2.le⟩ hsin
    · have := Real.injOn_sin
        (show π - ∠ A C B ∈ Set.Icc (-(π / 2)) (π / 2) from
          ⟨by linarith [angle_le_pi A C B, pi_pos], by linarith⟩)
        (show π - ∠ D F E ∈ Set.Icc (-(π / 2)) (π / 2) from
          ⟨by linarith [angle_le_pi D F E, pi_pos], by linarith⟩)
        (by rw [Real.sin_pi_sub, Real.sin_pi_sub, hsin])
      linarith
  refine ⟨?_, hC⟩
  have t1 := angle_add_angle_add_angle_eq_pi C m1.symm
  have t2 := angle_add_angle_add_angle_eq_pi F n1.symm
  rw [angle_comm B C A] at t1; rw [angle_comm E F D] at t2
  rw [angle_comm C A B] at t1; rw [angle_comm F D E] at t2
  linarith

/-! ## VI.8 and its porism -/

private lemma right_setup {A B C D : Pt} (h : AffineIndependent ℝ ![A, B, C]) (hA : ∠ B A C = π / 2)
    (hD : D ∈ line[ℝ, B, C]) (hp : inner ℝ (A - D) (C - B) = 0) :
    ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ dist B C ^ 2 = s ∧ dist A B ^ 2 = t * s ∧
      dist D B ^ 2 = t ^ 2 * s ∧ dist A D ^ 2 = t * s * (1 - t) ∧ dist C A ^ 2 = s * (1 - t) ∧
      dist D C ^ 2 = (1 - t) ^ 2 * s := by
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hD
  obtain ⟨hAB, hBC, hAC⟩ := ai_ne h
  have hs := nsq_pos hBC
  have hr := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord B A C).1 hA
  rw [inner2] at hp
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hp
  have hts : t * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
    linear_combination -hp - hr
  have hAB2 := nsq_pos hAB.symm
  have hCA2 := nsq_pos hAC
  have hCA : (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 =
      ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) * (1 - t) := by
    linear_combination 2 * hr + hts
  have ht0 : 0 < t := by
    by_contra hh; push_neg at hh; nlinarith
  have ht1 : t < 1 := by
    by_contra hh; push_neg at hh; nlinarith
  refine ⟨t, (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2, ht0, ht1, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [dist_sq2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  · ring
  · linarith
  · ring
  · linear_combination -hts - 2 * t * hp
  · exact hCA
  · ring

theorem c10_true : c10 := by
  intro A B C D h hA hD hp
  obtain ⟨t, s, ht0, ht1, hs, eBC, eAB, eDB, eAD, eCA, eDC⟩ := right_setup h hA hD hp
  have pos := fun x y : Pt => dist_nonneg (x := x) (y := y)
  have k1 : dist D B * dist B C = dist B A * dist A B := by
    apply sq_inj (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
    rw [mul_pow, mul_pow, eDB, eBC, dist_comm B A, eAB]; ring
  have k2 : dist D B * dist C A = dist A D * dist A B := by
    apply sq_inj (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
    rw [mul_pow, mul_pow, eDB, eCA, eAD, eAB]; ring
  have k3 : dist D A * dist B C = dist A C * dist A B := by
    apply sq_inj (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
    rw [mul_pow, mul_pow, dist_comm D A, eAD, eBC, dist_comm A C, eCA, eAB]; ring
  have k4 : dist D A * dist C A = dist C D * dist A B := by
    apply sq_inj (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
    rw [mul_pow, mul_pow, dist_comm D A, eAD, eCA, dist_comm C D, eDC, eAB]; ring
  have nDB : dist D B ≠ 0 := by intro e; rw [e] at eDB; nlinarith [mul_pos ht0 ht0]
  have nAB : dist A B ≠ 0 := by intro e; rw [e] at eAB; nlinarith [mul_pos ht0 hs]
  have nDA : dist D A ≠ 0 := by
    intro e; rw [dist_comm] at e; rw [e] at eAD; nlinarith [mul_pos (mul_pos ht0 hs) (sub_pos.2 ht1)]
  have S1 : Similar ![D, B, A] ![A, B, C] := similar_of_dist_mul_eq_dist_mul_eq nDB nAB k1 k2
  have S2 : Similar ![D, A, C] ![A, B, C] := similar_of_dist_mul_eq_dist_mul_eq nDA nAB k3 k4
  exact ⟨S1, S2, S1.trans S2.symm⟩

theorem c11_true : c11 := by
  intro A B C D h hA hD hp
  obtain ⟨t, s, ht0, ht1, hs, eBC, eAB, eDB, eAD, eCA, eDC⟩ := right_setup h hA hD hp
  have p1 : 0 < dist D A :=
    pos_of_sq dist_nonneg (by rw [dist_comm]; exact eAD) (mul_pos (mul_pos ht0 hs) (sub_pos.2 ht1))
  have p2 : 0 < dist D C := pos_of_sq dist_nonneg eDC (mul_pos (pow_pos (sub_pos.2 ht1) 2) hs)
  have p3 : 0 < dist B A := pos_of_sq dist_nonneg (by rw [dist_comm]; exact eAB) (mul_pos ht0 hs)
  have p4 : 0 < dist B D := pos_of_sq dist_nonneg (by rw [dist_comm]; exact eDB) (mul_pos (pow_pos ht0 2) hs)
  have p5 : 0 < dist C A := pos_of_sq dist_nonneg eCA (mul_pos hs (sub_pos.2 ht1))
  have p6 : 0 < dist C D := by rw [dist_comm]; exact p2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_div_iff p1.ne' p2.ne']
    apply sq_inj (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
    rw [mul_pow, mul_pow, dist_comm B D, eDB, eDC, dist_comm D A, eAD]; ring
  · rw [div_eq_div_iff p3.ne' p4.ne']
    apply sq_inj (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
    rw [mul_pow, mul_pow, dist_comm C B, eBC, dist_comm B D, eDB, dist_comm B A, eAB]; ring
  · rw [div_eq_div_iff p5.ne' p6.ne']
    apply sq_inj (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
    rw [mul_pow, mul_pow, eBC, dist_comm C D, eDC, eCA]; ring

/-! ## Constructions: VI.9 – VI.13 -/

/-- Transfer of a ratio from the line `AC` to a non-parallel line `PQ`. -/
private lemma tr1 {S : Set Pt} {A C P Q : Pt} (lam : ℝ) (hA : Constructible S A) (hC : Constructible S C)
    (hD : Constructible S (A + lam • (C - A))) (hP : Constructible S P) (hQ : Constructible S Q)
    (hnd : det2 (C - A) (Q - P) ≠ 0) : Constructible S (P + lam • (Q - P)) := by
  have hX := C_trans hA hC hP
  have hY := C_trans hA hD hP
  have hZ := C_trans hX hQ hY
  refine C_inter hP hQ hY hZ ?_ ?_ ?_
  · intro h; apply hnd
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Transfer of a ratio from the line `AC` to any line `PQ`. -/
private lemma tr2 {S : Set Pt} {A C P Q : Pt} (lam : ℝ) (hA : Constructible S A) (hC : Constructible S C)
    (hD : Constructible S (A + lam • (C - A))) (hP : Constructible S P) (hQ : Constructible S Q)
    (hAC : A ≠ C) (hPQ : P ≠ Q) : Constructible S (P + lam • (Q - P)) := by
  by_cases hnd : det2 (C - A) (Q - P) = 0
  · have hR := C_apex hP hQ hPQ sqrt3_sq
    have hq := nsq_pos hPQ
    have hRP : det2 (Q - P) (apex P Q (√3 / 2) - P) ≠ 0 := by
      have : det2 (Q - P) (apex P Q (√3 / 2) - P) = √3 / 2 * ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) := by
        simp [apex, det2]; ring
      rw [this]; positivity
    have hCR : det2 (C - A) (apex P Q (√3 / 2) - P) ≠ 0 := by
      intro h0; apply hRP
      rcases ne_iff2.1 hAC with h' | h'
      · have hw : C 0 - A 0 ≠ 0 := sub_ne_zero.2 (Ne.symm h')
        apply mul_left_cancel₀ hw
        simp only [det2, PiLp.sub_apply] at hnd h0 ⊢
        linear_combination (Q 0 - P 0) * h0 - (apex P Q (√3 / 2) 0 - P 0) * hnd
      · have hw : C 1 - A 1 ≠ 0 := sub_ne_zero.2 (Ne.symm h')
        apply mul_left_cancel₀ hw
        simp only [det2, PiLp.sub_apply] at hnd h0 ⊢
        linear_combination (Q 1 - P 1) * h0 - (apex P Q (√3 / 2) 1 - P 1) * hnd
    have hM := tr1 lam hA hC hD hP hR hCR
    refine tr1 lam hP hR hM hP hQ ?_
    intro h; apply hRP
    simp only [det2, PiLp.sub_apply] at h ⊢
    linear_combination -h
  · exact tr1 lam hA hC hD hP hQ hnd

/-- Laying off the length `CD` on the ray `AB` (I.3). -/
private lemma layoff {S : Set Pt} {A B C D : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hC : Constructible S C) (hD : Constructible S D) (hAB : A ≠ B) :
    Constructible S (A + (dist C D / dist A B) • (B - A)) := by
  have hR := C_trans hC hD hA
  refine Constructible.lineCircle hA hB hA hR hAB (mem_line_iff.2 ⟨_, rfl⟩) ?_
  have e1 : dist (A + (dist C D / dist A B) • (B - A)) A = dist C D := by
    rw [dist_comm, dist_param_left, abs_of_nonneg (div_nonneg dist_nonneg dist_nonneg),
      div_mul_cancel₀ _ (dist_ne_zero.2 hAB)]
  have e2 : dist (A + (D - C)) A = dist C D := by
    rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm]
  rw [e1, e2]

theorem c12_true : c12 := by
  intro A B n hAB hn
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  have hR := C_apex hA hB hAB sqrt3_sq
  have hq := nsq_pos hAB
  have hRA : apex A B (√3 / 2) - A ≠ 0 := by
    intro e
    have : det2 (B - A) (apex A B (√3 / 2) - A) = √3 / 2 * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
      simp [apex, det2]; ring
    rw [e] at this; simp [det2] at this
    have : 0 < √3 / 2 * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by positivity
    linarith
  have hmul : ∀ k : ℕ, Constructible {A, B} (A + (k : ℝ) • (apex A B (√3 / 2) - A)) := by
    intro k
    induction k with
    | zero => simpa using hA
    | succ k ih =>
      have := C_trans hA hR ih
      convert this using 1
      push_cast; module
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hN := hmul n
  have hAN : A ≠ A + (n : ℝ) • (apex A B (√3 / 2) - A) := by
    intro e
    have : (n : ℝ) • (apex A B (√3 / 2) - A) = 0 := by
      have e2 : (n : ℝ) • (apex A B (√3 / 2) - A) = (A + (n : ℝ) • (apex A B (√3 / 2) - A)) - A := by module
      rw [e2, ← e, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact hn0 h
    · exact hRA h
  have hD : Constructible {A, B}
      (A + (1 / (n : ℝ)) • (A + (n : ℝ) • (apex A B (√3 / 2) - A) - A)) := by
    convert hmul 1 using 1
    rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ hn0]; simp
  have hC := tr2 (1 / (n : ℝ)) hA hN hD hA hB hAN hAB
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨_, hC, sbtw_of_param hAB (by positivity) ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · rw [dist_param_left, abs_of_pos (by positivity)]; ring

theorem c13_true : c13 := by
  intro A B P Q m D hAB hPQ hD
  choose s hs0 hs1 hsD using fun i => sbtw_param (hD i)
  refine ⟨fun i => A + s i • (B - A), fun i => ⟨?_, sbtw_of_param hAB (hs0 i) (hs1 i), ?_⟩⟩
  · have hA : Constructible ({A, B, P, Q} ∪ Set.range D) A := .base (by simp)
    have hB : Constructible ({A, B, P, Q} ∪ Set.range D) B := .base (by simp)
    have hP : Constructible ({A, B, P, Q} ∪ Set.range D) P := .base (by simp)
    have hQ : Constructible ({A, B, P, Q} ∪ Set.range D) Q := .base (by simp)
    have hDi : Constructible ({A, B, P, Q} ∪ Set.range D) (P + s i • (Q - P)) := by
      rw [← hsD i]; exact .base (Or.inr ⟨i, rfl⟩)
    exact tr2 (s i) hP hQ hDi hA hB hPQ hAB
  · show dist A (A + s i • (B - A)) / dist A B = dist P (D i) / dist P Q
    rw [hsD i, dist_param_left, dist_param_left, abs_of_pos (hs0 i),
      mul_div_cancel_right₀ _ (dist_ne_zero.2 hAB), mul_div_cancel_right₀ _ (dist_ne_zero.2 hPQ)]

theorem c14_true : c14 := by
  intro A B C D hAB hCD
  have hA : Constructible {A, B, C, D} A := .base (by simp)
  have hB : Constructible {A, B, C, D} B := .base (by simp)
  have hC : Constructible {A, B, C, D} C := .base (by simp)
  have hD : Constructible {A, B, C, D} D := .base (by simp)
  have hE := layoff hA hB hC hD hAB
  have da := dist_pos.2 hAB
  have db := dist_pos.2 hCD
  have hl : 0 < dist C D / dist A B := by positivity
  have hdE : dist A (A + (dist C D / dist A B) • (B - A)) = dist C D := by
    rw [dist_param_left, abs_of_pos hl, div_mul_cancel₀ _ da.ne']
  have hAE : A ≠ A + (dist C D / dist A B) • (B - A) := by
    intro e; rw [← e, dist_self] at hdE; linarith
  have hG := tr2 (dist C D / dist A B) hA hB hE hA hE hAB hAE
  have hdG : dist A (A + (dist C D / dist A B) • (A + (dist C D / dist A B) • (B - A) - A)) =
      dist C D / dist A B * dist C D := by
    rw [dist_param_left, abs_of_pos hl, hdE]
  refine ⟨_, _, hA, hG, ?_, ?_⟩
  · intro e; rw [← e, dist_self] at hdG; have := mul_pos hl db; linarith
  · rw [hdG]; field_simp

theorem c15_true : c15 := by
  intro A B C D E F hAB hCD hEF
  have hA : Constructible {A, B, C, D, E, F} A := .base (by simp)
  have hB : Constructible {A, B, C, D, E, F} B := .base (by simp)
  have hC : Constructible {A, B, C, D, E, F} C := .base (by simp)
  have hD : Constructible {A, B, C, D, E, F} D := .base (by simp)
  have hE : Constructible {A, B, C, D, E, F} E := .base (by simp)
  have hF : Constructible {A, B, C, D, E, F} F := .base (by simp)
  have da := dist_pos.2 hAB
  have db := dist_pos.2 hCD
  have dc := dist_pos.2 hEF
  have hEb := layoff hA hB hC hD hAB
  have hEc := layoff hA hB hE hF hAB
  have hl : 0 < dist C D / dist A B := by positivity
  have hm : 0 < dist E F / dist A B := by positivity
  have hdE : dist A (A + (dist E F / dist A B) • (B - A)) = dist E F := by
    rw [dist_param_left, abs_of_pos hm, div_mul_cancel₀ _ da.ne']
  have hAE : A ≠ A + (dist E F / dist A B) • (B - A) := by
    intro e; rw [← e, dist_self] at hdE; linarith
  have hG := tr2 (dist C D / dist A B) hA hB hEb hA hEc hAB hAE
  have hdG : dist A (A + (dist C D / dist A B) • (A + (dist E F / dist A B) • (B - A) - A)) =
      dist C D / dist A B * dist E F := by
    rw [dist_param_left, abs_of_pos hl, hdE]
  refine ⟨_, _, hA, hG, ?_, ?_⟩
  · intro e; rw [← e, dist_self] at hdG; have := mul_pos hl dc; linarith
  · rw [hdG]; field_simp

/-- A quarter turn. -/
private noncomputable def rot (v : Pt) : Pt := !₂[-v 1, v 0]

theorem c16_true : c16 := by
  intro A B C D hAB hCD
  have hA : Constructible {A, B, C, D} A := .base (by simp)
  have hB : Constructible {A, B, C, D} B := .base (by simp)
  have hC : Constructible {A, B, C, D} C := .base (by simp)
  have hD : Constructible {A, B, C, D} D := .base (by simp)
  have da := dist_pos.2 hAB
  have db := dist_pos.2 hCD
  set a := dist A B with ha
  set b := dist C D with hb
  have hEb := layoff hA hB hC hD hAB
  have hG := C_trans hA hEb hB
  have hM := C_mid hA hG
  have hA' := C_reflect hA hB
  have hq := nsq_pos hAB
  have hAA' : A ≠ B + (B - A) := by
    intro e; apply hAB
    apply ext2
    · have := congrArg (fun p : Pt => p 0) e; simp at this; linarith
    · have := congrArg (fun p : Pt => p 1) e; simp at this; linarith
  have hK := C_apex hA hA' hAA' sqrt3_sq
  set μ := √(a * b) / a with hμd
  have hμ0 : 0 < μ := by positivity
  have hμ : μ ^ 2 = b / a := by
    rw [hμd, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have ha2 : a ^ 2 = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by rw [ha, dist_sq2]; ring
  have hBK : B ≠ apex A (B + (B - A)) (√3 / 2) := by
    intro e
    have h0 := congrArg (fun p : Pt => p 0) e
    have h1 := congrArg (fun p : Pt => p 1) e
    simp [apex] at h0 h1
    have : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = 0 := by
      have s3 : (0 : ℝ) < √3 := by positivity
      have e0 : B 1 - A 1 = 0 := by nlinarith
      have e1 : B 0 - A 0 = 0 := by nlinarith
      rw [e0, e1]; ring
    linarith
  have hH : Constructible {A, B, C, D} (B + μ • rot (B - A)) := by
    refine Constructible.lineCircle hB hK hM hA hBK ((mem_line_det hBK).2 ?_) ?_
    · simp [apex, rot, det2]; ring
    · apply dist_eq_of_sq
      rw [dist_sq2, dist_sq2]
      simp [rot]
      linear_combination ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) * hμ
  have hBH : dist B (B + μ • rot (B - A)) ^ 2 = a * b := by
    rw [dist_sq2]; simp [rot]
    have : a * b = μ ^ 2 * a ^ 2 := by rw [hμ]; field_simp
    rw [this, ha2]; ring
  have hBH0 : 0 < dist B (B + μ • rot (B - A)) := pos_of_sq dist_nonneg hBH (by positivity)
  refine ⟨_, _, hB, hH, ?_, ?_⟩
  · intro e; rw [← e, dist_self] at hBH0; exact lt_irrefl _ hBH0
  · rw [div_eq_div_iff hBH0.ne' db.ne', ← sq, hBH]

/-! ## VI.14 – VI.17 -/

private lemma area_pgram_sin (A B C D : Pt) (hD : A - B = D - C) :
    area (convexHull ℝ {A, B, C, D}) =
      2 * (dist A B * dist C B * Real.sin (∠ A B C) * area Prop39to42Aux.T0) := by
  have : D = A + C - B := by rw [show D = (D - C) + C by abel, ← hD]; abel
  subst this
  rw [Prop39to42Aux.area_para, ← Prop39to42Aux.area_tri, area_tri_sin]

theorem c17_true : c17 := by
  intro A B C D E F G H h1 hD h2 hH hang
  rw [area_pgram_sin A B C D hD, area_pgram_sin E F G H hH, ← hang]
  have hs := sin_pos_of_ai h1
  have hT := T0_pos
  obtain ⟨m1, m2, -⟩ := ai_ne h1
  obtain ⟨n1, n2, -⟩ := ai_ne h2
  have x1 := dist_pos.2 m1; have x2 := dist_pos.2 m2.symm
  have y1 := dist_pos.2 n1; have y2 := dist_pos.2 n2.symm
  rw [dist_comm B A, dist_comm F E, dist_comm B C, dist_comm F G, div_eq_div_iff y1.ne' x2.ne']
  constructor
  · intro e
    have : (dist A B * dist C B - dist E F * dist G F) * (2 * Real.sin (∠ A B C) * area Prop39to42Aux.T0) = 0 := by
      linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · linear_combination h
    · exfalso; have : 0 < 2 * Real.sin (∠ A B C) * area Prop39to42Aux.T0 := by positivity
      linarith
  · intro e
    linear_combination (2 * Real.sin (∠ A B C) * area Prop39to42Aux.T0) * e

theorem c18_true : c18 := by
  intro A B C D E F h1 h2 hang
  have r1 : convexHull ℝ ({A, B, C} : Set Pt) = convexHull ℝ {B, A, C} := by rw [Set.insert_comm]
  have r2 : convexHull ℝ ({D, E, F} : Set Pt) = convexHull ℝ {E, D, F} := by rw [Set.insert_comm]
  rw [r1, r2, area_tri_sin B A C, area_tri_sin E D F, ← hang]
  have hs : 0 < Real.sin (∠ B A C) := by
    have : AffineIndependent ℝ ![B, A, C] := by
      rw [affineIndependent_iff_not_collinear_set, Set.insert_comm]; exact ncol h1
    exact sin_pos_of_ai this
  have hT := T0_pos
  obtain ⟨m1, -, m3⟩ := ai_ne h1
  obtain ⟨n1, -, n3⟩ := ai_ne h2
  rw [div_eq_div_iff (dist_pos.2 n1).ne' (dist_pos.2 m3).ne', dist_comm B A, dist_comm C A,
    dist_comm E D, dist_comm F D]
  constructor
  · intro e
    have : (dist A B * dist A C - dist D E * dist D F) * (Real.sin (∠ B A C) * area Prop39to42Aux.T0) = 0 := by
      linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · linear_combination h
    · exfalso; have : 0 < Real.sin (∠ B A C) * area Prop39to42Aux.T0 := by positivity
      linarith
  · intro e
    linear_combination (Real.sin (∠ B A C) * area Prop39to42Aux.T0) * e

theorem c19_true : c19 := by
  intro a b c d P Q R S P' Q' R' S' _ hb _ hd ⟨h1, hP, hQ, ha', hd'⟩ ⟨h1', hP', hQ', hb', hc'⟩
  rw [Prop47to48Aux.area_rectangle h1 hP hQ, Prop47to48Aux.area_rectangle h1' hP' hQ', ha', hd', hb', hc',
    div_eq_div_iff hb.ne' hd.ne']
  constructor <;> intro e <;> linarith

theorem c20_true : c20 := by
  intro a b c P Q R S X X' Y' Y _ hb hc ⟨h1, hP, hQ, ha', hc'⟩ ⟨s1, s2, s3, s4, s5, s6, s7, hb'⟩
  rw [Prop47to48Aux.area_rectangle h1 hP hQ, Prop47to48Aux.area_square_on ⟨s1, s2, s3, s4, s5, s6, s7⟩,
    ha', hc', hb', div_eq_div_iff hb.ne' hc.ne']
  constructor <;> intro e <;> nlinarith

/-! ## VI.19 and figures -/

private lemma tri_area_pos {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < area (convexHull ℝ {A, B, C}) := by
  rw [Prop39to42Aux.area_tri]
  exact mul_pos (abs_pos.2 (Prop39to42Aux.cross_ne_zero_of_ai h)) T0_pos

theorem c22_true : c22 := by
  intro A B C D E F h hs
  obtain ⟨r, hr, hd⟩ := similar_iff_exists_pos_dist_eq.1 hs
  have hAB := hd 0 1; have hCB := hd 2 1; have hBC := hd 1 2
  simp at hAB hCB hBC
  have hang := hs.angle_eq
  have hpos := tri_area_pos h
  rw [area_tri_sin A B C] at hpos
  rw [area_tri_sin A B C, area_tri_sin D E F, hAB, hCB, hBC, hang]
  rw [hAB, hCB, hang] at hpos
  obtain ⟨m1, m2, -⟩ := ai_ne h
  have hEF : dist E F ≠ 0 := by
    intro e; rw [e, mul_zero] at hBC; exact m2 (dist_eq_zero.1 hBC)
  have hDE : dist D E ≠ 0 := by
    intro e; rw [e, mul_zero] at hAB; exact m1 (dist_eq_zero.1 hAB)
  have hFE : dist F E ≠ 0 := by rw [dist_comm]; exact hEF
  have hsin : Real.sin (∠ D E F) ≠ 0 := by rw [← hang]; exact (sin_pos_of_ai h).ne'
  have hT := T0_pos.ne'
  field_simp

/-- A map multiplying all distances by `k > 0` is `k` times a linear isometry, plus a translation. -/
private lemma sim_lin (f : Pt → Pt) (k : ℝ) (hk : 0 < k) (hf : ∀ x y, dist (f x) (f y) = k * dist x y) :
    ∃ L : Pt ≃ₗᵢ[ℝ] Pt, ∀ x, f x = k • L x + f 0 := by
  have hi : Isometry (fun x => k⁻¹ • (f x - f 0)) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_smul₀, dist_sub_right, hf, Real.norm_eq_abs, abs_inv, abs_of_pos hk, ← mul_assoc,
      inv_mul_cancel₀ hk.ne', one_mul]
  let e := hi.affineIsometryOfStrictConvexSpace
  refine ⟨e.linearIsometry.toLinearIsometryEquiv rfl, fun x => ?_⟩
  have h2 : e.linearIsometry x = e x - e 0 := by
    have := e.toAffineMap.linear_apply_vsub x 0
    rw [vsub_eq_sub, sub_zero] at this
    exact this
  have h3 : (e.linearIsometry.toLinearIsometryEquiv rfl) x = k⁻¹ • (f x - f 0) := by
    change e.linearIsometry x = _
    rw [h2]
    change k⁻¹ • (f x - f 0) - k⁻¹ • (f 0 - f 0) = _
    simp
  rw [h3, smul_smul, mul_inv_cancel₀ hk.ne', one_smul, sub_add_cancel]

private lemma sim_area (f : Pt → Pt) (k : ℝ) (hk : 0 < k) (hf : ∀ x y, dist (f x) (f y) = k * dist x y)
    (s : Set Pt) : area (f '' s) = k ^ 2 * area s := by
  obtain ⟨L, hL⟩ := sim_lin f k hk hf
  have hL' : ∀ t : Set Pt, MeasureTheory.volume (L '' t) = MeasureTheory.volume t := by
    intro t
    rw [show L '' t = L.symm ⁻¹' t from Set.ext fun x =>
      ⟨fun ⟨y, hy, hyx⟩ => by rw [Set.mem_preimage, ← hyx, L.symm_apply_apply]; exact hy,
        fun hx => ⟨L.symm x, hx, L.apply_symm_apply x⟩⟩]
    have hmp := (L.symm).measurePreserving
    have := MeasurableEquiv.map_apply (L.symm.toHomeomorph.toMeasurableEquiv)
      (μ := (MeasureTheory.volume : MeasureTheory.Measure Pt)) t
    change MeasureTheory.Measure.map (⇑L.symm) MeasureTheory.volume t = _ at this
    rw [hmp.map_eq] at this
    exact this.symm
  have e1 : f '' s = (fun y => y + f 0) '' (k • (L '' s)) := by
    rw [← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr (fun x _ => hL x)
  rw [area, e1, Set.image_add_right, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_smul, hL', finrank_euclideanSpace_fin, area, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity)]

private lemma sim_affine (f : Pt → Pt) (k : ℝ) (hk : 0 < k) (hf : ∀ x y, dist (f x) (f y) = k * dist x y) :
    ∃ g : Pt →ᵃ[ℝ] Pt, ⇑g = f := by
  obtain ⟨L, hL⟩ := sim_lin f k hk hf
  refine ⟨⟨f, k • (L : Pt →ₗ[ℝ] Pt), fun p v => ?_⟩, rfl⟩
  change f (v + p) = k • L v + f p
  rw [hL (v + p), hL p, map_add, smul_add]
  abel

private lemma rect_area_pos {X : Set Pt} (hX : RectilinealFigure X) : 0 < area X := by
  obtain ⟨L, hL, hai, rfl⟩ := hX
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hL
  have htri := tri_area_pos (hai t ht)
  have hfin : MeasureTheory.volume (⋃ t ∈ L, convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt)) < ⊤ :=
    MeasureTheory.measure_biUnion_lt_top (List.finite_toSet L)
      (fun t _ => ((Set.toFinite _).isCompact_convexHull ℝ).measure_lt_top)
  have hsub : convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt) ⊆ ⋃ t ∈ L, convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt) :=
    fun y hy => Set.mem_iUnion₂.2 ⟨t, ht, hy⟩
  exact lt_of_lt_of_le htri (ENNReal.toReal_mono hfin.ne (MeasureTheory.measure_mono hsub))

theorem c23_true : c23 := by
  intro a b c X f ha hb hc hp hX hf
  rw [sim_area f (b / a) (by positivity) hf X]
  have := rect_area_pos hX
  rw [div_eq_div_iff hb.ne' hc.ne'] at hp
  have hb2 : b ^ 2 = a * c := by linear_combination -hp
  rw [div_eq_div_iff hc.ne' (by positivity), div_pow, hb2]
  field_simp

theorem c25_true : c25 := by
  intro X f k P Q hX hk hf hPQ
  rw [sim_area f k hk hf X, hf]
  have := rect_area_pos hX
  have := dist_pos.2 hPQ
  field_simp

theorem c24_true : c24 := by
  intro n P f k hn hk hf hai _
  obtain ⟨g, hg⟩ := sim_affine f k hk hf
  have hconv : ∀ Z : Set Pt, convexHull ℝ (f '' Z) = f '' convexHull ℝ Z := by
    intro Z; rw [← hg]; exact (AffineMap.image_convexHull g Z).symm
  have hfin : (P '' Set.Iio n).Finite := (Set.finite_Iio n).image P
  have hpos : 0 < area (convexHull ℝ (P '' Set.Iio n)) := by
    have h1 := hai 1 le_rfl (by omega)
    refine lt_of_lt_of_le (tri_area_pos h1) (ENNReal.toReal_mono
      (hfin.isCompact_convexHull ℝ).measure_lt_top.ne (MeasureTheory.measure_mono (convexHull_mono ?_)))
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, by simp; omega, rfl⟩
    · exact ⟨1, by simp; omega, rfl⟩
    · exact ⟨2, by simp; omega, rfl⟩
  have hwhole : area (convexHull ℝ ((f ∘ P) '' Set.Iio n)) / area (convexHull ℝ (P '' Set.Iio n)) = k ^ 2 := by
    rw [Set.image_comp, hconv, sim_area f k hk hf]; field_simp
  refine ⟨fun i hi1 hi2 => ⟨?_, ?_⟩, ?_⟩
  · exact similar_iff_exists_pos_dist_eq.2 ⟨k, hk, fun x y => by fin_cases x <;> fin_cases y <;> simp [hf]⟩
  · rw [hwhole]
    have e : ({f (P 0), f (P i), f (P (i + 1))} : Set Pt) = f '' {P 0, P i, P (i + 1)} := by
      simp [Set.image_insert_eq]
    rw [e, hconv, sim_area f k hk hf]
    have := tri_area_pos (hai i hi1 hi2)
    field_simp
  · rw [hwhole, hf, mul_div_assoc, div_self, mul_one]
    exact dist_ne_zero.2 (ai_ne (hai 1 le_rfl (by omega))).1

/-! ## VI.18 -/

private noncomputable def nw (P0 P1 : Pt) : ℝ := (P1 0 - P0 0) ^ 2 + (P1 1 - P0 1) ^ 2

private noncomputable def al (P0 P1 x : Pt) : ℝ :=
  ((x 0 - P0 0) * (P1 0 - P0 0) + (x 1 - P0 1) * (P1 1 - P0 1)) / nw P0 P1

private noncomputable def be (P0 P1 x : Pt) : ℝ :=
  ((P1 0 - P0 0) * (x 1 - P0 1) - (P1 1 - P0 1) * (x 0 - P0 0)) / nw P0 P1

/-- The similarity taking `P0, P1` to `X, Y`, preserving orientation. -/
private noncomputable def smap (P0 P1 X Y x : Pt) : Pt :=
  X + al P0 P1 x • (Y - X) + be P0 P1 x • rot (Y - X)

private lemma refl_ne {P0 P1 : Pt} (h : P0 ≠ P1) : P0 + (P0 - P1) ≠ P1 := by
  intro e; apply h
  apply ext2
  · have := congrArg (fun p : Pt => p 0) e; simp at this; linarith
  · have := congrArg (fun p : Pt => p 1) e; simp at this; linarith

private lemma apex_sub (P0 P1 : Pt) :
    apex (P0 + (P0 - P1)) P1 (√3 / 2) - P0 = √3 • rot (P1 - P0) := by
  apply ext2 <;> simp [apex, rot] <;> ring

private lemma rot0 (v : Pt) : rot v 0 = -v 1 := by simp [rot]
private lemma rot1 (v : Pt) : rot v 1 = v 0 := by simp [rot]

private lemma apex_ne {P0 P1 : Pt} (h : P0 ≠ P1) : P0 ≠ apex (P0 + (P0 - P1)) P1 (√3 / 2) := by
  intro e
  have := apex_sub P0 P1
  rw [← e, sub_self] at this
  rcases smul_eq_zero.1 this.symm with h3 | hr
  · have : (0 : ℝ) < √3 := by positivity
    linarith
  · have h0 := congrArg (fun p : Pt => p 0) hr
    have h1 := congrArg (fun p : Pt => p 1) hr
    simp only [rot0, rot1, PiLp.sub_apply, PiLp.zero_apply] at h0 h1
    apply h
    apply ext2 <;> linarith

private lemma smap_dist (P0 P1 X Y x y : Pt) (hnw : nw P0 P1 ≠ 0) :
    dist (smap P0 P1 X Y x) (smap P0 P1 X Y y) ^ 2 = dist X Y ^ 2 / dist P0 P1 ^ 2 * dist x y ^ 2 := by
  have e : smap P0 P1 X Y x - smap P0 P1 X Y y =
      (al P0 P1 x - al P0 P1 y) • (Y - X) + (be P0 P1 x - be P0 P1 y) • rot (Y - X) := by
    unfold smap; module
  have hα : al P0 P1 x - al P0 P1 y =
      ((x 0 - y 0) * (P1 0 - P0 0) + (x 1 - y 1) * (P1 1 - P0 1)) / nw P0 P1 := by
    unfold al; rw [div_sub_div_same]; congr 1; ring
  have hβ : be P0 P1 x - be P0 P1 y =
      ((P1 0 - P0 0) * (x 1 - y 1) - (P1 1 - P0 1) * (x 0 - y 0)) / nw P0 P1 := by
    unfold be; rw [div_sub_div_same]; congr 1; ring
  have hP : dist P0 P1 ^ 2 = nw P0 P1 := by rw [dist_sq2]; unfold nw; ring
  have hsum : (al P0 P1 x - al P0 P1 y) ^ 2 + (be P0 P1 x - be P0 P1 y) ^ 2 = dist x y ^ 2 / nw P0 P1 := by
    rw [hα, hβ, dist_sq2]
    have h' := hnw
    unfold nw at h' ⊢
    field_simp
    ring
  have hv : dist (smap P0 P1 X Y x) (smap P0 P1 X Y y) ^ 2 =
      ((al P0 P1 x - al P0 P1 y) ^ 2 + (be P0 P1 x - be P0 P1 y) ^ 2) * dist X Y ^ 2 := by
    rw [dist_eq_norm, e, norm_sq2, dist_sq2 X Y]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rot0, rot1, PiLp.sub_apply]
    ring
  rw [hv, hsum, hP]; ring

theorem c21_true : c21 := by
  intro n P X Y hn hP01 hXY
  set S : Set Pt := {X, Y} ∪ P '' Set.Iio n with hS
  have hq := nsq_pos hP01
  have hnw : nw (P 0) (P 1) ≠ 0 := by unfold nw; exact hq.ne'
  have hX : Constructible S X := .base (by simp [hS])
  have hY : Constructible S Y := .base (by simp [hS])
  have hPm : ∀ i < n, Constructible S (P i) := fun i hi => .base (Or.inr ⟨i, hi, rfl⟩)
  have hP0 := hPm 0 (by omega)
  have hP1 := hPm 1 (by omega)
  have hK := C_apex (C_reflect hP1 hP0) hP1 (refl_ne hP01) sqrt3_sq
  have hK' := C_apex (C_reflect hY hX) hY (refl_ne hXY) sqrt3_sq
  have hs3 : (0 : ℝ) < √3 := by positivity
  refine ⟨fun i => smap (P 0) (P 1) X Y (P i), fun i hi => ?_, ?_, ?_, ?_⟩
  · have hPi := hPm i hi
    -- the foot of `P i` on the line `P 0 P 1`
    have hpar : Constructible S (P 0 + al (P 0) (P 1) (P i) • (P 1 - P 0)) := by
      refine C_inter hP0 hP1 hPi (C_trans hP0 hK hPi) ?_ ?_ ?_
      · rw [show P i + (apex (P 0 + (P 0 - P 1)) (P 1) (√3 / 2) - P 0) - P i =
          apex (P 0 + (P 0 - P 1)) (P 1) (√3 / 2) - P 0 by abel, apex_sub]
        simp [det2, rot]
        intro h; apply hq.ne'; nlinarith
      · simp [det2]; ring
      · rw [show P i + (apex (P 0 + (P 0 - P 1)) (P 1) (√3 / 2) - P 0) - P i =
          apex (P 0 + (P 0 - P 1)) (P 1) (√3 / 2) - P 0 by abel, apex_sub]
        simp [det2, rot, al]
        unfold nw at hnw ⊢
        field_simp
        ring
    -- the foot of `P i` on the perpendicular at `P 0`
    have hperp : Constructible S
        (P 0 + (be (P 0) (P 1) (P i) / √3) • (apex (P 0 + (P 0 - P 1)) (P 1) (√3 / 2) - P 0)) := by
      refine C_inter hP0 hK hPi (C_trans hP0 hP1 hPi) ?_ ?_ ?_
      · rw [show P i + (P 1 - P 0) - P i = P 1 - P 0 by abel, apex_sub]
        simp [det2, rot]
        intro h; apply hq.ne'; nlinarith
      · rw [apex_sub]; simp [det2, rot]; ring
      · rw [show P i + (P 1 - P 0) - P i = P 1 - P 0 by abel, apex_sub]
        simp [det2, rot, be]
        unfold nw at hnw ⊢
        field_simp
        ring
    have hXa := tr2 (al (P 0) (P 1) (P i)) hP0 hP1 hpar hX hY hP01 hXY
    have hXb := tr2 (be (P 0) (P 1) (P i) / √3) hP0 hK hperp hX hK' (apex_ne hP01) (apex_ne hXY)
    have := C_trans hX hXb hXa
    convert this using 1
    rw [apex_sub]
    unfold smap
    apply ext2 <;> simp <;> field_simp <;> ring
  · unfold smap al be; simp
  · unfold smap al be nw
    unfold nw at hnw
    apply ext2 <;> simp [rot] <;> field_simp <;> ring
  · have hd : 0 < dist (P 0) (P 1) := dist_pos.2 hP01
    refine ⟨smap (P 0) (P 1) X Y, dist X Y / dist (P 0) (P 1), by positivity [dist_pos.2 hXY], ?_,
      fun i _ => rfl⟩
    intro x y
    apply sq_inj dist_nonneg (mul_nonneg (div_nonneg dist_nonneg dist_nonneg) dist_nonneg)
    rw [mul_pow, div_pow]
    exact smap_dist (P 0) (P 1) X Y x y hnw

end OldestOpen.Listed.r2u06
