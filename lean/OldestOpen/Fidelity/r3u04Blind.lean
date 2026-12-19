import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u04, independent statements (Euclid, *On Divisions of Figures* (Hogendijk's Arabic text); *Optics* 4–32)

Conventions (beyond rules R1–R18).
* Plane `Pt` of `OldestOpen.Euclid.Basic`; space `E3 := EuclideanSpace ℝ (Fin 3)`.
* `det u v` is the cross product of plane vectors; the two sides of the line through `H ≠ Z` are the signs of
  `det (Z - H) (X - H)`. "A line divides a figure `F` into parts" is measured by `area` of the parts of `F` on
  each side.
* *Divisions*. Constructions are `Constructible` from the data points. A "known ratio" `k` is the ratio
  `dist P Q / dist R U` of two lengths between data points; "known ratios" of `n` parts are proportional to the
  data lengths `dist (P i) (Q i)`, `i < n`, and the parts are counted from the apex / the side `AD` / the vertex
  `B` (the cumulative area cut off up to the `i`-th line is the sum of the first `i` weights). "An assumed part"
  is a submultiple `1/n`, `n ≥ 2` (prop. 19 ends "into any part we wish"). A quadrilateral `ABCD` is convex
  (its diagonals cross); a trapezium has `AD ∥ BC` in the same sense. A circle is given by its centre and a
  point on it. In prop. 27 the arc `BG` is on the side of `BG` away from `A`; in Text B, `B` is the centre
  (Hogendijk's note) and the sector is the one with angle `ABG` < two right angles.
* Prop. 21: the translation's "A·B less than B·C" is OCR damage of "A·D less than B·G"; read so.
* *Optics*. Visual rays are straight lines from the eye (post. 1); a point of a body `K` is seen from `E` when the
  segment from `E` to it meets `K` only there (post. 3, `Seen`). The apparent size is the visual angle (post. 4).
  "Seen by a higher / lower / more rightward ray" (posts. 5, 6) is compared by the angle of the ray with the
  vertical (downward below the eye, upward above it) or with the rightward horizontal direction. Surface parts
  ("less than a hemisphere", "half the cylinder / cone") are compared by 2-dimensional Hausdorff measure of the
  curved surface; an arc by 1-dimensional Hausdorff measure.
* Prop. 5: "distance" of a magnitude is that of its midpoint, with the eye equidistant from its ends.
  Prop. 6: two parallel lines, cross-intervals perpendicular to them, the eye above (or in) the plane with its
  foot in the strip, the intervals ahead of it. Props. 13, 14: equal magnitudes standing upright on (hanging
  from) a horizontal plane, compared by their ends nearer the eye's level, as the proofs' rays. Props. 15–17:
  upright magnitudes `AB > CD` (feet `B`, `D` on the ground), the eye beyond `CD` from `AB`; the apparent excess is
  `AZ` where the ray through `C` meets line `AB`; in 15, 16 the eye approaches horizontally at a fixed height.
* Props. 25–27 (and the "two eyes" clauses of 28, 31): the eyes, as in the proof of 25, are `O + v ± s b` with
  `‖b‖ = 1`, `v ⊥ b`, `v ≠ 0` (a translate of a line through the centre, perpendicular to `v`); their distance
  `2s` is compared with the diameter `2r`; for cylinder and cone the eyes are in the base plane. Props. 28–31:
  the eye in the plane of the base, as in the proofs; 28's enunciation says "in any way", so its one-eye
  clause has the eye anywhere outside the cylinder.
-/

namespace OldestOpen.Listed.r3u04.Blind

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory RealInnerProductSpace

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Cross product of plane vectors (sign gives the side of a line). -/
def det (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Area of the part of `F` on the nonnegative side of the line `HZ`. -/
noncomputable def sideArea (F : Set Pt) (H Z : Pt) : ℝ := area {X | X ∈ F ∧ 0 ≤ det (Z - H) (X - H)}

/-- Area of the part of `F` on the nonpositive side of the line `HZ`. -/
noncomputable def sideArea' (F : Set Pt) (H Z : Pt) : ℝ := area {X | X ∈ F ∧ det (Z - H) (X - H) ≤ 0}

/-- Area of the part of `F` cut off by line `PX` on the side of the point `B`. -/
noncomputable def partToward (F : Set Pt) (P X B : Pt) : ℝ :=
  area {Y | Y ∈ F ∧ 0 ≤ det (X - P) (Y - P) * det (X - P) (B - P)}

/-- A convex quadrilateral `ABCD` (vertices in order). -/
def ConvexQuad (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∃ M, Sbtw ℝ A M C ∧ Sbtw ℝ B M D

/-- Points seen from the eye `E` on a body `K`: rays (straight segments) from `E` reach them first. -/
def Seen {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Set V) (E : V) : Set V :=
  {X | X ∈ K ∧ ∀ Y ∈ segment ℝ E X, Y ∈ K → Y = X}

/-! ## *On Divisions of Figures* -/

/-- `euclid-on-divisions-of-figures-p18`, the independent statement. -/
def c01 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D ∈ interior (convexHull ℝ {A, B, C}) →
    ∃ H Z, Constructible {A, B, C, D} H ∧ Constructible {A, B, C, D} Z ∧ Sbtw ℝ H D Z ∧
      H ∈ frontier (convexHull ℝ {A, B, C}) ∧ Z ∈ frontier (convexHull ℝ {A, B, C}) ∧
      sideArea (convexHull ℝ {A, B, C}) H Z = area (convexHull ℝ {A, B, C}) / 2

/-- `euclid-on-divisions-of-figures-p19`, the independent statement. -/
def c02 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] →
    D ∈ interior (convexHull ℝ {A, B, C}) →
    ∃ H Z, Constructible {A, B, C, D} H ∧ Constructible {A, B, C, D} Z ∧ Sbtw ℝ H D Z ∧
      H ∈ frontier (convexHull ℝ {A, B, C}) ∧ Z ∈ frontier (convexHull ℝ {A, B, C}) ∧
      (sideArea (convexHull ℝ {A, B, C}) H Z = area (convexHull ℝ {A, B, C}) / n ∨
        sideArea' (convexHull ℝ {A, B, C}) H Z = area (convexHull ℝ {A, B, C}) / n)

/-- `euclid-on-divisions-of-figures-p20`, the independent statement. -/
def c03 : Prop := ∀ A B G D : ℝ, 0 < A → 0 < B → 0 < G → 0 < D → B * G < A * D → G / D < A / B

/-- `euclid-on-divisions-of-figures-p21`, the independent statement. -/
def c04 : Prop := ∀ A B G D : ℝ, 0 < A → 0 < B → 0 < G → 0 < D → A * D < B * G → A / B < G / D

/-- `euclid-on-divisions-of-figures-p22`, the independent statement. -/
def c05 : Prop :=
  ∀ a b d e : ℝ, 0 < a → 0 < b → 0 < d → 0 < e → (d + e) / e < (a + b) / b → d / e < a / b

/-- `euclid-on-divisions-of-figures-p23`, the independent statement. -/
def c06 : Prop :=
  ∀ a b d e : ℝ, 0 < a → 0 < b → 0 < d → 0 < e → d / e < a / b → (d + e) / e < (a + b) / b

/-- `euclid-on-divisions-of-figures-p24`, the independent statement. -/
def c07 : Prop :=
  ∀ a b d e : ℝ, 0 < a → 0 < b → 0 < d → 0 < e → (a + b) / b < (d + e) / e → a / b < d / e

/-- `euclid-on-divisions-of-figures-p25`, the independent statement. -/
def c08 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D ∉ convexHull ℝ {A, B, C} →
    ∃ H Z, Constructible {A, B, C, D} H ∧ Constructible {A, B, C, D} Z ∧ H ≠ Z ∧ D ∈ line[ℝ, H, Z] ∧
      H ∈ frontier (convexHull ℝ {A, B, C}) ∧ Z ∈ frontier (convexHull ℝ {A, B, C}) ∧
      sideArea (convexHull ℝ {A, B, C}) H Z = area (convexHull ℝ {A, B, C}) / 2

/-- `euclid-on-divisions-of-figures-p26`, the independent statement. -/
def c09 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D ∉ convexHull ℝ {A, B, C} →
    ∃ H Z, Constructible {A, B, C, D} H ∧ Constructible {A, B, C, D} Z ∧ H ≠ Z ∧ D ∈ line[ℝ, H, Z] ∧
      H ∈ frontier (convexHull ℝ {A, B, C}) ∧ Z ∈ frontier (convexHull ℝ {A, B, C}) ∧
      (sideArea (convexHull ℝ {A, B, C}) H Z = area (convexHull ℝ {A, B, C}) / n ∨
        sideArea' (convexHull ℝ {A, B, C}) H Z = area (convexHull ℝ {A, B, C}) / n)

/-- The figure bounded by the straight lines `BA`, `AG` and the arc `BG` (circle centre `O` through `B`) on the
side of `BG` away from `A`. -/
def arcFigure (A B G O : Pt) : Set Pt :=
  convexHull ℝ {A, B, G} ∪ {X | dist X O ≤ dist B O ∧ det (G - B) (X - B) * det (G - B) (A - B) ≤ 0}

/-- `euclid-on-divisions-of-figures-p27`, the independent statement. -/
def c10 : Prop :=
  ∀ A B G O : Pt, AffineIndependent ℝ ![A, B, G] → B ≠ O → dist G O = dist B O →
    ∃ T Z, Constructible {A, B, G, O} T ∧ Constructible {A, B, G, O} Z ∧ T ≠ Z ∧
      dist Z O = dist B O ∧ det (G - B) (Z - B) * det (G - B) (A - B) ≤ 0 ∧
      (T ∈ segment ℝ A B ∨ T ∈ segment ℝ A G) ∧
      sideArea (arcFigure A B G O) T Z = area (arcFigure A B G O) / 2

/-- Two parallel chords of the circle (centre `O`, through `P`) cut off between them `1/n` of the circle. -/
def ParallelCut (O P : Pt) (n : ℕ) : Prop :=
  ∃ E Z G B, Constructible {O, P} E ∧ Constructible {O, P} Z ∧ Constructible {O, P} G ∧
    Constructible {O, P} B ∧ dist E O = dist P O ∧ dist Z O = dist P O ∧ dist G O = dist P O ∧
    dist B O = dist P O ∧ E ≠ Z ∧ G ≠ B ∧ (line[ℝ, E, Z]).Parallel (line[ℝ, G, B]) ∧ line[ℝ, E, Z] ≠ line[ℝ, G, B] ∧
    area {X | dist X O ≤ dist P O ∧ det (Z - E) (X - E) * det (Z - E) (X - G) ≤ 0} =
      area (Metric.closedBall O (dist P O)) / n

/-- `euclid-on-divisions-of-figures-p28`, the independent statement. -/
def c11 : Prop := ∀ O P : Pt, O ≠ P → ParallelCut O P 3

/-- `euclid-on-divisions-of-figures-p28c`, the independent statement. -/
def c12 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ O P : Pt, O ≠ P → ParallelCut O P n

/-- `euclid-on-divisions-of-figures-p29`, the independent statement. -/
def c13 : Prop :=
  ∀ A B C P Q R U : Pt, AffineIndependent ℝ ![A, B, C] → P ≠ Q → R ≠ U →
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Constructible {A, B, C, P, Q, R, U} (AffineMap.lineMap A B t) ∧
      Constructible {A, B, C, P, Q, R, U} (AffineMap.lineMap A C t) ∧
      area (convexHull ℝ {A, AffineMap.lineMap A B t, AffineMap.lineMap A C t}) =
        dist P Q / dist R U * (area (convexHull ℝ {A, B, C}) -
          area (convexHull ℝ {A, AffineMap.lineMap A B t, AffineMap.lineMap A C t}))

/-- `euclid-on-divisions-of-figures-p30`, the independent statement. -/
def c14 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (A B C : Pt) (P Q : ℕ → Pt), AffineIndependent ℝ ![A, B, C] →
    (∀ i < n, P i ≠ Q i) →
    ∃ t : ℕ → ℝ, ∀ i, 1 ≤ i → i < n → 0 < t i ∧ t i < 1 ∧
      Constructible ({A, B, C} ∪ P '' Set.Iio n ∪ Q '' Set.Iio n) (AffineMap.lineMap A B (t i)) ∧
      Constructible ({A, B, C} ∪ P '' Set.Iio n ∪ Q '' Set.Iio n) (AffineMap.lineMap A C (t i)) ∧
      area (convexHull ℝ {A, AffineMap.lineMap A B (t i), AffineMap.lineMap A C (t i)}) =
        area (convexHull ℝ {A, B, C}) * (∑ j ∈ Finset.range i, dist (P j) (Q j)) /
          ∑ j ∈ Finset.range n, dist (P j) (Q j)

/-- A trapezium `ABCD` with `AD ∥ BC` (bases), vertices in order. -/
def Trapezium (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∃ l : ℝ, 0 < l ∧ D - A = l • (C - B)

/-- `euclid-on-divisions-of-figures-p31`, the independent statement. -/
def c15 : Prop :=
  ∀ A B C D P Q R U : Pt, Trapezium A B C D → P ≠ Q → R ≠ U →
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Constructible {A, B, C, D, P, Q, R, U} (AffineMap.lineMap A B t) ∧
      Constructible {A, B, C, D, P, Q, R, U} (AffineMap.lineMap D C t) ∧
      area (convexHull ℝ {A, D, AffineMap.lineMap D C t, AffineMap.lineMap A B t}) =
        dist P Q / dist R U * (area (convexHull ℝ {A, B, C, D}) -
          area (convexHull ℝ {A, D, AffineMap.lineMap D C t, AffineMap.lineMap A B t}))

/-- `euclid-on-divisions-of-figures-p32`, the independent statement. -/
def c16 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (A B C D : Pt) (P Q : ℕ → Pt), Trapezium A B C D → (∀ i < n, P i ≠ Q i) →
    ∃ t : ℕ → ℝ, ∀ i, 1 ≤ i → i < n → 0 < t i ∧ t i < 1 ∧
      Constructible ({A, B, C, D} ∪ P '' Set.Iio n ∪ Q '' Set.Iio n) (AffineMap.lineMap A B (t i)) ∧
      Constructible ({A, B, C, D} ∪ P '' Set.Iio n ∪ Q '' Set.Iio n) (AffineMap.lineMap D C (t i)) ∧
      area (convexHull ℝ {A, D, AffineMap.lineMap D C (t i), AffineMap.lineMap A B (t i)}) =
        area (convexHull ℝ {A, B, C, D}) * (∑ j ∈ Finset.range i, dist (P j) (Q j)) /
          ∑ j ∈ Finset.range n, dist (P j) (Q j)

/-- `euclid-on-divisions-of-figures-p33`, the independent statement. -/
def c17 : Prop :=
  ∀ A B C D P Q R U : Pt, ConvexQuad A B C D → P ≠ Q → R ≠ U →
    ∃ X, Constructible {A, B, C, D, P, Q, R, U} X ∧ (X ∈ segment ℝ B C ∨ X ∈ segment ℝ C D) ∧
      partToward (convexHull ℝ {A, B, C, D}) A X B =
        dist P Q / dist R U * (area (convexHull ℝ {A, B, C, D}) -
          partToward (convexHull ℝ {A, B, C, D}) A X B)

/-- `euclid-on-divisions-of-figures-p34`, the independent statement. -/
def c18 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (A B C D : Pt) (P Q : ℕ → Pt), ConvexQuad A B C D → (∀ i < n, P i ≠ Q i) →
    ∃ X : ℕ → Pt, ∀ i, 1 ≤ i → i < n →
      Constructible ({A, B, C, D} ∪ P '' Set.Iio n ∪ Q '' Set.Iio n) (X i) ∧
      (X i ∈ segment ℝ B C ∨ X i ∈ segment ℝ C D) ∧
      partToward (convexHull ℝ {A, B, C, D}) A (X i) B =
        area (convexHull ℝ {A, B, C, D}) * (∑ j ∈ Finset.range i, dist (P j) (Q j)) /
          ∑ j ∈ Finset.range n, dist (P j) (Q j)

/-- `euclid-on-divisions-of-figures-p35`, the independent statement. -/
def c19 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (A B C D E : Pt) (P Q : ℕ → Pt), ConvexQuad A B C D → Sbtw ℝ A E B →
    (∀ i < n, P i ≠ Q i) →
    ∃ X : ℕ → Pt, ∀ i, 1 ≤ i → i < n →
      Constructible ({A, B, C, D, E} ∪ P '' Set.Iio n ∪ Q '' Set.Iio n) (X i) ∧
      (X i ∈ segment ℝ B C ∨ X i ∈ segment ℝ C D ∨ X i ∈ segment ℝ D A) ∧
      partToward (convexHull ℝ {A, B, C, D}) E (X i) B =
        area (convexHull ℝ {A, B, C, D}) * (∑ j ∈ Finset.range i, dist (P j) (Q j)) /
          ∑ j ∈ Finset.range n, dist (P j) (Q j)

/-- The sector of the circle centre `B` with radii `BA`, `BG`. -/
def sector (A B G : Pt) : Set Pt :=
  {X | dist X B ≤ dist A B ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ X - B = a • (A - B) + b • (G - B)}

/-- `euclid-on-divisions-of-figures-b5`, the independent statement. -/
def c20 : Prop :=
  ∀ A B G : Pt, A ≠ B → dist G B = dist A B → 0 < ∠ A B G → ∠ A B G < π →
    ∃ E Z H K, Constructible {A, B, G} E ∧ Constructible {A, B, G} Z ∧ Constructible {A, B, G} H ∧
      Constructible {A, B, G} K ∧ dist E B = dist A B ∧ dist Z B = dist A B ∧ dist H B = dist A B ∧
      dist K B = dist A B ∧ E ≠ Z ∧ H ≠ K ∧ (line[ℝ, E, Z]).Parallel (line[ℝ, H, K]) ∧
      line[ℝ, E, Z] ≠ line[ℝ, H, K] ∧
      area {X | dist X B ≤ dist A B ∧ det (Z - E) (X - E) * det (Z - E) (X - H) ≤ 0} =
        area (sector A B G)

/-- `euclid-on-divisions-of-figures-b6`, the independent statement. -/
def c21 : Prop :=
  ∀ A B G : Pt, dist B A = dist B G → B ≠ G → 0 < ∠ A B G → ∠ A B G < π / 2 →
    ∃ E Z, Sbtw ℝ G B Z ∧ dist E B = dist B G ∧ Sbtw ℝ A E Z ∧ dist E Z = dist B G ∧
      3 * ∠ A Z B = ∠ A B G

/-! ## *Optics* -/

/-- `c22` (prop. 4): of equal consecutive intervals on a line, seen from an eye on the perpendicular at the
first end, the farther appear smaller. -/
def c22 : Prop :=
  ∀ (A E v : Pt), v ≠ 0 → E ≠ A → ⟪E - A, v⟫ = 0 → ∀ i : ℕ,
    ∠ (A + ((i : ℝ) + 1) • v) E (A + ((i : ℝ) + 2) • v) < ∠ (A + (i : ℝ) • v) E (A + ((i : ℝ) + 1) • v)

/-- `c23` (prop. 5): equal magnitudes at unequal distances appear unequal, the nearer greater. -/
def c23 : Prop :=
  ∀ E A B C D : E3, A ≠ B → dist A B = dist C D → dist E A = dist E B → dist E C = dist E D →
    dist E (midpoint ℝ A B) < dist E (midpoint ℝ C D) → ∠ C E D < ∠ A E B

/-- `c24` (prop. 6): parallel intervals seen from a distance appear unequally wide, the nearer wider (eye in the
plane or raised above it). -/
def c24 : Prop :=
  ∀ (P u w n : E3) (l h : ℝ), ‖u‖ = 1 → ‖n‖ = 1 → w ≠ 0 → ⟪u, w⟫ = 0 → ⟪u, n⟫ = 0 → ⟪w, n⟫ = 0 →
    0 ≤ l → l ≤ 1 → 0 ≤ h → ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ →
      ∠ (P + x₂ • u) (P + l • w + h • n) (P + x₂ • u + w) <
        ∠ (P + x₁ • u) (P + l • w + h • n) (P + x₁ • u + w)

/-- `c25` (prop. 7): equal magnitudes on one line, not adjacent, at unequal distances from the eye appear
unequal (`EA > ED` makes `CD` appear greater). -/
def c25 : Prop :=
  ∀ A B C D E : Pt, Sbtw ℝ A B C → Sbtw ℝ B C D → dist A B = dist C D → E ∉ line[ℝ, A, D] →
    dist E D < dist E A → ∠ A E B < ∠ C E D

/-- `c26` (prop. 8): equal parallel magnitudes `AB`, `CD` (perpendicular at `B`, `D` to the line from the eye)
are not seen in proportion to their distances. -/
def c26 : Prop :=
  ∀ A B C D E : Pt, Sbtw ℝ E D B → A ≠ B → C ≠ D → ∠ A B E = π / 2 → ∠ C D E = π / 2 →
    dist A B = dist C D → ∠ C E D / ∠ A E B ≠ dist B E / dist E D

/-- `c27` (prop. 10): of a plane below the eye `A` (upward unit `n`), the farther parts are seen by higher rays
(greater angle with the downward vertical). -/
def c27 : Prop :=
  ∀ (A n X Y : E3) (h : ℝ), ‖n‖ = 1 → 0 < h → ⟪X - A, n⟫ = -h → ⟪Y - A, n⟫ = -h →
    ‖X - A + h • n‖ < ‖Y - A + h • n‖ →
    InnerProductGeometry.angle (X - A) (-n) < InnerProductGeometry.angle (Y - A) (-n)

/-- `c28` (prop. 11): of a plane above the eye, the farther parts are seen by lower rays (greater angle with
the upward vertical). -/
def c28 : Prop :=
  ∀ (A n X Y : E3) (h : ℝ), ‖n‖ = 1 → 0 < h → ⟪X - A, n⟫ = h → ⟪Y - A, n⟫ = h →
    ‖X - A - h • n‖ < ‖Y - A - h • n‖ →
    InnerProductGeometry.angle (X - A) n < InnerProductGeometry.angle (Y - A) n

/-- `c29` (prop. 12): of things extending forward (lines parallel to the forward direction `u`), those on the
right are seen by rays farther from the rightward direction `r` the farther they are, those on the left by rays
nearer to it. -/
def c29 : Prop :=
  ∀ (u r : Pt) (w x₁ x₂ : ℝ), ‖u‖ = 1 → ‖r‖ = 1 → ⟪u, r⟫ = 0 → 0 < x₁ → x₁ < x₂ →
    (0 < w → InnerProductGeometry.angle (x₁ • u + w • r) r < InnerProductGeometry.angle (x₂ • u + w • r) r) ∧
    (w < 0 → InnerProductGeometry.angle (x₂ • u + w • r) r < InnerProductGeometry.angle (x₁ • u + w • r) r)

/-- `c30` (prop. 13): of equal upright magnitudes below the eye, the farther are seen by higher rays. -/
def c30 : Prop :=
  ∀ (A n X Y : E3) (h l : ℝ), ‖n‖ = 1 → 0 < l → l < h → ⟪X - A, n⟫ = -h → ⟪Y - A, n⟫ = -h →
    ‖X - A + h • n‖ < ‖Y - A + h • n‖ →
    InnerProductGeometry.angle (X + l • n - A) (-n) < InnerProductGeometry.angle (Y + l • n - A) (-n)

/-- `c31` (prop. 14): of equal magnitudes hanging above the eye, the farther are seen by lower rays. -/
def c31 : Prop :=
  ∀ (A n X Y : E3) (h l : ℝ), ‖n‖ = 1 → 0 < l → l < h → ⟪X - A, n⟫ = h → ⟪Y - A, n⟫ = h →
    ‖X - A - h • n‖ < ‖Y - A - h • n‖ →
    InnerProductGeometry.angle (X - l • n - A) n < InnerProductGeometry.angle (Y - l • n - A) n

/-- Upright magnitudes `AB` (foot `B`, height `a`) and `CD` (foot `D`, height `c`) on the ground line through
`B`, `D`; `n` the upward unit normal. -/
def Uprights (B D n : Pt) (a c : ℝ) : Prop :=
  B ≠ D ∧ ‖n‖ = 1 ∧ ⟪D - B, n⟫ = 0 ∧ 0 < c ∧ c < a

/-- `c32` (prop. 15): of unequal magnitudes below the eye, as the eye approaches the apparent excess `AZ`
appears greater, as it recedes smaller. -/
def c32 : Prop :=
  ∀ (B D n Z₁ Z₂ : Pt) (a c h t₁ t₂ : ℝ), Uprights B D n a c → a < h → 0 < t₁ → t₁ < t₂ →
    Z₁ ∈ line[ℝ, B + a • n, B] → Z₁ ∈ line[ℝ, D + t₁ • (D - B) + h • n, D + c • n] →
    Z₂ ∈ line[ℝ, B + a • n, B] → Z₂ ∈ line[ℝ, D + t₂ • (D - B) + h • n, D + c • n] →
    dist (B + a • n) Z₂ < dist (B + a • n) Z₁

/-- `c33` (prop. 16): of unequal magnitudes above the eye, as the eye approaches the excess appears smaller,
as it recedes greater. -/
def c33 : Prop :=
  ∀ (B D n Z₁ Z₂ : Pt) (a c h t₁ t₂ : ℝ), Uprights B D n a c → 0 < h → h < c → 0 < t₁ → t₁ < t₂ →
    Z₁ ∈ segment ℝ (B + a • n) B → Z₁ ∈ line[ℝ, D + t₁ • (D - B) + h • n, D + c • n] →
    Z₂ ∈ segment ℝ (B + a • n) B → Z₂ ∈ line[ℝ, D + t₂ • (D - B) + h • n, D + c • n] →
    dist (B + a • n) Z₁ < dist (B + a • n) Z₂

/-- `c34` (prop. 17): the eye moving on a straight line through the top `C` of the smaller magnitude, the
greater always appears to exceed by the same amount. -/
def c34 : Prop :=
  ∀ (B D n X Z₁ Z₂ : Pt) (a c s : ℝ), Uprights B D n a c → X ≠ D + c • n → 0 < s →
    Z₁ ∈ line[ℝ, B + a • n, B] → Z₁ ∈ line[ℝ, X, D + c • n] →
    Z₂ ∈ line[ℝ, B + a • n, B] → Z₂ ∈ line[ℝ, D + c • n + s • (X - (D + c • n)), D + c • n] →
    dist (B + a • n) Z₁ = dist (B + a • n) Z₂

/-- `c35` (prop. 18): a height `AB` from its shadow `DB` and a known upright `EZ` meeting the sun's ray `DA`:
`DE : EZ = DB : BA`. -/
def c35 : Prop :=
  ∀ A B D E Z : Pt, A ≠ B → B ≠ D → ∠ A B D = π / 2 → Sbtw ℝ D E B → Z ≠ E → ∠ Z E D = π / 2 →
    Z ∈ segment ℝ D A → dist D E / dist E Z = dist D B / dist B A

/-- `c36` (prop. 19): a height `AB` by a mirror at `H` on the ground, reflection at equal angles:
`CΘ : ΘH = AB : BH`. -/
def c36 : Prop :=
  ∀ A B C H Θ : Pt, A ≠ B → C ≠ Θ → Sbtw ℝ B H Θ → ∠ A B H = π / 2 → ∠ C Θ H = π / 2 →
    ∠ C H Θ = ∠ A H B → dist C Θ / dist Θ H = dist A B / dist B H

/-- `c37` (prop. 20): a depth `AD` by the ray `EBD` and the perpendicular `EZ` on `AB` produced:
`EZ : ZB = DA : AB`. -/
def c37 : Prop :=
  ∀ A B D E Z : Pt, A ≠ D → Sbtw ℝ E B D → ∠ B A D = π / 2 → Sbtw ℝ Z B A → E ≠ Z → ∠ E Z B = π / 2 →
    dist E Z / dist Z B = dist D A / dist A B

/-- `c38` (prop. 21): a length `AB` by a parallel `DE` near the eye `C`: `CD : DE = CA : AB` (the manuscript's
"as CD to DE so [-] to AB" lacks the `CA`, supplied from the next clause). -/
def c38 : Prop :=
  ∀ A B C D E : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ C D A → Sbtw ℝ C E B →
    (line[ℝ, D, E]).Parallel (line[ℝ, A, B]) → dist C D / dist D E = dist C A / dist A B

/-- Points of the sphere (centre `O`, radius `r`) touched by the rays from `E`. -/
def tangency (O E : E3) (r : ℝ) : Set E3 := {X | dist X O = r ∧ ⟪X - O, E - X⟫ = 0}

/-- `c40` (prop. 23): a sphere seen by one eye: less than a hemisphere is seen, and the boundary of the part
seen is a circle. -/
def c40 : Prop :=
  ∀ (O E : E3) (r : ℝ), 0 < r → r < dist E O →
    μH[2] (Seen (Metric.closedBall O r) E) < μH[2] (Metric.sphere O r) / 2 ∧
    ∃ (C : E3) (ρ : ℝ), 0 < ρ ∧ tangency O E r = {X | dist X C = ρ ∧ ⟪X - C, E - O⟫ = 0}

/-- `c41` (prop. 24): as the eye approaches the sphere the part seen is less, but is seen under a greater
angle. -/
def c41 : Prop :=
  ∀ (O E₁ E₂ : E3) (r : ℝ), 0 < r → r < dist E₁ O → dist E₁ O < dist E₂ O →
    μH[2] (Seen (Metric.closedBall O r) E₁) < μH[2] (Seen (Metric.closedBall O r) E₂) ∧
    ∀ X₁ ∈ tangency O E₁ r, ∀ X₂ ∈ tangency O E₂ r, ∠ O E₂ X₂ < ∠ O E₁ X₁

/-- Two eyes `O + v ± s b`. -/
def EyePair (v b : E3) : Prop := ‖b‖ = 1 ∧ v ≠ 0 ∧ ⟪v, b⟫ = 0

/-- `c42` (prop. 25): eyes as far apart as the diameter see a whole hemisphere. -/
def c42 : Prop :=
  ∀ (O v b : E3) (r : ℝ), 0 < r → EyePair v b →
    μH[2] (Seen (Metric.closedBall O r) (O + v + r • b) ∪ Seen (Metric.closedBall O r) (O + v - r • b)) =
      μH[2] (Metric.sphere O r) / 2

/-- `c43` (prop. 26): eyes farther apart than the diameter see more than a hemisphere. -/
def c43 : Prop :=
  ∀ (O v b : E3) (r s : ℝ), 0 < r → EyePair v b → r < s →
    μH[2] (Metric.sphere O r) / 2 <
      μH[2] (Seen (Metric.closedBall O r) (O + v + s • b) ∪ Seen (Metric.closedBall O r) (O + v - s • b))

/-- `c44` (prop. 27): eyes nearer together than the diameter see less than a hemisphere. -/
def c44 : Prop :=
  ∀ (O v b : E3) (r s : ℝ), 0 < r → EyePair v b → 0 < s → s < r → r < dist (O + v + s • b) O →
    μH[2] (Seen (Metric.closedBall O r) (O + v + s • b) ∪ Seen (Metric.closedBall O r) (O + v - s • b)) <
      μH[2] (Metric.sphere O r) / 2

/-- Solid right cylinder: base centre `P`, unit axis `a`, radius `r`, height `L`. -/
def cyl (P a : E3) (r L : ℝ) : Set E3 :=
  {X | 0 ≤ ⟪X - P, a⟫ ∧ ⟪X - P, a⟫ ≤ L ∧ ‖X - P - ⟪X - P, a⟫ • a‖ ≤ r}

/-- Its curved surface. -/
def cylSurf (P a : E3) (r L : ℝ) : Set E3 :=
  {X | 0 ≤ ⟪X - P, a⟫ ∧ ⟪X - P, a⟫ ≤ L ∧ ‖X - P - ⟪X - P, a⟫ • a‖ = r}

/-- Solid right cone: base centre `P`, unit axis `a`, base radius `r`, apex `P + L • a`. -/
def cone (P a : E3) (r L : ℝ) : Set E3 :=
  {X | 0 ≤ ⟪X - P, a⟫ ∧ ⟪X - P, a⟫ ≤ L ∧ ‖X - P - ⟪X - P, a⟫ • a‖ ≤ r * (1 - ⟪X - P, a⟫ / L)}

/-- Its curved surface. -/
def coneSurf (P a : E3) (r L : ℝ) : Set E3 :=
  {X | 0 ≤ ⟪X - P, a⟫ ∧ ⟪X - P, a⟫ ≤ L ∧ ‖X - P - ⟪X - P, a⟫ • a‖ = r * (1 - ⟪X - P, a⟫ / L)}

/-- The two-eye results of props. 25–27 for a body `K` with curved surface `S` and base circle (centre `P`,
axis `a`, radius `r`), the eyes in the base plane. -/
def TwoEyeLaws (K S : Set E3) (P a : E3) (r : ℝ) : Prop :=
  ∀ (v b : E3) (s : ℝ), EyePair v b → ⟪v, a⟫ = 0 → ⟪b, a⟫ = 0 → 0 < s →
    r < dist (P + v + s • b) P →
    (s = r → μH[2] ((Seen K (P + v + s • b) ∪ Seen K (P + v - s • b)) ∩ S) = μH[2] S / 2) ∧
    (r < s → μH[2] S / 2 < μH[2] ((Seen K (P + v + s • b) ∪ Seen K (P + v - s • b)) ∩ S)) ∧
    (s < r → μH[2] ((Seen K (P + v + s • b) ∪ Seen K (P + v - s • b)) ∩ S) < μH[2] S / 2)

/-- `c45` (prop. 28): a cylinder seen in any way by one eye: less than half of it is seen; with two eyes the
results for the sphere hold. -/
def c45 : Prop :=
  ∀ (P a : E3) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L →
    (∀ E, E ∉ cyl P a r L → μH[2] (Seen (cyl P a r L) E ∩ cylSurf P a r L) < μH[2] (cylSurf P a r L) / 2) ∧
    TwoEyeLaws (cyl P a r L) (cylSurf P a r L) P a r

/-- `c46` (prop. 28, alternative): from a point outside a circle less than a semicircle is seen. -/
def c46 : Prop :=
  ∀ (O Z : Pt) (r : ℝ), 0 < r → r < dist Z O →
    μH[1] (Seen (Metric.closedBall O r) Z) < ENNReal.ofReal (π * r)

/-- `c47` (prop. 29): the eye (in the base plane) nearer the cylinder: the part enclosed by the rays is less,
but is seen under a greater angle. -/
def c47 : Prop :=
  ∀ (P a E₁ E₂ : E3) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L → ⟪E₁ - P, a⟫ = 0 → ⟪E₂ - P, a⟫ = 0 →
    r < dist E₁ P → dist E₁ P < dist E₂ P →
    μH[2] (Seen (cyl P a r L) E₁ ∩ cylSurf P a r L) < μH[2] (Seen (cyl P a r L) E₂ ∩ cylSurf P a r L) ∧
    ∀ X₁ ∈ tangency P E₁ r, ∀ X₂ ∈ tangency P E₂ r, ⟪X₁ - P, a⟫ = 0 → ⟪X₂ - P, a⟫ = 0 →
      ∠ P E₂ X₂ < ∠ P E₁ X₁

/-- `c48` (prop. 30): a right cone seen by one eye (in its base plane): less than half of it is seen. -/
def c48 : Prop :=
  ∀ (P a E : E3) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L → ⟪E - P, a⟫ = 0 → r < dist E P →
    μH[2] (Seen (cone P a r L) E ∩ coneSurf P a r L) < μH[2] (coneSurf P a r L) / 2

/-- `c49` (prop. 31): the eye nearer, in the base plane: the part enclosed is less but is seen under a greater
angle; with two eyes the results for the sphere and the cylinder hold. -/
def c49 : Prop :=
  ∀ (P a : E3) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L →
    (∀ E₁ E₂ : E3, ⟪E₁ - P, a⟫ = 0 → ⟪E₂ - P, a⟫ = 0 → r < dist E₁ P → dist E₁ P < dist E₂ P →
      μH[2] (Seen (cone P a r L) E₁ ∩ coneSurf P a r L) <
          μH[2] (Seen (cone P a r L) E₂ ∩ coneSurf P a r L) ∧
      ∀ X₁ ∈ tangency P E₁ r, ∀ X₂ ∈ tangency P E₂ r, ⟪X₁ - P, a⟫ = 0 → ⟪X₂ - P, a⟫ = 0 →
        ∠ P E₂ X₂ < ∠ P E₁ X₁) ∧
    TwoEyeLaws (cone P a r L) (coneSurf P a r L) P a r

/-- `c50` (prop. 32): the eye placed anywhere on the common section of the two planes through the tangent rays
(from an eye `D` in the base plane) and the cone's sides, i.e. on the line from the apex through `D`, sees an
equal part of the cone. -/
def c50 : Prop :=
  ∀ (P a D : E3) (r L t : ℝ), ‖a‖ = 1 → 0 < r → 0 < L → ⟪D - P, a⟫ = 0 → r < dist D P → 0 < t →
    μH[2] (Seen (cone P a r L) (P + L • a + t • (D - (P + L • a))) ∩ coneSurf P a r L) =
      μH[2] (Seen (cone P a r L) D ∩ coneSurf P a r L)

end OldestOpen.Listed.r3u04.Blind
