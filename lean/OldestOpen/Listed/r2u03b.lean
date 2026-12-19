import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Listed entries, unit r2u03 (half b): Euclid, *Data* 57–81 (Menge 1896)

CONVENTIONS (fixed here because the rules leave them open):

* "Given" (δεδομένον, Data defs. 1–4) is read as *determined by the data*: a proposition "if `X` is given then `Y`
  is given" is stated for two configurations that agree in everything the enunciation calls given (the same
  magnitudes, the same angles, the same ratios, the same forms); the conclusion is that they agree in `Y`. A
  magnitude, angle or ratio that the enunciation does not call given may differ between the two configurations.
* Plane: `Pt` from `OldestOpen.Euclid.Basic`. A triangle `ABC` is `NonDeg A B C` (three points not on a line); its
  region is `tri A B C` (closed convex hull).
* The parallelogram with corner `A` and sides `AB`, `AD` is the region `pg A B D` with corners
  `A, B, B + (D - A), D` (non-degenerate: `NonDeg A B D`); its angle is `∠ B A D`.
* A rectilinear figure is a region `F` with `OldestOpen.Euclid.BookI.RectilinealFigure F` and corners
  `V : Fin (n + 3) → Pt` (`Corners F V`: `F` is the convex hull of the strictly convex polygon `V`); its sides join
  `V k` and `V (k + 1)`. A figure *of the form of* `F` (Data def. 3: same
  angles, sides in the same ratios) is a similar copy: `place r f F` with `f` a motion and `r > 0` a scale, its
  corners `r • f (V k)`.
* Two triangles are of the same form (Data def. 3) when their corresponding angles are equal and their
  corresponding sides are in one ratio (`SameForm`). A triangle or other figure "given in form" whose correspondence
  of vertices is not fixed by the text (Data 79, 80) may match with two vertices exchanged.
* Areas are Lebesgue measure (`OldestOpen.Euclid.area`). "The square on `XY`" and "the rectangle contained by `XY`,
  `ZW`" inside a ratio of magnitudes are taken by size, `dist X Y ^ 2` and `dist X Y * dist Z W`, as in
  `OldestOpen.Euclid.BookII` (where these sizes are proved to be the areas of the actual figures).
-/

namespace OldestOpen.Listed.r2u03

open EuclideanGeometry Real MeasureTheory OldestOpen.Euclid OldestOpen.Euclid.BookI
open scoped Pointwise

/-- Three points not on one line. -/
def NonDeg (A B C : Pt) : Prop := AffineIndependent ℝ ![A, B, C]

/-- The parallelogram with corner `A` and sides `AB`, `AD`: the region with corners `A, B, B + (D - A), D`. -/
def pg (A B D : Pt) : Set Pt := convexHull ℝ {A, B, B + (D - A), D}

/-- The triangle `ABC` as a region. -/
def tri (A B C : Pt) : Set Pt := convexHull ℝ {A, B, C}

/-- A figure of the form of `F`: `F` moved by the motion `f` and scaled by `r`. -/
def place (r : ℝ) (f : Pt ≃ᵢ Pt) (F : Set Pt) : Set Pt := (fun x => r • f x) '' F

/-- Triangles `ABC`, `A'B'C'` of the same form (Data def. 3): equal angles, sides in one ratio. -/
def SameFormB (A B C A' B' C' : Pt) : Prop :=
  ∠ B A C = ∠ B' A' C' ∧ ∠ A B C = ∠ A' B' C' ∧ ∠ A C B = ∠ A' C' B' ∧
    dist A B / dist A' B' = dist B C / dist B' C' ∧ dist B C / dist B' C' = dist C A / dist C' A'

/-- `V` lists the corners of the figure `F` in order: `F` is the convex hull of a strictly convex polygon `V`, whose
sides join `V i` and `V (i + 1)`. -/
private def Corners (F : Set Pt) {n : ℕ} (V : Fin (n + 3) → Pt) : Prop :=
  F = convexHull ℝ (Set.range V) ∧ ∀ i, V i ≠ V (i + 1) ∧ ∀ j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    (line[ℝ, V i, V (i + 1)]).SSameSide (V j) (V k)

/-! ## Statements -/

/-- **euclid-data-prop57** (Data 57).
"If a given area be applied to a given straight line in a given angle, the breadth of the application is given."
Two parallelograms on bases of the same length, in the same angle, of the same area, have the same breadth. -/
def c26 : Prop :=
  ∀ A B D A' B' D' : Pt, NonDeg A B D → NonDeg A' B' D' →
    dist A B = dist A' B' → ∠ B A D = ∠ B' A' D' → area (pg A B D) = area (pg A' B' D') →
    dist A D = dist A' D'

/-- **euclid-data-prop58** (Data 58).
"If a given area be applied to a given straight line falling short by a figure given in form, the breadths of the
deficiency are given."
The given line is `AE`; the applied parallelogram `pg A B D` stands on `AB` (`B` strictly between `A` and `E`); the
deficiency is the parallelogram on `BE` with side `BC`, `C = B + (D - A)`; its form is its angle `∠ E B C` and the
ratio `BE : BC`. -/
def c27 : Prop :=
  ∀ A B D E A' B' D' E' : Pt, Sbtw ℝ A B E → NonDeg A B D → Sbtw ℝ A' B' E' → NonDeg A' B' D' →
    dist A E = dist A' E' → area (pg A B D) = area (pg A' B' D') →
    ∠ E B (B + (D - A)) = ∠ E' B' (B' + (D' - A')) →
    dist B E / dist B (B + (D - A)) = dist B' E' / dist B' (B' + (D' - A')) →
    dist B E = dist B' E' ∧ dist B (B + (D - A)) = dist B' (B' + (D' - A'))

/-- **euclid-data-prop59** (Data 59).
"If a given area be applied to a given straight line exceeding by a figure given in form, the breadths of the excess
are given."
The given line is `AB`; the applied parallelogram `pg A E D` stands on `AE` (`B` strictly between `A` and `E`); the
excess is the parallelogram on `BE` with side `BC`, `C = B + (D - A)`, its form being `∠ E B C` and `BE : BC`. -/
def c28 : Prop :=
  ∀ A B D E A' B' D' E' : Pt, Sbtw ℝ A B E → NonDeg A E D → Sbtw ℝ A' B' E' → NonDeg A' E' D' →
    dist A B = dist A' B' → area (pg A E D) = area (pg A' E' D') →
    ∠ E B (B + (D - A)) = ∠ E' B' (B' + (D' - A')) →
    dist B E / dist B (B + (D - A)) = dist B' E' / dist B' (B' + (D' - A')) →
    dist B E = dist B' E' ∧ dist B (B + (D - A)) = dist B' (B' + (D' - A'))

/-- **euclid-data-prop60** (Data 60).
"If a parallelogram given in form and in magnitude be increased or diminished by a given gnomon, the breadths of the
gnomon are given."
The parallelogram `pg A B D` is enlarged to the similar parallelogram `pg A B₁ D₁` about the same angle (`B₁`, `D₁`
beyond `B`, `D` on the sides, `AB₁ : AD₁ = AB : AD`), the gnomon being the region between; or diminished to such a
parallelogram inside it. The breadths are `BB₁` and `DD₁`. -/
def c29 : Prop :=
  (∀ A B D B₁ D₁ A' B' D' B₁' D₁' : Pt, NonDeg A B D → NonDeg A' B' D' →
    ∠ B A D = ∠ B' A' D' → dist A B / dist A D = dist A' B' / dist A' D' →
    area (pg A B D) = area (pg A' B' D') →
    Sbtw ℝ A B B₁ → Sbtw ℝ A D D₁ → dist A B₁ / dist A D₁ = dist A B / dist A D →
    Sbtw ℝ A' B' B₁' → Sbtw ℝ A' D' D₁' → dist A' B₁' / dist A' D₁' = dist A' B' / dist A' D' →
    area (pg A B₁ D₁ \ pg A B D) = area (pg A' B₁' D₁' \ pg A' B' D') →
    dist B B₁ = dist B' B₁' ∧ dist D D₁ = dist D' D₁') ∧
  (∀ A B D B₁ D₁ A' B' D' B₁' D₁' : Pt, NonDeg A B D → NonDeg A' B' D' →
    ∠ B A D = ∠ B' A' D' → dist A B / dist A D = dist A' B' / dist A' D' →
    area (pg A B D) = area (pg A' B' D') →
    Sbtw ℝ A B₁ B → Sbtw ℝ A D₁ D → dist A B₁ / dist A D₁ = dist A B / dist A D →
    Sbtw ℝ A' B₁' B' → Sbtw ℝ A' D₁' D' → dist A' B₁' / dist A' D₁' = dist A' B' / dist A' D' →
    area (pg A B D \ pg A B₁ D₁) = area (pg A' B' D' \ pg A' B₁' D₁') →
    dist B₁ B = dist B₁' B' ∧ dist D₁ D = dist D₁' D')

/-- **euclid-data-prop61** (Data 61).
"If to one of the sides of a figure given in form a parallelogram be applied in a given angle, and the figure have
to the parallelogram a given ratio, the parallelogram is given in form."
The figure is a copy of `F`; the parallelogram has corner `r • f (V k)`, base the side to `r • f (V (k + 1))`,
other side to `D`; its angle is given, so its form is the ratio of its sides. -/
def c30 : Prop :=
  ∀ (F : Set Pt) (n : ℕ) (V : Fin (n + 3) → Pt) (k : Fin (n + 3)), RectilinealFigure F → Corners F V →
  ∀ (r r' : ℝ) (f f' : Pt ≃ᵢ Pt) (D D' : Pt), 0 < r → 0 < r' →
    NonDeg (r • f (V k)) (r • f (V (k + 1))) D → NonDeg (r' • f' (V k)) (r' • f' (V (k + 1))) D' →
    ∠ (r • f (V (k + 1))) (r • f (V k)) D = ∠ (r' • f' (V (k + 1))) (r' • f' (V k)) D' →
    area (place r f F) / area (pg (r • f (V k)) (r • f (V (k + 1))) D) =
      area (place r' f' F) / area (pg (r' • f' (V k)) (r' • f' (V (k + 1))) D') →
    dist (r • f (V k)) (r • f (V (k + 1))) / dist (r • f (V k)) D =
      dist (r' • f' (V k)) (r' • f' (V (k + 1))) / dist (r' • f' (V k)) D'

/-- **euclid-data-prop62** (Data 62).
"If two straight lines have to one another a given ratio, and on one of them a figure given in form be described,
and on the other a parallelogram in a given angle, and the figure have to the parallelogram a given ratio, the
parallelogram is given in form."
The first line is the side `r • f (V k)`–`r • f (V (k + 1))` of a copy of `F`; the second is the base `AB` of the
parallelogram `pg A B D`. -/
def c31 : Prop :=
  ∀ (F : Set Pt) (n : ℕ) (V : Fin (n + 3) → Pt) (k : Fin (n + 3)), RectilinealFigure F → Corners F V → V k ≠ V (k + 1) →
  ∀ (r r' : ℝ) (f f' : Pt ≃ᵢ Pt) (A B D A' B' D' : Pt), 0 < r → 0 < r' →
    NonDeg A B D → NonDeg A' B' D' →
    dist (r • f (V k)) (r • f (V (k + 1))) / dist A B = dist (r' • f' (V k)) (r' • f' (V (k + 1))) / dist A' B' →
    ∠ B A D = ∠ B' A' D' →
    area (place r f F) / area (pg A B D) = area (place r' f' F) / area (pg A' B' D') →
    dist A B / dist A D = dist A' B' / dist A' D'

/-- **euclid-data-prop63** (Data 63).
"If a triangle be given in form, the square on each of its sides has to the triangle a given ratio." -/
def c32 : Prop :=
  ∀ A B C A' B' C' : Pt, NonDeg A B C → NonDeg A' B' C' → SameFormB A B C A' B' C' →
    dist A B ^ 2 / area (tri A B C) = dist A' B' ^ 2 / area (tri A' B' C') ∧
    dist B C ^ 2 / area (tri A B C) = dist B' C' ^ 2 / area (tri A' B' C') ∧
    dist C A ^ 2 / area (tri A B C) = dist C' A' ^ 2 / area (tri A' B' C')

/-- **euclid-data-prop64** (Data 64).
"If a triangle have a given obtuse angle, the area by which the square on the side subtending the obtuse angle is
greater than the squares on the sides containing the obtuse angle has to the triangle a given ratio." -/
def c33 : Prop :=
  ∀ A B C A' B' C' : Pt, NonDeg A B C → NonDeg A' B' C' → π / 2 < ∠ B A C → ∠ B A C = ∠ B' A' C' →
    (dist B C ^ 2 - dist A B ^ 2 - dist A C ^ 2) / area (tri A B C) =
      (dist B' C' ^ 2 - dist A' B' ^ 2 - dist A' C' ^ 2) / area (tri A' B' C')

/-- **euclid-data-prop65** (Data 65).
"If a triangle have a given acute angle, the area by which the square on the side subtending the acute angle is less
than the squares on the sides containing the acute angle has to the triangle a given ratio." -/
def c34 : Prop :=
  ∀ A B C A' B' C' : Pt, NonDeg A B C → NonDeg A' B' C' → ∠ B A C < π / 2 → ∠ B A C = ∠ B' A' C' →
    (dist A B ^ 2 + dist A C ^ 2 - dist B C ^ 2) / area (tri A B C) =
      (dist A' B' ^ 2 + dist A' C' ^ 2 - dist B' C' ^ 2) / area (tri A' B' C')

/-- **euclid-data-prop66** (Data 66).
"If a triangle have a given angle, the rectangle contained by the straight lines containing the given angle has to
the triangle a given ratio." -/
def c35 : Prop :=
  ∀ A B C A' B' C' : Pt, NonDeg A B C → NonDeg A' B' C' → ∠ B A C = ∠ B' A' C' →
    dist A B * dist A C / area (tri A B C) = dist A' B' * dist A' C' / area (tri A' B' C')

/-- **euclid-data-prop67** (Data 67).
"If a triangle have a given angle, the area by which the square on the sides containing the given angle, taken as
one, is greater than the square on the remaining side has to the triangle a given ratio." -/
def c36 : Prop :=
  ∀ A B C A' B' C' : Pt, NonDeg A B C → NonDeg A' B' C' → ∠ B A C = ∠ B' A' C' →
    ((dist A B + dist A C) ^ 2 - dist B C ^ 2) / area (tri A B C) =
      ((dist A' B' + dist A' C') ^ 2 - dist B' C' ^ 2) / area (tri A' B' C')

/-- **euclid-data-prop68** (Data 68).
"If two equiangular parallelograms have to one another a given ratio, and one side have to one side a given ratio,
the remaining side will also have to the remaining side a given ratio."
Parallelograms `pg A B D`, `pg E F H` with `∠ B A D = ∠ F E H`; the sides are `AB`, `EF` and `AD`, `EH`. -/
def c37 : Prop :=
  ∀ A B D E F H A' B' D' E' F' H' : Pt,
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' →
    ∠ B A D = ∠ F E H → ∠ B' A' D' = ∠ F' E' H' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H') →
    dist A B / dist E F = dist A' B' / dist E' F' →
    dist A D / dist E H = dist A' D' / dist E' H'

/-- **euclid-data-prop69** (Data 69).
"If two parallelograms have given angles and have to one another a given ratio, and one side have to one side a
given ratio, the remaining side will also have to the remaining side a given ratio." -/
def c38 : Prop :=
  ∀ A B D E F H A' B' D' E' F' H' : Pt,
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' →
    ∠ B A D = ∠ B' A' D' → ∠ F E H = ∠ F' E' H' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H') →
    dist A B / dist E F = dist A' B' / dist E' F' →
    dist A D / dist E H = dist A' D' / dist E' H'

/-- **euclid-data-prop70** (Data 70).
"If the sides about equal angles, or about unequal but given angles, of two parallelograms have to one another given
ratios, the parallelograms themselves will also have to one another a given ratio."
First conjunct: equal angles; second: given angles. -/
def c39 : Prop :=
  (∀ A B D E F H A' B' D' E' F' H' : Pt,
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' →
    ∠ B A D = ∠ F E H → ∠ B' A' D' = ∠ F' E' H' →
    dist A B / dist E F = dist A' B' / dist E' F' → dist A D / dist E H = dist A' D' / dist E' H' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H')) ∧
  (∀ A B D E F H A' B' D' E' F' H' : Pt,
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' →
    ∠ B A D = ∠ B' A' D' → ∠ F E H = ∠ F' E' H' →
    dist A B / dist E F = dist A' B' / dist E' F' → dist A D / dist E H = dist A' D' / dist E' H' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H'))

/-- **euclid-data-prop71** (Data 71).
"If the sides about equal angles, or about unequal but given angles, of two triangles have to one another given
ratios, the triangles themselves will also have to one another a given ratio."
Triangles `ABC` (angle at `A`) and `DEF` (angle at `D`). -/
def c40 : Prop :=
  (∀ A B C D E F A' B' C' D' E' F' : Pt,
    NonDeg A B C → NonDeg D E F → NonDeg A' B' C' → NonDeg D' E' F' →
    ∠ B A C = ∠ E D F → ∠ B' A' C' = ∠ E' D' F' →
    dist A B / dist D E = dist A' B' / dist D' E' → dist A C / dist D F = dist A' C' / dist D' F' →
    area (tri A B C) / area (tri D E F) = area (tri A' B' C') / area (tri D' E' F')) ∧
  (∀ A B C D E F A' B' C' D' E' F' : Pt,
    NonDeg A B C → NonDeg D E F → NonDeg A' B' C' → NonDeg D' E' F' →
    ∠ B A C = ∠ B' A' C' → ∠ E D F = ∠ E' D' F' →
    dist A B / dist D E = dist A' B' / dist D' E' → dist A C / dist D F = dist A' C' / dist D' F' →
    area (tri A B C) / area (tri D E F) = area (tri A' B' C') / area (tri D' E' F'))

/-- **euclid-data-prop72** (Data 72).
"If the bases of two triangles are in a given ratio, and the straight lines drawn to them from the angles, making
either equal angles or unequal but given angles with the bases, [are in a given ratio], the triangles themselves
will also have to one another a given ratio."
`AG` is drawn from `A` to the base line `BC`; its angle with the base is `∠ A G (G + (C - B))`; likewise `DH` in
`DEF`. First conjunct: equal angles; second: given angles. -/
def c41 : Prop :=
  (∀ A B C G D E F H A' B' C' G' D' E' F' H' : Pt,
    NonDeg A B C → NonDeg D E F → NonDeg A' B' C' → NonDeg D' E' F' →
    G ∈ line[ℝ, B, C] → H ∈ line[ℝ, E, F] → G' ∈ line[ℝ, B', C'] → H' ∈ line[ℝ, E', F'] →
    ∠ A G (G + (C - B)) = ∠ D H (H + (F - E)) → ∠ A' G' (G' + (C' - B')) = ∠ D' H' (H' + (F' - E')) →
    dist B C / dist E F = dist B' C' / dist E' F' → dist A G / dist D H = dist A' G' / dist D' H' →
    area (tri A B C) / area (tri D E F) = area (tri A' B' C') / area (tri D' E' F')) ∧
  (∀ A B C G D E F H A' B' C' G' D' E' F' H' : Pt,
    NonDeg A B C → NonDeg D E F → NonDeg A' B' C' → NonDeg D' E' F' →
    G ∈ line[ℝ, B, C] → H ∈ line[ℝ, E, F] → G' ∈ line[ℝ, B', C'] → H' ∈ line[ℝ, E', F'] →
    ∠ A G (G + (C - B)) = ∠ A' G' (G' + (C' - B')) → ∠ D H (H + (F - E)) = ∠ D' H' (H' + (F' - E')) →
    dist B C / dist E F = dist B' C' / dist E' F' → dist A G / dist D H = dist A' G' / dist D' H' →
    area (tri A B C) / area (tri D E F) = area (tri A' B' C') / area (tri D' E' F'))

/-- **euclid-data-prop73** (Data 73).
"If the sides about equal angles, or unequal but given angles, of two parallelograms be so related that, as the side
of the first is to the side of the second, so is the remaining side of the second to some other line, and the
remaining side of the first have to that line a given ratio, the parallelograms themselves will also have to one
another a given ratio."
`AB : EF = EH : x` and `AD : x` given. -/
def c42 : Prop :=
  (∀ (A B D E F H A' B' D' E' F' H' : Pt) (x x' : ℝ),
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' → 0 < x → 0 < x' →
    ∠ B A D = ∠ F E H → ∠ B' A' D' = ∠ F' E' H' →
    dist A B / dist E F = dist E H / x → dist A' B' / dist E' F' = dist E' H' / x' →
    dist A D / x = dist A' D' / x' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H')) ∧
  (∀ (A B D E F H A' B' D' E' F' H' : Pt) (x x' : ℝ),
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' → 0 < x → 0 < x' →
    ∠ B A D = ∠ B' A' D' → ∠ F E H = ∠ F' E' H' →
    dist A B / dist E F = dist E H / x → dist A' B' / dist E' F' = dist E' H' / x' →
    dist A D / x = dist A' D' / x' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H'))

/-- **euclid-data-prop74** (Data 74).
"If two parallelograms have to one another a given ratio, either in equal angles or in unequal but given angles, then
as the side of the first is to the side of the second, so will the other side of the second be to a line to which
the remaining side of the first has a given ratio."
For the line `x` with `AB : EF = EH : x`, the ratio `AD : x` is given. -/
def c43 : Prop :=
  (∀ (A B D E F H A' B' D' E' F' H' : Pt) (x x' : ℝ),
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' → 0 < x → 0 < x' →
    ∠ B A D = ∠ F E H → ∠ B' A' D' = ∠ F' E' H' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H') →
    dist A B / dist E F = dist E H / x → dist A' B' / dist E' F' = dist E' H' / x' →
    dist A D / x = dist A' D' / x') ∧
  (∀ (A B D E F H A' B' D' E' F' H' : Pt) (x x' : ℝ),
    NonDeg A B D → NonDeg E F H → NonDeg A' B' D' → NonDeg E' F' H' → 0 < x → 0 < x' →
    ∠ B A D = ∠ B' A' D' → ∠ F E H = ∠ F' E' H' →
    area (pg A B D) / area (pg E F H) = area (pg A' B' D') / area (pg E' F' H') →
    dist A B / dist E F = dist E H / x → dist A' B' / dist E' F' = dist E' H' / x' →
    dist A D / x = dist A' D' / x')

/-- **euclid-data-prop75** (Data 75).
"If two triangles have to one another a given ratio, either in equal angles or in unequal but given angles, then as
the side of the first is to the side of the second, so will the other side of the second be to a line to which the
remaining side of the first has a given ratio."
Triangles `ABC` (angle at `A`), `DEF` (angle at `D`); for `x` with `AB : DE = DF : x`, the ratio `AC : x` is given. -/
def c44 : Prop :=
  (∀ (A B C D E F A' B' C' D' E' F' : Pt) (x x' : ℝ),
    NonDeg A B C → NonDeg D E F → NonDeg A' B' C' → NonDeg D' E' F' → 0 < x → 0 < x' →
    ∠ B A C = ∠ E D F → ∠ B' A' C' = ∠ E' D' F' →
    area (tri A B C) / area (tri D E F) = area (tri A' B' C') / area (tri D' E' F') →
    dist A B / dist D E = dist D F / x → dist A' B' / dist D' E' = dist D' F' / x' →
    dist A C / x = dist A' C' / x') ∧
  (∀ (A B C D E F A' B' C' D' E' F' : Pt) (x x' : ℝ),
    NonDeg A B C → NonDeg D E F → NonDeg A' B' C' → NonDeg D' E' F' → 0 < x → 0 < x' →
    ∠ B A C = ∠ B' A' C' → ∠ E D F = ∠ E' D' F' →
    area (tri A B C) / area (tri D E F) = area (tri A' B' C') / area (tri D' E' F') →
    dist A B / dist D E = dist D F / x → dist A' B' / dist D' E' = dist D' F' / x' →
    dist A C / x = dist A' C' / x')

/-- **euclid-data-prop76** (Data 76).
"If in a triangle given in form a perpendicular be drawn from the vertex to the base, the line drawn has to the base
a given ratio."
`G` is the foot on the base line `BC` of the perpendicular from `A`. -/
def c45 : Prop :=
  ∀ A B C G A' B' C' G' : Pt, NonDeg A B C → NonDeg A' B' C' → SameFormB A B C A' B' C' →
    G ∈ line[ℝ, B, C] → inner ℝ (A - G) (C - B) = 0 →
    G' ∈ line[ℝ, B', C'] → inner ℝ (A' - G') (C' - B') = 0 →
    dist A G / dist B C = dist A' G' / dist B' C'

/-- **euclid-data-prop77** (Data 77).
"If two figures given in form have to one another a given ratio, any side whatever of the one will have to any side
whatever of the other a given ratio."
Copies of `F` (sides `V k`–`V (k + 1)`) and of `G` (sides `W l`–`W (l + 1)`). -/
def c46 : Prop :=
  ∀ (F G : Set Pt) (n m : ℕ) (V : Fin (n + 3) → Pt) (W : Fin (m + 3) → Pt) (k : Fin (n + 3)) (l : Fin (m + 3)),
    RectilinealFigure F → RectilinealFigure G → Corners F V → Corners G W →
  ∀ (r q r' q' : ℝ) (f g f' g' : Pt ≃ᵢ Pt), 0 < r → 0 < q → 0 < r' → 0 < q' →
    area (place r f F) / area (place q g G) = area (place r' f' F) / area (place q' g' G) →
    dist (r • f (V k)) (r • f (V (k + 1))) / dist (q • g (W l)) (q • g (W (l + 1))) =
      dist (r' • f' (V k)) (r' • f' (V (k + 1))) / dist (q' • g' (W l)) (q' • g' (W (l + 1)))

/-- **euclid-data-prop78** (Data 78).
"If a given figure have to some rectangle a given ratio, and one side have to one side a given ratio, the rectangle
is given in form."
The figure is a copy of `F` (Euclid's proof uses only that it is given in form); the rectangle is `pg P Q S` with a
right angle at `P`; the sides compared are a side of the figure and `PQ`. -/
def c47 : Prop :=
  ∀ (F : Set Pt) (n : ℕ) (V : Fin (n + 3) → Pt) (k : Fin (n + 3)), RectilinealFigure F → Corners F V → V k ≠ V (k + 1) →
  ∀ (r r' : ℝ) (f f' : Pt ≃ᵢ Pt) (P Q S P' Q' S' : Pt), 0 < r → 0 < r' →
    NonDeg P Q S → ∠ Q P S = π / 2 → NonDeg P' Q' S' → ∠ Q' P' S' = π / 2 →
    area (place r f F) / area (pg P Q S) = area (place r' f' F) / area (pg P' Q' S') →
    dist (r • f (V k)) (r • f (V (k + 1))) / dist P Q = dist (r' • f' (V k)) (r' • f' (V (k + 1))) / dist P' Q' →
    dist P Q / dist P S = dist P' Q' / dist P' S'

/-- **euclid-data-prop79** (Data 79).
"If two triangles have one angle equal to one angle, and from the equal angles perpendiculars be drawn to the bases,
and as the base of the first triangle is to the perpendicular, so is the base of the other triangle to the
perpendicular, the triangles will be equiangular."
`G`, `G'` are the feet of the perpendiculars from `A`, `A'`; equiangular, with the remaining vertices matched in
one of the two ways. -/
def c48 : Prop :=
  ∀ A B C G A' B' C' G' : Pt, NonDeg A B C → NonDeg A' B' C' → ∠ B A C = ∠ B' A' C' →
    G ∈ line[ℝ, B, C] → inner ℝ (A - G) (C - B) = 0 →
    G' ∈ line[ℝ, B', C'] → inner ℝ (A' - G') (C' - B') = 0 →
    dist B C / dist A G = dist B' C' / dist A' G' →
    (∠ A B C = ∠ A' B' C' ∧ ∠ A C B = ∠ A' C' B') ∨ (∠ A B C = ∠ A' C' B' ∧ ∠ A C B = ∠ A' B' C')

/-- **euclid-data-prop80** (Data 80).
"If a triangle have one given angle, and the rectangle contained by the straight lines containing the given angle
have to the square on the remaining side a given ratio, the triangle is given in form." -/
def c49 : Prop :=
  ∀ A B C A' B' C' : Pt, NonDeg A B C → NonDeg A' B' C' → ∠ B A C = ∠ B' A' C' →
    dist A B * dist A C / dist B C ^ 2 = dist A' B' * dist A' C' / dist B' C' ^ 2 →
    SameFormB A B C A' B' C' ∨ SameFormB A B C A' C' B'

/-- **euclid-data-prop81** (Data 81).
"If three straight lines in proportion have their extremes in given ratios to the extremes of three other straight
lines in proportion, they will also have their means in a given ratio; and if the extreme have to the extreme a given
ratio, and the mean to the mean, the remaining extreme will also have to the remaining extreme a given ratio."
`a : b = b : c` and `d : e = e : f`. -/
def c50 : Prop :=
  ∀ a b c d e f a' b' c' d' e' f' : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    0 < a' → 0 < b' → 0 < c' → 0 < d' → 0 < e' → 0 < f' →
    a / b = b / c → d / e = e / f → a' / b' = b' / c' → d' / e' = e' / f' →
    (a / d = a' / d' → c / f = c' / f' → b / e = b' / e') ∧
    (a / d = a' / d' → b / e = b' / e' → c / f = c' / f')

/-! ## Helper lemmas -/

private lemma nd_ne {A B C : Pt} (h : NonDeg A B C) : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  have hi : Function.Injective ![A, B, C] := AffineIndependent.injective h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact absurd (hi (a₁ := 0) (a₂ := 1) (by simp [e])) (by decide)
  · exact absurd (hi (a₁ := 0) (a₂ := 2) (by simp [e])) (by decide)
  · exact absurd (hi (a₁ := 1) (a₂ := 2) (by simp [e])) (by decide)

private lemma nd_sin {A B C : Pt} (h : NonDeg A B C) : 0 < Real.sin (∠ B A C) := by
  have h' : AffineIndependent ℝ ![A, B, C] := h
  apply sin_pos_of_not_collinear
  rw [Set.insert_comm]
  exact affineIndependent_iff_not_collinear_set.1 h'

private lemma dist_eq_norm' (A B : Pt) : dist A B = ‖B - A‖ := by rw [dist_comm, dist_eq_norm]

private lemma area_pg (A B D : Pt) : area (pg A B D) = dist A B * dist A D * Real.sin (∠ B A D) := by
  unfold pg
  rw [Prop43to46Aux.area_pgram rfl, ← Prop43to46Aux.norm_mul_sin, dist_eq_norm', dist_eq_norm']
  rfl

private lemma area_tri' {A B C : Pt} (h : NonDeg A B C) :
    area (tri A B C) = dist A B * dist A C * Real.sin (∠ B A C) / 2 := by
  unfold tri
  rw [Prop43to46Aux.area_tri h, ← Prop43to46Aux.norm_mul_sin, dist_eq_norm', dist_eq_norm']
  rfl

private lemma lc (A B C : Pt) :
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2 - 2 * dist A B * dist A C * Real.cos (∠ B A C) := by
  have := EuclideanGeometry.law_cos B A C
  rw [dist_comm B A, dist_comm C A] at this
  linear_combination this

private lemma tri_lc {A B C : Pt} (h : NonDeg A B C) :
    0 < dist A B ∧ 0 < dist A C ∧ 0 < Real.sin (∠ B A C) ∧
    area (tri A B C) = dist A B * dist A C * Real.sin (∠ B A C) / 2 ∧
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2 - 2 * dist A B * dist A C * Real.cos (∠ B A C) :=
  ⟨dist_pos.2 (nd_ne h).1, dist_pos.2 (nd_ne h).2.1, nd_sin h, area_tri' h, lc A B C⟩

private lemma rat3 (a d s e h t : ℝ) : a * d * s / (e * h * t) = a / e * (d / h) * (s / t) := by
  rw [mul_div_mul_comm, mul_div_mul_comm]

private lemma half_div (X Y : ℝ) : X / 2 / (Y / 2) = X / Y := div_div_div_cancel_right₀ two_ne_zero X Y

private lemma hx_canc {h x d : ℝ} (hh : h ≠ 0) : h / x * (d / h) = d / x := by
  rw [div_mul_div_comm, mul_comm h d, mul_div_mul_right _ _ hh]

/-- A motion of the plane preserves area. -/
private lemma area_iso (f : Pt ≃ᵢ Pt) (S : Set Pt) : area (f '' S) = area S := by
  set g := f.toRealAffineIsometryEquiv with hg
  set L := g.linearIsometryEquiv
  have hfx : ∀ x : Pt, f x = L x + g 0 := by
    intro x
    have h := g.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    rw [← h, hg, IsometryEquiv.coeFn_toRealAffineIsometryEquiv]
  have himg : f '' S = (fun y => y + g 0) '' (L '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hfx x
  have hL : volume (L '' S) = volume S := by
    have hpre : L '' S = L.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨L.symm x, hx, by simp⟩
    rw [hpre]
    have hmp : MeasurePreserving L.symm.toHomeomorph.toMeasurableEquiv volume volume :=
      L.symm.measurePreserving
    exact hmp.measure_preimage_equiv S
  unfold area
  rw [himg, Set.image_add_right, measure_preimage_add_right, hL]

private lemma area_place {r : ℝ} (hr : 0 < r) (f : Pt ≃ᵢ Pt) (F : Set Pt) :
    area (place r f F) = r ^ 2 * area F := by
  have hs : place r f F = r • (f '' F) := by
    unfold place
    rw [← Set.image_smul, Set.image_image]
  rw [hs]
  have h2 := area_iso f F
  unfold area at h2 ⊢
  rw [Measure.addHaar_smul, Prop43to46Aux.finrank_Pt, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), abs_of_nonneg (sq_nonneg r), h2]

private lemma dist_place {r : ℝ} (hr : 0 < r) (f : Pt ≃ᵢ Pt) (x y : Pt) :
    dist (r • f x) (r • f y) = r * dist x y := by
  rw [dist_smul₀, f.dist_eq, Real.norm_eq_abs, abs_of_pos hr]

private lemma rf_area_pos {F : Set Pt} (hF : RectilinealFigure F) : 0 < area F := by
  obtain ⟨L, hL, hind, rfl⟩ := hF
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hL
  have h1 : 0 < area (tri t.1 t.2.1 t.2.2) := by
    obtain ⟨hx, hy, hs, ha, -⟩ := tri_lc (hind t ht)
    rw [ha]; exact div_pos (mul_pos (mul_pos hx hy) hs) two_pos
  have hcpt : IsCompact (⋃ t ∈ L, convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt)) :=
    (List.finite_toSet L).isCompact_biUnion fun t _ => by exact (Set.toFinite _).isCompact_convexHull ℝ
  have hsub : tri t.1 t.2.1 t.2.2 ⊆ ⋃ t ∈ L, convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt) :=
    Set.subset_iUnion₂ (s := fun t (_ : t ∈ L) => convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt)) t ht
  unfold area at h1 ⊢
  apply ENNReal.toReal_pos
  · intro h0
    rw [measure_mono_null hsub h0] at h1
    simp at h1
  · exact hcpt.measure_lt_top.ne

private lemma sbtw_vec {A B E : Pt} (h : Sbtw ℝ A B E) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ B = A + t • (E - A) := by
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hB⟩, hBA, hBE⟩ := h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hB
  refine ⟨t, lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_, by rw [← hB, add_comm]⟩
  · rintro rfl; apply hBA; rw [← hB]; simp
  · rintro rfl; apply hBE; rw [← hB]; simp

private lemma dist_hom {A B B₁ : Pt} {t : ℝ} (ht : 0 ≤ t) (hB : B = A + t • (B₁ - A)) :
    dist A B = t * dist A B₁ := by
  rw [dist_eq_norm', dist_eq_norm', hB, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]

private lemma dist_tr (B D A : Pt) : dist B (B + (D - A)) = dist A D := by
  rw [dist_eq_norm', dist_eq_norm', add_sub_cancel_left]

private lemma pg_sub {A B D B₁ D₁ : Pt} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hB : B = A + t • (B₁ - A)) (hD : D = A + t • (D₁ - A)) : pg A B D ⊆ pg A B₁ D₁ := by
  unfold pg
  apply convexHull_min _ (convex_convexHull ℝ _)
  have key : ∀ w ∈ ({A, B₁, B₁ + (D₁ - A), D₁} : Set Pt),
      A + t • (w - A) ∈ convexHull ℝ ({A, B₁, B₁ + (D₁ - A), D₁} : Set Pt) := by
    intro w hw
    have hA' : A ∈ convexHull ℝ ({A, B₁, B₁ + (D₁ - A), D₁} : Set Pt) := subset_convexHull ℝ _ (by simp)
    have hw' : w ∈ convexHull ℝ ({A, B₁, B₁ + (D₁ - A), D₁} : Set Pt) := subset_convexHull ℝ _ hw
    apply (convex_convexHull ℝ _).segment_subset hA' hw'
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    simp only [smul_sub, sub_smul, one_smul]
    abel
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact subset_convexHull ℝ _ (by simp)
  · rw [hB]; exact key _ (by simp)
  · have : B + (D - A) = A + t • ((B₁ + (D₁ - A)) - A) := by
      rw [hB, hD]; simp only [smul_sub, smul_add]; abel
    rw [this]; exact key _ (by simp)
  · rw [hD]; exact key _ (by simp)

private lemma area_hom {A B D B₁ D₁ : Pt} {t : ℝ} (hB : B = A + t • (B₁ - A)) (hD : D = A + t • (D₁ - A)) :
    area (pg A B D) = t ^ 2 * area (pg A B₁ D₁) := by
  unfold pg
  rw [Prop43to46Aux.area_pgram rfl, Prop43to46Aux.area_pgram rfl, hB, hD, add_sub_cancel_left,
    add_sub_cancel_left]
  rw [show Prop43to46Aux.det2 (t • (B₁ - A)) (t • (D₁ - A)) = t ^ 2 * Prop43to46Aux.det2 (B₁ - A) (D₁ - A) by
    simp only [Prop43to46Aux.det2, PiLp.smul_apply, smul_eq_mul]; ring]
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)]

private lemma pg_compact (A B D : Pt) : IsCompact (pg A B D) := by
  unfold pg; exact (Set.toFinite _).isCompact_convexHull ℝ

private lemma area_sdiff {X Y : Set Pt} (hY : Y ⊆ X) (hX : IsCompact X) (hYc : IsCompact Y) :
    area (X \ Y) = area X - area Y := by
  unfold area
  rw [measure_sdiff hY hYc.measurableSet.nullMeasurableSet hYc.measure_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono hY) hX.measure_lt_top.ne]

private lemma form_mag {A B D A' B' D' : Pt} (h : NonDeg A B D) (h' : NonDeg A' B' D')
    (hang : ∠ B A D = ∠ B' A' D') (hrat : dist A B / dist A D = dist A' B' / dist A' D')
    (harea : area (pg A B D) = area (pg A' B' D')) : dist A B = dist A' B' ∧ dist A D = dist A' D' := by
  rw [area_pg, area_pg, hang] at harea
  have e1 := mul_right_cancel₀ (nd_sin h').ne' harea
  have pa := dist_pos.2 (nd_ne h).1
  have pd := dist_pos.2 (nd_ne h).2.1
  have pa' := dist_pos.2 (nd_ne h').1
  have pd' := dist_pos.2 (nd_ne h').2.1
  rw [div_eq_div_iff pd.ne' pd'.ne'] at hrat
  have h3 : (dist A B - dist A' B') * ((dist A B + dist A' B') * (dist A D * dist A' D')) = 0 := by
    linear_combination (dist A B * dist A' D') * e1 + (dist A' B' * dist A' D') * hrat
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have ha : dist A B = dist A' B' := by linarith
    refine ⟨ha, ?_⟩
    rw [ha] at e1
    exact mul_left_cancel₀ pa'.ne' e1
  · exact absurd h4 (mul_pos (add_pos pa pa') (mul_pos pd pd')).ne'

/-- Data for an enlargement about the angle `A`. -/
private lemma inc_data {A B D B₁ D₁ : Pt} (h : NonDeg A B D) (hB : Sbtw ℝ A B B₁) (hD : Sbtw ℝ A D D₁)
    (hr : dist A B₁ / dist A D₁ = dist A B / dist A D) :
    ∃ t : ℝ, 0 < t ∧ area (pg A B₁ D₁ \ pg A B D) = area (pg A B D) * ((1 / t) ^ 2 - 1) ∧
      dist B B₁ = dist A B * (1 / t - 1) ∧ dist D D₁ = dist A D * (1 / t - 1) := by
  obtain ⟨t, ht0, ht1, hBt⟩ := sbtw_vec hB
  obtain ⟨u, hu0, hu1, hDu⟩ := sbtw_vec hD
  have hx := dist_pos.2 hB.left_ne_right
  have hy := dist_pos.2 hD.left_ne_right
  have eB := dist_hom ht0.le hBt
  have eD := dist_hom hu0.le hDu
  have htu : t = u := by
    rw [eB, eD, div_eq_div_iff hy.ne' (mul_pos hu0 hy).ne'] at hr
    have h2 : (dist A B₁ * dist A D₁) * (u - t) = 0 := by linear_combination hr
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (mul_pos hx hy).ne'
    · linarith
  subst htu
  have hsmall := area_hom hBt hDu
  have hsub := pg_sub ht0.le ht1.le hBt hDu
  have hti : t * (1 / t) = 1 := mul_one_div_cancel ht0.ne'
  have ht2 : t ^ 2 * (1 / t) ^ 2 = 1 := by rw [← mul_pow, hti, one_pow]
  refine ⟨t, ht0, ?_, ?_, ?_⟩
  · rw [area_sdiff hsub (pg_compact _ _ _) (pg_compact _ _ _), hsmall]
    linear_combination (-(area (pg A B₁ D₁))) * ht2
  · have := hB.wbtw.dist_add_dist
    rw [eB] at this ⊢
    linear_combination this - dist A B₁ * hti
  · have := hD.wbtw.dist_add_dist
    rw [eD] at this ⊢
    linear_combination this - dist A D₁ * hti

/-- Data for a reduction about the angle `A`. -/
private lemma dim_data {A B D B₁ D₁ : Pt} (hB : Sbtw ℝ A B₁ B) (hD : Sbtw ℝ A D₁ D)
    (hr : dist A B₁ / dist A D₁ = dist A B / dist A D) :
    ∃ t : ℝ, 0 < t ∧ area (pg A B D \ pg A B₁ D₁) = area (pg A B D) * (1 - t ^ 2) ∧
      dist B₁ B = dist A B * (1 - t) ∧ dist D₁ D = dist A D * (1 - t) := by
  obtain ⟨t, ht0, ht1, hBt⟩ := sbtw_vec hB
  obtain ⟨u, hu0, hu1, hDu⟩ := sbtw_vec hD
  have hx := dist_pos.2 hB.left_ne_right
  have hy := dist_pos.2 hD.left_ne_right
  have eB := dist_hom ht0.le hBt
  have eD := dist_hom hu0.le hDu
  have htu : t = u := by
    rw [eB, eD, div_eq_div_iff (mul_pos hu0 hy).ne' hy.ne'] at hr
    have h2 : (dist A B * dist A D) * (u - t) = 0 := by linear_combination -hr
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (mul_pos hx hy).ne'
    · linarith
  subst htu
  have hsmall := area_hom hBt hDu
  have hsub := pg_sub ht0.le ht1.le hBt hDu
  refine ⟨t, ht0, ?_, ?_, ?_⟩
  · rw [area_sdiff hsub (pg_compact _ _ _) (pg_compact _ _ _), hsmall]
    ring
  · have := hB.wbtw.dist_add_dist
    rw [eB] at this
    linear_combination this
  · have := hD.wbtw.dist_add_dist
    rw [eD] at this
    linear_combination this

private lemma ang_exc {A B D E : Pt} (hs : Sbtw ℝ A B E) : ∠ E B (B + (D - A)) = ∠ E A D := by
  obtain ⟨t, ht0, ht1, hB⟩ := sbtw_vec hs
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub, add_sub_cancel_left]
  rw [show E - B = (1 - t) • (E - A) by rw [hB]; simp only [sub_smul, one_smul]; abel,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (by linarith)]

private lemma ang_dir (A G B C : Pt) :
    ∠ A G (G + (C - B)) = InnerProductGeometry.angle (A - G) (C - B) := by
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub, add_sub_cancel_left]

private lemma area_base {A B C G : Pt} (h : NonDeg A B C) (hG : G ∈ line[ℝ, B, C]) :
    area (tri A B C) = dist B C * dist A G * Real.sin (InnerProductGeometry.angle (A - G) (C - B)) / 2 := by
  have hBC := (nd_ne h).2.2
  have hdet := (Prop43to46Aux.mem_line_det hBC).1 hG
  unfold tri
  rw [Prop43to46Aux.area_tri h, dist_comm B C, dist_eq_norm, dist_eq_norm, mul_comm ‖C - B‖ ‖A - G‖,
    Prop43to46Aux.norm_mul_sin]
  rw [show Prop43to46Aux.det2 (A - G) (C - B) = -Prop43to46Aux.det2 (B - A) (C - A) by
    simp only [Prop43to46Aux.det2, PiLp.sub_apply] at hdet ⊢; linear_combination hdet, abs_neg]

private lemma area_base' {A B C G : Pt} (h : NonDeg A B C) (hG : G ∈ line[ℝ, B, C]) :
    area (tri A B C) = dist B C * dist A G * Real.sin (∠ A G (G + (C - B))) / 2 := by
  rw [ang_dir]; exact area_base h hG

private lemma base_pos {A B C G : Pt} (h : NonDeg A B C) (hG : G ∈ line[ℝ, B, C]) :
    0 < dist B C ∧ 0 < dist A G ∧ 0 < Real.sin (∠ A G (G + (C - B))) := by
  obtain ⟨hx, hy, hs, ha, -⟩ := tri_lc h
  have hp : 0 < dist B C * dist A G * Real.sin (∠ A G (G + (C - B))) := by
    have : 0 < area (tri A B C) := by rw [ha]; exact div_pos (mul_pos (mul_pos hx hy) hs) two_pos
    rw [area_base' h hG] at this; linarith
  have hs0 : 0 ≤ Real.sin (∠ A G (G + (C - B))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _ _) (angle_le_pi _ _ _)
  have hg0 : 0 ≤ dist A G := dist_nonneg
  refine ⟨dist_pos.2 (nd_ne h).2.2, ?_, ?_⟩
  · rcases hg0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hp; simp at hp
  · rcases hs0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0] at hp; simp at hp

private lemma perp_area {A B C G : Pt} (h : NonDeg A B C) (hG : G ∈ line[ℝ, B, C])
    (hp : inner ℝ (A - G) (C - B) = 0) : area (tri A B C) = dist B C * dist A G / 2 := by
  rw [area_base h hG, (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 hp,
    Real.sin_pi_div_two, mul_one]

private lemma alg_sas {x y z x' y' z' c cB cB' cC cC' : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z')
    (hzA : z ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * c) (hzA' : z' ^ 2 = x' ^ 2 + y' ^ 2 - 2 * x' * y' * c)
    (hB : y * y = x * x + z * z - 2 * x * z * cB) (hB' : y' * y' = x' * x' + z' * z' - 2 * x' * z' * cB')
    (hC : x * x = y * y + z * z - 2 * y * z * cC) (hC' : x' * x' = y' * y' + z' * z' - 2 * y' * z' * cC')
    (hr : y / x = y' / x') : cB = cB' ∧ cC = cC' ∧ x / x' = z / z' ∧ z / z' = y / y' := by
  obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ x' = l * x := ⟨x' / x, div_pos hx' hx, (div_mul_cancel₀ x' hx.ne').symm⟩
  have e1 : y' = l * y := by
    rw [div_eq_div_iff hx.ne' hx'.ne'] at hr
    exact mul_right_cancel₀ hx.ne' (by linear_combination -hr)
  subst e1
  have e2 : z' = l * z := by
    have : z' ^ 2 = (l * z) ^ 2 := by rw [hzA', show (l * z) ^ 2 = l ^ 2 * z ^ 2 by ring, hzA]; ring
    exact (pow_left_inj₀ hz'.le (by positivity) two_ne_zero).1 this
  subst e2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hk : (2 * l ^ 2 * x * z) ≠ 0 := by positivity
    exact mul_left_cancel₀ hk (by linear_combination l ^ 2 * hB - hB')
  · have hk : (2 * l ^ 2 * y * z) ≠ 0 := by positivity
    exact mul_left_cancel₀ hk (by linear_combination l ^ 2 * hC - hC')
  · rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  · rw [div_eq_div_iff (by positivity) (by positivity)]; ring

private lemma sas {A B C A' B' C' : Pt} (h1 : A ≠ B) (h2 : A ≠ C) (h3 : B ≠ C) (h1' : A' ≠ B') (h2' : A' ≠ C')
    (h3' : B' ≠ C') (hang : ∠ B A C = ∠ B' A' C') (hr : dist A C / dist A B = dist A' C' / dist A' B') :
    SameFormB A B C A' B' C' := by
  have lA := lc A B C
  have lA' := lc A' B' C'
  have lB := EuclideanGeometry.law_cos A B C
  have lB' := EuclideanGeometry.law_cos A' B' C'
  have lC := EuclideanGeometry.law_cos A C B
  have lC' := EuclideanGeometry.law_cos A' C' B'
  rw [hang] at lA
  rw [dist_comm C B] at lB
  rw [dist_comm C' B'] at lB'
  obtain ⟨e1, e2, e3, e4⟩ := alg_sas (dist_pos.2 h1) (dist_pos.2 h2) (dist_pos.2 h3) (dist_pos.2 h1')
    (dist_pos.2 h2') (dist_pos.2 h3') lA lA' lB lB' lC lC' hr
  refine ⟨hang, ?_, ?_, e3, ?_⟩
  · exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ e1
  · exact Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ e2
  · rw [dist_comm C A, dist_comm C' A']; exact e4

private lemma alg80 {x y z x' y' z' c : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hz : z ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y * c) (hz' : z' ^ 2 = x' ^ 2 + y' ^ 2 - 2 * x' * y' * c)
    (h : z ^ 2 / (x * y) = z' ^ 2 / (x' * y')) : x * y' = x' * y ∨ x * x' = y * y' := by
  rw [hz, hz', div_eq_div_iff (by positivity) (by positivity)] at h
  have : (x * y' - x' * y) * (x * x' - y * y') = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

private lemma key80 {A B C A' B' C' : Pt} (h : NonDeg A B C) (h' : NonDeg A' B' C')
    (hang : ∠ B A C = ∠ B' A' C')
    (hr : dist B C ^ 2 / (dist A B * dist A C) = dist B' C' ^ 2 / (dist A' B' * dist A' C')) :
    SameFormB A B C A' B' C' ∨ SameFormB A B C A' C' B' := by
  obtain ⟨hab, hac, hbc⟩ := nd_ne h
  obtain ⟨hab', hac', hbc'⟩ := nd_ne h'
  have lA := lc A B C
  have lA' := lc A' B' C'
  rw [hang] at lA
  rcases alg80 (dist_pos.2 hab) (dist_pos.2 hac) (dist_pos.2 hab') (dist_pos.2 hac') lA lA' hr with e | e
  · left
    apply sas hab hac hbc hab' hac' hbc' hang
    rw [div_eq_div_iff (dist_pos.2 hab).ne' (dist_pos.2 hab').ne']
    linear_combination -e
  · right
    apply sas hab hac hbc hac' hab' hbc'.symm (by rw [hang, EuclideanGeometry.angle_comm])
    rw [div_eq_div_iff (dist_pos.2 hab).ne' (dist_pos.2 hac').ne']
    linear_combination -e

/-! ## Proofs -/

theorem c26_true : c26 := by
  intro A B D A' B' D' h h' hAB hang harea
  rw [area_pg, area_pg, hAB, hang] at harea
  have := mul_right_cancel₀ (nd_sin h').ne' harea
  exact mul_left_cancel₀ (dist_pos.2 (nd_ne h').1).ne' this

private noncomputable def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

private lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
private lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl

private lemma pt_ext {p q : Pt} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma dist_pt (p q : Pt) (c : ℝ) (hc : 0 ≤ c) (h : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = c ^ 2) :
    dist p q = c := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h,
    Real.sqrt_sq hc]

private lemma pt_ne {a b c d : ℝ} (h : a ≠ c) : pt a b ≠ pt c d := by
  intro e; apply h; have := congrArg (fun p : Pt => p 0) e; simpa [pt0] using this

private lemma sbtw_pt (b : ℝ) (hb0 : 0 < b) (hb3 : b < 3) : Sbtw ℝ (pt 0 0) (pt b 0) (pt 3 0) := by
  refine ⟨⟨b / 3, ⟨by positivity, by rw [div_le_one (by norm_num)]; linarith⟩, ?_⟩,
    pt_ne hb0.ne', pt_ne hb3.ne⟩
  rw [AffineMap.lineMap_apply]
  apply pt_ext
  · simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt0, smul_eq_mul]
    ring
  · simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, pt1, smul_eq_mul]
    ring

private lemma nd_pt (b h : ℝ) (hb : b ≠ 0) (hh : h ≠ 0) : NonDeg (pt 0 0) (pt b 0) (pt 0 h) := by
  apply Prop39to42Aux.ai_of_cross_ne_zero
  simp only [Prop39to42Aux.cross, PiLp.sub_apply, pt0, pt1]
  intro e; apply mul_ne_zero hb hh; linear_combination -e

private lemma area_pt (b h : ℝ) : area (pg (pt 0 0) (pt b 0) (pt 0 h)) = |b * h| := by
  unfold pg
  rw [Prop43to46Aux.area_pgram rfl]
  simp only [Prop43to46Aux.det2, PiLp.sub_apply, pt0, pt1]
  ring_nf

/-- A counterexample: on the line `AE = 3`, the area `2` with a square deficiency is applied either on `AB = 1`
(deficiency of side `2`) or on `AB = 2` (deficiency of side `1`). -/
theorem c27_false : ¬ c27 := by
  intro h
  have hang : ∠ (pt 3 0) (pt 1 0) (pt 1 0 + (pt 0 2 - pt 0 0)) =
      ∠ (pt 3 0) (pt 2 0) (pt 2 0 + (pt 0 1 - pt 0 0)) := by
    unfold EuclideanGeometry.angle
    simp only [vsub_eq_sub, add_sub_cancel_left]
    rw [show pt 3 0 - pt 1 0 = (2 : ℝ) • (pt 3 0 - pt 2 0) by
          apply pt_ext <;> simp only [PiLp.sub_apply, PiLp.smul_apply, pt0, pt1, smul_eq_mul] <;> norm_num,
      show pt 0 2 - pt 0 0 = (2 : ℝ) • (pt 0 1 - pt 0 0) by
          apply pt_ext <;> simp only [PiLp.sub_apply, PiLp.smul_apply, pt0, pt1, smul_eq_mul] <;> norm_num,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (by norm_num : (0 : ℝ) < 2),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 2)]
  have d1 : dist (pt 1 0) (pt 3 0) = 2 :=
    dist_pt _ _ 2 (by norm_num) (by simp only [pt0, pt1]; norm_num)
  have d2 : dist (pt 1 0) (pt 1 0 + (pt 0 2 - pt 0 0)) = 2 :=
    dist_pt _ _ 2 (by norm_num) (by simp only [PiLp.add_apply, PiLp.sub_apply, pt0, pt1]; norm_num)
  have d3 : dist (pt 2 0) (pt 3 0) = 1 :=
    dist_pt _ _ 1 (by norm_num) (by simp only [pt0, pt1]; norm_num)
  have d4 : dist (pt 2 0) (pt 2 0 + (pt 0 1 - pt 0 0)) = 1 :=
    dist_pt _ _ 1 (by norm_num) (by simp only [PiLp.add_apply, PiLp.sub_apply, pt0, pt1]; norm_num)
  have harea : area (pg (pt 0 0) (pt 1 0) (pt 0 2)) = area (pg (pt 0 0) (pt 2 0) (pt 0 1)) := by
    rw [area_pt, area_pt]; norm_num
  have := (h (pt 0 0) (pt 1 0) (pt 0 2) (pt 3 0) (pt 0 0) (pt 2 0) (pt 0 1) (pt 3 0)
    (sbtw_pt 1 (by norm_num) (by norm_num)) (nd_pt 1 2 (by norm_num) (by norm_num))
    (sbtw_pt 2 (by norm_num) (by norm_num)) (nd_pt 2 1 (by norm_num) (by norm_num))
    rfl harea hang (by rw [d1, d2, d3, d4]; norm_num)).1
  rw [d1, d3] at this
  norm_num at this

theorem c28_true : c28 := by
  intro A B D E A' B' D' E' hs hnd hs' hnd' hAB harea hang hrat
  rw [area_pg, area_pg, hs.wbtw.dist_add_dist.symm, hs'.wbtw.dist_add_dist.symm, ← ang_exc hs,
    ← ang_exc hs', hang, hAB] at harea
  rw [dist_tr, dist_tr] at hrat ⊢
  have E0 := mul_right_cancel₀ (by rw [ang_exc hs']; exact (nd_sin hnd').ne') harea
  have ha : 0 < dist A' B' := dist_pos.2 hs'.left_ne
  have hh : 0 < dist A D := dist_pos.2 (nd_ne hnd).2.1
  have hh' : 0 < dist A' D' := dist_pos.2 (nd_ne hnd').2.1
  have he' : 0 ≤ dist B' E' := dist_nonneg
  rw [div_eq_div_iff hh.ne' hh'.ne'] at hrat
  have h3 : (dist A D - dist A' D') * (dist A' B' * dist A' D' + dist B' E' * (dist A D + dist A' D')) = 0 := by
    linear_combination dist A' D' * E0 - dist A D * hrat
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have e : dist A D = dist A' D' := by linarith
    refine ⟨?_, e⟩
    rw [e] at hrat
    exact mul_right_cancel₀ hh'.ne' hrat
  · have p1 := mul_pos ha hh'
    have p2 := mul_nonneg he' (add_pos hh hh').le
    exact absurd h4 (by linarith)

theorem c29_true : c29 := by
  constructor
  · intro A B D B₁ D₁ A' B' D' B₁' D₁' h h' hang hrat harea hB hD hr hB' hD' hr' hg
    obtain ⟨ea, ed⟩ := form_mag h h' hang hrat harea
    obtain ⟨t, ht, g1, b1, d1⟩ := inc_data h hB hD hr
    obtain ⟨t', ht', g1', b1', d1'⟩ := inc_data h' hB' hD' hr'
    have hS : 0 < area (pg A B D) := by
      rw [area_pg]
      exact mul_pos (mul_pos (dist_pos.2 (nd_ne h).1) (dist_pos.2 (nd_ne h).2.1)) (nd_sin h)
    rw [g1, g1', ← harea] at hg
    have e1 : (1 / t) ^ 2 = (1 / t') ^ 2 := by
      have := mul_left_cancel₀ hS.ne' hg; linarith
    have e2 : 1 / t = 1 / t' := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 e1
    rw [b1, b1', d1, d1', ea, ed, e2]
    exact ⟨rfl, rfl⟩
  · intro A B D B₁ D₁ A' B' D' B₁' D₁' h h' hang hrat harea hB hD hr hB' hD' hr' hg
    obtain ⟨ea, ed⟩ := form_mag h h' hang hrat harea
    obtain ⟨t, ht, g1, b1, d1⟩ := dim_data hB hD hr
    obtain ⟨t', ht', g1', b1', d1'⟩ := dim_data hB' hD' hr'
    have hS : 0 < area (pg A B D) := by
      rw [area_pg]
      exact mul_pos (mul_pos (dist_pos.2 (nd_ne h).1) (dist_pos.2 (nd_ne h).2.1)) (nd_sin h)
    rw [g1, g1', ← harea] at hg
    have e1 : t ^ 2 = t' ^ 2 := by
      have := mul_left_cancel₀ hS.ne' hg; linarith
    have e2 : t = t' := (pow_left_inj₀ ht.le ht'.le two_ne_zero).1 e1
    rw [b1, b1', d1, d1', ea, ed, e2]
    exact ⟨rfl, rfl⟩

private lemma alg61 {r r' d0 p p' s aF : ℝ} (hr : 0 < r) (hr' : 0 < r') (hd0 : 0 < d0) (hp : 0 < p)
    (hp' : 0 < p') (hs : 0 < s) (haF : 0 < aF)
    (h : r ^ 2 * aF / (r * d0 * p * s) = r' ^ 2 * aF / (r' * d0 * p' * s)) : r * d0 / p = r' * d0 / p' := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  rw [div_eq_div_iff hp.ne' hp'.ne']
  have h3 : (r * r' * aF * d0 * s) * (r * d0 * p' - r' * d0 * p) = 0 := by linear_combination d0 * h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (by positivity)
  · linarith

theorem c30_true : c30 := by
  intro F n V k hF _ r r' f f' D D' hr hr' hnd hnd' hang harea
  have hd0 : 0 < dist (V k) (V (k + 1)) := by
    have := dist_pos.2 (nd_ne hnd).1
    rw [dist_place hr] at this
    exact pos_of_mul_pos_right this hr.le
  rw [area_place hr, area_place hr', area_pg, area_pg, hang, dist_place hr, dist_place hr'] at harea
  rw [dist_place hr, dist_place hr']
  exact alg61 hr hr' hd0 (dist_pos.2 (nd_ne hnd).2.1) (dist_pos.2 (nd_ne hnd').2.1) (nd_sin hnd')
    (rf_area_pos hF) harea

private lemma alg62 {r r' d0 b b' e e' aF s : ℝ} (hr : 0 < r) (hr' : 0 < r') (hd0 : 0 < d0) (hb : 0 < b)
    (hb' : 0 < b') (he : 0 < e) (he' : 0 < e') (haF : 0 < aF) (hs : 0 < s)
    (h1 : r * d0 / b = r' * d0 / b') (h2 : r ^ 2 * aF / (b * e * s) = r' ^ 2 * aF / (b' * e' * s)) :
    b / e = b' / e' := by
  rw [div_eq_div_iff hb.ne' hb'.ne'] at h1
  rw [div_eq_div_iff (by positivity) (by positivity)] at h2
  rw [div_eq_div_iff he.ne' he'.ne']
  have h1' : b * r' = b' * r := mul_left_cancel₀ hd0.ne' (by linear_combination -h1)
  have h2' : r ^ 2 * b' * e' = r' ^ 2 * b * e :=
    mul_left_cancel₀ (mul_pos haF hs).ne' (by linear_combination h2)
  exact mul_left_cancel₀ (mul_pos hr hr').ne' (by linear_combination (r * e' + r' * e) * h1' + h2')

theorem c31_true : c31 := by
  intro F n V k hF _ hV r r' f f' A B D A' B' D' hr hr' h h' h1 hang h2
  rw [dist_place hr, dist_place hr'] at h1
  rw [area_place hr, area_place hr', area_pg, area_pg, hang] at h2
  exact alg62 hr hr' (dist_pos.2 hV) (dist_pos.2 (nd_ne h).1) (dist_pos.2 (nd_ne h').1)
    (dist_pos.2 (nd_ne h).2.1) (dist_pos.2 (nd_ne h').2.1) (rf_area_pos hF) (nd_sin h') h1 h2

private lemma alg63 {x y z x' y' z' s : ℝ} (hx' : 0 < x') (hy' : 0 < y') (hz' : 0 < z') (hs : 0 < s)
    (hx : 0 < x) (h1 : x / x' = z / z') (h2 : z / z' = y / y') :
    x ^ 2 / (x * y * s / 2) = x' ^ 2 / (x' * y' * s / 2) ∧ z ^ 2 / (x * y * s / 2) = z' ^ 2 / (x' * y' * s / 2) ∧
      y ^ 2 / (x * y * s / 2) = y' ^ 2 / (x' * y' * s / 2) := by
  obtain ⟨l, hl, rfl⟩ : ∃ l, 0 < l ∧ x = l * x' := ⟨x / x', div_pos hx hx', (div_mul_cancel₀ x hx'.ne').symm⟩
  rw [mul_div_cancel_right₀ _ hx'.ne'] at h1
  obtain rfl : z = l * z' := by rw [h1, div_mul_cancel₀ _ hz'.ne']
  obtain rfl : y = l * y' := by rw [h1, h2, div_mul_cancel₀ _ hy'.ne']
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_div_iff (by positivity) (by positivity)] <;> ring

theorem c32_true : c32 := by
  rintro A B C A' B' C' h h' ⟨hA, -, -, r1, r2⟩
  obtain ⟨hx, hy, hs, ha, -⟩ := tri_lc h
  obtain ⟨hx', hy', hs', ha', -⟩ := tri_lc h'
  rw [dist_comm C A, dist_comm C' A'] at r2 ⊢
  rw [ha, ha', hA]
  exact alg63 hx' hy' (dist_pos.2 (nd_ne h').2.2) hs' hx r1 r2

theorem c33_true : c33 := by
  intro A B C A' B' C' h h' _ hang
  obtain ⟨hx, hy, hs, ha, hz⟩ := tri_lc h
  obtain ⟨hx', hy', hs', ha', hz'⟩ := tri_lc h'
  have key : ∀ {x y s c z2 : ℝ}, 0 < x → 0 < y → 0 < s → z2 = x ^ 2 + y ^ 2 - 2 * x * y * c →
      (z2 - x ^ 2 - y ^ 2) / (x * y * s / 2) = -4 * c / s := by
    intro x y s c z2 hx hy hs hz
    rw [hz, div_eq_div_iff (by positivity) hs.ne']; ring
  rw [ha, ha', key hx hy hs hz, key hx' hy' hs' hz', hang]

theorem c34_true : c34 := by
  intro A B C A' B' C' h h' _ hang
  obtain ⟨hx, hy, hs, ha, hz⟩ := tri_lc h
  obtain ⟨hx', hy', hs', ha', hz'⟩ := tri_lc h'
  have key : ∀ {x y s c z2 : ℝ}, 0 < x → 0 < y → 0 < s → z2 = x ^ 2 + y ^ 2 - 2 * x * y * c →
      (x ^ 2 + y ^ 2 - z2) / (x * y * s / 2) = 4 * c / s := by
    intro x y s c z2 hx hy hs hz
    rw [hz, div_eq_div_iff (by positivity) hs.ne']; ring
  rw [ha, ha', key hx hy hs hz, key hx' hy' hs' hz', hang]

theorem c35_true : c35 := by
  intro A B C A' B' C' h h' hang
  obtain ⟨hx, hy, hs, ha, -⟩ := tri_lc h
  obtain ⟨hx', hy', hs', ha', -⟩ := tri_lc h'
  have key : ∀ {x y s : ℝ}, 0 < x → 0 < y → 0 < s → x * y / (x * y * s / 2) = 2 / s := by
    intro x y s hx hy hs
    rw [div_eq_div_iff (by positivity) hs.ne']; ring
  rw [ha, ha', key hx hy hs, key hx' hy' hs', hang]

theorem c36_true : c36 := by
  intro A B C A' B' C' h h' hang
  obtain ⟨hx, hy, hs, ha, hz⟩ := tri_lc h
  obtain ⟨hx', hy', hs', ha', hz'⟩ := tri_lc h'
  have key : ∀ {x y s c z2 : ℝ}, 0 < x → 0 < y → 0 < s → z2 = x ^ 2 + y ^ 2 - 2 * x * y * c →
      ((x + y) ^ 2 - z2) / (x * y * s / 2) = 4 * (1 + c) / s := by
    intro x y s c z2 hx hy hs hz
    rw [hz, div_eq_div_iff (by positivity) hs.ne']; ring
  rw [ha, ha', key hx hy hs hz, key hx' hy' hs' hz', hang]

theorem c37_true : c37 := by
  intro A B D E F H A' B' D' E' F' H' h1 h2 h1' h2' hθ hθ' harea hae
  rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hθ, hθ', div_self (nd_sin h2).ne',
    div_self (nd_sin h2').ne', mul_one, mul_one, hae] at harea
  exact mul_left_cancel₀ (div_pos (dist_pos.2 (nd_ne h1').1) (dist_pos.2 (nd_ne h2').1)).ne' harea

theorem c38_true : c38 := by
  intro A B D E F H A' B' D' E' F' H' h1 h2 h1' h2' hA hE harea hae
  rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hA, hE, hae] at harea
  have := mul_right_cancel₀ (div_pos (nd_sin h1') (nd_sin h2')).ne' harea
  exact mul_left_cancel₀ (div_pos (dist_pos.2 (nd_ne h1').1) (dist_pos.2 (nd_ne h2').1)).ne' this

theorem c39_true : c39 := by
  constructor
  · intro A B D E F H A' B' D' E' F' H' h1 h2 h1' h2' hθ hθ' hae hdh
    rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hae, hdh, hθ, hθ', div_self (nd_sin h2).ne',
      div_self (nd_sin h2').ne']
  · intro A B D E F H A' B' D' E' F' H' h1 h2 h1' h2' hA hE hae hdh
    rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hae, hdh, hA, hE]

theorem c40_true : c40 := by
  constructor
  · intro A B C D E F A' B' C' D' E' F' h1 h2 h1' h2' hθ hθ' hae hdh
    rw [area_tri' h1, area_tri' h2, area_tri' h1', area_tri' h2', half_div, half_div, rat3, rat3, hae, hdh,
      hθ, hθ', div_self (nd_sin h2).ne', div_self (nd_sin h2').ne']
  · intro A B C D E F A' B' C' D' E' F' h1 h2 h1' h2' hA hE hae hdh
    rw [area_tri' h1, area_tri' h2, area_tri' h1', area_tri' h2', half_div, half_div, rat3, rat3, hae, hdh,
      hA, hE]

theorem c41_true : c41 := by
  constructor
  · intro A B C G D E F H A' B' C' G' D' E' F' H' h1 h2 h1' h2' hG hH hG' hH' hθ hθ' hb hg
    rw [area_base' h1 hG, area_base' h2 hH, area_base' h1' hG', area_base' h2' hH', half_div, half_div,
      rat3, rat3, hb, hg, hθ, hθ', div_self (base_pos h2 hH).2.2.ne', div_self (base_pos h2' hH').2.2.ne']
  · intro A B C G D E F H A' B' C' G' D' E' F' H' h1 h2 h1' h2' hG hH hG' hH' hA hD hb hg
    rw [area_base' h1 hG, area_base' h2 hH, area_base' h1' hG', area_base' h2' hH', half_div, half_div,
      rat3, rat3, hb, hg, hA, hD]

theorem c42_true : c42 := by
  constructor
  · intro A B D E F H A' B' D' E' F' H' x x' h1 h2 h1' h2' hx hx' hθ hθ' hab hab' hdx
    rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hab, hab', hx_canc (dist_pos.2 (nd_ne h2).2.1).ne',
      hx_canc (dist_pos.2 (nd_ne h2').2.1).ne', hdx, hθ, hθ', div_self (nd_sin h2).ne',
      div_self (nd_sin h2').ne']
  · intro A B D E F H A' B' D' E' F' H' x x' h1 h2 h1' h2' hx hx' hA hE hab hab' hdx
    rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hab, hab', hx_canc (dist_pos.2 (nd_ne h2).2.1).ne',
      hx_canc (dist_pos.2 (nd_ne h2').2.1).ne', hdx, hA, hE]

theorem c43_true : c43 := by
  constructor
  · intro A B D E F H A' B' D' E' F' H' x x' h1 h2 h1' h2' hx hx' hθ hθ' harea hab hab'
    rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hab, hab', hx_canc (dist_pos.2 (nd_ne h2).2.1).ne',
      hx_canc (dist_pos.2 (nd_ne h2').2.1).ne', hθ, hθ', div_self (nd_sin h2).ne',
      div_self (nd_sin h2').ne', mul_one, mul_one] at harea
    exact harea
  · intro A B D E F H A' B' D' E' F' H' x x' h1 h2 h1' h2' hx hx' hA hE harea hab hab'
    rw [area_pg, area_pg, area_pg, area_pg, rat3, rat3, hab, hab', hx_canc (dist_pos.2 (nd_ne h2).2.1).ne',
      hx_canc (dist_pos.2 (nd_ne h2').2.1).ne', hA, hE] at harea
    exact mul_right_cancel₀ (div_pos (nd_sin h1') (nd_sin h2')).ne' harea

theorem c44_true : c44 := by
  constructor
  · intro A B C D E F A' B' C' D' E' F' x x' h1 h2 h1' h2' hx hx' hθ hθ' harea hab hab'
    rw [area_tri' h1, area_tri' h2, area_tri' h1', area_tri' h2', half_div, half_div, rat3, rat3, hab, hab',
      hx_canc (dist_pos.2 (nd_ne h2).2.1).ne', hx_canc (dist_pos.2 (nd_ne h2').2.1).ne', hθ, hθ',
      div_self (nd_sin h2).ne', div_self (nd_sin h2').ne', mul_one, mul_one] at harea
    exact harea
  · intro A B C D E F A' B' C' D' E' F' x x' h1 h2 h1' h2' hx hx' hA hE harea hab hab'
    rw [area_tri' h1, area_tri' h2, area_tri' h1', area_tri' h2', half_div, half_div, rat3, rat3, hab, hab',
      hx_canc (dist_pos.2 (nd_ne h2).2.1).ne', hx_canc (dist_pos.2 (nd_ne h2').2.1).ne', hA, hE] at harea
    exact mul_right_cancel₀ (div_pos (nd_sin h1') (nd_sin h2')).ne' harea

private lemma alg76 {z g T z' g' T' : ℝ} (hz : 0 < z) (hT : 0 < T) (hz' : 0 < z') (hT' : 0 < T')
    (e : T = z * g / 2) (e' : T' = z' * g' / 2) (h : z ^ 2 / T = z' ^ 2 / T') : g / z = g' / z' := by
  rw [div_eq_div_iff hT.ne' hT'.ne'] at h
  rw [div_eq_div_iff hz.ne' hz'.ne']
  have h3 : (z * z') * (g * z' - g' * z) = 0 := by
    linear_combination (-2) * h + (2 * z ^ 2) * e' - (2 * z' ^ 2) * e
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (by positivity)
  · linarith

theorem c45_true : c45 := by
  intro A B C G A' B' C' G' h h' hsf hG hp hG' hp'
  have key := (c32_true A B C A' B' C' h h' hsf).2.1
  obtain ⟨hx, hy, hs, ha, -⟩ := tri_lc h
  obtain ⟨hx', hy', hs', ha', -⟩ := tri_lc h'
  have hT : 0 < area (tri A B C) := by rw [ha]; exact div_pos (mul_pos (mul_pos hx hy) hs) two_pos
  have hT' : 0 < area (tri A' B' C') := by rw [ha']; exact div_pos (mul_pos (mul_pos hx' hy') hs') two_pos
  exact alg76 (dist_pos.2 (nd_ne h).2.2) hT (dist_pos.2 (nd_ne h').2.2) hT' (perp_area h hG hp)
    (perp_area h' hG' hp') key

private lemma alg77 {r q r' q' aF aG d1 d2 : ℝ} (hr : 0 < r) (hq : 0 < q) (hr' : 0 < r') (hq' : 0 < q')
    (haF : 0 < aF) (haG : 0 < aG) (h : r ^ 2 * aF / (q ^ 2 * aG) = r' ^ 2 * aF / (q' ^ 2 * aG)) :
    r * d1 / (q * d2) = r' * d1 / (q' * d2) := by
  rw [mul_div_mul_comm, mul_div_mul_comm, ← div_pow, ← div_pow] at h
  have e1 := mul_right_cancel₀ (div_pos haF haG).ne' h
  have e2 := (pow_left_inj₀ (div_pos hr hq).le (div_pos hr' hq').le two_ne_zero).1 e1
  rw [mul_div_mul_comm, mul_div_mul_comm, e2]

theorem c46_true : c46 := by
  intro F G n m V W k l hF hG _ _ r q r' q' f g f' g' hr hq hr' hq' h
  rw [area_place hr, area_place hq, area_place hr', area_place hq'] at h
  rw [dist_place hr, dist_place hq, dist_place hr', dist_place hq']
  exact alg77 hr hq hr' hq' (rf_area_pos hF) (rf_area_pos hG) h

theorem c47_true : c47 := by
  intro F n V k hF _ hV r r' f f' P Q S P' Q' S' hr hr' h hP h' hP' h2 h1
  rw [dist_place hr, dist_place hr'] at h1
  rw [area_place hr, area_place hr', area_pg, area_pg, hP, hP'] at h2
  exact alg62 hr hr' (dist_pos.2 hV) (dist_pos.2 (nd_ne h).1) (dist_pos.2 (nd_ne h').1)
    (dist_pos.2 (nd_ne h).2.1) (dist_pos.2 (nd_ne h').2.1) (rf_area_pos hF)
    (by rw [Real.sin_pi_div_two]; exact one_pos) h1 h2

private lemma alg79 {z g x y s z' g' x' y' : ℝ} (hz : 0 < z) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) (hz' : 0 < z') (hg' : 0 < g') (hx' : 0 < x') (hy' : 0 < y')
    (h1 : z * g = x * y * s) (h2 : z' * g' = x' * y' * s) (h : z / g = z' / g') :
    z ^ 2 / (x * y) = z' ^ 2 / (x' * y') := by
  rw [div_eq_div_iff hg.ne' hg'.ne'] at h
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact mul_left_cancel₀ hs.ne' (by linear_combination (z * z') * h - z ^ 2 * h2 + z' ^ 2 * h1)

theorem c48_true : c48 := by
  intro A B C G A' B' C' G' h h' hang hG hp hG' hp' hr
  obtain ⟨hx, hy, hs, ha, -⟩ := tri_lc h
  obtain ⟨hx', hy', hs', ha', -⟩ := tri_lc h'
  have hzg : dist B C * dist A G = dist A B * dist A C * Real.sin (∠ B' A' C') := by
    have := perp_area h hG hp; rw [ha, hang] at this; linarith
  have hzg' : dist B' C' * dist A' G' = dist A' B' * dist A' C' * Real.sin (∠ B' A' C') := by
    have := perp_area h' hG' hp'; rw [ha'] at this; linarith
  have hg : 0 < dist A G := by
    rcases (dist_nonneg (x := A) (y := G)).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, mul_zero] at hzg; nlinarith [mul_pos (mul_pos hx hy) hs']
  have hg' : 0 < dist A' G' := by
    rcases (dist_nonneg (x := A') (y := G')).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, mul_zero] at hzg'; nlinarith [mul_pos (mul_pos hx' hy') hs']
  rcases key80 h h' hang (alg79 (dist_pos.2 (nd_ne h).2.2) hg hx hy hs' (dist_pos.2 (nd_ne h').2.2) hg' hx'
    hy' hzg hzg' hr) with ⟨-, e1, e2, -⟩ | ⟨-, e1, e2, -⟩
  · exact Or.inl ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩

theorem c49_true : c49 := by
  intro A B C A' B' C' h h' hang hr
  apply key80 h h' hang
  rw [← inv_div (dist A B * dist A C) (dist B C ^ 2), ← inv_div (dist A' B' * dist A' C') (dist B' C' ^ 2), hr]

theorem c50_true : c50 := by
  intro a b c d e f a' b' c' d' e' f' ha hb hc hd he hf ha' hb' hc' hd' he' hf' h1 h2 h1' h2'
  have key : ∀ {a b c d e f : ℝ}, 0 < b → 0 < c → 0 < e → 0 < f → a / b = b / c → d / e = e / f →
      (b / e) ^ 2 = a / d * (c / f) := by
    intro a b c d e f hb hc he hf h1 h2
    rw [div_eq_div_iff hb.ne' hc.ne'] at h1
    rw [div_eq_div_iff he.ne' hf.ne'] at h2
    rw [div_pow, ← mul_div_mul_comm, sq, sq, ← h1, ← h2]
  have k := key hb hc he hf h1 h2
  have k' := key hb' hc' he' hf' h1' h2'
  constructor
  · intro had hcf
    rw [had, hcf, ← k'] at k
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 k
  · intro had hbe
    rw [hbe, k', had] at k
    exact (mul_left_cancel₀ (div_pos ha' hd').ne' k).symm

end OldestOpen.Listed.r2u03
