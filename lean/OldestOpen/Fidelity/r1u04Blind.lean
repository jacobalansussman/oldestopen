import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r1u04, blind statements

Conventions (beyond `OldestOpen.Euclid.Basic`):
- A circular segment is given by the centre `O`, the chord `AB` (with `A`, `B` on the circle) and a point `Q` on
  its arc: `seg O A B Q` is the part of the closed disk on `Q`'s side of the line `AB` (chord included).
  Similar segments (Euclid III Def. 11, as Eudemus uses it) are those admitting equal angles: `∠ A Q B` equal.
  A lune is an outer segment minus an inner segment on the same chord; its size is `area` of the difference.
- "Squaring" a figure means: there are points `P R`, constructible from the given points, with `dist P R ^ 2`
  equal to the figure's area.
- Inscribed regular polygons: `vtx O r θ n k` is the `k`-th vertex of the regular `n`-gon of circumradius `r`
  about `O`, starting at angle `θ`; `poly` is its convex hull.
- The quadratrix is put in `ℝ × ℝ`, centre of the arc at the origin, side `a`, arc from `(0,a)` to `(a,0)`;
  arcs are measured as radius times polar angle `pang`.
- Solids are in `(ℝ × ℝ) × ℝ` with Lebesgue measure; disks in `ℝ × ℝ` are written with the Euclidean formula.
- Areas of a square figure "in feet" are plain reals; musical intervals are ratios in `ℚ`.
-/

namespace OldestOpen.Listed.r1u04.Blind

open EuclideanGeometry OldestOpen.Euclid Real

/-- Segment of the circle centred `O` through `A`, cut off by chord `AB`, on the side of `Q`. -/
def seg (O A B Q : Pt) : Set Pt := {x | dist x O ≤ dist A O ∧ (line[ℝ, A, B]).WSameSide x Q}

/-- `A`, `B`, `Q` are three distinct points of the circle centred `O`. -/
def OnArc (O A B Q : Pt) : Prop :=
  dist B O = dist A O ∧ dist Q O = dist A O ∧ A ≠ B ∧ Q ≠ A ∧ Q ≠ B

/-- Squaring: a square constructible from `S` equal to the region `F`. -/
def Squarable (S : Set Pt) (F : Set Pt) : Prop :=
  ∃ P R : Pt, Constructible S P ∧ Constructible S R ∧ dist P R ^ 2 = area F

/-- The circle is squared (Alexander's report of the lune argument): every circle can be squared. -/
def c01 : Prop := ∀ O A : Pt, Squarable {O, A} (Metric.closedBall O (dist A O))

/-- Similar segments are as the squares on their bases; circles are as the squares on their diameters. -/
def c02 : Prop :=
  (∀ O A B Q O' A' B' Q' : Pt, OnArc O A B Q → OnArc O' A' B' Q' → ∠ A Q B = ∠ A' Q' B' →
      area (seg O A B Q) / area (seg O' A' B' Q') = dist A B ^ 2 / dist A' B' ^ 2) ∧
  (∀ (O O' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
      area (Metric.closedBall O r) / area (Metric.closedBall O' r') = (2 * r) ^ 2 / (2 * r') ^ 2)

/-- Segments that are the same part of their circles admit equal angles; the angle in a semicircle is right;
greater segments have smaller angles and lesser segments greater ones, by as much as the segment is greater or
less. -/
def c03 : Prop :=
  (∀ O A B Q O' A' B' Q' : Pt, OnArc O A B Q → OnArc O' A' B' Q' →
      area (seg O A B Q) / area (Metric.closedBall O (dist A O)) =
        area (seg O' A' B' Q') / area (Metric.closedBall O' (dist A' O')) → ∠ A Q B = ∠ A' Q' B') ∧
  (∀ O A B Q : Pt, OnArc O A B Q → O ∈ line[ℝ, A, B] → ∠ A Q B = π / 2) ∧
  (∀ O A B Q : Pt, OnArc O A B Q →
      area (Metric.closedBall O (dist A O)) / 2 < area (seg O A B Q) → ∠ A Q B < π / 2) ∧
  (∀ O A B Q : Pt, OnArc O A B Q →
      area (seg O A B Q) < area (Metric.closedBall O (dist A O)) / 2 → π / 2 < ∠ A Q B) ∧
  (∀ O A B Q O' A' B' Q' : Pt, OnArc O A B Q → OnArc O' A' B' Q' →
      area (seg O A B Q) / area (Metric.closedBall O (dist A O)) <
        area (seg O' A' B' Q') / area (Metric.closedBall O' (dist A' O')) → ∠ A' Q' B' < ∠ A Q B)

/-- Lune on the semicircle: about the isosceles right triangle `ACB` the semicircle on `AB`, and on `AB` a
segment similar to those cut off by `AC`, `CB`; the lune equals the triangle and so is squared. -/
def c04 : Prop :=
  ∀ A B C O' Q' : Pt, A ≠ B → dist C A = dist C B → ∠ A C B = π / 2 →
    OnArc O' A B Q' → (line[ℝ, A, B]).SSameSide Q' C →
    (∃ X, OnArc (midpoint ℝ A B) A C X ∧ (line[ℝ, A, C]).SOppSide X B ∧ ∠ A Q' B = ∠ A X C) →
    area (seg (midpoint ℝ A B) A B C \ seg O' A B Q') = area (convexHull ℝ {A, B, C}) ∧
    Squarable {A, B, C} (seg (midpoint ℝ A B) A B C \ seg O' A B Q')

/-- Lune with outer arc greater than a semicircle: trapezium `BACD` with `BA = AC = CD`, `AC ∥ BD`,
`BD² = 3·BA²`, inscribed in a circle; on `BD` a segment similar to those cut off by the equal sides.
The lune equals the trapezium. -/
def c05 : Prop :=
  ∀ B A C D O O' Q' : Pt, B ≠ A → dist B A = dist A C → dist A C = dist C D →
    dist B D ^ 2 = 3 * dist B A ^ 2 → (line[ℝ, A, C]).Parallel (line[ℝ, B, D]) →
    dist A O = dist B O → dist C O = dist B O → dist D O = dist B O →
    OnArc O' B D Q' → (line[ℝ, B, D]).SSameSide Q' A →
    (∃ X, OnArc O B A X ∧ (line[ℝ, B, A]).SOppSide X D ∧ ∠ B Q' D = ∠ B X A) →
    area (seg O B D A \ seg O' B D Q') = area (convexHull ℝ {B, A, C, D})

/-- Configuration of the third lune: circle on diameter `AB`, centre `K`; `C` the midpoint of `KB`; `Z` on the
perpendicular bisector of `KB`, with `E` on the circle, `B, Z, E` in line (`EZ` verging to `B`) and
`EZ² = 3/2 · KB²`; `EH ∥ AB` with `H` on `KZ` produced. -/
def Cfg6 (A B K E Z H : Pt) : Prop :=
  A ≠ B ∧ K = midpoint ℝ A B ∧ dist E K = dist B K ∧ dist Z K = dist Z B ∧ Sbtw ℝ B Z E ∧
  dist E Z ^ 2 = 3 / 2 * dist B K ^ 2 ∧ E ≠ H ∧ (line[ℝ, E, H]).Parallel (line[ℝ, A, B]) ∧ Sbtw ℝ K Z H

/-- The lune whose outer arc is `EKBH` and inner arc `EZH` equals the three triangles `BZH`, `BZK`, `EKZ`. -/
def c06 : Prop :=
  ∀ A B K E Z H Λ Ω : Pt, Cfg6 A B K E Z H →
    dist K Λ = dist E Λ → dist B Λ = dist E Λ → dist H Λ = dist E Λ →
    dist Z Ω = dist E Ω → dist H Ω = dist E Ω →
    area (seg Λ E H K \ seg Ω E H Z) =
      area (convexHull ℝ {B, Z, H}) + area (convexHull ℝ {B, Z, K}) + area (convexHull ℝ {E, K, Z})

/-- In that figure `EK² > 2·KZ²`, `EZ² > EK² + KZ²`, so `∠EKH` is obtuse and the outer segment is less than a
semicircle. -/
def c07 : Prop :=
  ∀ A B K E Z H Λ : Pt, Cfg6 A B K E Z H →
    dist K Λ = dist E Λ → dist B Λ = dist E Λ → dist H Λ = dist E Λ →
    2 * dist K Z ^ 2 < dist E K ^ 2 ∧ dist E K ^ 2 + dist K Z ^ 2 < dist E Z ^ 2 ∧
    π / 2 < ∠ E K H ∧ area (seg Λ E H K) < area (Metric.closedBall Λ (dist E Λ)) / 2

/-- Every lune can be squared. -/
def c08 : Prop :=
  ∀ O₁ O₂ A B Q₁ Q₂ : Pt, OnArc O₁ A B Q₁ → OnArc O₂ A B Q₂ → (line[ℝ, A, B]).SSameSide Q₁ Q₂ →
    seg O₂ A B Q₂ ⊆ seg O₁ A B Q₁ →
    Squarable {A, B, Q₁, Q₂} (seg O₁ A B Q₁ \ seg O₂ A B Q₂)

/-- Concentric circles about `K`, outer diameter six times the inner in square; regular hexagon `P` in the inner
circle; `H, Θ, I` where `KP₀, KP₁, KP₂` produced meet the outer circle; on `HI` a segment similar to that cut off
by `HΘ`. Then the lune `HΘI` with the inner circle equals triangle `HΘI` with the hexagon. -/
def c09 : Prop :=
  ∀ (K : Pt) (r R : ℝ) (P : Fin 6 → Pt) (O' Q' : Pt), 0 < r → 0 < R → (2 * R) ^ 2 = 6 * (2 * r) ^ 2 →
    Function.Injective P → (∀ i, dist (P i) K = r) → (∀ i, dist (P i) (P (i + 1)) = r) →
    let H := K + (R / r) • (P 0 - K)
    let Θ := K + (R / r) • (P 1 - K)
    let I := K + (R / r) • (P 2 - K)
    OnArc O' H I Q' → (line[ℝ, H, I]).SSameSide Q' Θ →
    (∃ X, OnArc K H Θ X ∧ (line[ℝ, H, Θ]).SOppSide X K ∧ ∠ H Q' I = ∠ H X Θ) →
    area (seg K H I Θ \ seg O' H I Q') + area (Metric.closedBall K r) =
      area (convexHull ℝ {H, Θ, I}) + area (convexHull ℝ (Set.range P))

/-- Gnomons (reading: odd gnomons about the unit, even ones apart from it): placed about the one the figure is
always a square, i.e. of one form; placed apart, an oblong `n(n+1)` whose side-ratio is always different. -/
def c10 : Prop :=
  (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2) ∧
  (∀ n : ℕ, ∑ i ∈ Finset.range n, 2 * (i + 1) = n * (n + 1)) ∧
  Function.Injective (fun n : ℕ => ((n : ℚ) + 2) / ((n : ℚ) + 1))

/-- Only the triangle (six times), square (four) and hexagon (three) fill the place about a point; copies of any
other regular polygon fall short of or exceed four right angles. Angles in right angles. -/
def c11 : Prop :=
  ∀ n k : ℕ, 3 ≤ n →
    ((k : ℚ) * (2 * ((n : ℚ) - 2) / n) = 4 ↔ (n = 3 ∧ k = 6) ∨ (n = 4 ∧ k = 4) ∨ (n = 6 ∧ k = 3))

/-- Every triangle has its interior angles equal to two right angles. -/
def c12 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → ∠ b a c + ∠ a b c + ∠ a c b = π

/-- Two mean proportionals in continued proportion between a line and its double double the cube. -/
def c15 : Prop :=
  ∀ a x y : ℝ, 0 < a → 0 < x → 0 < y → a / x = x / y → x / y = y / (2 * a) → x ^ 3 = 2 * a ^ 3

/-- `k`-th vertex of the regular `n`-gon inscribed in the circle of radius `r` about `O`. -/
noncomputable def vtx (O : Pt) (r θ : ℝ) (n k : ℕ) : Pt :=
  O + !₂[r * Real.cos (θ + 2 * π * k / n), r * Real.sin (θ + 2 * π * k / n)]

/-- The inscribed regular `n`-gon as a region. -/
noncomputable def poly (O : Pt) (r θ : ℝ) (n : ℕ) : Set Pt := convexHull ℝ (Set.range (vtx O r θ n))

/-- Doubling step: the point of the arc over each side of the inscribed regular `n`-gon, cut by the
perpendicular from the side's midpoint (equivalently, apex on the circumference of an isosceles triangle on the
side), is a vertex of the regular `2n`-gon, the old vertices being the others. -/
def DoublingStep (n : ℕ) : Prop :=
  ∀ (O : Pt) (r θ : ℝ) (k : ℕ) (X : Pt), 0 < r → dist X O = r →
    dist X (vtx O r θ n k) = dist X (vtx O r θ n (k + 1)) →
    (line[ℝ, vtx O r θ n k, vtx O r θ n (k + 1)]).SOppSide X O →
    X = vtx O r θ (2 * n) (2 * k + 1) ∧ vtx O r θ n k = vtx O r θ (2 * n) (2 * k)

/-- Antiphon: from the inscribed square, bisecting sides and erecting perpendiculars to the arc gives the octagon,
then the 16-gon, and so on. -/
def c16 : Prop := ∀ j : ℕ, DoublingStep (4 * 2 ^ j)

/-- From the inscribed equilateral triangle, isosceles triangles with apex on the circumference, and so on. -/
def c17 : Prop := ∀ j : ℕ, DoublingStep (3 * 2 ^ j)

/-- Some polygon of the doubling sequence from the square coincides with (equals) the circle. -/
def c18 : Prop :=
  ∀ (O : Pt) (r θ : ℝ), 0 < r → ∃ j : ℕ, area (poly O r θ (4 * 2 ^ j)) = area (Metric.closedBall O r)

/-- Some polygon of the doubling sequence from the triangle coincides with the circle. -/
def c19 : Prop :=
  ∀ (O : Pt) (r θ : ℝ), 0 < r → ∃ j : ℕ, area (poly O r θ (3 * 2 ^ j)) = area (Metric.closedBall O r)

/-- A square equal to any rectilinear figure (a finite union of triangles) can be constructed. -/
def c20 : Prop :=
  ∀ (m : ℕ) (a b c : Fin m → Pt),
    Squarable (Set.range a ∪ Set.range b ∪ Set.range c) (⋃ i, convexHull ℝ {a i, b i, c i})

/-- Hence a square equal to the circle is constructed. -/
def c21 : Prop := ∀ O A : Pt, Squarable {O, A} (Metric.closedBall O (dist A O))

/-- The cutting never uses up the space between chord and arc: every polygon of the sequence is less than the
circle. -/
def c22 : Prop :=
  ∀ (O : Pt) (r θ : ℝ), 0 < r → ∀ j : ℕ, area (poly O r θ (4 * 2 ^ j)) < area (Metric.closedBall O r)

/-- The quadratrix of side `a`, by its generation: the point where, at the same time `t ∈ [0,1)`, the radius
turning uniformly from the vertical to the horizontal meets the side descending uniformly from height `a`. -/
def quadratrix (a : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t ∈ Set.Ico (0 : ℝ) 1, ∃ ρ > 0,
    p = (ρ * Real.cos (π / 2 * (1 - t)), ρ * Real.sin (π / 2 * (1 - t))) ∧ p.2 = a * (1 - t)}

/-- Polar angle of a point of the first quadrant, from the horizontal side. -/
noncomputable def pang (p : ℝ × ℝ) : ℝ := Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))

/-- For a point `Z` of the quadratrix on the radius `AZE`: whole arc : arc `ED` = side `BA` : ordinate `ZΘ`. -/
def c23 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ p ∈ quadratrix a, (a * (π / 2)) / (a * pang p) = a / p.2

/-- If the quadratrix meets the base at `Θ`, arc `DEB` : side `BC` = `BC` : `CΘ`. -/
def c24 : Prop :=
  ∀ a x : ℝ, 0 < a → ((x, 0) : ℝ × ℝ) ∈ closure (quadratrix a) → (a * (π / 2)) / a = a / x

/-- The third proportional to `ΘC`, `CB` equals the quadrant, four times it the circumference; perimeter times
radius is twice the circle, whence a square equal to the circle. -/
def c25 : Prop :=
  (∀ a x : ℝ, 0 < a → ((x, 0) : ℝ × ℝ) ∈ closure (quadratrix a) →
      a ^ 2 / x = a * (π / 2) ∧ 4 * (a ^ 2 / x) = 2 * π * a) ∧
  (∀ a : ℝ, 0 < a → (2 * π * a) * a = 2 * area (Metric.closedBall (0 : Pt) a)) ∧
  (∀ (a : ℝ) (O R P : Pt), 0 < a → dist R O = a → dist P O = 2 * π * a →
      Squarable {O, R, P} (Metric.closedBall O a))

/-- To cut an angle in a given ratio: with `A` on the quadratrix, divide its ordinate at `Z`, take `D` on the curve
at the height of `Z`; then `∠ABD : ∠DBC = AZ : ZE`. -/
def c27 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ A ∈ quadratrix a, ∀ D ∈ quadratrix a, ∀ z : ℝ, 0 < z → z < A.2 → D.2 = z →
    (pang A - pang D) / pang D = (A.2 - z) / z

/-- Octave = five tones and two dieses, fifth = three tones and a diesis, fourth = two tones and a diesis
(fourth 4:3, fifth 3:2, octave 2:1, tone 9:8 the excess of fifth over fourth). -/
def c28 : Prop :=
  (3 / 2 : ℚ) = 4 / 3 * (9 / 8) ∧ (2 : ℚ) = 4 / 3 * (3 / 2) ∧
  ∃ d : ℚ, (9 / 8 : ℚ) ^ 5 * d ^ 2 = 2 ∧ (9 / 8 : ℚ) ^ 3 * d = 3 / 2 ∧ (9 / 8 : ℚ) ^ 2 * d = 4 / 3

/-- Within the decad, seven alone neither generates nor is generated by another number except the unit. -/
def c29 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10 →
    ((¬ ∃ k, 2 ≤ k ∧ n * k ≤ 10) ∧ (¬ ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a * b = n) ↔ n = 7)

/-- A square `ABCD`. -/
def IsSq (A B C D : Pt) : Prop :=
  A ≠ B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
  ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2 ∧ ∠ D A B = π / 2

/-- A square has four equal sides and equal lines through the middle; it may be larger or smaller. -/
def c31 : Prop :=
  (∀ A B C D : Pt, IsSq A B C D →
      dist (midpoint ℝ A B) (midpoint ℝ C D) = dist (midpoint ℝ B C) (midpoint ℝ D A)) ∧
  (∀ s : ℝ, 0 < s → ∃ A B C D : Pt, IsSq A B C D ∧ dist A B = s)

/-- The boy: the side of the double square is double the side. -/
def c32 : Prop := ∀ s t : ℝ, 0 < s → 0 < t → t ^ 2 = 2 * s ^ 2 → t = 2 * s

/-- The eight-foot square is double the four-foot and half the sixteen-foot; its side is between 2 and 4. -/
def c33 : Prop := ∀ t : ℝ, 0 < t → t ^ 2 = 8 → (8 : ℝ) = 2 * 4 ∧ (8 : ℝ) = 16 / 2 ∧ 2 < t ∧ t < 4

/-- The square on the diagonal is double the square. -/
def c34 : Prop := ∀ A B C D : Pt, IsSq A B C D → dist A C ^ 2 = 2 * area (convexHull ℝ {A, B, C, D})

/-- Cone (or pyramid) over base `B` in the plane `z = 0` with apex above `v` at height `h`. -/
def coneOver (B : Set (ℝ × ℝ)) (v : ℝ × ℝ) (h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {q | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ B, q = ((1 - t) • b + t • v, t * h)}

/-- Euclidean disk in `ℝ × ℝ`. -/
def disk (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {p | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2}

/-- A cone is a third of the cylinder with the same base and equal height. -/
def c35 : Prop :=
  ∀ (c v : ℝ × ℝ) (r h : ℝ), 0 < r → 0 < h →
    (MeasureTheory.volume (coneOver (disk c r) v h)).toReal =
      (MeasureTheory.volume (disk c r ×ˢ Set.Icc (0 : ℝ) h)).toReal / 3

/-- A pyramid is a third of the prism with the same base and equal height. -/
def c36 : Prop :=
  ∀ (m : ℕ) (f : Fin m → ℝ × ℝ) (v : ℝ × ℝ) (h : ℝ), 0 < h →
    (MeasureTheory.volume (coneOver (convexHull ℝ (Set.range f)) v h)).toReal =
      (MeasureTheory.volume (convexHull ℝ (Set.range f) ×ˢ Set.Icc (0 : ℝ) h)).toReal / 3

/-- Theodorus: the sides of the 3- and 5-foot squares are incommensurable with the foot, and so each in turn up
to the 17-foot. -/
def c38 : Prop :=
  Irrational (Real.sqrt 3) ∧ Irrational (Real.sqrt 5) ∧
  ∀ n : ℕ, 3 ≤ n → n ≤ 17 → ¬ IsSquare n → Irrational (Real.sqrt n)

/-- Every number is either square (equal times equal) or oblong (not so, but greater times less). -/
def c39 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ k, n = k * k) ∨ ((¬ ∃ k, n = k * k) ∧ ∃ a b, b < a ∧ n = a * b)

/-- Lines squaring an oblong number ("powers") are incommensurable in length with those squaring a square number
("lengths"), but commensurable in their squares. -/
def c40 : Prop :=
  ∀ n m : ℕ, 0 < m → IsSquare m → ¬ IsSquare n →
    Irrational (Real.sqrt n / Real.sqrt m) ∧ ∃ q : ℚ, Real.sqrt n ^ 2 / Real.sqrt m ^ 2 = q

/-- The same for solids: sides of cubes of non-cube numbers are incommensurable with those of cube numbers, but
commensurable in the cubes. -/
def c41 : Prop :=
  ∀ n m : ℕ, 0 < m → (∃ k, m = k ^ 3) → (¬ ∃ k, n = k ^ 3) →
    Irrational ((n : ℝ) ^ (1 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) ∧
    ∃ q : ℚ, ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 / ((m : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = q

/-- Elements X.9: lines are commensurable in length iff their squares are as a square number to a square number. -/
def c42 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    ((∃ q : ℚ, a / b = q) ↔ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ a ^ 2 / b ^ 2 = (m : ℝ) ^ 2 / (n : ℝ) ^ 2)

/-- Theodorus: the 3- and 5-foot cases. -/
def c46 : Prop := Irrational (Real.sqrt 3) ∧ Irrational (Real.sqrt 5)

/-- Theodorus: each non-square case in turn up to seventeen feet. -/
def c47 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 17 → ¬ IsSquare n → Irrational (Real.sqrt n)

/-- The powers are infinite in number. -/
def c48 : Prop := {n : ℕ | Irrational (Real.sqrt n)}.Infinite

/-- Square and oblong numbers (Theaetetus 147e–148a). -/
def c49 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ k, n = k * k) ∨ ((¬ ∃ k, n = k * k) ∧ ∃ a b, b < a ∧ n = a * b)

/-- Lengths and powers (Theaetetus 148a–b). -/
def c50 : Prop :=
  ∀ n m : ℕ, 0 < m → IsSquare m → ¬ IsSquare n →
    Irrational (Real.sqrt n / Real.sqrt m) ∧ ∃ q : ℚ, Real.sqrt n ^ 2 / Real.sqrt m ^ 2 = q

end OldestOpen.Listed.r1u04.Blind
