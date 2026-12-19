import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u52, independent statements (blind)

Hero, *De mensuris*, *Geometrica*, *Stereometrica*.

Conventions not fixed by the rules:
* Plane is `Pt`, space is `E3 := EuclideanSpace ℝ (Fin 3)`. Areas are Lebesgue measure (`area`, `vol`);
  lengths of curves (a circle's circumference) are `μH[1]` of the actual curve, surfaces in space `μH[2]`.
* A circle of radius `r` is `Metric.sphere o r`, its disc `Metric.closedBall o r`; diameter `2 r`.
* A figure is "inscribed" in a convex polygon when its disc lies in the polygon and touches (meets) every side.
  A circle is "circumscribed" about a triangle when it passes through the three vertices.
* `ht a b c` is the height from `a` onto the line `b c`.
* A rectangle `a b c d` has corner `a`, neighbours `b`, `d`, opposite corner `c`.
* A regular `n`-gon inscribed in the circle `(c, R)` has vertices `c + R cos(2πk/n) u + R sin(2πk/n) v` for an
  orthonormal pair `u, v` (general up to congruence); its side is the distance of consecutive vertices.
* A circular segment is `{p ∈ disc | ⟪p - o, u⟫ ≥ t}` (unit `u`, `-r < t < r`): base `2√(r²-t²)`, height `r - t`.
* Cylinders and cones are right circular (axis unit vector `u` through the centre `o` of the base).
* c01: the field is taken as a disc; the rule (a third of the diameter times the circumference) is stated for
  every disc, since the stated perimeter 540 and diameter 180 cannot both hold for a circle.
* c07: only the arithmetic of the units is stated (1 modius = 40 litra = 200 fathoms ⇒ 5 fathoms per litron).
* c18: "in numbers" (Greek arithmetic): no isosceles right triangle with whole-number sides.
* c28: the fraction of twice the height is read as 1/13 (Greek ιγ΄, OCR "y΄"), which fits Makarios's 13/15 rule;
  the editor's footnote is unclear.
* c46: "length" of the column is its axial length (height of the frustum).
* c50: the rule for the segment ("multiply all together") is too vague to state; only the sphere clause is stated.
* c51/c55: "length, breadth, depth" of any figure are its widths along three perpendicular directions.
* c57: the specific sphere of diameter 20 (stated answer 4190 1/3 1/7).
* c60: the text takes the decagon side as half the pentagon side (12 → 6) and the hexagon side as the radius;
  these clauses are stated; the approximate root 10 1/3 1/15 is not.
* c61: a "parallelepiped with the same base" as a pyramid on any figure is read as the prism over that base.
-/

namespace OldestOpen.Listed.r3u52.Blind

open Real EuclideanGeometry OldestOpen.Euclid MeasureTheory RealInnerProductSpace

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def vol (s : Set E3) : ℝ := (volume s).toReal
def len (s : Set Pt) : ℝ := (Measure.hausdorffMeasure 1 s).toReal
def len3 (s : Set E3) : ℝ := (Measure.hausdorffMeasure 1 s).toReal
def surf (s : Set E3) : ℝ := (Measure.hausdorffMeasure 2 s).toReal

def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]
def tri (a b c : Pt) : Set Pt := convexHull ℝ {a, b, c}
def quad (a b c d : Pt) : Set Pt := convexHull ℝ {a, b, c, d}
/-- Height from `a` onto the line `b c`. -/
def ht (a b c : Pt) : ℝ := Metric.infDist a ((line[ℝ, b, c] : AffineSubspace ℝ Pt) : Set Pt)

def Equi (a b c : Pt) : Prop := dist a b = dist b c ∧ dist b c = dist c a
def Scal (a b c : Pt) : Prop := dist a b ≠ dist b c ∧ dist b c ≠ dist c a ∧ dist c a ≠ dist a b
def Isos (a b c : Pt) : Prop := ¬ Equi a b c ∧ ¬ Scal a b c
def Acute (a b c : Pt) : Prop := ∠ b a c < π / 2 ∧ ∠ a b c < π / 2 ∧ ∠ a c b < π / 2
def Right (a b c : Pt) : Prop := ∠ b a c = π / 2 ∨ ∠ a b c = π / 2 ∨ ∠ a c b = π / 2
def Obtuse (a b c : Pt) : Prop := π / 2 < ∠ b a c ∨ π / 2 < ∠ a b c ∨ π / 2 < ∠ a c b

def IsRect (a b c d : Pt) : Prop := a ≠ b ∧ a ≠ d ∧ ⟪b - a, d - a⟫ = 0 ∧ c - b = d - a
def IsSq (a b c d : Pt) : Prop := IsRect a b c d ∧ dist a b = dist a d

/-- The circle `(o, r)` is inscribed in the quadrilateral `a b c d`. -/
def InscQ (a b c d o : Pt) (r : ℝ) : Prop :=
  0 < r ∧ Metric.closedBall o r ⊆ quad a b c d ∧ (segment ℝ a b ∩ Metric.sphere o r).Nonempty ∧
    (segment ℝ b c ∩ Metric.sphere o r).Nonempty ∧ (segment ℝ c d ∩ Metric.sphere o r).Nonempty ∧
    (segment ℝ d a ∩ Metric.sphere o r).Nonempty

/-- The circle `(o, r)` is inscribed in the triangle `a b c`. -/
def InscT (a b c o : Pt) (r : ℝ) : Prop :=
  0 < r ∧ Metric.closedBall o r ⊆ tri a b c ∧ (segment ℝ a b ∩ Metric.sphere o r).Nonempty ∧
    (segment ℝ b c ∩ Metric.sphere o r).Nonempty ∧ (segment ℝ c a ∩ Metric.sphere o r).Nonempty

def ON (u v : Pt) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0

/-- Vertex `k` of the regular `n`-gon inscribed in the circle `(c, R)`. -/
def vtx (c u v : Pt) (R : ℝ) (n k : ℕ) : Pt :=
  c + (R * Real.cos (2 * π * k / n)) • u + (R * Real.sin (2 * π * k / n)) • v
def side (c u v : Pt) (R : ℝ) (n : ℕ) : ℝ := dist (vtx c u v R n 0) (vtx c u v R n 1)
def poly (c u v : Pt) (R : ℝ) (n : ℕ) : Set Pt := convexHull ℝ (Set.range fun k : Fin n => vtx c u v R n k)

/-- Regular `n`-gons have area `q · side²`. -/
def PolyRule (n : ℕ) (q : ℝ) : Prop :=
  ∀ c u v : Pt, ∀ R : ℝ, ON u v → 0 < R → area (poly c u v R n) = q * side c u v R n ^ 2

/-- Circular segment. -/
def seg (o u : Pt) (r t : ℝ) : Set Pt := {p ∈ Metric.closedBall o r | t ≤ ⟪p - o, u⟫}

/-- c01: area of the round field = a third of the diameter times the circumference. -/
def c01 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r → area (Metric.closedBall o r) = 2 * r / 3 * len (Metric.sphere o r)

/-- c02: a square with two triangles on it is measured as the square and the triangles separately. -/
def c02 : Prop :=
  ∀ a b c d p₁ q₁ r₁ p₂ q₂ r₂ : Pt, IsSq a b c d → Tri p₁ q₁ r₁ → Tri p₂ q₂ r₂ →
    Disjoint (interior (quad a b c d)) (interior (tri p₁ q₁ r₁)) →
    Disjoint (interior (quad a b c d)) (interior (tri p₂ q₂ r₂)) →
    Disjoint (interior (tri p₁ q₁ r₁)) (interior (tri p₂ q₂ r₂)) →
    area (quad a b c d ∪ tri p₁ q₁ r₁ ∪ tri p₂ q₂ r₂) =
      area (quad a b c d) + area (tri p₁ q₁ r₁) + area (tri p₂ q₂ r₂)

/-- c03: any two sides of a triangle, taken in any way, exceed the third. -/
def c03 : Prop :=
  ∀ a b c : Pt, Tri a b c →
    dist a c < dist a b + dist b c ∧ dist b a < dist b c + dist c a ∧ dist c b < dist c a + dist a b

/-- c04: Pythagoras. -/
def c04 : Prop :=
  ∀ a b c : Pt, Tri a b c → ∠ a b c = π / 2 → dist a b ^ 2 + dist b c ^ 2 = dist a c ^ 2

/-- c05: circumference = 3 1/7 diameters. -/
def c05 : Prop := ∀ (o : Pt) (r : ℝ), 0 < r → len (Metric.sphere o r) = (3 + 1 / 7) * (2 * r)

/-- c06: 11 squares on the diameter = 14 circles. -/
def c06 : Prop := ∀ (o : Pt) (r : ℝ), 0 < r → 11 * (2 * r) ^ 2 = 14 * area (Metric.closedBall o r)

/-- c07: 1 modius = 40 litra and = 200 fathoms, so each litron is 5 fathoms. -/
def c07 : Prop := ∀ m l f : ℚ, 0 < f → m = 40 * l → m = 200 * f → l = 5 * f

/-- c08: Pythagoras (again). -/
def c08 : Prop :=
  ∀ a b c : Pt, Tri a b c → ∠ a b c = π / 2 → dist a b ^ 2 + dist b c ^ 2 = dist a c ^ 2

/-- c09: Pythagoras's method from an odd number. -/
def c09 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → n ^ 2 + ((n ^ 2 - 1) / 2) ^ 2 = ((n ^ 2 - 1) / 2 + 1) ^ 2

/-- c10: Plato's method from an even number (other leg `(n/2)² - 1`, hypotenuse that plus 2). -/
def c10 : Prop :=
  ∀ n : ℕ, Even n → 2 < n → n ^ 2 + ((n / 2) ^ 2 - 1) ^ 2 = ((n / 2) ^ 2 - 1 + 2) ^ 2

/-- c11: equilateral triangle area = side² (1/3 + 1/10). -/
def c11 : Prop :=
  ∀ a b c : Pt, Tri a b c → Equi a b c → area (tri a b c) = dist b c ^ 2 * (1 / 3 + 1 / 10)

/-- c12: height of an equilateral triangle = side less its tenth and thirtieth. -/
def c12 : Prop :=
  ∀ a b c : Pt, Tri a b c → Equi a b c → ht a b c = dist b c - dist b c / 10 - dist b c / 30

/-- c13: the 13-14-15 triangle has the same area whichever side is the base. -/
def c13 : Prop :=
  ∀ a b c : Pt, Tri a b c → dist b c = 13 → dist c a = 14 → dist a b = 15 →
    1 / 2 * dist b c * ht a b c = area (tri a b c) ∧ 1 / 2 * dist c a * ht b c a = area (tri a b c) ∧
    1 / 2 * dist a b * ht c a b = area (tri a b c)

/-- c14: scalene acute: squares about an angle exceed the third; scalene obtuse (about the obtuse angle): less. -/
def c14 : Prop :=
  (∀ a b c : Pt, Tri a b c → Scal a b c → Acute a b c → dist a c ^ 2 < dist a b ^ 2 + dist b c ^ 2) ∧
  (∀ a b c : Pt, Tri a b c → Scal a b c → π / 2 < ∠ a b c → dist a b ^ 2 + dist b c ^ 2 < dist a c ^ 2)

/-- c15: Heron's formula holds for every triangle (equilateral, isosceles, scalene, right). -/
def c15 : Prop :=
  ∀ a b c : Pt, Tri a b c →
    let x := dist b c; let y := dist c a; let z := dist a b; let s := (x + y + z) / 2
    area (tri a b c) = √(s * (s - x) * (s - y) * (s - z))

/-- c16: Elements II.12. -/
def c16 : Prop :=
  ∀ a b c d : Pt, Tri a b c → π / 2 < ∠ a b c → d ∈ line[ℝ, b, c] → ⟪a - d, c - b⟫ = 0 →
    Sbtw ℝ d b c ∧ dist a c ^ 2 = dist a b ^ 2 + dist b c ^ 2 + 2 * (dist b c * dist b d)

/-- c17: seven kinds of triangles. -/
def c17 : Prop :=
  (∀ a b c : Pt, Tri a b c →
    (Equi a b c ∧ Acute a b c) ∨ (Isos a b c ∧ (Right a b c ∨ Obtuse a b c ∨ Acute a b c)) ∨
      (Scal a b c ∧ (Right a b c ∨ Obtuse a b c ∨ Acute a b c))) ∧
  (∃ a b c : Pt, Tri a b c ∧ Equi a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Isos a b c ∧ Right a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Isos a b c ∧ Obtuse a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Isos a b c ∧ Acute a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Scal a b c ∧ Right a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Scal a b c ∧ Obtuse a b c) ∧
  (∃ a b c : Pt, Tri a b c ∧ Scal a b c ∧ Acute a b c)

/-- c18: no square number is double a square number; no isosceles right triangle in numbers. -/
def c18 : Prop :=
  (¬ ∃ a b : ℕ, 0 < b ∧ a ^ 2 = 2 * b ^ 2) ∧ (¬ ∃ a c : ℕ, 0 < a ∧ a ^ 2 + a ^ 2 = c ^ 2)

/-- c19: the isosceles triangle (10, 10, 12), cut along its height, gives two right triangles (6, 8, 10), and
equals two such right triangles. -/
def c19 : Prop :=
  ∀ a b c d : Pt, Tri a b c → dist a b = 10 → dist a c = 10 → dist b c = 12 → d ∈ line[ℝ, b, c] →
    ⟪a - d, c - b⟫ = 0 →
    (dist b d = 6 ∧ dist c d = 6 ∧ dist a d = 8 ∧ ∠ a d b = π / 2 ∧ ∠ a d c = π / 2) ∧
    area (tri a b c) = area (tri a b d) + area (tri a d c) ∧
    ∀ p q r p' q' r' : Pt, dist p q = 6 → dist q r = 8 → dist p r = 10 →
      dist p' q' = 6 → dist q' r' = 8 → dist p' r' = 10 →
      area (tri a b c) = area (tri p q r) + area (tri p' q' r')

/-- c20: the obtuse isosceles triangles (5, 5, 8) equal the acute ones (5, 5, 6). -/
def c20 : Prop :=
  ∀ a b c p q r : Pt, dist a b = 5 → dist a c = 5 → dist b c = 8 →
    dist p q = 5 → dist p r = 5 → dist q r = 6 →
    π / 2 < ∠ b a c ∧ Acute p q r ∧ area (tri a b c) = area (tri p q r)

/-- c21: a parallelogram measured whole or divided into pieces gives the same area. -/
def c21 : Prop :=
  ∀ (a b c d : Pt) (n : ℕ) (P : Fin n → Finset Pt), Tri a b d → c - b = d - a →
    (Pairwise fun i j => Disjoint (interior (convexHull ℝ (P i : Set Pt)))
      (interior (convexHull ℝ (P j : Set Pt)))) →
    (⋃ i, convexHull ℝ (P i : Set Pt)) = quad a b c d →
    area (quad a b c d) = ∑ i, area (convexHull ℝ (P i : Set Pt))

/-- c22: the right trapezium (parallel sides 16 and 8, height 12) and its three divisions, in each of which
one piece is double the other. -/
def c22 : Prop :=
  ∀ a b c d : Pt, a ≠ b → dist a b = 16 → dist a d = 12 → ⟪b - a, d - a⟫ = 0 →
    c - d = (1 / 2 : ℝ) • (b - a) →
    let e := midpoint ℝ a b
    area (quad a e c d) = 2 * area (tri e b c) ∧
    area (tri a b d) = 2 * area (tri b c d) ∧
    area (tri a b c) = 2 * area (tri a c d)

/-- c23: diameter times circumference = 4 circles. -/
def c23 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r → 2 * r * len (Metric.sphere o r) = 4 * area (Metric.closedBall o r)

/-- c24: segment less than a semicircle. -/
def c24 : Prop :=
  ∀ (o u : Pt) (r t : ℝ), ‖u‖ = 1 → 0 < t → t < r →
    let b := 2 * √(r ^ 2 - t ^ 2); let h := r - t
    area (seg o u r t) = (b + h) / 2 * h + (b / 2) ^ 2 / 14

/-- c25: a segment is a semicircle, greater, or less, as its height equals, exceeds, or falls short of half
the base. -/
def c25 : Prop :=
  ∀ (o u : Pt) (r t : ℝ), ‖u‖ = 1 → 0 < r → -r < t → t < r →
    let b := 2 * √(r ^ 2 - t ^ 2); let h := r - t
    (h = b / 2 → area (seg o u r t) = area (Metric.closedBall o r) / 2) ∧
    (b / 2 < h → area (Metric.closedBall o r) / 2 < area (seg o u r t)) ∧
    (h < b / 2 → area (seg o u r t) < area (Metric.closedBall o r) / 2)

/-- c26: circumference times radius is double the circle; radius times half circumference is the circle. -/
def c26 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r →
    len (Metric.sphere o r) * r = 2 * area (Metric.closedBall o r) ∧
    r * (len (Metric.sphere o r) / 2) = area (Metric.closedBall o r)

/-- c27: a rectilineal figure divided into triangles is measured by the triangles. -/
def c27 : Prop :=
  ∀ (n : ℕ) (a b c : Fin n → Pt), (∀ i, Tri (a i) (b i) (c i)) →
    (Pairwise fun i j => Disjoint (interior (tri (a i) (b i) (c i))) (interior (tri (a j) (b j) (c j)))) →
    area (⋃ i, tri (a i) (b i) (c i)) = ∑ i, area (tri (a i) (b i) (c i))

/-- c28: Makarios: side² = 30·area/13, and side = height + (2·height)/13. -/
def c28 : Prop :=
  ∀ a b c : Pt, Tri a b c → Equi a b c →
    dist b c ^ 2 = 30 * area (tri a b c) / 13 ∧ dist b c = ht a b c + 2 * ht a b c / 13

/-- c29: acute / obtuse / right, triangle inequality, circumference 3 1/7 diameters. -/
def c29 : Prop :=
  (∀ a b c : Pt, Tri a b c → Scal a b c → Acute a b c → dist a c ^ 2 < dist a b ^ 2 + dist b c ^ 2) ∧
  (∀ a b c : Pt, Tri a b c → Scal a b c → π / 2 < ∠ a b c → dist a b ^ 2 + dist b c ^ 2 < dist a c ^ 2) ∧
  (∀ a b c : Pt, Tri a b c → ∠ a b c = π / 2 → dist a b ^ 2 + dist b c ^ 2 = dist a c ^ 2) ∧
  (∀ a b c : Pt, Tri a b c →
    dist a c < dist a b + dist b c ∧ dist b a < dist b c + dist c a ∧ dist c b < dist c a + dist a b) ∧
  (∀ (o : Pt) (r : ℝ), 0 < r → len (Metric.sphere o r) = (3 + 1 / 7) * (2 * r))

/-- c30: the summary rules of Geometrica 22.13-24. -/
def c30 : Prop :=
  (∀ a b c : Pt, Tri a b c → Equi a b c → area (tri a b c) = dist b c ^ 2 * 13 / 30) ∧
  (∀ a b c : Pt, Tri a b c → Equi a b c → ht a b c = √(dist a b ^ 2 - (dist b c / 2) ^ 2)) ∧
  (∀ a b c : Pt, Tri a b c → area (tri a b c) = dist b c * ht a b c / 2) ∧
  (∀ a b c d : Pt, IsSq a b c d →
    area (quad a b c d) = dist a b ^ 2 ∧ dist a c = √(2 * area (quad a b c d))) ∧
  (∀ a b c d : Pt, IsRect a b c d →
    area (quad a b c d) = dist a b * dist a d ∧ dist a c = √(dist a b ^ 2 + dist a d ^ 2)) ∧
  PolyRule 5 (5 / 3) ∧ PolyRule 6 (13 / 5) ∧ PolyRule 7 (43 / 12) ∧ PolyRule 8 (29 / 6) ∧
  PolyRule 9 (51 / 8) ∧ PolyRule 10 (15 / 2) ∧ PolyRule 10 (38 / 5) ∧
  (∀ c u v : Pt, ∀ R : ℝ, ON u v → 0 < R →
    |area (poly c u v R 10) - 38 / 5 * side c u v R 10 ^ 2| <
      |area (poly c u v R 10) - 15 / 2 * side c u v R 10 ^ 2|) ∧
  PolyRule 11 (66 / 7) ∧ PolyRule 12 (45 / 4) ∧
  (∀ (o : Pt) (r : ℝ), 0 < r →
    let d := 2 * r; let C := len (Metric.sphere o r); let A := area (Metric.closedBall o r)
    A = d ^ 2 * 11 / 14 ∧ C = 3 * d + d / 7 ∧ C = 22 * d / 7 ∧ A = C ^ 2 * 7 / 88 ∧
      d = (d + C) * 7 / 29 ∧ d = C * 7 / 22)

/-- c31: the circle inscribed in a square has diameter equal to the side. -/
def c31 : Prop :=
  ∀ a b c d : Pt, IsSq a b c d →
    (∃ o r, InscQ a b c d o r) ∧ ∀ o r, InscQ a b c d o r → 2 * r = dist a b

/-- c32: the circle inscribed in the rectangle 4 × 3 has diameter 3. -/
def c32 : Prop :=
  ∀ a b c d : Pt, IsRect a b c d → dist a b = 4 → dist a d = 3 →
    (∃ o r, InscQ a b c d o r ∧ 2 * r = 3) ∧ ∀ o r, InscQ a b c d o r → 2 * r = 3

/-- c33: right triangle `a b c` (right angle at `b`), `b d` perpendicular to `a c`. -/
def c33 : Prop :=
  ∀ a b c d : Pt, Tri a b c → ∠ a b c = π / 2 → d ∈ line[ℝ, a, c] → ⟪b - d, c - a⟫ = 0 →
    dist a c * dist c d = dist c b ^ 2 ∧ dist c a * dist a d = dist a b ^ 2

/-- c34: the square inscribed in a triangle on its base has side base·height/(base + height). -/
def c34 : Prop :=
  ∀ a b c p q r s : Pt, Tri a b c → IsSq p q r s → p ∈ segment ℝ b c → q ∈ segment ℝ b c →
    s ∈ segment ℝ a b → r ∈ segment ℝ a c →
    dist p q = dist b c * ht a b c / (dist b c + ht a b c)

/-- c35: the inscribed circle of a right triangle: diameter = legs − hypotenuse = 4·area/perimeter. -/
def c35 : Prop :=
  ∀ (a b c o : Pt) (r : ℝ), Tri a b c → ∠ a b c = π / 2 → InscT a b c o r →
    2 * r = dist a b + dist b c - dist a c ∧
    2 * r = 4 * area (tri a b c) / (dist a b + dist b c + dist c a)

/-- c36: the circle about a right triangle has diameter equal to the hypotenuse. -/
def c36 : Prop :=
  ∀ (a b c o : Pt) (r : ℝ), Tri a b c → ∠ a b c = π / 2 →
    dist a o = r → dist b o = r → dist c o = r → 2 * r = dist a c

/-- c37: the circumscribed diameter = product of two sides / height on the third. -/
def c37 : Prop :=
  ∀ (a b c o : Pt) (r : ℝ), Tri a b c → dist a o = r → dist b o = r → dist c o = r →
    2 * r = dist a b * dist a c / ht a b c

/-! Solids. -/

/-- Right circular cylinder: base centre `o`, unit axis `u`, radius `r`, height `H`. -/
def cyl (o u : E3) (r H : ℝ) : Set E3 :=
  {p | 0 ≤ ⟪p - o, u⟫ ∧ ⟪p - o, u⟫ ≤ H ∧ ‖(p - o) - ⟪p - o, u⟫ • u‖ ≤ r}

/-- Right circular cone with the same base and height. -/
def cone (o u : E3) (r H : ℝ) : Set E3 :=
  convexHull ℝ (insert (o + H • u) {p | ⟪p - o, u⟫ = 0 ∧ ‖p - o‖ ≤ r})

/-- Plane section of a solid sphere is the disc `(o, ρ)` in the plane `P`. -/
def SecDisc (c : E3) (r : ℝ) (P : AffineSubspace ℝ E3) (o : E3) (ρ : ℝ) : Prop :=
  Module.finrank ℝ P.direction = 2 ∧ o ∈ P ∧ 0 < ρ ∧
    (P : Set E3) ∩ Metric.closedBall c r = (P : Set E3) ∩ Metric.closedBall o ρ

/-- c38: cylinder on a great circle with height the diameter is 3/2 of the sphere. -/
def c38 : Prop :=
  ∀ (c o u : E3) (r : ℝ), 0 < r → ‖u‖ = 1 → vol (cyl o u r (2 * r)) = 3 / 2 * vol (Metric.closedBall c r)

/-- c39: 11 cubes on the diameter equal 21 spheres. -/
def c39 : Prop := ∀ (c : E3) (r : ℝ), 0 < r → 11 * (2 * r) ^ 3 = 21 * vol (Metric.closedBall c r)

/-- c40: surface of the sphere = 4 great circles. -/
def c40 : Prop :=
  ∀ (c n : E3) (r : ℝ), 0 < r → ‖n‖ = 1 →
    surf (Metric.sphere c r) = 4 * surf {p ∈ Metric.closedBall c r | ⟪p - c, n⟫ = 0}

/-- c41: the section of a sphere by a plane is a circle. -/
def c41 : Prop :=
  ∀ (c : E3) (r : ℝ) (P : AffineSubspace ℝ E3), 0 < r → Module.finrank ℝ P.direction = 2 →
    ((P : Set E3) ∩ Metric.ball c r).Nonempty → ∃ o ρ, SecDisc c r P o ρ

/-- c42: great circles all equal; the others not all equal, but some equal to some. -/
def c42 : Prop :=
  ∀ (c : E3) (r : ℝ), 0 < r →
    (∀ P P' o o' ρ ρ', c ∈ P → c ∈ P' → SecDisc c r P o ρ → SecDisc c r P' o' ρ' → ρ = ρ') ∧
    (∃ P P' o o' ρ ρ', c ∉ P ∧ c ∉ P' ∧ SecDisc c r P o ρ ∧ SecDisc c r P' o' ρ' ∧ ρ ≠ ρ') ∧
    (∃ P P' o o' ρ ρ', c ∉ P ∧ c ∉ P' ∧ P ≠ P' ∧ SecDisc c r P o ρ ∧ SecDisc c r P' o' ρ' ∧ ρ = ρ')

/-- c43: circles at right angles to the axis keep always the same distance between them. -/
def c43 : Prop :=
  ∀ (c u : E3) (r : ℝ) (P Q : AffineSubspace ℝ E3) (o o' : E3) (ρ ρ' : ℝ), 0 < r → ‖u‖ = 1 →
    SecDisc c r P o ρ → SecDisc c r Q o' ρ' →
    (∀ w ∈ P.direction, ⟪w, u⟫ = 0) → (∀ w ∈ Q.direction, ⟪w, u⟫ = 0) →
    ∃ k : ℝ, (∀ p ∈ (P : Set E3) ∩ Metric.sphere c r, Metric.infDist p Q = k) ∧
      ∀ q ∈ (Q : Set E3) ∩ Metric.sphere c r, Metric.infDist q P = k

/-- c44: every cone is a third of the cylinder with the same base and equal height. -/
def c44 : Prop :=
  ∀ (o u : E3) (r H : ℝ), 0 < r → 0 < H → ‖u‖ = 1 → vol (cone o u r H) = 1 / 3 * vol (cyl o u r H)

/-- c45: the perimeter is 3 1/7 times the diameter. -/
def c45 : Prop := ∀ (o : Pt) (r : ℝ), 0 < r → len (Metric.sphere o r) = (3 + 1 / 7) * (2 * r)

/-- c46: surface of a column (frustum): half the sum of base and top circles times the length. -/
def c46 : Prop :=
  ∀ (o u : E3) (r₁ r₂ H : ℝ), 0 < r₁ → 0 < r₂ → 0 < H → ‖u‖ = 1 →
    surf {p | 0 ≤ ⟪p - o, u⟫ ∧ ⟪p - o, u⟫ ≤ H ∧
        ‖(p - o) - ⟪p - o, u⟫ • u‖ = r₁ + (r₂ - r₁) * ⟪p - o, u⟫ / H} =
      (len3 {p | ⟪p - o, u⟫ = 0 ∧ ‖p - o‖ = r₁} +
        len3 {p | ⟪p - o, u⟫ = H ∧ ‖(p - o) - H • u‖ = r₂}) / 2 * H

/-- c47: 8 : 6 is sesquitertian (4 : 3); 9 : 6 is double. -/
def c47 : Prop := (8 : ℚ) / 6 = 4 / 3 ∧ (9 : ℚ) / 6 = 2

/-- c48: 6, 9, 12 in arithmetic proportion, the difference being 3. -/
def c48 : Prop := (9 : ℚ) - 6 = 3 ∧ (12 : ℚ) - 9 = 3

/-- c49: 8 : 6 = 12 : 9, sesquitertian. -/
def c49 : Prop := (8 : ℚ) / 6 = 12 / 9 ∧ (8 : ℚ) / 6 = 4 / 3

/-- c50: every sphere is 1/2 1/42 of the cube on its diameter. -/
def c50 : Prop :=
  ∀ (c : E3) (r : ℝ), 0 < r → vol (Metric.closedBall c r) = (1 / 2 + 1 / 42) * (2 * r) ^ 3

/-- Width of a solid along a direction. -/
def width (K : Set E3) (e : E3) : ℝ :=
  sSup ((fun p => ⟪p, e⟫) '' K) - sInf ((fun p => ⟪p, e⟫) '' K)

/-- c51: any figure: length × breadth × depth gives its solid content. -/
def c51 : Prop :=
  ∀ (K : Set E3) (e : OrthonormalBasis (Fin 3) ℝ E3), MeasurableSet K → Bornology.IsBounded K →
    (interior K).Nonempty → vol K = width K (e 0) * width K (e 1) * width K (e 2)

/-- c52: quarter conch d³·11/84, hemisphere d³·11/42, sphere d³·11/21. -/
def c52 : Prop :=
  ∀ (c u v : E3) (r : ℝ), 0 < r → ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 →
    vol {p ∈ Metric.closedBall c r | 0 ≤ ⟪p - c, u⟫ ∧ 0 ≤ ⟪p - c, v⟫} = (2 * r) ^ 3 * 11 / 84 ∧
    vol {p ∈ Metric.closedBall c r | 0 ≤ ⟪p - c, u⟫} = (2 * r) ^ 3 * 11 / 42 ∧
    vol (Metric.closedBall c r) = (2 * r) ^ 3 * 11 / 21

/-- c53: the rectangle under the axes of an ellipse = the square on the diameter of the equal circle. -/
def c53 : Prop :=
  ∀ (o u v o' : Pt) (a b D : ℝ), ON u v → 0 < a → 0 < b → 0 < D →
    area (Metric.closedBall o' (D / 2)) =
      area {p : Pt | (⟪p - o, u⟫ / a) ^ 2 + (⟪p - o, v⟫ / b) ^ 2 ≤ 1} →
    (2 * a) * (2 * b) = D ^ 2

/-- c54: a parabolic segment is 4/3 of the triangle with the same base and equal height. -/
def c54 : Prop :=
  ∀ (o u v : Pt) (k x₁ x₂ : ℝ), ON u v → 0 < k → x₁ < x₂ →
    let P₁ := o + x₁ • u + (k * x₁ ^ 2) • v
    let P₂ := o + x₂ • u + (k * x₂ ^ 2) • v
    let S : Set Pt := {p | ∃ x y : ℝ, p = o + x • u + y • v ∧ k * x ^ 2 ≤ y ∧
      y ≤ k * (x₁ + x₂) * x - k * x₁ * x₂}
    let h := sSup ((fun p => Metric.infDist p ((line[ℝ, P₁, P₂] : AffineSubspace ℝ Pt) : Set Pt)) '' S)
    area S = 4 / 3 * (1 / 2 * dist P₁ P₂ * h)

/-- c55: same rule as c51. -/
def c55 : Prop :=
  ∀ (K : Set E3) (e : OrthonormalBasis (Fin 3) ℝ E3), MeasurableSet K → Bornology.IsBounded K →
    (interior K).Nonempty → vol K = width K (e 0) * width K (e 1) * width K (e 2)

/-- c56: rod : its shadow = tree : its shadow (upright objects on level ground, parallel rays). -/
def c56 : Prop :=
  ∀ g₁ a₁ s₁ g₂ a₂ s₂ : Pt, g₁ ≠ s₁ → a₁ ≠ g₁ → a₂ ≠ g₂ →
    g₂ ∈ line[ℝ, g₁, s₁] → s₂ ∈ line[ℝ, g₁, s₁] → g₂ ≠ s₂ →
    ⟪a₁ - g₁, s₁ - g₁⟫ = 0 → ⟪a₂ - g₂, s₁ - g₁⟫ = 0 →
    (∃ t : ℝ, a₂ - s₂ = t • (a₁ - s₁)) →
    dist a₁ g₁ / dist g₁ s₁ = dist a₂ g₂ / dist g₂ s₂

/-- c57: the sphere of diameter 20 is 4190 1/3 1/7 feet. -/
def c57 : Prop := ∀ c : E3, vol (Metric.closedBall c 10) = 4190 + 1 / 3 + 1 / 7

def tetra (a b c d : E3) : Set E3 := convexHull ℝ {a, b, c, d}
def prism (a b c w : E3) : Set E3 := convexHull ℝ {a, b, c, a + w, b + w, c + w}
def ppd (a u v w : E3) : Set E3 :=
  convexHull ℝ {a, a + u, a + v, a + u + v, a + w, a + u + w, a + v + w, a + u + v + w}

/-- A triangular prism splits into three tetrahedra of equal volume. -/
def PrismSplit : Prop :=
  ∀ a b c w : E3, AffineIndependent ℝ ![a, b, c, a + w] →
    tetra a b c (a + w) ∪ tetra b c (a + w) (b + w) ∪ tetra c (a + w) (b + w) (c + w) = prism a b c w ∧
    vol (tetra a b c (a + w) ∩ tetra b c (a + w) (b + w)) = 0 ∧
    vol (tetra a b c (a + w) ∩ tetra c (a + w) (b + w) (c + w)) = 0 ∧
    vol (tetra b c (a + w) (b + w) ∩ tetra c (a + w) (b + w) (c + w)) = 0 ∧
    vol (tetra a b c (a + w)) = vol (tetra b c (a + w) (b + w)) ∧
    vol (tetra b c (a + w) (b + w)) = vol (tetra c (a + w) (b + w) (c + w))

/-- A prism is triple the pyramid on the same base with equal height. -/
def PrismTriple : Prop :=
  ∀ a b c w p : E3, AffineIndependent ℝ ![a, b, c, a + w] →
    Metric.infDist p (affineSpan ℝ {a, b, c}) = Metric.infDist (a + w) (affineSpan ℝ {a, b, c}) →
    vol (prism a b c w) = 3 * vol (tetra a b c p)

/-- c58: prism into three pyramids; parallelepiped into two prisms; each prism triple its pyramid; so the
pyramid on a (parallelogram) base is a third of the parallelepiped. -/
def c58 : Prop :=
  PrismSplit ∧
  (∀ a u v w : E3, AffineIndependent ℝ ![a, a + u, a + v, a + w] →
    prism a (a + u) (a + v) w ∪ prism (a + u) (a + u + v) (a + v) w = ppd a u v w ∧
    vol (prism a (a + u) (a + v) w ∩ prism (a + u) (a + u + v) (a + v) w) = 0 ∧
    vol (prism a (a + u) (a + v) w) = vol (prism (a + u) (a + u + v) (a + v) w)) ∧
  PrismTriple ∧
  (∀ a u v w p : E3, AffineIndependent ℝ ![a, a + u, a + v, a + w] →
    Metric.infDist p (affineSpan ℝ {a, a + u, a + v}) =
      Metric.infDist (a + w) (affineSpan ℝ {a, a + u, a + v}) →
    vol (convexHull ℝ {a, a + u, a + v, a + u + v, p}) = 1 / 3 * vol (ppd a u v w))

/-- c59: pyramid on an obtuse- (or acute-) angled triangle = triangle × height / 3. -/
def c59 : Prop :=
  ∀ a b c p : E3, AffineIndependent ℝ ![a, b, c, p] →
    ((π / 2 < ∠ b a c ∨ π / 2 < ∠ a b c ∨ π / 2 < ∠ a c b) ∨
      (∠ b a c < π / 2 ∧ ∠ a b c < π / 2 ∧ ∠ a c b < π / 2)) →
    vol (tetra a b c p) = surf (convexHull ℝ {a, b, c}) * Metric.infDist p (affineSpan ℝ {a, b, c}) / 3

/-- c60: pentagon² = hexagon² + decagon² (same circle); with pentagon side 12 the text takes the decagon
side as 6 and the hexagon side = radius = √(144 − 36). -/
def c60 : Prop :=
  (∀ c u v : Pt, ∀ R : ℝ, ON u v → 0 < R →
    side c u v R 5 ^ 2 = side c u v R 6 ^ 2 + side c u v R 10 ^ 2) ∧
  (∀ c u v : Pt, ∀ R : ℝ, ON u v → 0 < R → side c u v R 5 = 12 →
    side c u v R 10 = 12 / 2 ∧ side c u v R 6 = √(12 ^ 2 - 6 ^ 2) ∧ side c u v R 6 = R) ∧
  (12 : ℝ) ^ 2 - 6 ^ 2 = 108

/-- c61: prism into three equal pyramids; pyramid = third of the prism; pyramid on any base = third of the
solid on the same base with equal height. -/
def c61 : Prop :=
  PrismSplit ∧ PrismTriple ∧
  ∀ (F : Finset E3) (P : AffineSubspace ℝ E3) (p w : E3),
    Module.finrank ℝ P.direction = 2 → affineSpan ℝ (F : Set E3) = P → p ∉ P → w ∉ P.direction →
    (∀ x ∈ F, Metric.infDist p P = Metric.infDist (x + w) P) →
    vol (convexHull ℝ (insert p (F : Set E3))) =
      1 / 3 * vol (convexHull ℝ ((F : Set E3) ∪ (fun x => x + w) '' F))

end

end OldestOpen.Listed.r3u52.Blind
