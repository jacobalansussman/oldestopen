import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u38, blind statements (Plutarch, Marinus/Ptolemy, Menelaus)

Conventions not fixed by the rules:
- Plane figures live in `Pt` (OldestOpen/Euclid/Basic.lean); a triangle region is the convex hull of its vertices.
- "Composed of" / "made of" triangles of a kind (Timaeus' elements) is a tiling: finitely many non-degenerate
  triangles of that kind, with pairwise disjoint interiors, whose union is the figure.
- Plato's "half-triangle" / "first scalene" triangle is the half of an equilateral triangle (angles π/2, π/3, π/6);
  his isosceles element is the isosceles right triangle.
- A regular pentagon is five points equally spaced, in order, on a circle.
- The regular solids (c01, c02, c16) are treated through their face/vertex data: a solid with regular `p`-gon faces,
  `q` at each solid angle, needs `q` face angles summing to less than four right angles (Elements XI.21, XIII.18).
- Arcs of great circles (c48, c49) are measured by the angle they subtend at the centre (arc = radius × angle).
- Numbers (Greek sense) are naturals ≥ 2 where the text says "number"; the unit is 1.
-/

namespace OldestOpen.Listed.r3u38.Blind

open EuclideanGeometry OldestOpen.Euclid Real

/-- Triangle region. -/
def tri (a b c : Pt) : Set Pt := convexHull ℝ {a, b, c}

/-- Plato's half-equilateral (first scalene) triangle: right angle at `a`, angle π/3 at `b`. -/
def HalfEq (a b c : Pt) : Prop := ∠ b a c = π / 2 ∧ ∠ a b c = π / 3

/-- Plato's isosceles element: right angle at `a`, legs equal. -/
def IsoRight (a b c : Pt) : Prop := a ≠ b ∧ ∠ b a c = π / 2 ∧ dist a b = dist a c

/-- `R` is tiled by `n` triangles each satisfying `P`. -/
def TiledBy (R : Set Pt) (n : ℕ) (P : Pt → Pt → Pt → Prop) : Prop :=
  ∃ T : Fin n → Pt × Pt × Pt,
    (∀ i, P (T i).1 (T i).2.1 (T i).2.2) ∧
    (∀ i, AffineIndependent ℝ ![(T i).1, (T i).2.1, (T i).2.2]) ∧
    (∀ i j, i ≠ j → Disjoint (interior (tri (T i).1 (T i).2.1 (T i).2.2))
                              (interior (tri (T j).1 (T j).2.1 (T j).2.2))) ∧
    (⋃ i, tri (T i).1 (T i).2.1 (T i).2.2) = R

def Tileable (R : Set Pt) (P : Pt → Pt → Pt → Prop) : Prop := ∃ n, TiledBy R n P

/-- Square `ABCD` (vertices in order) with positive side. -/
def IsSq (A B C D : Pt) : Prop :=
  A ≠ B ∧ dist A B = dist A D ∧ ∠ B A D = π / 2 ∧ C -ᵥ B = D -ᵥ A

def Equilateral (A B C : Pt) : Prop := A ≠ B ∧ dist A B = dist B C ∧ dist B C = dist C A

/-- Regular pentagon: five points equally spaced in order on the circle of centre `c`, radius `r`. -/
noncomputable def pent (c : Pt) (r θ : ℝ) (i : Fin 5) : Pt :=
  c + r • !₂[Real.cos (θ + 2 * π * (i : ℝ) / 5), Real.sin (θ + 2 * π * (i : ℝ) / 5)]

/-- A rectilineal figure (Elements, R18): finitely many non-degenerate triangles with disjoint interiors. -/
def Rectilineal {n : ℕ} (T : Fin n → Pt × Pt × Pt) : Prop :=
  0 < n ∧ (∀ i, AffineIndependent ℝ ![(T i).1, (T i).2.1, (T i).2.2]) ∧
    (∀ i j, i ≠ j → Disjoint (interior (tri (T i).1 (T i).2.1 (T i).2.2))
                              (interior (tri (T j).1 (T j).2.1 (T j).2.2)))

def region {n : ℕ} (T : Fin n → Pt × Pt × Pt) : Set Pt := ⋃ i, tri (T i).1 (T i).2.1 (T i).2.2

def verts {n : ℕ} (T : Fin n → Pt × Pt × Pt) : Set Pt :=
  ⋃ i, ({(T i).1, (T i).2.1, (T i).2.2} : Set Pt)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- c01: there are five solids equiangular, equilateral, bounded by equal (regular) planes: exactly five pairs
(faces `p`-gons, `q` at each solid angle) with the face angles at a solid angle less than four right angles. -/
def c01 : Prop :=
  {pq : ℕ × ℕ | 3 ≤ pq.1 ∧ 3 ≤ pq.2 ∧ (pq.2 : ℚ) * (((pq.1 : ℚ) - 2) / pq.1) < 2}.ncard = 5

/-- c02: counted in Plato's elementary triangles (6 per equilateral face, 30 per pentagon, 1003D): the pyramid
(4 faces) has fewest, the dodecahedron (12 pentagons) most, and the icosahedron more than twice the octahedron.
"Smallest/largest" read as fewest/most elementary triangles. -/
def c02 : Prop :=
  let pyr := 4 * 6; let oct := 8 * 6; let ico := 20 * 6; let dod := 12 * 30
  (pyr < oct ∧ pyr < ico ∧ pyr < dod) ∧ (oct < dod ∧ ico < dod) ∧ 2 * oct < ico ∧ 2 * 8 < 20

/-- c03: each equilateral face is made of six half-triangles; pyramid 4 faces → 24, octahedron 8 faces → 48. -/
def c03 : Prop :=
  (∀ A B C : Pt, Equilateral A B C → TiledBy (tri A B C) 6 HalfEq) ∧ 4 * 6 = 24 ∧ 8 * 6 = 48

/-- c04: equilateral faces (pyramid, octahedron, icosahedron) are made of half-triangles, the cube's square face of
isosceles right triangles, and the two kinds do not combine: no square is made of half-triangles and no
equilateral triangle of isosceles right triangles. -/
def c04 : Prop :=
  (∀ A B C : Pt, Equilateral A B C → Tileable (tri A B C) HalfEq) ∧
  (∀ A B C D : Pt, IsSq A B C D → Tileable (convexHull ℝ {A, B, C, D}) IsoRight) ∧
  (∀ A B C D : Pt, IsSq A B C D → ¬ Tileable (convexHull ℝ {A, B, C, D}) HalfEq) ∧
  (∀ A B C : Pt, Equilateral A B C → ¬ Tileable (tri A B C) IsoRight)

/-- c06: two is the first even, three the first odd number; five is composed of them and is odd. -/
def c06 : Prop :=
  (Even 2 ∧ ∀ n : ℕ, 2 ≤ n → Even n → 2 ≤ n) ∧ (Odd 3 ∧ ∀ n : ℕ, 2 ≤ n → Odd n → 3 ≤ n) ∧
  5 = 2 + 3 ∧ Odd 5

/-- c07 (read on last digits): other numbers multiplied by others come out into a different number, while five taken
an even number of times makes the decad and an odd number of times gives itself back. "Others" read as the
digits 2–9 other than 5: each has some multiple not ending in itself. -/
def c07 : Prop :=
  (∀ n : ℕ, 2 ≤ n → n ≤ 9 → n ≠ 5 → ∃ m : ℕ, 2 ≤ m ∧ (n * m) % 10 ≠ n) ∧
  (∀ k : ℕ, 1 ≤ k → (5 * (2 * k)) % 10 = 0 ∧ (5 * (2 * k + 1)) % 10 = 5)

/-- c08: five is first composed of the first two squares, unit and four. -/
def c08 : Prop :=
  5 = 1 + 4 ∧ 1 = 1 ^ 2 ∧ 4 = 2 ^ 2 ∧
  (∀ n : ℕ, (∃ a b : ℕ, 0 < a ∧ a < b ∧ n = a ^ 2 + b ^ 2) → 5 ≤ n)

/-- c09: five is the first whose square equals the squares of the two before it, and 3, 4, 5 make a right
triangle. -/
def c09 : Prop :=
  5 ^ 2 = 4 ^ 2 + 3 ^ 2 ∧ (∀ n : ℕ, 3 ≤ n → n ^ 2 = (n - 1) ^ 2 + (n - 2) ^ 2 → 5 ≤ n) ∧
  ∀ A B C : Pt, dist A B = 3 → dist B C = 4 → dist A C = 5 → ∠ A B C = π / 2

/-- c11 (Elements VI.25): given two rectilineal figures, to construct a third similar to one and equal to the
other; vertices constructible from the given vertices. -/
def c11 : Prop :=
  ∀ (n m : ℕ) (F : Fin n → Pt × Pt × Pt) (G : Fin m → Pt × Pt × Pt), Rectilineal F → Rectilineal G →
    ∃ (σ : Pt → Pt) (k : ℝ), 0 < k ∧ (∀ x y, dist (σ x) (σ y) = k * dist x y) ∧
      area (σ '' region F) = area (region G) ∧
      ∀ p ∈ verts F, Constructible (verts F ∪ verts G) (σ p)

/-- c12: the square on the hypotenuse equals the squares on the sides about the right angle (Elements I.47). -/
def c12 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2

/-- c16: the regular pentagon's angle is one and a fifth right angles (obtuse); twelve pentagons, three at each
solid angle, give twenty solid angles; each pentagon is made of thirty of the first scalene (half-equilateral)
triangles. -/
def c16 : Prop :=
  (∀ (c : Pt) (r θ : ℝ), 0 < r → ∀ i : Fin 5,
      ∠ (pent c r θ (i - 1)) (pent c r θ i) (pent c r θ (i + 1)) = (6 / 5) * (π / 2) ∧
      π / 2 < (6 / 5) * (π / 2)) ∧
  12 * 5 = 20 * 3 ∧
  (∀ (c : Pt) (r θ : ℝ), 0 < r → TiledBy (convexHull ℝ (Set.range (pent c r θ))) 30 HalfEq)

/-- c17: the straight line is the least of all lines with the same ends. -/
def c17 : Prop :=
  ∀ (γ : ℝ → Pt), edist (γ 0) (γ 1) ≤ eVariationOn γ (Set.Icc 0 1)

/-- c18: every triangular number taken eight times and increased by one becomes a square; so for the unit. -/
def c18 : Prop :=
  (∀ n : ℕ, 1 ≤ n → IsSquare (8 * (n * (n + 1) / 2) + 1)) ∧ 1 = 1 * 2 / 2 ∧ IsSquare (8 * 1 + 1)

/-- c19: two diameters cut the circle into four triangles (first clause, "a triangle resolves into nothing
circular", too vague; omitted). -/
def c19 : Prop :=
  ∀ (c A A' B B' : Pt) (r : ℝ), 0 < r → dist A c = r → dist B c = r → c = midpoint ℝ A A' →
    c = midpoint ℝ B B' → B ≠ A → B ≠ A' →
    Metric.closedBall c r = tri c A B ∪ tri c B A' ∪ tri c A' B' ∪ tri c B' A

/-- c21: the diagram of Pythagoras' sacrifice, the hypotenuse equal in square to the sides about the right angle. -/
def c21 : Prop := c12

/-- c23: the cylinder enclosing (touching) a sphere has to it the ratio 3 : 2 (value not in the text; determined). -/
def c23 : Prop :=
  ∀ (c u : E3) (r : ℝ), 0 < r → ‖u‖ = 1 →
    (MeasureTheory.volume {x : E3 | ‖(x - c) - (inner ℝ (x - c) u) • u‖ ≤ r ∧
        |inner ℝ (x - c) u| ≤ r}).toReal / (MeasureTheory.volume (Metric.closedBall c r)).toReal = 3 / 2

/-- c27: similar arcs of the great circle and of the parallel 36° from the equator are as `1 : cos 36°`, nearest
of the superparticular ratios to 5 : 4 ("ἐπιτέταρτον ἔγγιστα", read as nearest superparticular). -/
def c27 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |1 / Real.cos (36 * π / 180) - 5 / 4| ≤ |1 / Real.cos (36 * π / 180) - ((n : ℝ) + 1) / n|

/-- c28: sixteen (square) and eighteen (oblong) alone among plane numbers have perimeter equal to area. -/
def c28 : Prop :=
  {N : ℕ | ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ N = a * b ∧ 2 * (a + b) = a * b} = {16, 18} ∧
  16 = 4 * 4 ∧ 2 * (4 + 4) = 16 ∧ 18 = 3 * 6 ∧ 3 ≠ 6 ∧ 2 * (3 + 6) = 18

/-- c29: seventeen, between 16 and 18, cuts their sesquioctave ratio into unequal intervals. -/
def c29 : Prop :=
  (18 : ℚ) / 16 = 9 / 8 ∧ 16 < 17 ∧ 17 < 18 ∧ (17 : ℚ) / 16 ≠ 18 / 17

/-- c30: the triangle with upright 3, base 4, hypotenuse 5 is right-angled at the meeting of upright and base and
the hypotenuse is equal in square to the containing sides. -/
def c30 : Prop :=
  ∀ A B C : Pt, dist A B = 3 → dist B C = 4 → dist A C = 5 →
    ∠ A B C = π / 2 ∧ dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

/-- c31: the equilateral triangle is divided by the three perpendiculars from its three angles: their feet lie on
the opposite sides and the three meet in one point. -/
def c31 : Prop :=
  ∀ A B C D E F : Pt, Equilateral A B C →
    D ∈ line[ℝ, B, C] → ∠ A D B = π / 2 → E ∈ line[ℝ, C, A] → ∠ B E C = π / 2 →
    F ∈ line[ℝ, A, B] → ∠ C F A = π / 2 →
    Wbtw ℝ B D C ∧ Wbtw ℝ C E A ∧ Wbtw ℝ A F B ∧
    ∃ O : Pt, Wbtw ℝ A O D ∧ Wbtw ℝ B O E ∧ Wbtw ℝ C O F

/-- c32: sixteen is a square from a square, and alone of squares has perimeter equal to area. -/
def c32 : Prop :=
  16 = 4 ^ 2 ∧ 4 = 2 ^ 2 ∧ ∀ a : ℕ, 1 ≤ a → (4 * a = a * a ↔ a = 4)

/-- c47 (Elements I.25, Menelaus' proof): two sides equal to two sides, base greater, angle greater. -/
def c47 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F → dist E F < dist B C → ∠ E D F < ∠ B A C

/-- c48: three great-circle arcs each less than a semicircle cutting one another (a trilateral): any two together
greater than the remaining one. -/
def c48 : Prop :=
  ∀ (O A B C : E3) (r : ℝ), 0 < r → dist A O = r → dist B O = r → dist C O = r →
    AffineIndependent ℝ ![O, A, B, C] →
    ∠ A O B + ∠ B O C > ∠ A O C ∧ ∠ B O C + ∠ C O A > ∠ B O A ∧ ∠ C O A + ∠ A O B > ∠ C O B

/-- c49: two great-circle arcs on side `BC` of a trilateral meeting at `D` within it are together less than the
remaining two sides. -/
def c49 : Prop :=
  ∀ (O A B C D : E3) (r a b c : ℝ), 0 < r → dist A O = r → dist B O = r → dist C O = r → dist D O = r →
    AffineIndependent ℝ ![O, A, B, C] → 0 < a → 0 < b → 0 < c →
    D -ᵥ O = a • (A -ᵥ O) + b • (B -ᵥ O) + c • (C -ᵥ O) →
    ∠ B O D + ∠ D O C < ∠ B O A + ∠ A O C

end OldestOpen.Listed.r3u38.Blind
