import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r4u10: independent statements (Diophantus, *On Polygonal Numbers*; Epaphroditus and
Vitruvius Rufus, *Geometry*)

Conventions not fixed by the rules:
* `polygonal a n` is the `n`-th `a`-gonal number by Hypsicles' definition as Diophantus uses it:
  `n + (a - 2) * n * (n - 1) / 2` (so the first is 1), taken in `ℚ`, for `a ≥ 3`, `n ≥ 1`.
  "The square of (angles less 4)" is read as `((a : ℚ) - 4) ^ 2` (for `a = 3` this is `1`).
* Epaphroditus' Pythagorean rules (§1, §14) are stated arithmetically on whole numbers: the
  three numbers satisfy `c² + b² = h²`, i.e. (Elements I.48) they are the sides of a right triangle.
  §1 is read as the rule for an odd cathetus (≥ 3, so the base is positive), in contrast with §14
  ("numero pari"), where the cathetus is `2m`, `m ≥ 2`.
* A regular `k`-gon of side `s` is the convex hull of `k` equally spaced points on a circle,
  `s` being the distance of two consecutive vertices (`IsRegularPolygon`). The rules §17–§24 say
  "omnis ... aequis lateribus"; by R8 they are read as rules for the regular polygon.
  §22 omits "eight times" from the rule; it is taken from the worked example (R17).
* §15 is read as the rule for an equilateral triangle whose side is an even number of feet.
* §2: "per XXXVIS" is read as the (approximate) side of 1325; the claim stated is that the slant
  side is the side of 1325.
* The circumference of a circle of radius `r` is `2 * π * r`.
* §29 "absis": a circular segment less than a semicircle (as in Columella); base = chord,
  height = sagitta.
* §30: a circle inscribed in a triangle has its centre inside the triangle and touches all three
  side-lines (distance from centre to each line = radius).
-/

namespace OldestOpen.Listed.r4u10.Blind

open OldestOpen.Euclid EuclideanGeometry Real Finset

/-- Hypsicles' `n`-th `a`-gonal number. -/
def polygonal (a n : ℕ) : ℚ := n + ((a : ℚ) - 2) * n * (n - 1) / 2

/-- c01: 8(a-2)P + (a-4)² is a square. -/
def c01 : Prop :=
  ∀ a n : ℕ, 3 ≤ a → 1 ≤ n →
    ∃ m : ℕ, 8 * ((a : ℚ) - 2) * polygonal a n + ((a : ℚ) - 4) ^ 2 = (m : ℚ) ^ 2

/-- c02: side to polygonal number. -/
def c02 : Prop :=
  ∀ a n : ℕ, 3 ≤ a → 1 ≤ n →
    polygonal a n =
      (((2 * (n : ℚ) - 1) * ((a : ℚ) - 2) + 2) ^ 2 - ((a : ℚ) - 4) ^ 2) / (8 * ((a : ℚ) - 2))

/-- c03: polygonal number to side (the result is a square, and its root gives the side). -/
def c03 : Prop :=
  ∀ a n : ℕ, 3 ≤ a → 1 ≤ n →
    (∃ r : ℕ, (r : ℚ) ^ 2 = 8 * ((a : ℚ) - 2) * polygonal a n + ((a : ℚ) - 4) ^ 2) ∧
    ∀ r : ℕ, (r : ℚ) ^ 2 = 8 * ((a : ℚ) - 2) * polygonal a n + ((a : ℚ) - 4) ^ 2 →
      (((r : ℚ) - 2) / ((a : ℚ) - 2) + 1) / 2 = n

/-- c04: equal sums give crosswise equal differences. -/
def c04 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d → a + b = c + d → (a : ℤ) - c = (d : ℤ) - b

/-- c05 (§1): odd cathetus `c`: base `(c²-1)/2`, hypotenuse base + 1. -/
def c05 : Prop :=
  ∀ c : ℕ, Odd c → 3 ≤ c → c ^ 2 + ((c ^ 2 - 1) / 2) ^ 2 = ((c ^ 2 - 1) / 2 + 1) ^ 2

/-- c06 (§2): right trapezoid, base 40, cathetus 30, top 25: the slant side is the side of
`40² + 25² - 30² = 1325`. -/
def c06 : Prop :=
  ∀ A B C D : Pt, dist A B = 40 → dist A D = 30 → dist D C = 25 →
    ∠ D A B = π / 2 → ∠ A D C = π / 2 → (line[ℝ, A, D]).SSameSide B C →
    dist B C = Real.sqrt 1325

/-- c07 (§4): Pythagoras. -/
def c07 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    dist A C ^ 2 + dist B C ^ 2 = dist A B ^ 2

/-- c08 (§5): a figure bounded by four lines at right angles has area length × breadth. -/
def c08 : Prop :=
  ∀ A B C D : Pt, A ≠ B → B ≠ C → C ≠ D → D ≠ A →
    ∠ D A B = π / 2 → ∠ A B C = π / 2 → ∠ B C D = π / 2 → ∠ C D A = π / 2 →
    area (convexHull ℝ {A, B, C, D}) = dist A B * dist B C

/-- c09 (§6): area of a right triangle, both forms. -/
def c09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    area (convexHull ℝ {A, B, C}) = dist A C * dist B C / 2 ∧
    area (convexHull ℝ {A, B, C}) = dist A C / 2 * dist B C

/-- c10 (§14): even cathetus `2m`: base `m² - 1`, hypotenuse base + 2. -/
def c10 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (2 * m) ^ 2 + (m ^ 2 - 1) ^ 2 = (m ^ 2 - 1 + 2) ^ 2

/-- c11 (§15): equilateral triangle with side an even number `s`: area `(s² + s)/2`. -/
def c11 : Prop :=
  ∀ (m : ℕ) (A B C : Pt), 0 < m → dist A B = 2 * m → dist B C = 2 * m → dist C A = 2 * m →
    area (convexHull ℝ {A, B, C}) = (((2 * m : ℝ)) ^ 2 + 2 * m) / 2

/-- Vertex `i` of a regular `k`-gon with centre `c`, circumradius `ρ`, initial angle `θ`. -/
noncomputable def regVertex (c : Pt) (ρ θ : ℝ) (k i : ℕ) : Pt :=
  c + ρ • !₂[Real.cos (θ + 2 * π * i / k), Real.sin (θ + 2 * π * i / k)]

/-- `R` is a regular `k`-gon (as a region) with side `s`. -/
def IsRegularPolygon (k : ℕ) (s : ℝ) (R : Set Pt) : Prop :=
  ∃ (c : Pt) (ρ θ : ℝ), 0 < ρ ∧
    R = convexHull ℝ (Set.range fun i : Fin k => regVertex c ρ θ k i) ∧
    s = dist (regVertex c ρ θ k 0) (regVertex c ρ θ k 1)

/-- c12 (§17): regular pentagon area `(3s² + s)/2`. -/
def c12 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 5 s R →
  area R = (3 * s ^ 2 + s) / 2

/-- c13 (§18): regular hexagon area `(4s² + 2s)/2`. -/
def c13 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 6 s R →
  area R = (4 * s ^ 2 + 2 * s) / 2

/-- c14 (§19): regular heptagon area `(5s² - 3s)/2`. -/
def c14 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 7 s R →
  area R = (5 * s ^ 2 - 3 * s) / 2

/-- c15 (§20): regular octagon area `(6s² - 4s)/2`. -/
def c15 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 8 s R →
  area R = (6 * s ^ 2 - 4 * s) / 2

/-- c16 (§21): regular nonagon area `(7s² - 5s)/2`. -/
def c16 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 9 s R →
  area R = (7 * s ^ 2 - 5 * s) / 2

/-- c17 (§22): regular decagon area `(8s² - 6s)/2` (the 8 from the example). -/
def c17 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 10 s R →
  area R = (8 * s ^ 2 - 6 * s) / 2

/-- c18 (§23): regular 11-gon area `(9s² - 7s)/2`. -/
def c18 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 11 s R →
  area R = (9 * s ^ 2 - 7 * s) / 2

/-- c19 (§24): regular 12-gon area `(10s² - 8s)/2`. -/
def c19 : Prop := ∀ (s : ℝ) (R : Set Pt), 0 < s → IsRegularPolygon 12 s R →
  area R = (10 * s ^ 2 - 8 * s) / 2

/-- c20: sum of the polygonal numbers from 1 to n: (2·P(n) + n)·(n+1)/6. -/
def c20 : Prop :=
  ∀ a n : ℕ, 3 ≤ a → 1 ≤ n →
    ∑ k ∈ Icc 1 n, polygonal a k = (2 * polygonal a n + n) * (n + 1) / 6

/-- c21 (§26): circle area = diameter² · 11 / 14. -/
def c21 : Prop :=
  ∀ (c : Pt) (d : ℝ), 0 < d → area (Metric.ball c (d / 2)) = d ^ 2 * 11 / 14

/-- c22 (§27): circle area = half circumference × half diameter. -/
def c22 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → area (Metric.ball c r) = (2 * π * r) / 2 * ((2 * r) / 2)

/-- c23 (§29): a circular segment less than a semicircle (centre `c`, radius `ρ`, chord `PQ`
with midpoint `M ≠ c`) has area height × base × 11 / 14. -/
def c23 : Prop :=
  ∀ (c P Q : Pt) (ρ : ℝ), 0 < ρ → dist P c = ρ → dist Q c = ρ → P ≠ Q → midpoint ℝ P Q ≠ c →
    area {x : Pt | dist x c ≤ ρ ∧ 0 ≤ inner ℝ (x - midpoint ℝ P Q) (midpoint ℝ P Q - c)} =
      (ρ - dist c (midpoint ℝ P Q)) * dist P Q * 11 / 14

/-- A circle (centre `O`, radius `r`) inscribed in triangle `ABC`. -/
def Inscribed (A B C O : Pt) (r : ℝ) : Prop :=
  0 < r ∧ O ∈ interior (convexHull ℝ {A, B, C}) ∧
    Metric.infDist O (line[ℝ, A, B] : Set Pt) = r ∧
    Metric.infDist O (line[ℝ, B, C] : Set Pt) = r ∧
    Metric.infDist O (line[ℝ, C, A] : Set Pt) = r

/-- c24 (§30): in a right triangle a circle can be inscribed, and its diameter is
cathetus + base − hypotenuse. -/
def c24 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    (∃ O r, Inscribed A B C O r) ∧
    ∀ O r, Inscribed A B C O r → 2 * r = dist A C + dist B C - dist A B

/-- c25 (§35): 1² + … + n² = (2n² + n)(n + 1)/6. -/
def c25 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 6 * ∑ k ∈ Icc 1 n, k ^ 2 = (2 * n ^ 2 + n) * (n + 1)

/-- c26 (§38): 1³ + … + n³ = (1 + … + n)². -/
def c26 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Icc 1 n, k ^ 3 = (∑ k ∈ Icc 1 n, k) ^ 2

-- c27 (§39): no Lean (a physical sighting procedure; the sighting condition is not mathematical).

end OldestOpen.Listed.r4u10.Blind
