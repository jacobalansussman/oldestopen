import Mathlib
import OldestOpen.Euclid.Basic

/-!
Blind statements for unit r1u05 (statements only, no proofs).

Conventions:
* Lengths, areas and ratios are real numbers; counting numbers are `ℕ`.
* Plane geometry uses `OldestOpen.Euclid.Pt`, `area`; a "polygon" / "rectilinear figure" is the convex hull
  of a finite set of points (convex rectilinear figures only).
* An inscribed polygon has its vertices on the circle; a circumscribed polygon contains the closed disk.
* Solid geometry uses `E3 := EuclideanSpace ℝ (Fin 3)` or plain real coordinates `(x, y, z)`. A regular solid
  is described by its vertex set: the faces are the triples (resp. quadruples) of vertices forming
  equilateral triangles (resp. squares) of the edge length `s`; "inscribed in a sphere" means all vertices
  are equidistant from one point.
* "a is to b as c is to d" is `a / b = c / d` for positive quantities.
* Mechanical (non straightedge-and-compass) constructions are stated as existence of the configuration
  together with the asserted ratios.
-/

namespace OldestOpen.Listed.r1u05.Blind

open OldestOpen.Euclid EuclideanGeometry Classical

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Polygon = convex hull of a finite set of points. -/
def poly (P : Finset Pt) : Set Pt := convexHull ℝ (P : Set Pt)

/-- `ABCD` is a (nondegenerate) square, vertices in order. -/
def IsSq (A B C D : Pt) : Prop :=
  0 < dist A B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
  ∠ D A B = Real.pi / 2 ∧ ∠ A B C = Real.pi / 2 ∧ ∠ B C D = Real.pi / 2 ∧ ∠ C D A = Real.pi / 2

/-- Equilateral triangular faces of edge `s` among the vertex set `V`. -/
noncomputable def triFaces (V : Finset E3) (s : ℝ) : Finset (Finset E3) :=
  V.powerset.filter (fun t => t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → dist x y = s)

/-- Square faces of side `s` among the vertex set `V`. -/
noncomputable def sqFaces (V : Finset E3) (s : ℝ) : Finset (Finset E3) :=
  V.powerset.filter (fun t => t.card = 4 ∧ ∀ x ∈ t,
    (t.filter (fun y => dist x y = s)).card = 2 ∧ (t.filter (fun y => dist x y = s * Real.sqrt 2)).card = 1)

/-- Number of faces in `F` meeting at the vertex `v`. -/
noncomputable def deg (F : Finset (Finset E3)) (v : E3) : ℕ := (F.filter (fun t => v ∈ t)).card

def OnSphere (V : Finset E3) : Prop := ∃ c : E3, ∃ R : ℝ, 0 < R ∧ ∀ v ∈ V, dist v c = R

/-- Sides of cubes equal to non-cube numbers are incommensurable in length with sides of cube numbers. -/
def c01 : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → (¬ ∃ k : ℕ, k ^ 3 = n) → (∃ k : ℕ, k ^ 3 = m) →
    Irrational ((n : ℝ) ^ ((1 : ℝ) / 3) / (m : ℝ) ^ ((1 : ℝ) / 3))

/-- Taking two mean proportionals between the side `a` and its double doubles the cube. -/
def c03 : Prop :=
  ∀ a x y : ℝ, 0 < a → 0 < x → 0 < y → a / x = x / y → x / y = y / (2 * a) → x ^ 3 = 2 * a ^ 3

/-- Archytas: `A` at the origin, `AΔ = d` on the x-axis, `Γ = c < d`.
Half-cylinder on the circle with diameter `AΔ`; the surface swept by the semicircle on `AΔ`
(perpendicular to the base plane) rotating about the axis through `A`; the cone from rotating `AΠ`
about `AΔ`, `AΠ` making the angle with cosine `c/d`. At a common point `K ≠ A`, with `I` the foot of `K` on
the base plane: `AΔ : AK = AK : AI = AI : AM`, `AM = Γ`. -/
def c07 : Prop :=
  ∀ c d : ℝ, 0 < c → c < d →
    let cyl : ℝ → ℝ → ℝ → Prop := fun x y _ => (x - d / 2) ^ 2 + y ^ 2 = (d / 2) ^ 2
    let tor : ℝ → ℝ → ℝ → Prop := fun x y z => x ^ 2 + y ^ 2 + z ^ 2 = d * Real.sqrt (x ^ 2 + y ^ 2)
    let cone : ℝ → ℝ → ℝ → Prop := fun x y z => d * x = c * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    (∃ x y z : ℝ, 0 < z ∧ cyl x y z ∧ tor x y z ∧ cone x y z) ∧
    ∀ x y z : ℝ, (x, y, z) ≠ (0, 0, 0) → cyl x y z → tor x y z → cone x y z →
      let AK := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
      let AI := Real.sqrt (x ^ 2 + y ^ 2)
      d / AK = AK / AI ∧ AK / AI = AI / c

/-- Arithmetic mean: the ratio of the greater terms is smaller than that of the smaller terms. -/
def c08 : Prop :=
  ∀ a b c : ℝ, 0 < c → c < b → b < a → a - b = b - c → a / b < b / c

/-- Geometric mean: the greater and smaller terms make an equal ratio. -/
def c09 : Prop :=
  ∀ a b c : ℝ, 0 < c → c < b → b < a → a / b = b / c → a / b = b / c

/-- Harmonic mean: the first exceeds the second by the same part of itself as the middle exceeds the
third by part of the third; then the ratio of the greater terms is greater. -/
def c10 : Prop :=
  ∀ a b c : ℝ, 0 < c → c < b → b < a → (a - b) / a = (b - c) / c → a / b > b / c

/-- Two mean proportionals can be found between any two given lines. -/
def c11 : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c → ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ a / x = x / y ∧ x / y = y / c

/-- Equals taken from unequals leave unequals. -/
def c12 : Prop := ∀ a b c : ℝ, a ≠ b → a - c ≠ b - c

/-- No number is a mean proportional between two numbers in a superparticular ratio `(n+1):n`. -/
def c13 : Prop :=
  ∀ a b n : ℕ, 0 < n → 0 < b → a * n = b * (n + 1) → ¬ ∃ m : ℕ, m * m = a * b

/-- The least numbers in a ratio are coprime; least numbers of a superparticular ratio differ by one. -/
def c14 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → (∀ c d : ℕ, 0 < c → 0 < d → a * d = b * c → a ≤ c) →
    Nat.Coprime a b ∧ ∀ n : ℕ, 0 < n → a * n = b * (n + 1) → a = b + 1

/-- One added to an even number makes an odd one, added to an odd one makes an even one. -/
def c15 : Prop := ∀ n : ℕ, (Even n → Odd (n + 1)) ∧ (Odd n → Even (n + 1))

/-- Bryson: a square between the inscribed and the circumscribed square equals the circle. -/
def c16 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ A B C D E F G H P Q R S : Pt,
    IsSq A B C D → IsSq E F G H → IsSq P Q R S →
    ({A, B, C, D} : Set Pt) ⊆ Metric.sphere O r → Metric.closedBall O r ⊆ convexHull ℝ {E, F, G, H} →
    area (convexHull ℝ {A, B, C, D}) < area (convexHull ℝ {P, Q, R, S}) →
    area (convexHull ℝ {P, Q, R, S}) < area (convexHull ℝ {E, F, G, H}) →
    area (convexHull ℝ {P, Q, R, S}) = area (Metric.closedBall O r)

/-- Bryson's axiom: things greater and less than the same things are equal to one another. -/
def c17 : Prop := ∀ x y a b : ℝ, a < x → x < b → a < y → y < b → x = y

/-- The circle is greater than every inscribed and less than every circumscribed polygon. -/
def c18 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    (∀ P : Finset Pt, (P : Set Pt) ⊆ Metric.sphere O r → area (poly P) < area (Metric.closedBall O r)) ∧
    (∀ P : Finset Pt, Metric.closedBall O r ⊆ poly P → area (Metric.closedBall O r) < area (poly P))

/-- A polygon drawn between an inscribed and a circumscribed polygon equals the circle. -/
def c19 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ P Q R : Finset Pt,
    (P : Set Pt) ⊆ Metric.sphere O r → Metric.closedBall O r ⊆ poly R →
    area (poly P) < area (poly Q) → area (poly Q) < area (poly R) →
    area (poly Q) = area (Metric.closedBall O r)

/-- As `c19` for rectilinear figures, and every rectilinear figure can be squared, so the circle is squared. -/
def c20 : Prop :=
  c19 ∧ ∀ Q : Finset Pt, ∃ A B C D : Pt, IsSq A B C D ∧ area (convexHull ℝ {A, B, C, D}) = area (poly Q)

/-- Proclus' Bryson: there are rectilinear figures greater and less than the circle, hence one equal. -/
def c21 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    (∃ P : Finset Pt, area (poly P) < area (Metric.closedBall O r)) ∧
    (∃ P : Finset Pt, area (Metric.closedBall O r) < area (poly P)) ∧
    ∃ P : Finset Pt, area (poly P) = area (Metric.closedBall O r)

/-- Not wherever number is, is there the odd. -/
def c22 : Prop := ∃ n : ℕ, ¬ Odd n

/-- Two things together even may each be odd, or each be even. -/
def c24 : Prop :=
  (∃ a b : ℕ, Odd a ∧ Odd b ∧ Even (a + b)) ∧ (∃ a b : ℕ, Even a ∧ Even b ∧ Even (a + b))

/-- Two irrationals may together be rational, or together irrational. -/
def c25 : Prop :=
  (∃ x y : ℝ, Irrational x ∧ Irrational y ∧ ¬ Irrational (x + y)) ∧
  (∃ x y : ℝ, Irrational x ∧ Irrational y ∧ Irrational (x + y))

/-- The diagonal of the unit square is "in power two feet"; the diagonal of the square on that diagonal
is "in power four feet". -/
def c26 : Prop :=
  (∀ A B C : Pt, dist A B = 1 → dist B C = 1 → ∠ A B C = Real.pi / 2 → dist A C ^ 2 = 2) ∧
  (∀ A C E : Pt, dist A C ^ 2 = 2 → dist C E = dist A C → ∠ A C E = Real.pi / 2 → dist A E ^ 2 = 4)

/-- One added to a pair gives three; three odd, two even; two is twice one, three thrice one;
twice three and thrice two. -/
def c27 : Prop :=
  2 + 1 = 3 ∧ Odd 3 ∧ Even 2 ∧ 2 = 2 * 1 ∧ 3 = 3 * 1 ∧ 2 * 3 = 3 * 2

/-- Adding equals to unequals leaves the difference as it was. -/
def c28 : Prop := ∀ a b c : ℝ, (a + c) - (b + c) = a - b

/-- Adding an equal to a greater and a lesser time, the greater exceeds by a smaller fraction. -/
def c29 : Prop := ∀ a b c : ℝ, 0 < b → b < a → 0 < c → (a + c) / (b + c) < a / b

/-- Three, five and half of all numbers are odd; two, four and the rest are even. -/
def c30 : Prop :=
  Odd 3 ∧ Odd 5 ∧ Even 2 ∧ Even 4 ∧ (∀ n : ℕ, ¬ Odd n → Even n) ∧
  ∀ N : ℕ, ((Finset.range (2 * N)).filter Odd).card = N

/-- Three is never even. -/
def c31 : Prop := ¬ Even 3

/-- Five does not admit the even, and ten, the double of five, does not admit the odd. -/
def c32 : Prop := ¬ Even 5 ∧ 10 = 2 * 5 ∧ ¬ Odd 10

/-- One-and-a-half and other mixed fractions, one-third and other simple fractions, are not whole. -/
def c33 : Prop :=
  (¬ ∃ n : ℤ, (3 / 2 : ℚ) = n) ∧ (¬ ∃ n : ℤ, (1 / 3 : ℚ) = n) ∧
  ∀ m p k : ℕ, 0 < p → p < k → ¬ ∃ n : ℤ, ((m : ℚ) + (p : ℚ) / k) = n

/-- Plato's rule: even leg `2m`, other leg `m² - 1`, hypotenuse `m² + 1`. -/
def c34 : Prop := ∀ m : ℕ, 0 < m → (2 * m) ^ 2 + (m ^ 2 - 1) ^ 2 = (m ^ 2 + 1) ^ 2

/-- Plato's mean proportionals: `AB ⊥ BΓ`, produced to `Δ` and `E`; right angles `ΓΔE`, `ΔEA`;
then `ΓB : BΔ = ΔB : BE = EB : BA`. -/
def c35 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → Γ ≠ B → ∠ A B Γ = Real.pi / 2 →
    (∃ Δ E : Pt, Sbtw ℝ A B Δ ∧ Sbtw ℝ Γ B E ∧ ∠ Γ Δ E = Real.pi / 2 ∧ ∠ Δ E A = Real.pi / 2) ∧
    ∀ Δ E : Pt, Sbtw ℝ A B Δ → Sbtw ℝ Γ B E → ∠ Γ Δ E = Real.pi / 2 → ∠ Δ E A = Real.pi / 2 →
      dist Γ B / dist B Δ = dist Δ B / dist B E ∧ dist Δ B / dist B E = dist E B / dist B A

/-- If first : middle = middle : last, then last : middle = middle : first. -/
def c36 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b = b / c → c / b = b / a

/-- One mean joins planes (squares), but solids (cubes) are never joined by one mean, always by two. -/
def c37 : Prop :=
  (∀ a b : ℕ, ∃ m : ℕ, a ^ 2 * b ^ 2 = m ^ 2) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → ¬ ∃ m : ℕ, a ^ 3 * b ^ 3 = m ^ 2) ∧
  (∀ a b : ℕ, ∃ m n : ℕ, a ^ 3 * n = m ^ 2 ∧ m * b ^ 3 = n ^ 2)

/-- Each double and triple interval can be filled with a harmonic and an arithmetic mean. -/
def c38 : Prop :=
  ∀ a : ℝ, 0 < a → ∀ k : ℝ, (k = 2 ∨ k = 3) →
    ∃ h m : ℝ, a < h ∧ h < k * a ∧ (h - a) / a = (k * a - h) / (k * a) ∧
      a < m ∧ m < k * a ∧ m - a = k * a - m

/-- The inserted means make intervals of 3:2, 4:3 and 9:8. -/
def c39 : Prop :=
  let H : ℚ → ℚ := fun k => 2 * k / (1 + k)
  let A : ℚ → ℚ := fun k => (1 + k) / 2
  H 2 / 1 = 4 / 3 ∧ A 2 / H 2 = 9 / 8 ∧ 2 / A 2 = 4 / 3 ∧
  H 3 / 1 = 3 / 2 ∧ A 3 / H 3 = 4 / 3 ∧ 3 / A 3 = 3 / 2

/-- Every rectilinear figure is made of triangles, and every triangle is split into two right triangles. -/
def c40 : Prop :=
  (∀ P : Finset Pt, ∃ T : Finset (Pt × Pt × Pt),
      poly P = ⋃ t ∈ T, convexHull ℝ ({t.1, t.2.1, t.2.2} : Set Pt)) ∧
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∃ D : Pt,
    (Sbtw ℝ B D C ∧ ∠ A D B = Real.pi / 2) ∨ (Sbtw ℝ A D C ∧ ∠ B D A = Real.pi / 2) ∨
    (Sbtw ℝ A D B ∧ ∠ C D A = Real.pi / 2)

/-- The isosceles right triangle has one shape, the scalene right triangle infinitely many. -/
def c41 : Prop :=
  (∀ a b c : ℝ, 0 < a → a = b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 → c / a = Real.sqrt 2) ∧
  Set.Infinite {r : ℝ | ∃ a b c : ℝ, 0 < a ∧ a < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ r = b / a}

/-- The half-equilateral triangle: hypotenuse twice the lesser side; the greater side is triple in square. -/
def c42 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → a ^ 2 + b ^ 2 = c ^ 2 → c = 2 * a → b ^ 2 = 3 * a ^ 2

/-- Six half-equilateral triangles about the centre make one equilateral triangle. -/
def c43 : Prop :=
  ∀ A B C O : Pt, 0 < dist A B → dist A B = dist B C → dist B C = dist C A →
    dist O A = dist O B → dist O B = dist O C →
    let half : Pt → Pt → Prop := fun M V => ∠ O M V = Real.pi / 2 ∧ dist O V = 2 * dist O M
    let Mab := midpoint ℝ A B
    let Mbc := midpoint ℝ B C
    let Mca := midpoint ℝ C A
    half Mab A ∧ half Mab B ∧ half Mbc B ∧ half Mbc C ∧ half Mca C ∧ half Mca A ∧
    convexHull ℝ {A, B, C} =
      convexHull ℝ {O, Mab, A} ∪ convexHull ℝ {O, Mab, B} ∪ convexHull ℝ {O, Mbc, B} ∪
      convexHull ℝ {O, Mbc, C} ∪ convexHull ℝ {O, Mca, C} ∪ convexHull ℝ {O, Mca, A}

/-- Pyramid: four equilateral triangles, three plane angles at each of four solid angles (three angles of
an equilateral triangle make two right angles, the most obtuse plane angle); inscribed in a sphere. -/
def c44 : Prop :=
  3 * (Real.pi / 3) = Real.pi ∧
  ∃ V : Finset E3, ∃ s : ℝ, 0 < s ∧ V.card = 4 ∧ (triFaces V s).card = 4 ∧
    (∀ v ∈ V, deg (triFaces V s) v = 3) ∧ OnSphere V

/-- Octahedron: eight equilateral triangles, six solid angles of four plane angles each. -/
def c45 : Prop :=
  ∃ V : Finset E3, ∃ s : ℝ, 0 < s ∧ V.card = 6 ∧ (triFaces V s).card = 8 ∧
    (∀ v ∈ V, deg (triFaces V s) v = 4) ∧ OnSphere V

/-- Icosahedron: 120 elemental triangles (six per equilateral face), twelve solid angles of five
equilateral triangles each, twenty equilateral faces. -/
def c46 : Prop :=
  20 * 6 = 120 ∧
  ∃ V : Finset E3, ∃ s : ℝ, 0 < s ∧ V.card = 12 ∧ (triFaces V s).card = 20 ∧
    (∀ v ∈ V, deg (triFaces V s) v = 5) ∧ OnSphere V

/-- Four isosceles right triangles with right angles at the centre make a square; six squares make a cube
with eight solid angles of three plane right angles each. -/
def c47 : Prop :=
  (∀ A B C D : Pt, IsSq A B C D →
    let O := midpoint ℝ A C
    O = midpoint ℝ B D ∧
    ∠ A O B = Real.pi / 2 ∧ ∠ B O C = Real.pi / 2 ∧ ∠ C O D = Real.pi / 2 ∧ ∠ D O A = Real.pi / 2 ∧
    dist O A = dist O B ∧ dist O B = dist O C ∧ dist O C = dist O D ∧
    convexHull ℝ {A, B, C, D} =
      convexHull ℝ {O, A, B} ∪ convexHull ℝ {O, B, C} ∪ convexHull ℝ {O, C, D} ∪ convexHull ℝ {O, D, A}) ∧
  ∃ V : Finset E3, ∃ s : ℝ, 0 < s ∧ V.card = 8 ∧ (sqFaces V s).card = 6 ∧
    (∀ v ∈ V, deg (sqFaces V s) v = 3) ∧ OnSphere V

/-- Not all lines (magnitudes) are commensurable with one another; some are, some are not. -/
def c49 : Prop :=
  (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ Irrational (x / y)) ∧ (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ¬ Irrational (x / y))

/-- The perfect number must be even so that odds and evens up to it are equal in count; odd comes first,
so if the last were not even the odds would exceed. -/
def c50 : Prop :=
  Odd 1 ∧ ∀ n : ℕ,
    ((((Finset.Icc 1 n).filter Odd).card = ((Finset.Icc 1 n).filter Even).card) ↔ Even n) ∧
    (¬ Even n → ((Finset.Icc 1 n).filter Even).card < ((Finset.Icc 1 n).filter Odd).card)

end OldestOpen.Listed.r1u05.Blind
