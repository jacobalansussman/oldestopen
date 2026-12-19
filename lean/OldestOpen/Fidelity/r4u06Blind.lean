import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r4u06, blind statements (Hero via an-Nayrizi on Euclid II-IV, VII-VIII; Menelaus, Sphaerica I)

Conventions not fixed by the rules:
* Plane claims live in `Pt` (Euclid/Basic). "The rectangle contained by `x, y`" in Book II is the product of the
  lengths `x * y`, "the square on `x`" is `x ^ 2` (Book II compares these magnitudes, not placed regions).
* "Nearer the centre" (III.7, III.8 extensions): read as making the smaller angle with the line through the centre
  (Euclid's sense, R8); a line from an outside point "cutting" the circle ends at the far intersection,
  one falling on the "convex circumference" ends at the near intersection.
* A circle segment is the closed disc cut off by a chord, on the side of a named arc point `p`.
* A tangent ("touching" line) meets the circle in exactly one point.
* Touching circles: externally = open discs disjoint; internally = closed inner disc inside closed outer disc.
* Polygons: `P : Fin (n+3) → Pt` in order, strictly convex (all other vertices strictly on one side of each side).
* Sphere (Menelaus): the unit sphere in `ℝ³`; arcs are great-circle arcs, measured by the central angle `arc`;
  the angle at a vertex `a` between arcs to `x`, `y` is the dihedral angle of their planes (Sphaerica def. 4),
  i.e. the angle between the tangent vectors at `a`. A spherical triangle has vertices not on one great circle
  (each side less than a semicircle). The exterior angle made by producing `AΓ` beyond `Γ` is `π - ∠Γ`.
* On the sphere there is no compass framework, so the construction I.1 asserts existence only. Equal arcs of the
  equal small circles about the vertices (I.1 corollary) are taken as equal chords.
-/

namespace OldestOpen.Listed.r4u06.Blind

open EuclideanGeometry OldestOpen.Euclid

/-! ## Plane helpers -/

/-- Circle segment cut off by chord `ab` of the circle `(o, r)`, on the side of the arc point `p`. -/
def seg (o : Pt) (r : ℝ) (a b p : Pt) : Set Pt :=
  {x | dist x o ≤ r ∧ (x ∈ line[ℝ, a, b] ∨ (line[ℝ, a, b]).SSameSide x p)}

/-- Two figures are similar: one is the image of the other under a similarity. -/
def Similar (S T : Set Pt) : Prop :=
  ∃ f : Pt → Pt, ∃ k : ℝ, 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' S = T

/-- A strictly convex polygon with `n+3` vertices in order. -/
def ConvexPoly {n : ℕ} (P : Fin (n + 3) → Pt) : Prop :=
  Function.Injective P ∧ ∀ i j k : Fin (n + 3), j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P k)

/-- An equilateral and equiangular rectilinear figure. -/
def RegularPoly {n : ℕ} (P : Fin (n + 3) → Pt) : Prop :=
  ConvexPoly P ∧ (∀ i, dist (P i) (P (i + 1)) = dist (P 0) (P 1)) ∧
    ∀ i, ∠ (P i) (P (i + 1)) (P (i + 1 + 1)) = ∠ (P 0) (P 1) (P 2)

/-! ## Hero on Elements II -/

/-- II.5: `ab` bisected at `g`, cut unequally at `d`: `ad·db + gd² = gb²`. -/
def c01 : Prop :=
  ∀ a b g d : Pt, a ≠ b → g = midpoint ℝ a b → Sbtw ℝ a d b → d ≠ g →
    dist a d * dist d b + dist g d ^ 2 = dist g b ^ 2

/-- II.6: `ab` bisected at `g`, `bd` added in a straight line: `ad·db + gb² = gd²`. -/
def c02 : Prop :=
  ∀ a b g d : Pt, a ≠ b → g = midpoint ℝ a b → Sbtw ℝ a b d →
    dist a d * dist d b + dist g b ^ 2 = dist g d ^ 2

/-- II.7: `ab` cut at `g`: `ab² + bg² = 2·ab·bg + ag²`. -/
def c03 : Prop :=
  ∀ a b g : Pt, Sbtw ℝ a g b →
    dist a b ^ 2 + dist b g ^ 2 = 2 * (dist a b * dist b g) + dist a g ^ 2

/-- II.8: `ab` cut at `g`, `bd = bg` added: `4·ab·bg + ag² = ad²`. -/
def c04 : Prop :=
  ∀ a b g d : Pt, Sbtw ℝ a g b → Sbtw ℝ a b d → dist b d = dist b g →
    4 * (dist a b * dist b g) + dist a g ^ 2 = dist a d ^ 2

/-- II.9: `ab` bisected at `g`, cut unequally at `d`: `ad² + db² = 2(ag² + gd²)`. -/
def c05 : Prop :=
  ∀ a b g d : Pt, a ≠ b → g = midpoint ℝ a b → Sbtw ℝ a d b → d ≠ g →
    dist a d ^ 2 + dist d b ^ 2 = 2 * (dist a g ^ 2 + dist g d ^ 2)

/-- II.10: `ab` bisected at `g`, produced to `d`: `ad² + db² = 2(ag² + gd²)`. -/
def c06 : Prop :=
  ∀ a b g d : Pt, a ≠ b → g = midpoint ℝ a b → Sbtw ℝ a b d →
    dist a d ^ 2 + dist d b ^ 2 = 2 * (dist a g ^ 2 + dist g d ^ 2)

/-- II.11 (Hero's construction): a given line `ab` can be cut at `e` so that `ab·ae = be²`; and Hero's way does it:
`ag ⟂ ab` at `a` with `ag = ab/2`, `d` on `gb` with `gd = ga`, `e` on `ab` with `be = bd`. -/
def c07 : Prop :=
  (∀ a b : Pt, a ≠ b → ∃ e, Constructible {a, b} e ∧ Sbtw ℝ a e b ∧
      dist a b * dist a e = dist b e ^ 2) ∧
  (∀ a b g d e : Pt, a ≠ b → ∠ g a b = Real.pi / 2 → dist a g = dist a b / 2 →
      Wbtw ℝ g d b → dist g d = dist g a → Wbtw ℝ a e b → dist b e = dist b d →
      dist a b * dist a e = dist b e ^ 2)

/-- Converse of II.12: if `bg² > ab² + ag²` the angle `bag` is obtuse. -/
def c08 : Prop :=
  ∀ a b g : Pt, AffineIndependent ℝ ![a, b, g] →
    dist b g ^ 2 > dist a b ^ 2 + dist a g ^ 2 → ∠ b a g > Real.pi / 2

/-- Converse of II.13: if `bg² < ab² + ag²` the angle `bag` is acute. -/
def c09 : Prop :=
  ∀ a b g : Pt, AffineIndependent ℝ ![a, b, g] →
    dist b g ^ 2 < dist a b ^ 2 + dist a g ^ 2 → ∠ b a g < Real.pi / 2

/-! ## Hero on Elements III -/

/-- III def. 1: circles with equal diameters have equal radii; circles with equal radii are equal (congruent). -/
def c10 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    (Metric.diam (Metric.sphere c₁ r₁) = Metric.diam (Metric.sphere c₂ r₂) → r₁ = r₂) ∧
    (r₁ = r₂ → ∃ f : Pt ≃ᵢ Pt, f '' Metric.sphere c₁ r₁ = Metric.sphere c₂ r₂)

/-- Similar segments have equal angles in them, and conversely. -/
def c11 : Prop :=
  ∀ (o a b p o' a' b' p' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
    dist a o = r → dist b o = r → dist p o = r → a ≠ b → p ≠ a → p ≠ b →
    dist a' o' = r' → dist b' o' = r' → dist p' o' = r' → a' ≠ b' → p' ≠ a' → p' ≠ b' →
    (Similar (seg o r a b p) (seg o' r' a' b' p') ↔ ∠ a p b = ∠ a' p' b')

/-- III.7 extended: from `e` on a diameter (not the centre `d`), of two lines to the circle on opposite sides of
the diameter, the one nearer the line through the centre is greater. -/
def c12 : Prop :=
  ∀ (d e a z : Pt) (r : ℝ), dist e d < r → e ≠ d → dist a d = r → dist z d = r →
    (line[ℝ, d, e]).SOppSide a z → ∠ a e d < ∠ z e d → dist e z < dist e a

/-- III.8 extended: from an outside point `d`, of two lines cutting the circle (to the concave circumference) on
opposite sides of the diameter, the one nearer the centre is greater. -/
def c13 : Prop :=
  ∀ (o d a e : Pt) (r : ℝ), 0 < r → r < dist d o → dist a o = r → dist e o = r →
    (∃ p, dist p o = r ∧ p ≠ a ∧ Wbtw ℝ d p a) → (∃ p, dist p o = r ∧ p ≠ e ∧ Wbtw ℝ d p e) →
    (line[ℝ, o, d]).SOppSide a e → ∠ a d o < ∠ e d o → dist d e < dist d a

/-- III.8 extended: of the lines from an outside point to the convex circumference on opposite sides of the
diameter, the one nearer the least line is less. -/
def c14 : Prop :=
  ∀ (o d a e : Pt) (r : ℝ), 0 < r → r < dist d o → dist a o = r → dist e o = r →
    (∃ p, dist p o = r ∧ p ≠ a ∧ Wbtw ℝ d a p) → (∃ p, dist p o = r ∧ p ≠ e ∧ Wbtw ℝ d e p) →
    (line[ℝ, o, d]).SOppSide a e → ∠ a d o < ∠ e d o → dist d a < dist d e

/-- III.10: a circle does not cut a circle in more than two points. -/
def c15 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → (c₁ ≠ c₂ ∨ r₁ ≠ r₂) →
    ¬ ∃ p q s : Pt, p ≠ q ∧ p ≠ s ∧ q ≠ s ∧
      p ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ ∧ q ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ ∧
      s ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂

/-- III.11/12 for external contact: the line through the centres passes through the point of contact. -/
def c16 : Prop :=
  ∀ (c₁ c₂ g : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ = {g} → Metric.ball c₁ r₁ ∩ Metric.ball c₂ r₂ = ∅ →
    g ∈ line[ℝ, c₁, c₂]

/-- A straight line does not cut a circle in more than two points. -/
def c17 : Prop :=
  ∀ (o p q : Pt) (r : ℝ), 0 < r → p ≠ q →
    ¬ ∃ x y z : Pt, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∈ line[ℝ, p, q] ∧ y ∈ line[ℝ, p, q] ∧ z ∈ line[ℝ, p, q] ∧
      dist x o = r ∧ dist y o = r ∧ dist z o = r

/-- III.13: circles touching internally touch in at most one point; the inner centre lies within the outer. -/
def c18 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → (c₁ ≠ c₂ ∨ r₁ ≠ r₂) →
    Metric.closedBall c₂ r₂ ⊆ Metric.closedBall c₁ r₁ →
    (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂).Subsingleton ∧ c₂ ∈ Metric.ball c₁ r₁

/-- Hero on III.14: the centre lies between two equal (non-meeting) chords, on neither and outside neither. -/
def c19 : Prop :=
  ∀ (o a b g d : Pt) (r : ℝ), 0 < r → dist a o = r → dist b o = r → dist g o = r → dist d o = r →
    a ≠ b → g ≠ d → dist a b = dist g d → segment ℝ a b ∩ segment ℝ g d = ∅ →
    (line[ℝ, a, b]).SSameSide o g ∧ (line[ℝ, a, b]).SSameSide o d ∧
    (line[ℝ, g, d]).SSameSide o a ∧ (line[ℝ, g, d]).SSameSide o b

/-- Hero's direct proof: for parallel equal chords `ab, gd`, the crossing point of `ag, bd` is the centre; for
non-parallel ones, meeting at `e`, the centre is on the line from `e` through the crossing `t` of `ag, bd`. -/
def c20 : Prop :=
  ∀ (o a b g d : Pt) (r : ℝ), 0 < r → dist a o = r → dist b o = r → dist g o = r → dist d o = r →
    a ≠ b → g ≠ d → dist a b = dist g d → line[ℝ, a, b] ≠ line[ℝ, g, d] →
    ((line[ℝ, a, b]).Parallel (line[ℝ, g, d]) →
        ∀ e, e ∈ segment ℝ a g → e ∈ segment ℝ b d → e = o) ∧
    (¬ (line[ℝ, a, b]).Parallel (line[ℝ, g, d]) →
        ∀ e t, e ∈ line[ℝ, a, b] → e ∈ line[ℝ, g, d] → t ∈ segment ℝ a g → t ∈ segment ℝ b d →
          e ≠ t → o ∈ line[ℝ, e, t])

/-- Equal chords `ab, ad` meeting on the circumference: the centre is on the line from `a` through the midpoint
of `bd`. -/
def c21 : Prop :=
  ∀ (o a b d : Pt) (r : ℝ), 0 < r → dist a o = r → dist b o = r → dist d o = r →
    a ≠ b → a ≠ d → b ≠ d → dist a b = dist a d → o ∈ line[ℝ, a, midpoint ℝ b d]

/-- III.17: no tangent from a point inside; at a point on the circle the perpendicular to the radius touches;
from a point outside two tangents can be drawn, and any two tangents from it are equal. -/
def c22 : Prop :=
  ∀ (o c : Pt) (r : ℝ), 0 < r → dist c o = r →
    (∀ p, dist p o < r → ∀ q, q ≠ p → ¬ ∃ x, (line[ℝ, p, q] : Set Pt) ∩ Metric.sphere o r = {x}) ∧
    (∀ p q, dist p o = r → q ≠ p → ∠ o p q = Real.pi / 2 → (line[ℝ, p, q] : Set Pt) ∩ Metric.sphere o r = {p}) ∧
    (∀ p, r < dist p o →
      (∃ t₁ t₂, t₁ ≠ t₂ ∧ Constructible {o, c, p} t₁ ∧ Constructible {o, c, p} t₂ ∧
        (line[ℝ, p, t₁] : Set Pt) ∩ Metric.sphere o r = {t₁} ∧ (line[ℝ, p, t₂] : Set Pt) ∩ Metric.sphere o r = {t₂}) ∧
      ∀ t₁ t₂, dist t₁ o = r → dist t₂ o = r →
        (line[ℝ, p, t₁] : Set Pt) ∩ Metric.sphere o r = {t₁} → (line[ℝ, p, t₂] : Set Pt) ∩ Metric.sphere o r = {t₂} →
        dist p t₁ = dist p t₂)

/-- III.20, crossing case: the angle at the centre `d` is double the angle at `e` on the same arc when `gd` cuts
`eb`. -/
def c23 : Prop :=
  ∀ (d g b e : Pt) (r : ℝ), 0 < r → dist g d = r → dist b d = r → dist e d = r →
    g ≠ b → e ≠ g → e ≠ b → (segment ℝ g d ∩ segment ℝ e b).Nonempty →
    ∠ g d b = 2 * ∠ g e b

/-- III.20 universally: the angle `geb` at the centre is double every angle on the arc on the centre's side, and
the rest of four right angles at the centre is double every angle on the other arc. -/
def c24 : Prop :=
  ∀ (e g b : Pt) (r : ℝ), 0 < r → dist g e = r → dist b e = r → g ≠ b → e ∉ line[ℝ, g, b] →
    (∀ a, dist a e = r → (line[ℝ, g, b]).SSameSide a e → ∠ g e b = 2 * ∠ g a b) ∧
    (∀ t, dist t e = r → (line[ℝ, g, b]).SOppSide t e → 2 * Real.pi - ∠ g e b = 2 * ∠ g t b)

/-- III.21: all angles in one segment are equal. -/
def c25 : Prop :=
  ∀ (o g b a a' : Pt) (r : ℝ), 0 < r → dist g o = r → dist b o = r → dist a o = r → dist a' o = r →
    g ≠ b → (line[ℝ, g, b]).SSameSide a a' → ∠ g a b = ∠ g a' b

/-- III.22: opposite angles of a quadrilateral in a circle make two right angles. -/
def c26 : Prop :=
  ∀ (o a b c d : Pt) (r : ℝ), 0 < r → dist a o = r → dist b o = r → dist c o = r → dist d o = r →
    (line[ℝ, b, d]).SOppSide a c → (line[ℝ, a, c]).SOppSide b d →
    ∠ d a b + ∠ b c d = Real.pi ∧ ∠ a b c + ∠ c d a = Real.pi

/-- III.25 (Hero): the circle of a given segment can be completed; with `b` the midpoint of the arc and `d` the
foot on the chord, the point `c` of `bd` with `∠bgc = ∠gbd` is the centre, which is at `d`, outside, or inside
the segment as it is a semicircle, less, or greater. -/
def c27 : Prop :=
  ∀ (o a b g : Pt) (r : ℝ), 0 < r → dist a o = r → dist b o = r → dist g o = r →
    a ≠ g → b ≠ a → b ≠ g →
    Constructible {a, b, g} o ∧
    (dist b a = dist b g →
      (∀ c, c ∈ line[ℝ, b, midpoint ℝ a g] → ∠ b g c = ∠ g b (midpoint ℝ a g) → c = o) ∧
      (o = midpoint ℝ a g ↔ area (seg o r a g b) = Real.pi * r ^ 2 / 2) ∧
      ((line[ℝ, a, g]).SOppSide o b ↔ area (seg o r a g b) < Real.pi * r ^ 2 / 2) ∧
      ((line[ℝ, a, g]).SSameSide o b ↔ area (seg o r a g b) > Real.pi * r ^ 2 / 2))

/-! ## Hero on Elements IV -/

/-- On IV.2: with `∠hab = ∠dez` (`h, a, t` on the tangent), the line `ag` on `b`'s side with `∠tag = ∠dze` falls
strictly within the angle `tab`. -/
def c28 : Prop :=
  ∀ d e z h a t b g : Pt, AffineIndependent ℝ ![d, e, z] → Sbtw ℝ h a t → b ∉ line[ℝ, h, t] →
    ∠ h a b = ∠ d e z → (line[ℝ, h, t]).SSameSide g b → ∠ t a g = ∠ d z e → ∠ t a g < ∠ t a b

/-- In every equilateral and equiangular rectilinear figure there is a point inside it equidistant from all the
angles, from which all perpendiculars to the sides are equal: the centre of the circles about it and in it. -/
def c29 : Prop :=
  ∀ (n : ℕ) (P : Fin (n + 3) → Pt), RegularPoly P →
    ∃ h, h ∈ interior (convexHull ℝ (Set.range P)) ∧ ∃ R ρ : ℝ, 0 < R ∧ 0 < ρ ∧
      (∀ i, dist h (P i) = R) ∧
      ∀ i, ∃ f ∈ segment ℝ (P i) (P (i + 1)), dist h f = ρ ∧
        ∀ x ∈ line[ℝ, P i, P (i + 1)], ρ ≤ dist h x

/-- In a regular hexagon `abgdez`, the bisector of `abg` passes through `e`, bisects the angle at `e`, and cuts
the diagonal `zd` at right angles. -/
def c30 : Prop :=
  ∀ P : Fin 6 → Pt, RegularPoly (n := 3) P →
    ∠ (P 0) (P 1) (P 4) = ∠ (P 2) (P 1) (P 4) ∧ ∠ (P 5) (P 4) (P 1) = ∠ (P 3) (P 4) (P 1) ∧
    ∃ t, Sbtw ℝ (P 5) t (P 3) ∧ Sbtw ℝ (P 1) t (P 4) ∧ ∠ (P 1) t (P 5) = Real.pi / 2

/-! ## Hero on Elements VII-VIII -/

/-- From VII.2: a number measuring two numbers measures their sum; one measuring a number and a part taken from
it measures the remainder. -/
def c31 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    (a ∣ b → a ∣ c → a ∣ b + c) ∧ (a ∣ b → a ∣ c → c < b → a ∣ b - c)

/-- VII.3 extended: for any number of given numbers, Euclid's method (iterated) finds the greatest common measure,
which every common measure measures. -/
def c32 : Prop :=
  ∀ l : List ℕ, l ≠ [] → (∀ x ∈ l, 0 < x) →
    (∀ x ∈ l, l.foldr Nat.gcd 0 ∣ x) ∧ ∀ h, 0 < h → (∀ x ∈ l, h ∣ x) → h ∣ l.foldr Nat.gcd 0

/-- VII.19 for three numbers: `a : b = b : c` iff `a·c = b²`. -/
def c33 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ((a : ℚ) / b = (b : ℚ) / c ↔ a * c = b * b)

/-- Similar plane numbers (VII def. 21): products of two numbers with proportional sides. -/
def SimPlane (m n : ℕ) : Prop :=
  ∃ p q p' q' : ℕ, 0 < p ∧ 0 < q ∧ 0 < p' ∧ 0 < q' ∧ m = p * q ∧ n = p' * q' ∧ p * q' = p' * q

/-- Similar solid numbers: products of three numbers with proportional sides. -/
def SimSolid (m n : ℕ) : Prop :=
  ∃ p q s p' q' s' : ℕ, 0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < p' ∧ 0 < q' ∧ 0 < s' ∧
    m = p * q * s ∧ n = p' * q' * s' ∧ p * q' = p' * q ∧ q * s' = q' * s

/-- Two numbers in the ratio of a square number to a square number are similar plane numbers. -/
def c34 : Prop :=
  ∀ m n s t : ℕ, 0 < m → 0 < n → 0 < s → 0 < t →
    (m : ℚ) / n = ((s : ℚ) * s) / ((t : ℚ) * t) → SimPlane m n

/-- Two numbers in the ratio of a cube number to a cube number are similar solid numbers. -/
def c35 : Prop :=
  ∀ m n s t : ℕ, 0 < m → 0 < n → 0 < s → 0 < t →
    (m : ℚ) / n = ((s : ℚ) * s * s) / ((t : ℚ) * t * t) → SimSolid m n

/-! ## Menelaus, Sphaerica I -/

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of the (unit) sphere. -/
def OnS (x : E3) : Prop := ‖x‖ = 1

/-- Great-circle arc between two points of the sphere, as a central angle. -/
noncomputable def arc (x y : E3) : ℝ := InnerProductGeometry.angle x y

/-- Tangent direction at `a` of the great-circle arc towards `x`. -/
noncomputable def tang (a x : E3) : E3 := x - (@inner ℝ _ _ a x) • a

/-- Spherical angle at `a` between the arcs `ax`, `ay` (inclination of their planes, defs. 3-4). -/
noncomputable def sang (x a y : E3) : ℝ := InnerProductGeometry.angle (tang a x) (tang a y)

/-- A spherical triangle: three points of the sphere not on one great circle. -/
def STri (a b c : E3) : Prop := OnS a ∧ OnS b ∧ OnS c ∧ LinearIndependent ℝ ![a, b, c]

/-- `p` is inside the spherical triangle `abc`. -/
def SInside (p a b c : E3) : Prop :=
  OnS p ∧ ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ p = α • a + β • b + γ • c

/-- I.1: at a given point `b` of a given great-circle arc `ab`, an angle equal to a given angle `tde`. -/
def c36 : Prop :=
  ∀ a b t d e : E3, OnS a → OnS b → LinearIndependent ℝ ![a, b] → STri t d e →
    ∃ z, OnS z ∧ LinearIndependent ℝ ![b, z] ∧ sang a b z = sang t d e

/-- I.1 corollary: angles at two points, with arcs about them at one distance `ρ` subtending them: the angles are
equal iff the subtending arcs (chords) are equal. -/
def c37 : Prop :=
  ∀ (p x y p' x' y' : E3) (ρ : ℝ), 0 < ρ → ρ < Real.pi →
    OnS p → OnS x → OnS y → OnS p' → OnS x' → OnS y' →
    arc p x = ρ → arc p y = ρ → arc p' x' = ρ → arc p' y' = ρ →
    (sang x p y = sang x' p' y' ↔ dist x y = dist x' y')

/-- I.2: in a spherical triangle with `ab = bc`, the angles at `ac` are equal. -/
def c38 : Prop :=
  ∀ a b c : E3, STri a b c → arc a b = arc b c → sang b a c = sang a c b

/-- I.3: if the angles at `a` and `c` are equal, `ab = cb`. -/
def c39 : Prop :=
  ∀ a b c : E3, STri a b c → sang b a c = sang a c b → arc a b = arc c b

/-- I.4: side-angle-side. -/
def c40 : Prop :=
  ∀ a b c d e z : E3, STri a b c → STri d e z → sang a b c = sang d e z →
    arc a b = arc d e → arc b c = arc e z → arc a c = arc d z

/-- I.4 converse: equal containing sides and equal third sides give equal included angles. -/
def c41 : Prop :=
  ∀ a b c d e z : E3, STri a b c → STri d e z →
    arc a b = arc d e → arc b c = arc e z → arc a c = arc d z → sang a b c = sang d e z

/-- I.5: any two sides of a spherical triangle exceed the third. -/
def c42 : Prop :=
  ∀ a b c : E3, STri a b c →
    arc a c < arc a b + arc b c ∧ arc a b < arc b c + arc c a ∧ arc b c < arc c a + arc a b

/-- I.6: two arcs from the ends of `ac` meeting at `d` inside the triangle are together less than `ab + bc`. -/
def c43 : Prop :=
  ∀ a b c d : E3, STri a b c → SInside d a b c → arc a d + arc d c < arc a b + arc b c

/-- I.7: the greater angle is subtended by the greater side. -/
def c44 : Prop :=
  ∀ a b c : E3, STri a b c → sang a c b > sang a b c → arc a b > arc a c

/-- I.8: two sides equal; the greater included angle has the greater base, and conversely. -/
def c45 : Prop :=
  ∀ a b c d e z : E3, STri a b c → STri d e z → arc a b = arc d e → arc b c = arc e z →
    (sang a b c > sang d e z → arc a c > arc d z) ∧ (arc a c > arc d z → sang a b c > sang d e z)

/-- I.9: the greater side subtends the greater angle. -/
def c46 : Prop :=
  ∀ a b c : E3, STri a b c → arc b c > arc b a → sang b a c > sang a c b

/-- I.10: `ac` produced beyond `c`: the exterior angle `π - ∠c` equals, exceeds, or is less than the interior
opposite angle `∠a` as `ab + bc` equals, falls short of, or exceeds a semicircle. -/
def c47 : Prop :=
  ∀ a b c : E3, STri a b c →
    (arc a b + arc b c = Real.pi → Real.pi - sang a c b = sang b a c) ∧
    (arc a b + arc b c < Real.pi → Real.pi - sang a c b > sang b a c) ∧
    (arc a b + arc b c > Real.pi → Real.pi - sang a c b < sang b a c)

/-- I.10 converse. -/
def c48 : Prop :=
  ∀ a b c : E3, STri a b c →
    (Real.pi - sang a c b = sang b a c → arc a b + arc b c = Real.pi) ∧
    (Real.pi - sang a c b > sang b a c → arc a b + arc b c < Real.pi) ∧
    (Real.pi - sang a c b < sang b a c → arc a b + arc b c > Real.pi)

/-- I.11: the exterior angle is less than the two interior opposite angles; the three angles exceed two right
angles. -/
def c49 : Prop :=
  ∀ a b c : E3, STri a b c →
    Real.pi - sang a c b < sang b a c + sang a b c ∧
    sang b a c + sang a b c + sang a c b > Real.pi

/-- I.12: right angles at `a`, `d`; equal non-right angles at `c`, `z`; equal sides `bc = ez` opposite the right
angles: the remaining sides and angles are equal. -/
def c50 : Prop :=
  ∀ a b c d e z : E3, STri a b c → STri d e z →
    sang b a c = Real.pi / 2 → sang e d z = Real.pi / 2 →
    sang a c b = sang d z e → sang a c b ≠ Real.pi / 2 → arc b c = arc e z →
    arc a c = arc d z ∧ arc a b = arc d e ∧ sang a b c = sang d e z

end OldestOpen.Listed.r4u06.Blind
