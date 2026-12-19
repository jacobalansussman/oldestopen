import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Blind statements for unit r1u06

Conventions (beyond `OldestOpen.Euclid.Basic`):
- Speusippus counts 1 among the "first and incomposite" numbers; "composite" is `1 < k ∧ ¬ k.Prime`.
- Solids live in `Fin 3 → ℝ` with Lebesgue `volume`; a pyramid is the convex hull of a (finite) base in the plane
  `z = 0` and an apex at height `h`; the prism on that base with equal height is base × `[0, h]`.
  A cone is the convex hull of a disc in `z = 0` and the point at height `h` above its centre.
- Conic constructions (Menaechmus) are stated in coordinates: the intersection point is given by its two coordinates.
- "Fills a place" for plane figures: copies of the regular `n`-gon fit exactly round a point, i.e. some whole number
  of interior angles `(n-2)π/n` makes `2π`. For solids: some whole number of dihedral angles of the regular solid
  makes `2π` (a necessary condition for filling space).
- Rotation in the plane is taken in `ℂ`: `z ↦ c + exp(iθ)(z - c)`.
-/

namespace OldestOpen.Listed.r1u06.Blind

open EuclideanGeometry OldestOpen.Euclid MeasureTheory Real

/-- Up to `n`, as many incomposites (1 and primes) as composites. -/
def EqualIncompComp (n : ℕ) : Prop :=
  ((Finset.Icc 1 n).filter (fun k => k = 1 ∨ k.Prime)).card =
    ((Finset.Icc 1 n).filter (fun k => 1 < k ∧ ¬ k.Prime)).card

def c01 : Prop :=
  (Finset.Icc 1 10).filter (fun k => k = 1 ∨ k.Prime) = {1, 2, 3, 5, 7} ∧
  (Finset.Icc 1 10).filter (fun k => 1 < k ∧ ¬ k.Prime) = {4, 6, 8, 9, 10} ∧
  EqualIncompComp 10

def c02 : Prop :=
  EqualIncompComp 10 ∧ ∀ n, 1 ≤ n → n < 10 → ¬ EqualIncompComp n

def c03 : Prop :=
  EqualIncompComp 12 ∧ (∃ n, 12 < n ∧ EqualIncompComp n) ∧
  ∀ n, 1 ≤ n → EqualIncompComp n → 10 ≤ n

/-- The progression 1, 2, 3, 4, exceeding by equal amounts, ends (sums) in ten. -/
def c04 : Prop :=
  (∀ i < 3, (List.range' 1 4)[i + 1]! - (List.range' 1 4)[i]! = 1) ∧ (List.range' 1 4).sum = 10

/-- Square pyramid: base vertices 0..3, apex 4; faces listed. Each base vertex lies on three faces, the apex
on four. -/
def squarePyramidFaces : Finset (Finset (Fin 5)) :=
  {{0, 1, 2, 3}, {0, 1, 4}, {1, 2, 4}, {2, 3, 4}, {3, 0, 4}}

def c05 : Prop :=
  (∀ v : Fin 5, v ≠ 4 → (squarePyramidFaces.filter (fun f => v ∈ f)).card = 3) ∧
  (squarePyramidFaces.filter (fun f => (4 : Fin 5) ∈ f)).card = 4

/-- Lift a plane point to height `z`. -/
def lift (p : Fin 2 → ℝ) (z : ℝ) : Fin 3 → ℝ := ![p 0, p 1, z]

def pyramid (B : Finset (Fin 2 → ℝ)) (a : Fin 2 → ℝ) (h : ℝ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ ((fun p => lift p 0) '' (B : Set (Fin 2 → ℝ)) ∪ {lift a h})

def prism (B : Finset (Fin 2 → ℝ)) (h : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ![x 0, x 1] ∈ convexHull ℝ (B : Set (Fin 2 → ℝ)) ∧ x 2 ∈ Set.Icc 0 h}

def disc (c : Fin 2 → ℝ) (r : ℝ) : Set (Fin 2 → ℝ) := {p | (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 ≤ r ^ 2}

def cone (c : Fin 2 → ℝ) (r h : ℝ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ ((fun p => lift p 0) '' disc c r ∪ {lift c h})

def cylinder (c : Fin 2 → ℝ) (r h : ℝ) : Set (Fin 3 → ℝ) :=
  {x | ![x 0, x 1] ∈ disc c r ∧ x 2 ∈ Set.Icc 0 h}

def c15 : Prop :=
  (∀ (B : Finset (Fin 2 → ℝ)) (a : Fin 2 → ℝ) (h : ℝ), 0 < h →
      3 * volume (pyramid B a h) = volume (prism B h)) ∧
  (∀ (c : Fin 2 → ℝ) (r h : ℝ), 0 < r → 0 < h → 3 * volume (cone c r h) = volume (cylinder c r h))

def c16 : Prop := c15

/-- Menaechmus: parabola `y² = A x` (vertex D, axis DH, parameter A) meets hyperbola `x y = A E` (asymptotes
KD, DZ); with B = y = ZΘ and Γ = x = DZ, A : B = B : Γ = Γ : E. -/
def c18 : Prop :=
  ∀ A E : ℝ, 0 < A → 0 < E →
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ y ^ 2 = A * x ∧ x * y = A * E) ∧
    ∀ x y : ℝ, 0 < x → 0 < y → y ^ 2 = A * x → x * y = A * E → A / y = y / x ∧ y / x = x / E

/-- Two parabolas: Z with ZE = BD = v, ZD = BE = u; `v² = BC·u` and `u² = AB·v`; then CB:BD = BD:BE = BE:BA. -/
def c19 : Prop :=
  ∀ a c : ℝ, 0 < a → 0 < c →
    (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ v ^ 2 = c * u ∧ u ^ 2 = a * v) ∧
    ∀ u v : ℝ, 0 < u → 0 < v → v ^ 2 = c * u → u ^ 2 = a * v → c / v = v / u ∧ v / u = u / a

def c21 : Prop :=
  (∀ n : ℕ, ∃ k : ℕ, n * (2 * n - 1) = k * (k + 1) / 2) ∧
  ¬ ∀ k : ℕ, ∃ n : ℕ, k * (k + 1) / 2 = n * (2 * n - 1)

def c25 : Prop := ¬ ∃ p q : ℕ, 0 < q ∧ p ^ 2 = 2 * q ^ 2

def c26 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C → ∠ A B C = ∠ A C B

def c28 : Prop := ∀ a b c d : ℝ, a = b → c = d → a - c = b - d

def c30 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ A → D ≠ B →
    inner ℝ (C - A) (B - A) = 0 → inner ℝ (D - B) (A - B) = 0 →
    Disjoint (line[ℝ, A, C] : Set Pt) (line[ℝ, B, D] : Set Pt)

def c31 : Prop :=
  ∀ {K : Type} [Field K] (a b c d : K), b ≠ 0 → c ≠ 0 → d ≠ 0 → a / b = c / d → a / c = b / d

def c32 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ A C B = π

def c33 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C → ∠ B A C + ∠ A B C + ∠ A C B = π

def c34 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    (π - ∠ B A C) + (π - ∠ A B C) + (π - ∠ A C B) = 2 * π

def c35 : Prop :=
  ∀ A B C : Pt, B ≠ C → A ≠ B → A ≠ C → dist (midpoint ℝ B C) A = dist (midpoint ℝ B C) B → ∠ B A C = π / 2

def c36 : Prop :=
  (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → a / c = b / d) ∧
  (∀ a b c d : ℕ, a * d = b * c → a * d = c * b)

/-- Rotation by `θ` about `c` in the plane `ℂ`. -/
noncomputable def rot (c : ℂ) (θ : ℝ) (z : ℂ) : ℂ := c + Complex.exp (θ * Complex.I) * (z - c)

/-- A rectilinear figure (polygon on at least three non-collinear vertices) turned about any centre by any angle
that is not a whole turn never occupies the same place. -/
def c40 : Prop :=
  ∀ (S : Finset ℂ) (c : ℂ) (θ : ℝ), ¬ Collinear ℝ (S : Set ℂ) →
    (∀ k : ℤ, θ ≠ 2 * π * k) → rot c θ '' convexHull ℝ (S : Set ℂ) ≠ convexHull ℝ (S : Set ℂ)

def c42 : Prop :=
  ∀ A B C D : Pt, dist A B = dist A C → B ≠ C → Sbtw ℝ B D C → dist A D < dist A B

/-- Regular plane figures filling a place: exactly the triangle, square and hexagon. -/
def c45 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ((∃ k : ℕ, (k : ℝ) * ((n - 2 : ℝ) * π / n) = 2 * π) ↔ n = 3 ∨ n = 4 ∨ n = 6)

/-- Dihedral angles of the five regular solids: 0 tetrahedron (pyramid), 1 cube, 2 octahedron, 3 dodecahedron,
4 icosahedron. -/
noncomputable def dihedral : Fin 5 → ℝ :=
  ![arccos (1 / 3), π / 2, arccos (-1 / 3), arccos (-(√5) / 5), arccos (-(√5) / 3)]

def c46 : Prop :=
  ∀ s : Fin 5, (∃ k : ℕ, (k : ℝ) * dihedral s = 2 * π) ↔ s = 0 ∨ s = 1

def c47 : Prop := Irrational (√2)

def c48 : Prop := ∀ a b s : ℝ, 0 < a → 0 < b → 0 < s → (s ^ 2 = a * b ↔ a / s = s / b)

def c49 : Prop :=
  (∀ A B C D : Pt, A ≠ B → C ≠ B → Sbtw ℝ A B D → ∠ A B C + ∠ C B D = π) ∧
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ A C B = π

def c50 : Prop :=
  ∀ A B C : Pt, B ≠ C → A ≠ B → A ≠ C →
    dist (midpoint ℝ B C) B = dist (midpoint ℝ B C) C → dist (midpoint ℝ B C) A = dist (midpoint ℝ B C) B →
    ∠ B A C = π / 2

end OldestOpen.Listed.r1u06.Blind
