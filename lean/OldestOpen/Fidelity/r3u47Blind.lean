import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u47 — blind statements (Hero, Definitiones; Podismus; Diophantus' Porisms; Katyayana Sulbasutra;
Euclid, Catoptrica)

Conventions not fixed by the rules:
- Plane figures live in `Pt`; areas are `area` (Lebesgue measure) of the actual region (convex hull of the vertices).
- A rectangle `IsRect A B C D` has a right angle at `B`, distinct `A ≠ B`, `C ≠ B`, and `D = A + (C - B)`; a square
  is a rectangle with `AB = BC`. Breadth is `AB`, length `BC`.
- Sulbasutra "the cord produces x" (karaṇī): every square on a side of that length has area `x` (`Produces`).
  A pada/measure is an arbitrary unit length `u > 0`.
- Diophantus works with positive rationals: "numbers" there are positive `ℚ`, squares are squares of rationals,
  "consecutive squares" are `m²`, `(m+1)²`.
- Podismus 1 (c07): the manuscripts read XVIII for the greater side; the editor corrects to XVII. Following the
  scribe (R7) the instance uses 18. The text gives the rule but no numeric answer; with 18, 9, 10 the rule gives
  143/18.
- Catoptrica: everything is taken in a plane section. A visual ray from the eye `E` striking a mirror at `P` is
  reflected along the ray `P → R` when, with `a, b` on the mirror (plane) or on its tangent at `P` (curved), `P`
  strictly between `a` and `b`, `R` is on the same side as `E`, and `∠ E P a = ∠ R P b` (equal angles). A
  spherical mirror is a circle with centre `O`; it is convex when the eye side is outside
  (`⟪E - P, P - O⟫ > 0`), concave when inside. Rays are open half-lines `{P + t (R - P) | t > 0}`.
- Hero 55 (c06): "figure" with sides and angles = convex polygon (all other vertices strictly on one side of each
  side line); a simple polygon with all interior angles right is convex anyway.
-/

namespace OldestOpen.Listed.r3u47.Blind

open EuclideanGeometry OldestOpen.Euclid RealInnerProductSpace

/-! ## Shared definitions -/

/-- Rectangle `ABCD` with breadth `AB`, length `BC`. -/
def IsRect (A B C D : Pt) : Prop :=
  A ≠ B ∧ C ≠ B ∧ ∠ A B C = Real.pi / 2 ∧ D = A + (C - B)

/-- Square `ABCD`. -/
def IsSquare (A B C D : Pt) : Prop := IsRect A B C D ∧ dist A B = dist B C

/-- Area of the quadrilateral region `ABCD`. -/
noncomputable def quadArea (A B C D : Pt) : ℝ := area (convexHull ℝ {A, B, C, D})

/-- A cord of length `s` "produces" `x`: every square on a side of length `s` has area `x`. -/
def Produces (s x : ℝ) : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D → dist A B = s → quadArea A B C D = x

/-- Euclid X def. 3: `x` is rational (commensurable in length) with the assumed unit `u`. -/
def RatLen (u x : ℝ) : Prop := ∃ q : ℚ, x / u = q

/-- `x` is rational in square with respect to the unit `u`. -/
def RatSq (u x : ℝ) : Prop := ∃ q : ℚ, (x / u) ^ 2 = q

/-- A rational square. -/
def IsSqQ (x : ℚ) : Prop := ∃ r : ℚ, x = r ^ 2

/-- Reflection with equal angles: ray from `E` strikes at `P` (mirror or tangent through `a, b`) and goes on
towards `R`. -/
def Refl (E P R a b : Pt) : Prop :=
  Sbtw ℝ a P b ∧ (line[ℝ, a, b]).SSameSide E R ∧ ∠ E P a = ∠ R P b

/-- Reflection on the plane mirror `L` at `P`. -/
def ReflLine (L : AffineSubspace ℝ Pt) (E P R : Pt) : Prop :=
  P ∈ L ∧ ∃ a ∈ L, ∃ b ∈ L, Refl E P R a b

/-- Reflection at `P` on a mirror whose trace is perpendicular to `OP` at `P` (the tangent of a circle with centre
`O` through `P`). -/
def ReflTangent (O E P R : Pt) : Prop :=
  ∃ a b : Pt, ⟪a - P, P - O⟫ = 0 ∧ Refl E P R a b

/-- Open half-line from `P` through `R`. -/
def ray (P R : Pt) : Set Pt := {X | ∃ t : ℝ, 0 < t ∧ X = P + t • (R - P)}

/-- A visual ray from the eye `B` reaches the object `A` after reflecting at `k` successive mirrors, the `i`-th
reflection given by `refl i`. -/
def ReflPath (B A : Pt) (k : ℕ) (refl : ℕ → Pt → Pt → Pt → Prop) : Prop :=
  ∃ Q : ℕ → Pt, Q 0 = B ∧ Q (k + 1) = A ∧ ∀ i < k, refl i (Q i) (Q (i + 1)) (Q (i + 2))

/-- Path through `k` distinct plane mirrors. -/
def PlaneMirrorPath (B A : Pt) (k : ℕ) : Prop :=
  ∃ U V : ℕ → Pt, (∀ i < k, U i ≠ V i) ∧
    (∀ i < k, ∀ j < k, i ≠ j → line[ℝ, U i, V i] ≠ line[ℝ, U j, V j]) ∧
    ReflPath B A k (fun i E P R => ReflLine line[ℝ, U i, V i] E P R)

/-- Path through `k` distinct convex spherical mirrors. -/
def ConvexMirrorPath (B A : Pt) (k : ℕ) : Prop :=
  ∃ (O : ℕ → Pt) (ρ : ℕ → ℝ), (∀ i < k, 0 < ρ i) ∧
    (∀ i < k, ∀ j < k, i ≠ j → (O i, ρ i) ≠ (O j, ρ j)) ∧
    ReflPath B A k (fun i E P R =>
      dist P (O i) = ρ i ∧ 0 < ⟪E - P, P - O i⟫ ∧ ReflTangent (O i) E P R)

/-- Path through `k` distinct concave spherical mirrors. -/
def ConcaveMirrorPath (B A : Pt) (k : ℕ) : Prop :=
  ∃ (O : ℕ → Pt) (ρ : ℕ → ℝ), (∀ i < k, 0 < ρ i) ∧
    (∀ i < k, ∀ j < k, i ≠ j → (O i, ρ i) ≠ (O j, ρ j)) ∧
    ReflPath B A k (fun i E P R =>
      dist P (O i) = ρ i ∧ ⟪E - P, P - O i⟫ < 0 ∧ ReflTangent (O i) E P R)

/-! ## Hero, Definitiones -/

/-- 136.27: no square number is double a square number; no isosceles right triangle has hypotenuse and legs in
(whole-number) ratio. -/
def c01 : Prop :=
  (¬ ∃ m n : ℕ, 0 < n ∧ m ^ 2 = 2 * n ^ 2) ∧
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = Real.pi / 2 → dist A B = dist B C →
    ¬ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ dist A C * q = dist A B * p

/-- 136.30: every circle equals the right triangle with legs the radius and the circumference (Archimedes). -/
def c02 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ A B C : Pt, ∠ A B C = Real.pi / 2 → dist A B = r →
    dist B C = 2 * Real.pi * r → area (Metric.ball O r) = area (convexHull ℝ {A, B, C})

/-- 136.35: side rational ⇒ diagonal rational in square only; and conversely. -/
def c03 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D → ∀ u : ℝ, 0 < u →
    (RatLen u (dist A B) → RatSq u (dist A C) ∧ ¬ RatLen u (dist A C)) ∧
    (RatLen u (dist A C) → RatSq u (dist A B) ∧ ¬ RatLen u (dist A B))

/-- 136.45: copies of a regular `n`-gon fill the angle round a point exactly for `n = 3, 4, 6`. -/
def c04 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((∃ k : ℕ, (k : ℝ) * (((n : ℝ) - 2) * Real.pi / n) = 2 * Real.pi) ↔ n = 3 ∨ n = 4 ∨ n = 6)

/-- 136.48: isosceles ⇔ equal base angles (and sides opposite equal angles are equal). -/
def c05 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    (dist A B = dist A C → ∠ A B C = ∠ A C B) ∧ (∠ A B C = ∠ A C B → dist A B = dist A C)

/-- 136.55: a (convex) polygon with equal sides and right angles is a square (has four sides). -/
def c06 : Prop :=
  ∀ (n : ℕ) (v : ZMod n → Pt), 3 ≤ n → Function.Injective v →
    (∀ i j : ZMod n, j ≠ i → j ≠ i + 1 → (line[ℝ, v i, v (i + 1)]).SSameSide (v j) (v (i + 2))) →
    (∀ i : ZMod n, dist (v i) (v (i + 1)) = dist (v 0) (v 1)) →
    (∀ i : ZMod n, ∠ (v (i - 1)) (v i) (v (i + 1)) = Real.pi / 2) → n = 4

/-! ## Podismus -/

/-- Obtuse triangle (obtuse at `C`), base `BC`, greater side `AB`, lesser `AC`, `D` the foot of the perpendicular
from `A` on `BC` produced. -/
def ObtuseSetup (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ Real.pi / 2 < ∠ A C B ∧ D ∈ line[ℝ, B, C] ∧ ⟪A - D, C - B⟫ = 0

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p1a`, the independent statement. -/
def c07 : Prop :=
  (∀ A B C D : Pt, ObtuseSetup A B C D →
    Sbtw ℝ B C D ∧ dist C D = (dist A B ^ 2 - dist B C ^ 2 - dist A C ^ 2) / 2 / dist B C) ∧
  (∀ A B C D : Pt, ObtuseSetup A B C D → dist A B = 18 → dist B C = 9 → dist A C = 10 →
    dist C D = 143 / 18)

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p1b`, the independent statement. -/
def c08 : Prop :=
  ∀ A B C D : Pt, ObtuseSetup A B C D → dist A D = Real.sqrt (dist A C ^ 2 - dist C D ^ 2)

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p5-rule`, the independent statement. -/
def c09 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n → ∀ A B C : Pt,
    dist A B = n → dist B C = ((n ^ 2 - 1) / 2 : ℕ) → dist A C = ((n ^ 2 - 1) / 2 + 1 : ℕ) →
    ∠ A B C = Real.pi / 2

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p6-rule`, the independent statement. -/
def c10 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → ∃ h : ℕ, ∀ A B C : Pt,
    dist A B = n → dist B C = ((n / 2) ^ 2 - 1 : ℕ) → dist A C = h → ∠ A B C = Real.pi / 2

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-p7-rule`, the independent statement. -/
def c11 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    let a := dist B C; let b := dist A C; let c := dist A B; let s := (a + b + c) / 2
    area (convexHull ℝ {A, B, C}) = Real.sqrt (s * (s - a) * (s - b) * (s - c))

/-! ## Diophantus, Porisms -/

/-- V.3: if `x + a`, `y + a`, `xy + a` are squares, then `x, y` come from consecutive squares less `a`. -/
def c12 : Prop :=
  ∀ a x y : ℚ, 0 < a → 0 < x → 0 < y → IsSqQ (x + a) → IsSqQ (y + a) → IsSqQ (x * y + a) →
    ∃ m : ℚ, 0 < m ∧ ((x = m ^ 2 - a ∧ y = (m + 1) ^ 2 - a) ∨ (y = m ^ 2 - a ∧ x = (m + 1) ^ 2 - a))

/-- V.5: consecutive squares and twice their sum plus 2 (the greatest of the three). -/
def c13 : Prop :=
  ∀ m : ℚ, 0 < m →
    let a := m ^ 2; let b := (m + 1) ^ 2; let c := 2 * (a + b) + 2
    b < c ∧ IsSqQ (a * b + (a + b)) ∧ IsSqQ (a * b + c) ∧ IsSqQ (a * c + (a + c)) ∧ IsSqQ (a * c + b) ∧
      IsSqQ (b * c + (b + c)) ∧ IsSqQ (b * c + a)

/-- V.16: the difference of two cubes is a sum of two cubes. -/
def c14 : Prop :=
  ∀ a b : ℚ, 0 < b → b < a → ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ a ^ 3 - b ^ 3 = x ^ 3 + y ^ 3

/-! ## Katyayana Sulbasutra -/

/-- `katyayana-sulbasutra-1-2`, the independent statement. -/
def c15 : Prop :=
  ∀ A B P Q : Pt, A ≠ B → P ≠ Q → dist P A = dist A B → dist P B = dist A B →
    dist Q A = dist A B → dist Q B = dist A B → ⟪Q - P, B - A⟫ = 0

/-- `katyayana-sulbasutra-2-4`, the independent statement. -/
def c16 : Prop :=
  ∀ u : ℝ, 0 < u → ∀ A B C D : Pt, IsRect A B C D → dist A B = u → dist B C = 3 * u →
    Produces (dist A C) (10 * u ^ 2)

/-- `katyayana-sulbasutra-2-5`, the independent statement. -/
def c17 : Prop :=
  ∀ u : ℝ, 0 < u → ∀ A B C D : Pt, IsRect A B C D → dist A B = 2 * u → dist B C = 6 * u →
    Produces (dist A C) (40 * u ^ 2)

/-- `katyayana-sulbasutra-2-7`, the independent statement. -/
def c18 : Prop :=
  ∀ A B C D : Pt, IsRect A B C D → ∀ x y : ℝ, Produces (dist A B) x → Produces (dist B C) y →
    Produces (dist A C) (x + y)

/-- `katyayana-sulbasutra-2-8`, the independent statement. -/
def c19 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D → Produces (dist A C) (2 * quadArea A B C D)

/-- `katyayana-sulbasutra-2-10`, the independent statement. -/
def c20 : Prop :=
  ∀ A B C D : Pt, IsRect A B C D → ∀ x : ℝ, Produces (dist A B) x → Produces (dist B C) (2 * x) →
    Produces (dist A C) (3 * x)

/-- `katyayana-sulbasutra-2-11`, the independent statement. -/
def c21 : Prop :=
  ∀ m : ℝ, 0 < m → Produces (m / 3) (m ^ 2 / 9) ∧ 3 * (m ^ 2 / 9) = m ^ 2 / 3

/-- `katyayana-sulbasutra-2-13`, the independent statement. -/
def c22 : Prop :=
  ∀ A B C D E : Pt, IsSquare A B C D → ∀ a : ℝ, 0 < a → a < dist A B → Wbtw ℝ A E D → dist A E = a →
    ∀ x y : ℝ, Produces a x → Produces (dist A B) y → Produces (dist B E) (x + y)

/-- `katyayana-sulbasutra-3-1`, the independent statement. -/
def c23 : Prop :=
  ∀ A E F D G : Pt, IsRect E A D F → dist A E < dist A D → Wbtw ℝ E G F → dist A G = dist A D →
    ∀ x y : ℝ, Produces (dist A E) x → Produces (dist A D) y → Produces (dist E G) (y - x)

/-- `katyayana-sulbasutra-3-2`, the independent statement. -/
def c24 : Prop :=
  ∀ A B C D : Pt, IsRect A B C D → dist A B < dist B C → ∀ x y : ℝ,
    Produces ((dist A B + dist B C) / 2) x → Produces ((dist B C - dist A B) / 2) y →
    quadArea A B C D = x - y

/-- `katyayana-sulbasutra-3-7`, the independent statement. -/
def c25 : Prop :=
  ∀ (n : ℕ) (m : ℝ), 1 ≤ n → 0 < m → Produces (n * m) ((n * n : ℕ) * m ^ 2)

/-- `katyayana-sulbasutra-3-11`, the independent statement. -/
def c26 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D →
    let O := midpoint ℝ A C; let a := dist A B / 2
    area (Metric.ball O (a + (dist O A - a) / 3)) = quadArea A B C D

/-- `katyayana-sulbasutra-3-12`, the independent statement. -/
def c27 : Prop :=
  ∀ (O : Pt) (d : ℝ), 0 < d → Produces (13 * d / 15) (area (Metric.ball O (d / 2)))

/-- `katyayana-sulbasutra-4-3`, the independent statement. -/
def c28 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D →
    area (convexHull ℝ {A, B, midpoint ℝ C D}) = quadArea A B C D / 2

/-- `katyayana-sulbasutra-4-4`, the independent statement. -/
def c29 : Prop :=
  ∀ A B C D : Pt, IsRect A B C D →
    area (convexHull ℝ {midpoint ℝ A B, midpoint ℝ B C, midpoint ℝ C D, midpoint ℝ D A}) =
      quadArea A B C D / 2

/-- `katyayana-sulbasutra-4-5`, the independent statement. -/
def c30 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C →
    ∀ P Q R S : Pt, IsRect P Q R S → dist P Q = dist B (midpoint ℝ B C) →
      dist Q R = dist A (midpoint ℝ B C) → quadArea P Q R S = area (convexHull ℝ {A, B, C})

/-- `katyayana-sulbasutra-4-6`, the independent statement. -/
def c31 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D = A + (C - B) → dist A B = dist B C →
    ∀ P Q R S : Pt, IsRect P Q R S → dist P Q = dist B D → dist Q R = dist A C / 2 →
      quadArea P Q R S = quadArea A B C D

/-- `katyayana-sulbasutra-6-7`, the independent statement. -/
def c32 : Prop :=
  ∀ (n : ℕ) (m : ℝ), 2 ≤ n → 0 < m → ∀ A B C : Pt,
    dist B C = ((n : ℝ) - 1) * m → dist A B = ((n : ℝ) + 1) * m / 2 → dist A C = ((n : ℝ) + 1) * m / 2 →
    Produces (dist A (midpoint ℝ B C)) (n * m ^ 2)

/-! ## Euclid, Catoptrica -/

/-- Prop. 2: a ray making equal angles with any mirror is reflected back along itself. -/
def c34 : Prop :=
  ∀ E P R a b : Pt, Refl E P R a b → ∠ E P a = ∠ E P b → ∠ E P R = 0

/-- Prop. 3: with unequal angles, the reflection is neither back along itself nor on the side of the smaller angle
(here `∠ E P a` the smaller). -/
def c35 : Prop :=
  ∀ E P R a b : Pt, Refl E P R a b → ∠ E P a < ∠ E P b → ∠ E P R ≠ 0 ∧ ∠ E P a < ∠ R P a

/-- Prop. 4: rays from one eye reflected from a plane or a convex mirror neither meet (forwards) nor are
parallel. -/
def c36 : Prop :=
  (∀ (U V E P₁ P₂ R₁ R₂ : Pt), U ≠ V → P₁ ≠ P₂ →
    ReflLine line[ℝ, U, V] E P₁ R₁ → ReflLine line[ℝ, U, V] E P₂ R₂ →
    ray P₁ R₁ ∩ ray P₂ R₂ = ∅ ∧ ¬ (line[ℝ, P₁, R₁]).Parallel line[ℝ, P₂, R₂]) ∧
  (∀ (O : Pt) (ρ : ℝ) (E P₁ P₂ R₁ R₂ : Pt), 0 < ρ → P₁ ≠ P₂ → dist P₁ O = ρ → dist P₂ O = ρ →
    0 < ⟪E - P₁, P₁ - O⟫ → 0 < ⟪E - P₂, P₂ - O⟫ →
    ReflTangent O E P₁ R₁ → ReflTangent O E P₂ R₂ →
    ray P₁ R₁ ∩ ray P₂ R₂ = ∅ ∧ ¬ (line[ℝ, P₁, R₁]).Parallel line[ℝ, P₂, R₂])

/-- Prop. 6: concave mirror, eye strictly between centre and circumference: some pairs of reflected rays meet,
some do not. -/
def c38 : Prop :=
  ∀ (O E : Pt) (ρ : ℝ), 0 < dist E O → dist E O < ρ →
    (∃ P₁ P₂ R₁ R₂ : Pt, P₁ ≠ P₂ ∧ dist P₁ O = ρ ∧ dist P₂ O = ρ ∧
      ReflTangent O E P₁ R₁ ∧ ReflTangent O E P₂ R₂ ∧ (ray P₁ R₁ ∩ ray P₂ R₂).Nonempty) ∧
    (∃ P₁ P₂ R₁ R₂ : Pt, P₁ ≠ P₂ ∧ dist P₁ O = ρ ∧ dist P₂ O = ρ ∧
      ReflTangent O E P₁ R₁ ∧ ReflTangent O E P₂ R₂ ∧ ray P₁ R₁ ∩ ray P₂ R₂ = ∅)

/-- Prop. 13: the same object can be seen through several plane mirrors. -/
def c45 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ k : ℕ, 2 ≤ k ∧ PlaneMirrorPath B A k

/-- Prop. 14: through any prescribed number `n` of plane mirrors, placed at the further vertices of a regular
`(n+2)`-gon on the eye–object segment, perpendicular to the radii. -/
def c46 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A B : Pt, A ≠ B → ∃ (O : Pt) (Q : ℕ → Pt),
    Q 0 = B ∧ Q (n + 1) = A ∧ (∀ i ≤ n + 1, ∀ j ≤ n + 1, Q i = Q j → i = j) ∧
    (∀ i ≤ n + 1, dist (Q i) O = dist B O) ∧
    (∀ i ≤ n, ∠ (Q i) O (Q (i + 1)) = 2 * Real.pi / (n + 2)) ∧
    ∀ i < n, ReflTangent O (Q i) (Q (i + 1)) (Q (i + 2))

/-- Prop. 15: the same object can also be seen through (several) convex and through (several) concave mirrors. -/
def c47 : Prop :=
  ∀ A B : Pt, A ≠ B →
    (∃ k : ℕ, 2 ≤ k ∧ ConvexMirrorPath B A k) ∧ (∃ k : ℕ, 2 ≤ k ∧ ConcaveMirrorPath B A k)

end OldestOpen.Listed.r3u47.Blind
