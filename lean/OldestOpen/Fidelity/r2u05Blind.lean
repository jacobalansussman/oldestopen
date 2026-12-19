import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Blind statements, unit r2u05 (Euclid, *Elements* III.33 – V.23)

Conventions not fixed by the rules:
- A given circle is given by its centre `O` and a point `R` on it (`R ≠ O`); its radius is `dist R O`. A circle
  to be constructed is given by a constructible centre `O` and a constructible point `X` on it, radius `dist X O > 0`.
- "Touches" (Def. III.2 / IV.4–5): the segment `AB` touches the circle `(O, r)` when some point of the segment lies on
  the circle and the line `AB` meets the circle in no other point.
- A polygon is `P : Fin n → Pt`, vertices in order; it is a (convex, simple) rectilinear figure when every side is
  non-degenerate and all the remaining vertices lie strictly on one side of each side's line. "Equilateral and
  equiangular" = equal sides and equal angles `∠ P(i-1) P(i) P(i+1)`. A square (Def. I.22) is such a quadrilateral
  with equal sides and right angles.
- Inscribed figure in a circle: vertices on the circle; figure circumscribed about a circle: every side touches it;
  circle inscribed in a figure: touches every side; circle circumscribed about a figure: through every vertex.
- A segment of a circle "admitting" an angle: every angle at a point of its arc subtended by its base equals it.
- Book V: magnitudes are positive reals, "same ratio" is equality of real quotients, a "greater ratio" is a greater
  quotient, multiples are by positive natural numbers. Componendo/separando: wholes `a + b`, parts `a`, `b`.
- IV.5 porism (c11): "outside the triangle" is read, as in Euclid's third figure, as beyond `BC` (the centre and `A`
  strictly on opposite sides of `BC`); read as merely outside the closed triangle the claim fails (obtuse angle at
  `B`), so per R8 the classical reading is stated. The cited lines stop inside the following "so that…" clause
  (the converse), so only the three forward cases are stated.
-/

namespace OldestOpen.Listed.r2u05.Blind

open EuclideanGeometry OldestOpen.Euclid

/-- The segment `AB` touches the circle with centre `O` and radius `r`. -/
def Touches (O : Pt) (r : ℝ) (A B : Pt) : Prop :=
  ∃ X ∈ segment ℝ A B, dist X O = r ∧ ∀ Y ∈ line[ℝ, A, B], dist Y O = r → Y = X

/-- A convex simple polygon with vertices `P 0, …, P (n-1)` in order. -/
def ConvexPoly {n : ℕ} [NeZero n] (P : Fin n → Pt) : Prop :=
  ∀ i : Fin n, P i ≠ P (i + 1) ∧ ∀ j k : Fin n, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P k)

/-- Equilateral and equiangular (convex) polygon. -/
def RegularPoly {n : ℕ} [NeZero n] (P : Fin n → Pt) : Prop :=
  ConvexPoly P ∧ (∀ i j : Fin n, dist (P i) (P (i + 1)) = dist (P j) (P (j + 1))) ∧
    ∀ i j : Fin n, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P (j - 1)) (P j) (P (j + 1))

/-- A square: an equilateral, right-angled quadrilateral. -/
def IsSquare (P : Fin 4 → Pt) : Prop :=
  ConvexPoly P ∧ (∀ i j : Fin 4, dist (P i) (P (i + 1)) = dist (P j) (P (j + 1))) ∧
    ∀ i : Fin 4, ∠ (P (i - 1)) (P i) (P (i + 1)) = Real.pi / 2

/-- Polygon inscribed in the circle `(O, r)`. -/
def InscribedIn {n : ℕ} (P : Fin n → Pt) (O : Pt) (r : ℝ) : Prop := ∀ i, dist (P i) O = r

/-- Polygon circumscribed about the circle `(O, r)` (equivalently circle inscribed in the polygon). -/
def CircumAbout {n : ℕ} [NeZero n] (P : Fin n → Pt) (O : Pt) (r : ℝ) : Prop :=
  ∀ i, Touches O r (P i) (P (i + 1))

/-- To inscribe an equilateral and equiangular `n`-gon in a given circle. -/
def InscribeRegular (n : ℕ) [NeZero n] : Prop :=
  ∀ O R : Pt, O ≠ R → ∃ P : Fin n → Pt, (∀ i, Constructible {O, R} (P i)) ∧
    RegularPoly P ∧ InscribedIn P O (dist R O)

/-- To circumscribe an equilateral and equiangular `n`-gon about a given circle. -/
def CircumscribeRegular (n : ℕ) [NeZero n] : Prop :=
  ∀ O R : Pt, O ≠ R → ∃ P : Fin n → Pt, (∀ i, Constructible {O, R} (P i)) ∧
    RegularPoly P ∧ CircumAbout P O (dist R O)

/-- In a given equilateral and equiangular `n`-gon to inscribe a circle. -/
def InscribeCircleRegular (n : ℕ) [NeZero n] : Prop :=
  ∀ P : Fin n → Pt, RegularPoly P → ∃ O X : Pt, Constructible (Set.range P) O ∧
    Constructible (Set.range P) X ∧ 0 < dist X O ∧ CircumAbout P O (dist X O)

/-- About a given equilateral and equiangular `n`-gon to circumscribe a circle. -/
def CircumscribeCircleRegular (n : ℕ) [NeZero n] : Prop :=
  ∀ P : Fin n → Pt, RegularPoly P → ∃ O : Pt, Constructible (Set.range P) O ∧
    ∀ i, dist (P i) O = dist (P 0) O

/-- III.33: on a given straight line to describe a segment of a circle admitting a given rectilinear angle. -/
def c01 : Prop :=
  ∀ A B D E F : Pt, A ≠ B → AffineIndependent ℝ ![D, E, F] →
    ∃ O P : Pt, Constructible {A, B, D, E, F} O ∧ Constructible {A, B, D, E, F} P ∧
      dist A O = dist B O ∧ dist P O = dist A O ∧ P ∉ line[ℝ, A, B] ∧
      ∀ Q : Pt, dist Q O = dist A O → (line[ℝ, A, B]).SSameSide Q P → ∠ A Q B = ∠ D E F

/-- III.34: from a given circle to cut off a segment admitting a given rectilinear angle. -/
def c02 : Prop :=
  ∀ O R D E F : Pt, O ≠ R → AffineIndependent ℝ ![D, E, F] →
    ∃ A B P : Pt, Constructible {O, R, D, E, F} A ∧ Constructible {O, R, D, E, F} B ∧
      Constructible {O, R, D, E, F} P ∧ A ≠ B ∧
      dist A O = dist R O ∧ dist B O = dist R O ∧ dist P O = dist R O ∧ P ∉ line[ℝ, A, B] ∧
      ∀ Q : Pt, dist Q O = dist R O → (line[ℝ, A, B]).SSameSide Q P → ∠ A Q B = ∠ D E F

/-- III.35: intersecting chords. -/
def c03 : Prop :=
  ∀ (O A B C D E : Pt) (r : ℝ), 0 < r → dist A O = r → dist B O = r → dist C O = r → dist D O = r →
    line[ℝ, A, C] ≠ line[ℝ, B, D] → Sbtw ℝ A E C → Sbtw ℝ B E D →
    dist A E * dist E C = dist B E * dist E D

/-- III.36: secant and tangent from an outside point. -/
def c04 : Prop :=
  ∀ (O P A C T : Pt) (r : ℝ), 0 < r → r < dist P O → dist A O = r → dist C O = r → A ≠ C →
    Sbtw ℝ P A C → dist T O = r → (∀ Y ∈ line[ℝ, P, T], dist Y O = r → Y = T) →
    dist P C * dist P A = dist P T ^ 2

/-- III.37: converse of III.36. -/
def c05 : Prop :=
  ∀ (O P A C T : Pt) (r : ℝ), 0 < r → r < dist P O → dist A O = r → dist C O = r → A ≠ C →
    Sbtw ℝ P A C → dist T O = r → dist P C * dist P A = dist P T ^ 2 →
    ∀ Y ∈ line[ℝ, P, T], dist Y O = r → Y = T

/-- IV.1: to fit into a given circle a chord equal to a given line not greater than the diameter. -/
def c06 : Prop :=
  ∀ O R D E : Pt, O ≠ R → D ≠ E → dist D E ≤ 2 * dist R O →
    ∃ A B : Pt, Constructible {O, R, D, E} A ∧ Constructible {O, R, D, E} B ∧
      dist A O = dist R O ∧ dist B O = dist R O ∧ dist A B = dist D E

/-- IV.2: in a given circle to inscribe a triangle equiangular with a given triangle. -/
def c07 : Prop :=
  ∀ O R D E F : Pt, O ≠ R → AffineIndependent ℝ ![D, E, F] →
    ∃ A B C : Pt, Constructible {O, R, D, E, F} A ∧ Constructible {O, R, D, E, F} B ∧
      Constructible {O, R, D, E, F} C ∧ AffineIndependent ℝ ![A, B, C] ∧
      dist A O = dist R O ∧ dist B O = dist R O ∧ dist C O = dist R O ∧
      ∠ B A C = ∠ E D F ∧ ∠ A B C = ∠ D E F ∧ ∠ B C A = ∠ E F D

/-- IV.3: about a given circle to circumscribe a triangle equiangular with a given triangle. -/
def c08 : Prop :=
  ∀ O R D E F : Pt, O ≠ R → AffineIndependent ℝ ![D, E, F] →
    ∃ A B C : Pt, Constructible {O, R, D, E, F} A ∧ Constructible {O, R, D, E, F} B ∧
      Constructible {O, R, D, E, F} C ∧ AffineIndependent ℝ ![A, B, C] ∧
      Touches O (dist R O) A B ∧ Touches O (dist R O) B C ∧ Touches O (dist R O) C A ∧
      ∠ B A C = ∠ E D F ∧ ∠ A B C = ∠ D E F ∧ ∠ B C A = ∠ E F D

/-- IV.4: in a given triangle to inscribe a circle. -/
def c09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ O X : Pt, Constructible {A, B, C} O ∧ Constructible {A, B, C} X ∧ 0 < dist X O ∧
      Touches O (dist X O) A B ∧ Touches O (dist X O) B C ∧ Touches O (dist X O) C A

/-- IV.5: about a given triangle to circumscribe a circle. -/
def c10 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ O : Pt, Constructible {A, B, C} O ∧ dist A O = dist B O ∧ dist C O = dist B O

/-- IV.5 porism: position of the circumcentre and the angle `BAC` (see the header note). -/
def c11 : Prop :=
  ∀ A B C O : Pt, AffineIndependent ℝ ![A, B, C] → dist A O = dist B O → dist C O = dist B O →
    (O ∈ interior (convexHull ℝ {A, B, C}) → ∠ B A C < Real.pi / 2) ∧
    (O ∈ line[ℝ, B, C] → ∠ B A C = Real.pi / 2) ∧
    ((line[ℝ, B, C]).SOppSide A O → Real.pi / 2 < ∠ B A C)

/-- IV.6: in a given circle to inscribe a square. -/
def c12 : Prop :=
  ∀ O R : Pt, O ≠ R → ∃ P : Fin 4 → Pt, (∀ i, Constructible {O, R} (P i)) ∧
    IsSquare P ∧ InscribedIn P O (dist R O)

/-- IV.7: about a given circle to circumscribe a square. -/
def c13 : Prop :=
  ∀ O R : Pt, O ≠ R → ∃ P : Fin 4 → Pt, (∀ i, Constructible {O, R} (P i)) ∧
    IsSquare P ∧ CircumAbout P O (dist R O)

/-- IV.8: in a given square to inscribe a circle. -/
def c14 : Prop :=
  ∀ P : Fin 4 → Pt, IsSquare P → ∃ O X : Pt, Constructible (Set.range P) O ∧
    Constructible (Set.range P) X ∧ 0 < dist X O ∧ CircumAbout P O (dist X O)

/-- IV.9: about a given square to circumscribe a circle. -/
def c15 : Prop :=
  ∀ P : Fin 4 → Pt, IsSquare P → ∃ O : Pt, Constructible (Set.range P) O ∧
    ∀ i, dist (P i) O = dist (P 0) O

/-- IV.10: to construct (from any given segment `AB`) an isosceles triangle with each base angle double the
vertex angle. -/
def c16 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ X Y Z : Pt, Constructible {A, B} X ∧ Constructible {A, B} Y ∧
    Constructible {A, B} Z ∧ AffineIndependent ℝ ![X, Y, Z] ∧ dist X Y = dist X Z ∧
    ∠ X Y Z = 2 * ∠ Y X Z ∧ ∠ X Z Y = 2 * ∠ Y X Z

/-- IV.11 -/
def c17 : Prop := InscribeRegular 5
/-- IV.12 -/
def c18 : Prop := CircumscribeRegular 5
/-- IV.13 -/
def c19 : Prop := InscribeCircleRegular 5
/-- IV.14 -/
def c20 : Prop := CircumscribeCircleRegular 5
/-- IV.15 -/
def c21 : Prop := InscribeRegular 6

/-- IV.15 porism: the side of the (inscribed regular) hexagon equals the radius. -/
def c22 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 6 → Pt), 0 < r → RegularPoly P → InscribedIn P O r →
    dist (P 0) (P 1) = r

/-- IV.15 addition: circumscribe a regular hexagon about a circle; inscribe and circumscribe a circle in/about a
given regular hexagon. -/
def c23 : Prop := CircumscribeRegular 6 ∧ InscribeCircleRegular 6 ∧ CircumscribeCircleRegular 6

/-- IV.16 -/
def c24 : Prop := InscribeRegular 15

/-- IV.16 addition. -/
def c25 : Prop := CircumscribeRegular 15 ∧ InscribeCircleRegular 15 ∧ CircumscribeCircleRegular 15

/-! ## Book V -/

/-- V.1 -/
def c26 : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ) (m : ℕ), 0 < n → 0 < m → (∀ i, 0 < b i) → (∀ i, a i = m * b i) →
    ∑ i, a i = m * ∑ i, b i

/-- V.2 -/
def c27 : Prop :=
  ∀ (a b c d e f : ℝ) (m k : ℕ), 0 < b → 0 < d → 0 < m → 0 < k →
    a = m * b → c = m * d → e = k * b → f = k * d →
    ∃ N : ℕ, 0 < N ∧ a + e = N * b ∧ c + f = N * d

/-- V.3 -/
def c28 : Prop :=
  ∀ (a b c d A C : ℝ) (m k : ℕ), 0 < b → 0 < d → 0 < m → 0 < k →
    a = m * b → c = m * d → A = k * a → C = k * c →
    ∃ N : ℕ, 0 < N ∧ A = N * b ∧ C = N * d

/-- V.4 -/
def c29 : Prop :=
  ∀ (a b c d : ℝ) (m k : ℕ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < m → 0 < k →
    a / b = c / d → (m * a) / (k * b) = (m * c) / (k * d)

/-- V.5: whole `x` and subtracted part `u` are the same multiple of `y` and of `v`. -/
def c30 : Prop :=
  ∀ (x y u v : ℝ) (m : ℕ), 0 < y → 0 < v → 0 < m → u < x → v < y →
    x = m * y → u = m * v → x - u = m * (y - v)

/-- V.6 -/
def c31 : Prop :=
  ∀ (x y e f u v : ℝ) (m k : ℕ), 0 < e → 0 < f → 0 < m → 0 < k →
    x = m * e → y = m * f → u = k * e → v = k * f → u < x → v < y →
    (x - u = e ∧ y - v = f) ∨ ∃ N : ℕ, 1 < N ∧ x - u = N * e ∧ y - v = N * f

/-- V.7 -/
def c32 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = b → a / c = b / c ∧ c / a = c / b

/-- V.7 porism (invertendo). -/
def c33 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → b / a = d / c

/-- V.8 -/
def c34 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → b < a → b / c < a / c ∧ c / a < c / b

/-- V.9 -/
def c35 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a / c = b / c → a = b) ∧ (c / a = c / b → a = b)

/-- V.10 -/
def c36 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (b / c < a / c → b < a) ∧ (c / b < c / a → a < b)

/-- V.11 -/
def c37 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = e / f → c / d = e / f → a / b = c / d

/-- V.12 -/
def c38 : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ), 0 < n → (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i j, a i / b i = a j / b j) → ∀ i, a i / b i = (∑ j, a j) / (∑ j, b j)

/-- V.13 -/
def c39 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = c / d → e / f < c / d → e / f < a / b

/-- V.14 -/
def c40 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d →
    (c < a → d < b) ∧ (a = c → b = d) ∧ (a < c → b < d)

/-- V.15 -/
def c41 : Prop :=
  ∀ (a b : ℝ) (m : ℕ), 0 < a → 0 < b → 0 < m → a / b = (m * a) / (m * b)

/-- V.16 (alternando) -/
def c42 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → a / c = b / d

/-- V.17 (separando) -/
def c43 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → (a + b) / b = (c + d) / d → a / b = c / d

/-- V.18 (componendo) -/
def c44 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → a / b = c / d → (a + b) / b = (c + d) / d

/-- V.19 -/
def c45 : Prop :=
  ∀ x y u v : ℝ, 0 < x → 0 < y → 0 < u → 0 < v → u < x → v < y →
    x / y = u / v → (x - u) / (y - v) = x / y

/-- V.19 porism (convertendo) -/
def c46 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → (a + b) / b = (c + d) / d →
    (a + b) / a = (c + d) / c

/-- V.20 -/
def c47 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = d / e → b / c = e / f →
    (c < a → f < d) ∧ (a = c → d = f) ∧ (a < c → d < f)

/-- V.21 (perturbed proportion) -/
def c48 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = e / f → b / c = d / e →
    (c < a → f < d) ∧ (a = c → d = f) ∧ (a < c → d < f)

/-- V.22 (ex aequali) -/
def c49 : Prop :=
  ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ), (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    (∀ i : Fin n, a i.castSucc / a i.succ = b i.castSucc / b i.succ) →
    a 0 / a (Fin.last n) = b 0 / b (Fin.last n)

/-- V.23 (ex aequali, perturbed) -/
def c50 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = e / f → b / c = d / e → a / c = d / f

end OldestOpen.Listed.r2u05.Blind
