import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u03, independent statements (Euclid, Elements XIII; papyri; On Divisions)

Conventions not fixed by the rules:
- Plane figures live in `Pt`; solids in `P3 := EuclideanSpace ℝ (Fin 3)`.
- A "rectangle contained by a, b" is compared through the product `a * b`.
- Extreme and mean ratio (VI def. 3): a whole `w` with greater segment `g` and lesser `l = w - g` satisfies `w * l = g ^ 2`.
- Rational lines (X def. 3) are relative to an assigned line `ρ > 0`: `x` is rational when `x ^ 2 / ρ ^ 2 ∈ ℚ`.
  Apotome (X.73) and minor (X.76) by Euclid's definitions. "Rational ratio" of two lines (XIII.18) means
  commensurable at least in square.
- A polygon is `P : Fin n → Pt` with every edge line leaving all other vertices strictly on one side (convex);
  angle at a vertex is the unoriented angle, which is the interior angle of a convex polygon.
- Solids (XI defs. 12, 25-28): a finite vertex set `V` spanning space; its faces are the subsets cut out by
  supporting planes that are not collinear; the regular solid with `f` faces, each a regular `k`-gon of side `s`.
  "Comprehended in a sphere": every vertex on the sphere. Constructibility in space is not formalised: solid
  constructions assert existence (R6).
- On Divisions: a line through `P, Q` "cuts off the part `r`" of a region when the open half-plane on one side has
  area `r` times the whole. "An assigned part" is a part in Euclid's sense (V def. 1), `1 / n` with `n ≥ 2`.
  Quadrilaterals and trapezia are convex; a trapezium `ABCD` has base `AB`, upper side `DC ∥ AB`, `DC < AB`.
- c18 (VI.32): "corresponding sides parallel" read as parallel and pointing the same way (R8).
- c25: read (R8) with the assumption in Euclid's argument that every vertex has the same number of faces.
- c49: stated as the words give it, without a diorism (it then fails when `4 · AG > AB`).
-/

namespace OldestOpen.Listed.r3u03.Blind

open OldestOpen.Euclid EuclideanGeometry Real

/-! ## Plane definitions -/

/-- Side of the point `x` with respect to the directed line `P → Q`. -/
def cross (P Q x : Pt) : ℝ := (Q 0 - P 0) * (x 1 - P 1) - (Q 1 - P 1) * (x 0 - P 0)

/-- Convex polygon with vertices in order. -/
def ConvexPoly {n : ℕ} [NeZero n] (P : Fin n → Pt) : Prop :=
  ∀ i j k : Fin n, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    0 < cross (P i) (P (i + 1)) (P j) * cross (P i) (P (i + 1)) (P k)

def Equilateral {n : ℕ} [NeZero n] (P : Fin n → Pt) : Prop :=
  ∀ i : Fin n, dist (P i) (P (i + 1)) = dist (P 0) (P 1)

noncomputable def angAt {n : ℕ} [NeZero n] (P : Fin n → Pt) (i : Fin n) : ℝ := ∠ (P (i - 1)) (P i) (P (i + 1))

def Equiangular {n : ℕ} [NeZero n] (P : Fin n → Pt) : Prop := ∀ i j : Fin n, angAt P i = angAt P j

def InCircle {n : ℕ} (P : Fin n → Pt) (O : Pt) (r : ℝ) : Prop := ∀ i, dist (P i) O = r

/-- Regular `n`-gon (equilateral, convex) inscribed in the circle `(O, r)`. -/
def InscribedEq {n : ℕ} [NeZero n] (P : Fin n → Pt) (O : Pt) (r : ℝ) : Prop :=
  ConvexPoly P ∧ Equilateral P ∧ InCircle P O r

/-- The line through `P ≠ Q` cuts off the part `r` of the region `R`. -/
def CutsOff (R : Set Pt) (P Q : Pt) (r : ℝ) : Prop :=
  P ≠ Q ∧ (area (R ∩ {x | 0 < cross P Q x}) = r * area R ∨ area (R ∩ {x | cross P Q x < 0}) = r * area R)

def Parallelogram (A B C D : Pt) : Prop := AffineIndependent ℝ ![A, B, C] ∧ B - A = C - D

def ConvexQuad (A B C D : Pt) : Prop := ConvexPoly ![A, B, C, D]

def Trapezium (A B C D : Pt) : Prop :=
  ConvexQuad A B C D ∧ (line[ℝ, A, B]).Parallel (line[ℝ, D, C]) ∧ dist D C < dist A B

/-! ## Euclid X: rational lines, apotome, minor -/

def RatL (ρ x : ℝ) : Prop := ∃ q : ℚ, x ^ 2 = q * ρ ^ 2

def MedialA (ρ A : ℝ) : Prop := (∃ q : ℚ, A ^ 2 = q * ρ ^ 4) ∧ ¬ ∃ q : ℚ, A = q * ρ ^ 2

def Apotome (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < b ∧ b < a ∧ x = a - b ∧ RatL ρ a ∧ RatL ρ b ∧
    (∃ q : ℚ, a ^ 2 = q * b ^ 2) ∧ ¬ ∃ q : ℚ, a = q * b

def Minor (ρ x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < b ∧ b < a ∧ x = a - b ∧ (¬ ∃ q : ℚ, a ^ 2 = q * b ^ 2) ∧
    (∃ q : ℚ, a ^ 2 + b ^ 2 = q * ρ ^ 2) ∧ MedialA ρ (a * b)

/-! ## Solid definitions -/

abbrev P3 := EuclideanSpace ℝ (Fin 3)

def dot3 (a b : P3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def triple (a b c : P3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- A face of the solid with vertex set `V`. -/
def IsFace (V F : Set P3) : Prop :=
  F ⊆ V ∧ ¬ Collinear ℝ F ∧ ∃ n : P3, ∃ c : ℝ, n ≠ 0 ∧ ∀ v ∈ V, dot3 n v ≤ c ∧ (dot3 n v = c ↔ v ∈ F)

noncomputable def regPt (c u w : P3) (ρ : ℝ) (k i : ℕ) : P3 :=
  c + (ρ * Real.cos (2 * π * i / k)) • u + (ρ * Real.sin (2 * π * i / k)) • w

/-- `F` is an equilateral and equiangular `k`-gon of side `s`. -/
def RegPolygon (F : Set P3) (k : ℕ) (s : ℝ) : Prop :=
  ∃ c u w : P3, ∃ ρ : ℝ, 0 < ρ ∧ dot3 u u = 1 ∧ dot3 w w = 1 ∧ dot3 u w = 0 ∧
    F = Set.range (fun i : Fin k => regPt c u w ρ k i) ∧ s = dist (regPt c u w ρ k 0) (regPt c u w ρ k 1)

/-- Solid contained by `f` equal regular `k`-gons of side `s`. -/
def RegularSolid (V : Set P3) (f k : ℕ) (s : ℝ) : Prop :=
  V.Finite ∧ affineSpan ℝ V = ⊤ ∧ (∀ v ∈ V, ∃ F, IsFace V F ∧ v ∈ F) ∧
    {F | IsFace V F}.ncard = f ∧ ∀ F, IsFace V F → RegPolygon F k s

def Pyramid (V : Set P3) (s : ℝ) : Prop := RegularSolid V 4 3 s
def Octahedron (V : Set P3) (s : ℝ) : Prop := RegularSolid V 8 3 s
def Cube (V : Set P3) (s : ℝ) : Prop := RegularSolid V 6 4 s
def Icosahedron (V : Set P3) (s : ℝ) : Prop := RegularSolid V 20 3 s
def Dodecahedron (V : Set P3) (s : ℝ) : Prop := RegularSolid V 12 5 s

def InSphere (V : Set P3) (O : P3) (R : ℝ) : Prop := ∀ v ∈ V, dist v O = R

/-- Convex solid angle at `A` with edges through `B 0, …, B (n+2)` in order. -/
def ConvexSolidAngle {n : ℕ} (A : P3) (B : Fin (n + 3) → P3) : Prop :=
  (∀ i j : Fin (n + 3), j ≠ i → j ≠ i + 1 → 0 < triple (B i - A) (B (i + 1) - A) (B j - A)) ∨
  (∀ i j : Fin (n + 3), j ≠ i → j ≠ i + 1 → triple (B i - A) (B (i + 1) - A) (B j - A) < 0)

/-! ## Elements XIII -/

/-- XIII.4 -/
def c01 : Prop := ∀ w g l : ℝ, 0 < g → 0 < l → w = g + l → w * l = g ^ 2 → w ^ 2 + l ^ 2 = 3 * g ^ 2

/-- XIII.5 -/
def c02 : Prop := ∀ w g l : ℝ, 0 < g → 0 < l → w = g + l → w * l = g ^ 2 → g < w ∧ (w + g) * g = w ^ 2

/-- XIII.6 -/
def c03 : Prop := ∀ ρ w g l : ℝ, 0 < ρ → 0 < g → 0 < l → w = g + l → w * l = g ^ 2 → RatL ρ w →
  Apotome ρ g ∧ Apotome ρ l

/-- XIII.7 -/
def c04 : Prop := ∀ P : Fin 5 → Pt, ConvexPoly P → Equilateral P →
  ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k → angAt P i = angAt P j → angAt P j = angAt P k → Equiangular P

/-- XIII.8, pentagon `ABCDE = P 0 … P 4`; `AC` and `BE` subtend the angles at `B` and `A`. -/
def c05 : Prop := ∀ P : Fin 5 → Pt, ConvexPoly P → Equilateral P → Equiangular P →
  ∃ H : Pt, Sbtw ℝ (P 0) H (P 2) ∧ Sbtw ℝ (P 1) H (P 4) ∧
    dist (P 0) (P 2) * dist (P 0) H = dist H (P 2) ^ 2 ∧ dist H (P 2) = dist (P 0) (P 1) ∧
    dist (P 1) (P 4) * dist (P 1) H = dist H (P 4) ^ 2 ∧ dist H (P 4) = dist (P 0) (P 1)

/-- XIII.9 -/
def c06 : Prop := ∀ (O : Pt) (r : ℝ) (H : Fin 6 → Pt) (D : Fin 10 → Pt), 0 < r →
  InscribedEq H O r → InscribedEq D O r →
  dist (D 0) (D 1) < dist (H 0) (H 1) ∧
    (dist (H 0) (H 1) + dist (D 0) (D 1)) * dist (D 0) (D 1) = dist (H 0) (H 1) ^ 2

/-- XIII.10 -/
def c07 : Prop := ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt) (H : Fin 6 → Pt) (D : Fin 10 → Pt), 0 < r →
  InscribedEq P O r → InscribedEq H O r → InscribedEq D O r →
  dist (P 0) (P 1) ^ 2 = dist (H 0) (H 1) ^ 2 + dist (D 0) (D 1) ^ 2

/-- XIII.11 -/
def c08 : Prop := ∀ (ρ r : ℝ) (O : Pt) (P : Fin 5 → Pt), 0 < ρ → 0 < r → RatL ρ (2 * r) →
  InscribedEq P O r → Minor ρ (dist (P 0) (P 1))

/-- XIII.11, in the proof: `BK² = 5 KM²`, `N² = BK² - KM²`. -/
def c09 : Prop := ∀ bk km n : ℝ, 0 < bk → 0 < km → 0 < n → bk ^ 2 = 5 * km ^ 2 → n ^ 2 = bk ^ 2 - km ^ 2 →
  bk ^ 2 / n ^ 2 = 5 / 4 ∧ (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 5 * b ^ 2 = 4 * a ^ 2) ∧ ¬ ∃ q : ℚ, bk = q * n

/-- XIII.12 -/
def c10 : Prop := ∀ (O : Pt) (r : ℝ) (P : Fin 3 → Pt), 0 < r → InscribedEq P O r →
  dist (P 0) (P 1) ^ 2 = 3 * r ^ 2

/-- XIII.13 -/
def c11 : Prop := ∀ (O : P3) (R : ℝ), 0 < R → ∃ V s, Pyramid V s ∧ InSphere V O R ∧ (2 * R) ^ 2 = 3 / 2 * s ^ 2

/-- XIII.13, lemma: `D` on the semicircle on `AB`, `DC ⊥ AB` with `C` on `AB`. -/
def c12 : Prop := ∀ A B C D : Pt, A ≠ B → dist D (midpoint ℝ A B) = dist A B / 2 → D ≠ A → D ≠ B →
  C ∈ line[ℝ, A, B] → ∠ D C A = π / 2 →
  dist A B / dist B C = dist A D ^ 2 / dist D C ^ 2

/-- XIII.14 -/
def c13 : Prop := ∀ (O : P3) (R : ℝ), 0 < R → ∃ V s, Octahedron V s ∧ InSphere V O R ∧ (2 * R) ^ 2 = 2 * s ^ 2

/-- XIII.15 -/
def c14 : Prop := ∀ (O : P3) (R : ℝ), 0 < R → ∃ V s, Cube V s ∧ InSphere V O R ∧ (2 * R) ^ 2 = 3 * s ^ 2

/-- XIII.16 -/
def c15 : Prop := ∀ (O : P3) (R ρ : ℝ), 0 < R → 0 < ρ → RatL ρ (2 * R) →
  ∃ V s, Icosahedron V s ∧ InSphere V O R ∧ Minor ρ s

/-- XIII.16, porism: the circle through the five vertices next to a vertex `v`. -/
def c16 : Prop := ∀ (O : P3) (R : ℝ) (V : Set P3) (s : ℝ), Icosahedron V s → InSphere V O R →
  ∀ v ∈ V, ∀ (c : P3) (ρ : ℝ), 0 < ρ → (∀ u ∈ V, dist u v = s → dist u c = ρ) →
    c ∈ affineSpan ℝ {u | u ∈ V ∧ dist u v = s} →
    (2 * R) ^ 2 = 5 * ρ ^ 2 ∧
    ∀ (c' : Pt) (H : Fin 6 → Pt) (D : Fin 10 → Pt), InscribedEq H c' ρ → InscribedEq D c' ρ →
      2 * R = dist (H 0) (H 1) + 2 * dist (D 0) (D 1)

/-- XIII.17 -/
def c17 : Prop := ∀ (O : P3) (R ρ : ℝ), 0 < R → 0 < ρ → RatL ρ (2 * R) →
  ∃ V s, Dodecahedron V s ∧ InSphere V O R ∧ Apotome ρ s

/-- XIII.17, in the proof (VI.32): triangles `ABC`, `DCE` joined at `C`, `BA : AC = CD : DE`,
`BA ∥ CD`, `AC ∥ DE` (same direction). -/
def c18 : Prop := ∀ A B C D E : P3, ¬ Collinear ℝ {A, B, C} → ¬ Collinear ℝ {D, C, E} →
  dist B A / dist A C = dist C D / dist D E →
  SameRay ℝ (A - B) (D - C) → SameRay ℝ (C - A) (E - D) → Sbtw ℝ B C E

/-- XIII.17, in the proof: `NO = a` with greater segment `OR = g₁`, `OX = b` with greater segment `OS = g₂`;
`RS = g₁ + g₂`, `NR + SX = (a - g₁) + (b - g₂)`. -/
def c19 : Prop := ∀ a b g₁ g₂ : ℝ, 0 < g₁ → g₁ < a → 0 < g₂ → g₂ < b →
  a * (a - g₁) = g₁ ^ 2 → b * (b - g₂) = g₂ ^ 2 →
  (a + b) * ((a - g₁) + (b - g₂)) = (g₁ + g₂) ^ 2 ∧ (a - g₁) + (b - g₂) < g₁ + g₂

/-- XIII.17, porism -/
def c20 : Prop := ∀ (O : P3) (R : ℝ) (V W : Set P3) (c d : ℝ), Cube V c → Dodecahedron W d →
  InSphere V O R → InSphere W O R → d < c ∧ c * (c - d) = d ^ 2

/-- XIII.18 -/
def c22 : Prop := ∀ (O : P3) (R : ℝ) (V₁ V₂ V₃ : Set P3) (t o c : ℝ), 0 < R →
  Pyramid V₁ t → Octahedron V₂ o → Cube V₃ c → InSphere V₁ O R → InSphere V₂ O R → InSphere V₃ O R →
  ((2 * R) ^ 2 = 3 / 2 * t ^ 2 ∧ (2 * R) ^ 2 = 2 * o ^ 2 ∧ (2 * R) ^ 2 = 3 * c ^ 2) ∧
  (6 * t ^ 2 = 4 * (2 * R) ^ 2 ∧ 6 * o ^ 2 = 3 * (2 * R) ^ 2 ∧ 6 * c ^ 2 = 2 * (2 * R) ^ 2) ∧
  (3 * t ^ 2 = 4 * o ^ 2 ∧ t ^ 2 = 2 * c ^ 2 ∧ 2 * o ^ 2 = 3 * c ^ 2)

/-- XIII.18 -/
def c23 : Prop := ∀ (O : P3) (R ρ : ℝ) (V₁ V₂ V₃ V₄ V₅ : Set P3) (t o c i d : ℝ), 0 < R → 0 < ρ →
  RatL ρ (2 * R) →
  Pyramid V₁ t → Octahedron V₂ o → Cube V₃ c → Icosahedron V₄ i → Dodecahedron V₅ d →
  InSphere V₁ O R → InSphere V₂ O R → InSphere V₃ O R → InSphere V₄ O R → InSphere V₅ O R →
  ((∃ q : ℚ, t ^ 2 = q * o ^ 2) ∧ (∃ q : ℚ, t ^ 2 = q * c ^ 2) ∧ (∃ q : ℚ, o ^ 2 = q * c ^ 2)) ∧
  ((¬ ∃ q : ℚ, i ^ 2 = q * d ^ 2) ∧
    (∀ x ∈ ({t, o, c} : Set ℝ), (¬ ∃ q : ℚ, i ^ 2 = q * x ^ 2) ∧ ¬ ∃ q : ℚ, d ^ 2 = q * x ^ 2)) ∧
  Minor ρ i ∧ Apotome ρ d

/-- XIII.18 -/
def c24 : Prop := ∀ (O : P3) (R : ℝ) (V W : Set P3) (i d : ℝ), Icosahedron V i → Dodecahedron W d →
  InSphere V O R → InSphere W O R → d < i

/-- XIII.18, closing claim (R8 reading: every vertex in the same number of faces). -/
def c25 : Prop := ∀ (V : Set P3) (k : ℕ) (s : ℝ), V.Finite → affineSpan ℝ V = ⊤ →
  (∀ v ∈ V, ∃ F, IsFace V F ∧ v ∈ F) → (∀ F, IsFace V F → RegPolygon F k s) →
  (∃ m : ℕ, ∀ v ∈ V, {F | IsFace V F ∧ v ∈ F}.ncard = m) →
  ({F | IsFace V F}.ncard, k) ∈ ({(4, 3), (8, 3), (20, 3), (6, 4), (12, 5)} : Set (ℕ × ℕ))

/-- XIII.18 (XI def. 11, XI.21): two plane angles at a point lie in one plane, so form no solid angle; every
solid angle is contained by plane angles less than four right angles. -/
def c26 : Prop := (∀ (A : P3) (B : Fin 2 → P3), Coplanar ℝ (insert A (Set.range B))) ∧
  ∀ (n : ℕ) (A : P3) (B : Fin (n + 3) → P3), ConvexSolidAngle A B →
    ∑ i : Fin (n + 3), ∠ (B i) A (B (i + 1)) < 4 * (π / 2)

/-- XIII.18 -/
def c27 : Prop := ∀ A B C : Pt, A ≠ B → dist A B = dist B C → dist B C = dist C A →
  ∠ B A C = 2 / 3 * (π / 2) ∧ 6 * ∠ B A C = 4 * (π / 2)

/-- XIII.18, lemma -/
def c28 : Prop := ∀ P : Fin 5 → Pt, ConvexPoly P → Equilateral P → Equiangular P →
  ∀ i, angAt P i = 6 / 5 * (π / 2)

/-! ## Papyri -/

/-- P.Oxy. I 29 (II.5) -/
def c29 : Prop := ∀ A B D : Pt, Sbtw ℝ A D B → D ≠ midpoint ℝ A B →
  dist A D * dist D B + dist (midpoint ℝ A B) D ^ 2 = dist (midpoint ℝ A B) B ^ 2

/-- P.Fay. 9 (I.39) -/
def c30 : Prop := ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, B, C] → A ≠ D →
  (line[ℝ, B, C]).SSameSide A D →
  area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, B, C}) → (line[ℝ, A, D]).Parallel (line[ℝ, B, C])

/-- P.Fay. 9 (I.41) -/
def c31 : Prop := ∀ A B C D E : Pt, Parallelogram A B C D → E ∈ line[ℝ, A, D] →
  area (convexHull ℝ {A, B, C, D}) = 2 * area (convexHull ℝ {E, B, C})

/-! ## On Divisions (text A) -/

/-- `euclid-on-divisions-of-figures-p01`, the independent statement. -/
def c32 : Prop := ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
  ∃ D E, Constructible {A, B, C} D ∧ Constructible {A, B, C} E ∧
    (line[ℝ, D, E]).Parallel (line[ℝ, B, C]) ∧ CutsOff (convexHull ℝ {A, B, C}) D E (1 / 2)

/-- `euclid-on-divisions-of-figures-p02`, the independent statement. -/
def c33 : Prop := ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
  ∃ D E D' E', Constructible {A, B, C} D ∧ Constructible {A, B, C} E ∧
    Constructible {A, B, C} D' ∧ Constructible {A, B, C} E' ∧ line[ℝ, D, E] ≠ line[ℝ, D', E'] ∧
    (line[ℝ, D, E]).Parallel (line[ℝ, B, C]) ∧ (line[ℝ, D', E']).Parallel (line[ℝ, B, C]) ∧
    CutsOff (convexHull ℝ {A, B, C}) D E (1 / 3) ∧ CutsOff (convexHull ℝ {A, B, C}) D' E' (1 / 3)

/-- `euclid-on-divisions-of-figures-p03`, the independent statement. -/
def c34 : Prop := ∀ A B C P : Pt, AffineIndependent ℝ ![A, B, C] → Wbtw ℝ B P C →
  ∃ Q, Constructible {A, B, C, P} Q ∧ CutsOff (convexHull ℝ {A, B, C}) P Q (1 / 2)

/-- `euclid-on-divisions-of-figures-p04`, the independent statement. -/
def c35 : Prop := ∀ A B C D : Pt, Trapezium A B C D →
  ∃ E F, Constructible {A, B, C, D} E ∧ Constructible {A, B, C, D} F ∧
    (line[ℝ, E, F]).Parallel (line[ℝ, A, B]) ∧ CutsOff (convexHull ℝ {A, B, C, D}) E F (1 / 2)

/-- `euclid-on-divisions-of-figures-p04c`, the independent statement. -/
def c36 : Prop := ∀ A B C D : Pt, Trapezium A B C D →
  ∃ E F E' F', Constructible {A, B, C, D} E ∧ Constructible {A, B, C, D} F ∧
    Constructible {A, B, C, D} E' ∧ Constructible {A, B, C, D} F' ∧ line[ℝ, E, F] ≠ line[ℝ, E', F'] ∧
    (line[ℝ, E, F]).Parallel (line[ℝ, A, B]) ∧ (line[ℝ, E', F']).Parallel (line[ℝ, A, B]) ∧
    CutsOff (convexHull ℝ {A, B, C, D}) E F (1 / 3) ∧ CutsOff (convexHull ℝ {A, B, C, D}) E' F' (1 / 3)

/-- `euclid-on-divisions-of-figures-p05`, the independent statement. -/
def c37 : Prop := ∀ A B C D P : Pt, Parallelogram A B C D → Wbtw ℝ A P B →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / 2)

/-- `euclid-on-divisions-of-figures-p06`, the independent statement. -/
def c38 : Prop := ∀ (A B C D P : Pt) (n : ℕ), 2 ≤ n → Parallelogram A B C D → Wbtw ℝ A P B →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / n)

/-- `euclid-on-divisions-of-figures-p07`, the independent statement. -/
def c39 : Prop := ∀ A B C D P : Pt, Trapezium A B C D → Wbtw ℝ D P C →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / 2)

/-- `euclid-on-divisions-of-figures-p08`, the independent statement. -/
def c40 : Prop := ∀ (A B C D P : Pt) (n : ℕ), 2 ≤ n → Trapezium A B C D → Wbtw ℝ D P C →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / n)

/-- `euclid-on-divisions-of-figures-p09`, the independent statement. -/
def c41 : Prop := ∀ A B C D P : Pt, Parallelogram A B C D → P ∉ convexHull ℝ {A, B, C, D} →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / 2)

/-- `euclid-on-divisions-of-figures-p10`, the independent statement. -/
def c42 : Prop := ∀ (A B C D P : Pt) (n : ℕ), 2 ≤ n → Parallelogram A B C D → P ∉ convexHull ℝ {A, B, C, D} →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / n)

/-- `euclid-on-divisions-of-figures-p11`, the independent statement. -/
def c43 : Prop := ∀ A B C D E P : Pt, Trapezium A B C D → E ∈ line[ℝ, A, D] → E ∈ line[ℝ, B, C] →
  P ∈ convexHull ℝ {E, D, C} → P ∉ segment ℝ D C →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / 2)

/-- `euclid-on-divisions-of-figures-p12`, the independent statement. -/
def c44 : Prop := ∀ (A B C D E P : Pt) (n : ℕ), 2 ≤ n → Trapezium A B C D → E ∈ line[ℝ, A, D] →
  E ∈ line[ℝ, B, C] → P ∈ convexHull ℝ {E, D, C} → P ∉ segment ℝ D C →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / n)

/-- `euclid-on-divisions-of-figures-p13`, the independent statement. -/
def c45 : Prop := ∀ A B C D : Pt, ConvexQuad A B C D →
  ∃ Q, Constructible {A, B, C, D} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) A Q (1 / 2)

/-- `euclid-on-divisions-of-figures-p14`, the independent statement. -/
def c46 : Prop := ∀ (A B C D : Pt) (n : ℕ), 2 ≤ n → ConvexQuad A B C D →
  ∃ Q, Constructible {A, B, C, D} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) A Q (1 / n)

/-- `euclid-on-divisions-of-figures-p15`, the independent statement. -/
def c47 : Prop := ∀ A B C D P : Pt, ConvexQuad A B C D → Wbtw ℝ A P B →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / 2)

/-- `euclid-on-divisions-of-figures-p16`, the independent statement. -/
def c48 : Prop := ∀ (A B C D P : Pt) (n : ℕ), 2 ≤ n → ConvexQuad A B C D → Wbtw ℝ A P B →
  ∃ Q, Constructible {A, B, C, D, P} Q ∧ CutsOff (convexHull ℝ {A, B, C, D}) P Q (1 / n)

/-- `euclid-on-divisions-of-figures-p17`, the independent statement. -/
def c49 : Prop := ∀ A B G : Pt, A ≠ B → A ≠ G →
  ∃ Z, Constructible {A, B, G} Z ∧ Sbtw ℝ A Z B ∧ dist A Z * dist Z B = dist A B * dist A G

/-- `euclid-on-divisions-of-figures-p17r`, the independent statement. -/
def c50 : Prop := ∀ A B E G : Pt, dist B E < dist A B → dist A E < dist A G →
  dist A E * dist E B < dist A B * dist A G

end OldestOpen.Listed.r3u03.Blind
