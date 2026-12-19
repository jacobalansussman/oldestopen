import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Blind statements, unit r2u06 (Euclid, *Elements* V.24 – VII.9)

Conventions not fixed by the rules:
- Book V/VI: magnitudes are positive reals and "same ratio" is equality of real quotients.
- A triangle `ABC` is `AffineIndependent ℝ ![A, B, C]`; its area is the measure of `convexHull ℝ {A, B, C}`.
  Similar triangles (Def. VI.1) `SimTri A B C D E F`: equal angles at corresponding vertices and corresponding
  sides proportional, with the correspondence `A ↔ D`, `B ↔ E`, `C ↔ F`.
- The parallelogram with vertex `A` and adjacent vertices `B`, `D` is the region `pgram A B D`
  (convex hull of `A, B, B + D - A, D`); a rectangle is such a parallelogram with a right angle at `A`.
- A rectilinear figure is a convex polygon `P : Fin n → Pt` (`n ≥ 3`, vertices in order). Similar figures
  (Def. VI.1) `SimPoly P Q`: both convex, equal angles at corresponding vertices, corresponding sides proportional;
  the correspondence is by index. "Similarly situated / described on a line `XY`" = the side `P 0 P 1` of the
  figure corresponds to (or is placed on) `XY`.
- VI.9 "part": an aliquot part `1/n`, `n ≥ 2`. VI.20: "polygons" are taken with `n ≥ 3`.
- VI.23 "compounded ratio of the sides": product of the ratios of the corresponding sides.
- VI.27–29: a parallelogram applied to `AB` deficient (exceeding) by a parallelogram similar and similarly situated
  to a given one: the applied parallelogram is `A, K, K + w, A + w`, the defect (excess) is `K, B, B + w, K + w`
  (`B, K, K + w, B + w`), similar to the given one with its first side on `KB` (`BK`).
- VI.32 (R8): "corresponding sides parallel" is read as in Euclid's figure, parallel in the same sense
  (`D - C` a positive multiple of `A - B`, `E - D` of `C - A`); with opposite senses the claim fails.
- VI.33: an arc is measured by 1-dimensional Hausdorff measure; the arc on which the angle `∠ B Z C` (`Z` the centre
  or a point of the circumference) stands is the arc of points of the circle on the other side of line `BC` from `Z`.
- Book VII: numbers are positive naturals. "Prime to one another" (Def. VII.12): only the unit measures both.
  "Part" (Def. VII.3): `b = n * a`, `n ≥ 2`. "Parts" (Def. VII.4): `a = m * q`, `b = n * q`, `1 < m < n`, `a` not
  measuring `b` (`¬ m ∣ n`). "The same part/parts" = the same `n` (and `m`).
- VII.1: the anthyphairesis is run as the remainder sequence `(x, y) ↦ (y, x % y)` (repeated subtraction).
- VII.4: since "parts" is read as a multiple of a part, the claim is not trivially a disjunction of a claim and its
  negation.
- VI.19 porism (c23) is stated for triangles (the figures of VI.19); VI.20 porism 2 (c26) for polygons, as it says.
-/

namespace OldestOpen.Listed.r2u06.Blind

open EuclideanGeometry OldestOpen.Euclid MeasureTheory

/-- Triangle (non-collinear). -/
def Tri (A B C : Pt) : Prop := AffineIndependent ℝ ![A, B, C]

/-- Area of triangle `ABC`. -/
noncomputable def triArea (A B C : Pt) : ℝ := area (convexHull ℝ {A, B, C})

/-- Parallelogram region with vertex `A` and adjacent vertices `B`, `D`. -/
def pgram (A B D : Pt) : Set Pt := convexHull ℝ {A, B, B + D - A, D}

/-- Similar triangles with correspondence `A ↔ D`, `B ↔ E`, `C ↔ F`. -/
def SimTri (A B C D E F : Pt) : Prop :=
  Tri A B C ∧ Tri D E F ∧ ∠ B A C = ∠ E D F ∧ ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E ∧
    ∃ k : ℝ, 0 < k ∧ dist D E = k * dist A B ∧ dist E F = k * dist B C ∧ dist F D = k * dist C A

/-- A convex simple polygon with vertices `P 0, …, P (n-1)` in order. -/
def ConvexPoly {n : ℕ} [NeZero n] (P : Fin n → Pt) : Prop :=
  ∀ i : Fin n, P i ≠ P (i + 1) ∧ ∀ j k : Fin n, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P k)

/-- Area of a polygon. -/
noncomputable def polyArea {n : ℕ} (P : Fin n → Pt) : ℝ := area (convexHull ℝ (Set.range P))

/-- Similar rectilinear figures, correspondence by index. -/
def SimPoly {n : ℕ} [NeZero n] (P Q : Fin n → Pt) : Prop :=
  ConvexPoly P ∧ ConvexPoly Q ∧ ∃ k : ℝ, 0 < k ∧ ∀ i : Fin n,
    dist (Q i) (Q (i + 1)) = k * dist (P i) (P (i + 1)) ∧
    ∠ (Q (i - 1)) (Q i) (Q (i + 1)) = ∠ (P (i - 1)) (P i) (P (i + 1))

/-- The parallelogram with vertices `A, B, B + D - A, D` as a polygon. -/
def pquad (A B D : Pt) : Fin 4 → Pt := ![A, B, B + D - A, D]

/-! ## Book V -/

/-- V.24 -/
def c01 : Prop :=
  ∀ a b c d e f : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < e → 0 < f →
    a / b = c / d → e / b = f / d → (a + e) / b = (c + f) / d

/-- V.25: of four proportional magnitudes, the greatest and the least exceed the other two. -/
def c02 : Prop :=
  ∀ m : Fin 4 → ℝ, (∀ k, 0 < m k) → m 0 / m 1 = m 2 / m 3 →
    ∀ i j : Fin 4, (∀ k, k ≠ i → m k < m i) → (∀ k, k ≠ j → m j < m k) →
      (∑ k, m k) - m i - m j < m i + m j

/-! ## Book VI -/

/-- VI.1 -/
def c03 : Prop :=
  (∀ A B C D E F : Pt, Tri A B C → Tri D E F →
    Metric.infDist A (line[ℝ, B, C] : Set Pt) = Metric.infDist D (line[ℝ, E, F] : Set Pt) →
    triArea A B C / triArea D E F = dist B C / dist E F) ∧
  (∀ A B C D E F : Pt, Tri A B C → Tri D E F →
    Metric.infDist A (line[ℝ, B, C] : Set Pt) = Metric.infDist D (line[ℝ, E, F] : Set Pt) →
    area (pgram B C A) / area (pgram E F D) = dist B C / dist E F)

/-- VI.2 -/
def c04 : Prop :=
  ∀ A B C D E : Pt, Tri A B C → Sbtw ℝ A D B → Sbtw ℝ A E C →
    ((line[ℝ, D, E]).Parallel line[ℝ, B, C] ↔ dist B D / dist D A = dist C E / dist E A)

/-- VI.3 -/
def c05 : Prop :=
  ∀ A B C D : Pt, Tri A B C → Sbtw ℝ B D C →
    (∠ B A D = ∠ D A C ↔ dist B D / dist D C = dist A B / dist A C)

/-- VI.4 -/
def c06 : Prop :=
  ∀ A B C D E F : Pt, Tri A B C → Tri D E F →
    ∠ B A C = ∠ E D F → ∠ A B C = ∠ D E F → ∠ A C B = ∠ D F E →
    dist A B / dist D E = dist B C / dist E F ∧ dist B C / dist E F = dist C A / dist F D

/-- VI.5 -/
def c07 : Prop :=
  ∀ A B C D E F : Pt, Tri A B C → Tri D E F →
    dist A B / dist D E = dist B C / dist E F → dist B C / dist E F = dist C A / dist F D →
    ∠ B A C = ∠ E D F ∧ ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-- VI.6 -/
def c08 : Prop :=
  ∀ A B C D E F : Pt, Tri A B C → Tri D E F →
    ∠ B A C = ∠ E D F → dist A B / dist D E = dist A C / dist D F →
    ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-- VI.7 -/
def c09 : Prop :=
  ∀ A B C D E F : Pt, Tri A B C → Tri D E F →
    ∠ B A C = ∠ E D F → dist A B / dist D E = dist B C / dist E F →
    ((∠ A C B < Real.pi / 2 ∧ ∠ D F E < Real.pi / 2) ∨
      (¬ ∠ A C B < Real.pi / 2 ∧ ¬ ∠ D F E < Real.pi / 2)) →
    ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-- VI.8 -/
def c10 : Prop :=
  ∀ A B C D : Pt, Tri A B C → ∠ B A C = Real.pi / 2 →
    D ∈ line[ℝ, B, C] → inner ℝ (A - D) (C - B) = 0 →
    SimTri A B C D B A ∧ SimTri A B C D A C ∧ SimTri A B D C A D

/-- VI.8 porism -/
def c11 : Prop :=
  ∀ A B C D : Pt, Tri A B C → ∠ B A C = Real.pi / 2 →
    D ∈ line[ℝ, B, C] → inner ℝ (A - D) (C - B) = 0 →
    dist B D / dist A D = dist A D / dist D C ∧
    dist B C / dist A B = dist A B / dist B D ∧ dist B C / dist A C = dist A C / dist C D

/-- VI.9 -/
def c12 : Prop :=
  ∀ A B : Pt, A ≠ B → ∀ n : ℕ, 2 ≤ n →
    ∃ P, Constructible {A, B} P ∧ P ∈ segment ℝ A B ∧ dist A P = dist A B / n

/-- VI.10 -/
def c13 : Prop :=
  ∀ (A B A' C : Pt) (k : ℕ) (Q : Fin k → Pt), A ≠ B → A' ≠ C → (∀ i, Sbtw ℝ A' (Q i) C) →
    ∃ P : Fin k → Pt, (∀ i, Constructible ({A, B, A', C} ∪ Set.range Q) (P i)) ∧
      ∀ i, P i ∈ segment ℝ A B ∧ dist A (P i) / dist A B = dist A' (Q i) / dist A' C

/-- VI.11 -/
def c14 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D →
    ∃ X Y, Constructible {A, B, C, D} X ∧ Constructible {A, B, C, D} Y ∧ X ≠ Y ∧
      dist A B / dist C D = dist C D / dist X Y

/-- VI.12 -/
def c15 : Prop :=
  ∀ A B C D E F : Pt, A ≠ B → C ≠ D → E ≠ F →
    ∃ X Y, Constructible {A, B, C, D, E, F} X ∧ Constructible {A, B, C, D, E, F} Y ∧ X ≠ Y ∧
      dist A B / dist C D = dist E F / dist X Y

/-- VI.13 -/
def c16 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D →
    ∃ X Y, Constructible {A, B, C, D} X ∧ Constructible {A, B, C, D} Y ∧ X ≠ Y ∧
      dist A B / dist X Y = dist X Y / dist C D

/-- VI.14 -/
def c17 : Prop :=
  ∀ A B D E F H : Pt, Tri A B D → Tri E F H → ∠ B A D = ∠ F E H →
    (area (pgram A B D) = area (pgram E F H) ↔ dist A B / dist E F = dist E H / dist A D)

/-- VI.15 -/
def c18 : Prop :=
  ∀ A B C D E F : Pt, Tri A B C → Tri D E F → ∠ B A C = ∠ E D F →
    (triArea A B C = triArea D E F ↔ dist A B / dist D E = dist D F / dist A C)

/-- VI.16 -/
def c19 : Prop :=
  ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
    ∀ A B D E F H : Pt, ∠ B A D = Real.pi / 2 → ∠ F E H = Real.pi / 2 →
      dist A B = a → dist A D = d → dist E F = b → dist E H = c →
      (a / b = c / d ↔ area (pgram A B D) = area (pgram E F H))

/-- VI.17 -/
def c20 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    ∀ A B D E F H : Pt, ∠ B A D = Real.pi / 2 → ∠ F E H = Real.pi / 2 →
      dist A B = a → dist A D = c → dist E F = b → dist E H = b →
      (a / b = b / c ↔ area (pgram A B D) = area (pgram E F H))

/-- VI.18 -/
def c21 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (P : Fin n → Pt) (A B : Pt), ConvexPoly P → A ≠ B →
    ∃ Q : Fin n → Pt, (∀ i, Constructible ({A, B} ∪ Set.range P) (Q i)) ∧
      Q 0 = A ∧ Q 1 = B ∧ SimPoly P Q

/-- VI.19 -/
def c22 : Prop :=
  ∀ A B C D E F : Pt, SimTri A B C D E F →
    triArea A B C / triArea D E F = (dist B C / dist E F) ^ 2

/-- VI.19 porism (triangles) -/
def c23 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b = b / c →
    ∀ A B C D E F : Pt, SimTri A B C D E F → dist A B = a → dist D E = b →
      a / c = triArea A B C / triArea D E F

/-- VI.20 -/
def c24 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P Q : Fin n → Pt, SimPoly P Q →
    (∀ i : Fin n, 1 ≤ i.val → i.val + 1 < n →
      SimTri (P 0) (P i) (P (i + 1)) (Q 0) (Q i) (Q (i + 1)) ∧
      triArea (P 0) (P i) (P (i + 1)) / triArea (Q 0) (Q i) (Q (i + 1)) = polyArea P / polyArea Q) ∧
    polyArea P / polyArea Q = (dist (P 0) (P 1) / dist (Q 0) (Q 1)) ^ 2

/-- VI.20 porism 1 -/
def c25 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P Q : Fin n → Pt, SimPoly P Q →
    polyArea P / polyArea Q = (dist (P 0) (P 1) / dist (Q 0) (Q 1)) ^ 2

/-- VI.20 porism 2 -/
def c26 : Prop :=
  (∀ a b x : ℝ, 0 < a → 0 < b → 0 < x → a / b = b / x → a / x = (a / b) ^ 2) ∧
  (∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P Q : Fin n → Pt, SimPoly P Q →
    polyArea P / polyArea Q = (dist (P 0) (P 1) / dist (Q 0) (Q 1)) ^ 2) ∧
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b = b / c →
    ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P Q : Fin n → Pt, SimPoly P Q →
      dist (P 0) (P 1) = a → dist (Q 0) (Q 1) = b → a / c = polyArea P / polyArea Q)

/-- VI.21 -/
def c27 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P Q R : Fin n → Pt, SimPoly P R → SimPoly Q R → SimPoly P Q

/-- VI.22 -/
def c28 : Prop :=
  ∀ (n m : ℕ) [NeZero n] [NeZero m], 3 ≤ n → 3 ≤ m →
    ∀ (P Q : Fin n → Pt) (R S : Fin m → Pt), SimPoly P Q → SimPoly R S →
      (dist (P 0) (P 1) / dist (Q 0) (Q 1) = dist (R 0) (R 1) / dist (S 0) (S 1) ↔
        polyArea P / polyArea Q = polyArea R / polyArea S)

/-- VI.22 lemma -/
def c29 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ P Q : Fin n → Pt, SimPoly P Q → polyArea P = polyArea Q →
    ∀ i : Fin n, dist (P i) (P (i + 1)) = dist (Q i) (Q (i + 1))

/-- VI.23 -/
def c30 : Prop :=
  ∀ A B D E F H : Pt, Tri A B D → Tri E F H → ∠ B A D = ∠ F E H →
    area (pgram A B D) / area (pgram E F H) = (dist A B / dist E F) * (dist A D / dist E H)

/-- VI.24 -/
def c31 : Prop :=
  ∀ (A B D : Pt) (t : ℝ), Tri A B D → 0 < t → t < 1 →
    let P := pquad A B D
    let C := B + D - A
    let P₁ : Fin 4 → Pt := fun i => A + t • (P i - A)
    let P₂ : Fin 4 → Pt := fun i => C + (1 - t) • (P i - C)
    SimPoly P P₁ ∧ SimPoly P P₂ ∧ SimPoly P₁ P₂

/-- VI.25 -/
def c32 : Prop :=
  ∀ (n m : ℕ) [NeZero n] [NeZero m], 3 ≤ n → 3 ≤ m → ∀ (P : Fin n → Pt) (Q : Fin m → Pt),
    ConvexPoly P → ConvexPoly Q →
    ∃ R : Fin n → Pt, (∀ i, Constructible (Set.range P ∪ Set.range Q) (R i)) ∧
      SimPoly P R ∧ polyArea R = polyArea Q

/-- VI.26 -/
def c33 : Prop :=
  ∀ A B D B' D' : Pt, Tri A B D → B' ∈ segment ℝ A B → B' ≠ A → D' ∈ segment ℝ A D → D' ≠ A →
    SimPoly (pquad A B D) (pquad A B' D') → B' + D' - A ∈ line[ℝ, A, B + D - A]

/-- VI.27 -/
def c34 : Prop :=
  ∀ A B v : Pt, Tri A B (A + v) →
    let C := midpoint ℝ A B
    let w : Pt → Pt := fun K => (dist K B / dist C B) • v
    SimPoly (pquad A C (A + v)) (pquad C B (C + v)) ∧
    ∀ K : Pt, Sbtw ℝ A K B → K ≠ C → area (pgram A K (A + w K)) < area (pgram A C (A + v))

/-- VI.28 -/
def c35 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (P : Fin n → Pt) (A B D₀ D₁ D₃ : Pt),
    ConvexPoly P → A ≠ B → Tri D₀ D₁ D₃ →
    (∀ w : Pt, SimPoly (pquad D₀ D₁ D₃) (pquad (midpoint ℝ A B) B (midpoint ℝ A B + w)) →
      polyArea P ≤ area (pgram (midpoint ℝ A B) B (midpoint ℝ A B + w))) →
    ∃ K w : Pt, Constructible ({A, B, D₀, D₁, D₃} ∪ Set.range P) K ∧
      Constructible ({A, B, D₀, D₁, D₃} ∪ Set.range P) (K + w) ∧ Sbtw ℝ A K B ∧
      SimPoly (pquad D₀ D₁ D₃) (pquad K B (K + w)) ∧ area (pgram A K (A + w)) = polyArea P

/-- VI.29 -/
def c36 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (P : Fin n → Pt) (A B D₀ D₁ D₃ : Pt),
    ConvexPoly P → A ≠ B → Tri D₀ D₁ D₃ →
    ∃ K w : Pt, Constructible ({A, B, D₀, D₁, D₃} ∪ Set.range P) K ∧
      Constructible ({A, B, D₀, D₁, D₃} ∪ Set.range P) (K + w) ∧ Sbtw ℝ A B K ∧
      SimPoly (pquad D₀ D₁ D₃) (pquad B K (B + w)) ∧ area (pgram A K (A + w)) = polyArea P

/-- VI.30 -/
def c37 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ C, Constructible {A, B} C ∧ Sbtw ℝ A C B ∧
    dist A B / dist A C = dist A C / dist C B

/-- VI.31 -/
def c38 : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (A B C : Pt) (F G H : Fin n → Pt), Tri A B C →
    ∠ B A C = Real.pi / 2 → F 0 = B → F 1 = C → G 0 = B → G 1 = A → H 0 = A → H 1 = C →
    SimPoly F G → SimPoly F H → polyArea F = polyArea G + polyArea H

/-- VI.32 (R8: parallel in the same sense, as in Euclid's figure) -/
def c39 : Prop :=
  ∀ A B C D E : Pt, Tri A B C → Tri D C E →
    (∃ k : ℝ, 0 < k ∧ D - C = k • (A - B)) → (∃ m : ℝ, 0 < m ∧ E - D = m • (C - A)) →
    dist B A / dist A C = dist C D / dist D E → Sbtw ℝ B C E

/-- The open arc of the circle `(O, r)` cut off by `BC` on the side away from `Z`. -/
def Arc (O : Pt) (r : ℝ) (B C Z : Pt) : Set Pt :=
  {X | dist X O = r ∧ (line[ℝ, B, C]).SOppSide X Z}

/-- VI.33 -/
def c40 : Prop :=
  ∀ (O O' : Pt) (r : ℝ), 0 < r →
    (∀ B C E F : Pt, dist B O = r → dist C O = r → dist E O' = r → dist F O' = r → B ≠ C → E ≠ F →
      O ∉ line[ℝ, B, C] → O' ∉ line[ℝ, E, F] →
      ∠ B O C / ∠ E O' F = (μH[1] (Arc O r B C O)).toReal / (μH[1] (Arc O' r E F O')).toReal) ∧
    (∀ A B C D E F : Pt, dist A O = r → dist B O = r → dist C O = r →
      dist D O' = r → dist E O' = r → dist F O' = r →
      A ≠ B → A ≠ C → B ≠ C → D ≠ E → D ≠ F → E ≠ F →
      ∠ B A C / ∠ E D F = (μH[1] (Arc O r B C A)).toReal / (μH[1] (Arc O' r E F D)).toReal)

/-! ## Book VII -/

/-- Prime to one another (Def. VII.12). -/
def RelPrime (a b : ℕ) : Prop := ∀ d, d ∣ a → d ∣ b → d = 1

/-- `d` is the greatest common measure of `a`, `b`. -/
def IsGCM (d a b : ℕ) : Prop := d ∣ a ∧ d ∣ b ∧ ∀ e, e ∣ a → e ∣ b → e ≤ d

/-- `a` is the `n`-th part of `b`. -/
def PartOf (n a b : ℕ) : Prop := 2 ≤ n ∧ b = n * a

/-- `a` is `m` `n`-th parts of `b`, not measuring it. -/
def PartsOf (m n a b : ℕ) : Prop := 1 < m ∧ m < n ∧ ¬ m ∣ n ∧ ∃ q, 0 < q ∧ a = m * q ∧ b = n * q

/-- One step of anthyphairesis. -/
def eStep (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1 % p.2)

/-- VII.1 -/
def c41 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → ∀ k : ℕ,
    (∀ j < k, ¬ (eStep^[j] (a, b)).2 ∣ (eStep^[j] (a, b)).1) → (eStep^[k] (a, b)).2 = 1 → RelPrime a b

/-- VII.2 -/
def c42 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ¬ RelPrime a b → ∃ d, IsGCM d a b

/-- VII.2 porism -/
def c43 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → c ∣ a → c ∣ b → IsGCM d a b → c ∣ d

/-- VII.3 -/
def c44 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ¬ (∀ d, d ∣ a → d ∣ b → d ∣ c → d = 1) →
    ∃ d, d ∣ a ∧ d ∣ b ∧ d ∣ c ∧ ∀ e, e ∣ a → e ∣ b → e ∣ c → e ≤ d

/-- VII.4 -/
def c45 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → (∃ n, PartOf n a b) ∨ (∃ m n, PartsOf m n a b)

/-- VII.5 -/
def c46 : Prop :=
  ∀ n a b c d : ℕ, 0 < a → 0 < c → PartOf n a b → PartOf n c d → PartOf n (a + c) (b + d)

/-- VII.6 -/
def c47 : Prop :=
  ∀ m n a b c d : ℕ, PartsOf m n a b → PartsOf m n c d → PartsOf m n (a + c) (b + d)

/-- VII.7 -/
def c48 : Prop :=
  ∀ n a b c d : ℕ, 0 < c → 0 < d → c < a → d < b → PartOf n a b → PartOf n c d →
    PartOf n (a - c) (b - d)

/-- VII.8 -/
def c49 : Prop :=
  ∀ m n a b c d : ℕ, c < a → d < b → PartsOf m n a b → PartsOf m n c d →
    PartsOf m n (a - c) (b - d)

/-- VII.9 -/
def c50 : Prop :=
  ∀ n a b c d : ℕ, 0 < a → 0 < c → PartOf n a b → PartOf n c d →
    (∀ k, PartOf k a c → PartOf k b d) ∧ (∀ m k, PartsOf m k a c → PartsOf m k b d)

end OldestOpen.Listed.r2u06.Blind
