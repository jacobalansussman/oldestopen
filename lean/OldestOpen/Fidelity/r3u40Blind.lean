import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Nicomachus, *Introduction to Arithmetic* I.21 – II.27 (unit r3u40), blind statements

Conventions (beyond the shared rules):
* "Numbers" are positive naturals; a ratio `a : b` of numbers is compared by cross-multiplication.
* Kinds of ratio (Nicomachus I.17–23), for the greater `a` to the lesser `b`:
  multiple `a = m b` (m ≥ 2); superparticular with part `1/n` (`n a = (n+1) b`, n ≥ 2);
  superpartient with `j` parts of `p`-ths (`p a = (p+j) b`, 2 ≤ j < p, j, p coprime);
  multiple superparticular `n a = (m n + 1) b`; multiple superpartient `p a = (m p + j) b` (m ≥ 2).
* Polygonal numbers are defined, as in II.8–11, as sums of gnomons: the `k`-gonal gnomons are
  `1, 1+(k-2), 1+2(k-2), …`; triangular numbers `T n = 1 + 2 + ⋯ + n`.
* The three rules of I.23: `(x, y, z) ↦ (x, x+y, x+2y+z)`.
* Harmonic mean `h` of `a < b`: `h` exceeds `a` and falls short of `b` by the same part of each,
  i.e. `(h - a) b = (b - h) a`.
* II.4 diagrams: entry in row `i`, place `k` is `n^k (n+1)^i` (row ratio `n`).
* c16: "rectilinear figure" is read (R8) as a convex polygon, "centre" as an interior point.
* c29: "ending in the same" is read for sides 1..9 (the units), the natural reading.
* c32: the squares are taken from 4 on (unity is only "potentially" square), so `n ≥ 2`.
-/

namespace OldestOpen.Listed.r3u40.Blind

open Finset OldestOpen.Euclid

/-! ## Definitions -/

def IsMultiple (a b : ℕ) : Prop := 0 < b ∧ ∃ m, 2 ≤ m ∧ a = m * b
def IsSuperparticular (a b n : ℕ) : Prop := 0 < b ∧ 2 ≤ n ∧ n * a = (n + 1) * b
def IsSuperpartient (a b j p : ℕ) : Prop :=
  0 < b ∧ 2 ≤ j ∧ j < p ∧ Nat.Coprime j p ∧ p * a = (p + j) * b
def IsMultSuperparticular (a b m n : ℕ) : Prop := 0 < b ∧ 2 ≤ m ∧ 2 ≤ n ∧ n * a = (m * n + 1) * b
def IsMultSuperpartient (a b m j p : ℕ) : Prop :=
  0 < b ∧ 2 ≤ m ∧ 2 ≤ j ∧ j < p ∧ Nat.Coprime j p ∧ p * a = (m * p + j) * b

/-- Triangular number `1 + 2 + ⋯ + n`. -/
def T (n : ℕ) : ℕ := ∑ i ∈ range (n + 1), i
/-- `k`-gonal number with `n` gnomons. -/
def poly (k n : ℕ) : ℕ := ∑ i ∈ range n, (1 + (k - 2) * i)
/-- Triangular pyramidal number: the first `n` triangles piled. -/
def pyr (n : ℕ) : ℕ := ∑ i ∈ range n, T (i + 1)
/-- Heteromecic number `m (m+1)`, `m ≥ 1`. -/
def IsHeteromecic (x : ℕ) : Prop := ∃ m, 1 ≤ m ∧ x = m * (m + 1)
/-- The three rules of I.23. -/
def rule (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1, t.1 + t.2.1, t.1 + 2 * t.2.1 + t.2.2)
/-- The inverse procedure of II.2: put the least first, then subtract. -/
def unstep (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let s := if t.1 ≤ t.2.2 then t else (t.2.2, t.2.1, t.1)
  (s.1, s.2.1 - s.1, s.2.2 + s.1 - 2 * s.2.1)
/-- A continued proportion of `len` positive numbers. -/
def ContProp (x : ℕ → ℕ) (len : ℕ) : Prop :=
  (∀ i < len, 0 < x i) ∧ ∀ i, i + 2 < len → x i * x (i + 2) = x (i + 1) * x (i + 1)
def Harm (a h b : ℕ) : Prop := 0 < a ∧ a < h ∧ h < b ∧ (h - a) * b = (b - h) * a
def Arith (a m b : ℕ) : Prop := 0 < a ∧ a < m ∧ m < b ∧ m - a = b - m
def Geom (a g b : ℕ) : Prop := 0 < a ∧ a < g ∧ g < b ∧ g * g = a * b
/-- Orientation of three plane points. -/
noncomputable def cross (p q r : Pt) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)
/-- Distance between two vertices of the cube `[0,n]³` with vertex set `Fin 3 → Bool`. -/
noncomputable def cubeDist (n : ℕ) (v w : Fin 3 → Bool) : ℝ :=
  Real.sqrt (∑ i, ((if v i then (n : ℝ) else 0) - (if w i then (n : ℝ) else 0)) ^ 2)
def cubeAdj (v w : Fin 3 → Bool) : Bool := decide ((univ.filter fun i => v i ≠ w i).card = 1)

/-! ## Statements -/

/-- I.21.1-2: odd numbers from 5 against numbers from 3 give the superpartients in order, and
their equimultiples the further terms. -/
def c01 : Prop :=
  ∀ m, 2 ≤ m → Nat.Coprime (2 * m + 1) (m + 1) ∧
    ∀ k, 1 ≤ k → IsSuperpartient (k * (2 * m + 1)) (k * (m + 1)) m (m + 1)

/-- I.21.4: with `j` parts in the series of bases, the part is the `(j+1)`-th. -/
def c02 : Prop := ∀ j, 2 ≤ j → IsSuperpartient (2 * j + 1) (j + 1) j (j + 1)

/-- I.21.5: the simple and compound relations exhaust the inequalities. -/
def c03 : Prop :=
  ∀ a b, 0 < b → b < a →
    IsMultiple a b ∨ (∃ n, IsSuperparticular a b n) ∨ (∃ j p, IsSuperpartient a b j p) ∨
      (∃ m n, IsMultSuperparticular a b m n) ∨ ∃ m j p, IsMultSuperpartient a b m j p

/-- I.22.2-5: multiple superparticulars. -/
def c04 : Prop :=
  (∀ n, 2 ≤ n → IsMultSuperparticular (2 * n + 1) n 2 n) ∧
  (∀ k, 1 ≤ k → IsMultSuperparticular (5 * k) (2 * k) 2 2) ∧
  (∀ k, 1 ≤ k → IsMultSuperparticular (7 * k) (2 * k) 3 2) ∧
  (∀ k, 1 ≤ k → IsMultSuperparticular (10 * k) (3 * k) 3 3)

/-- I.22.3: `7k : 3k` double sesquitertian, `9k : 4k` double sesquiquartan. -/
def c05 : Prop :=
  ∀ k, 1 ≤ k → IsMultSuperparticular (7 * k) (3 * k) 2 3 ∧ IsMultSuperparticular (9 * k) (4 * k) 2 4

/-- I.22.7: the ten-by-ten table (row `i`, column `j` holds `i j`). -/
def c06 : Prop :=
  ∀ j, 1 ≤ j → j ≤ 10 →
    (∀ i, 2 ≤ i → i ≤ 10 → IsMultiple (i * j) (1 * j)) ∧
    (∀ i, 2 ≤ i → i + 1 ≤ 10 → IsSuperparticular ((i + 1) * j) (i * j) i) ∧
    (∀ m, 2 ≤ m → 2 * m + 1 ≤ 10 → IsSuperpartient ((2 * m + 1) * j) ((m + 1) * j) m (m + 1)) ∧
    (∀ m, 2 ≤ m → 2 * m + 1 ≤ 10 → IsMultSuperparticular ((2 * m + 1) * j) (m * j) 2 m)

/-- I.23.1-2: `8k : 3k` double superbipartient. -/
def c07 : Prop := ∀ k, 1 ≤ k → IsMultSuperpartient (8 * k) (3 * k) 2 2 3

/-- I.23.4-6: the rules turn equality into doubles, doubles into triples, and so on. -/
def c08 : Prop :=
  ∀ a n, 1 ≤ a → 1 ≤ n → rule (a, n * a, n * n * a) = (a, (n + 1) * a, (n + 1) * (n + 1) * a)

/-- I.23.7-9: multiples reversed give the superparticulars, superparticulars reversed the
superpartients, superparticulars in direct order the multiple superparticulars. -/
def c09 : Prop :=
  ∀ n, 2 ≤ n →
    (rule (n ^ 2, n, 1) = (n ^ 2, n * (n + 1), (n + 1) ^ 2) ∧
      IsSuperparticular (n * (n + 1)) (n ^ 2) n) ∧
    (rule ((n + 1) ^ 2, n * (n + 1), n ^ 2) = ((n + 1) ^ 2, (n + 1) * (2 * n + 1), (2 * n + 1) ^ 2) ∧
      IsSuperpartient ((n + 1) * (2 * n + 1)) ((n + 1) ^ 2) n (n + 1)) ∧
    (rule (n ^ 2, n * (n + 1), (n + 1) ^ 2) = (n ^ 2, n * (2 * n + 1), (2 * n + 1) ^ 2) ∧
      IsMultSuperparticular (n * (2 * n + 1)) (n ^ 2) 2 n)

/-- I.23.13: extremes are squares; the last square is the same either way, the first is kept. -/
def c10 : Prop :=
  ∀ p q, 1 ≤ p → 1 ≤ q →
    rule (p ^ 2, p * q, q ^ 2) = (p ^ 2, p * (p + q), (p + q) ^ 2) ∧
    rule (q ^ 2, p * q, p ^ 2) = (q ^ 2, q * (p + q), (p + q) ^ 2)

/-- II.1-2: the inverse procedure keeps a continued proportion and leads back to equality. -/
def c11 : Prop :=
  ∀ a b c, 0 < a → 0 < b → 0 < c → a * c = b * b →
    (¬ (a = b ∧ b = c) →
      let t := unstep (a, b, c)
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.2 = t.2.1 * t.2.1) ∧
    ∃ k, let t := unstep^[k] (a, b, c)
      0 < t.1 ∧ t.1 = t.2.1 ∧ t.2.1 = t.2.2

/-- II.3.1-2: the `k`-th `n`-fold multiple leads exactly `k` superparticulars `(n+1)/n`. -/
def c12 : Prop :=
  ∀ n k, 2 ≤ n → 1 ≤ k → ∀ j, n ^ j ∣ n ^ k * (n + 1) ^ j ↔ j ≤ k

/-- II.4: in the diagrams, rows `n`-fold, diagonals `(n+1)`-fold, columns superparticular. -/
def c13 : Prop :=
  ∀ n, 2 ≤ n → ∀ i k,
    n ^ (k + 1) * (n + 1) ^ i = n * (n ^ k * (n + 1) ^ i) ∧
    n ^ k * (n + 1) ^ (i + 1) = (n + 1) * (n ^ k * (n + 1) ^ i) ∧
    n * (n ^ k * (n + 1) ^ (i + 1)) = (n + 1) * (n ^ (k + 1) * (n + 1) ^ i)

/-- II.5.1-4: superparticular and multiple compound (as ratios) to the next multiple. -/
def c14 : Prop :=
  ((3 / 2 : ℚ) * (4 / 3) = 2) ∧ ((2 : ℚ) * (3 / 2) = 3) ∧ ((3 : ℚ) * (4 / 3) = 4) ∧
  ((4 : ℚ) * (5 / 4) = 5) ∧ (∀ n : ℕ, 1 ≤ n → (n : ℚ) * ((n + 1) / n) = n + 1) ∧
  (6 : ℚ) / 3 = (6 / 4) * (4 / 3) ∧ (18 : ℚ) / 6 = (18 / 12) * (12 / 6) ∧
  (18 : ℚ) / 6 = (18 / 9) * (9 / 6) ∧ (6 : ℚ) / 2 = (6 / 3) * (3 / 2)

/-- II.6.4-5: unity alone multiplied by itself produces no more than itself. -/
def c15 : Prop := ∀ n : ℕ, 1 ≤ n → (n * n = n ↔ n = 1)

/-- II.7.4: a (convex) rectilinear figure, joined from its angles to an interior point, is
resolved into as many triangles as it has sides. -/
def c16 : Prop :=
  ∀ (n : ℕ) (v : Fin (n + 3) → Pt) (O : Pt),
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < cross (v i) (v (i + 1)) (v j)) →
    (∀ i, 0 < cross (v i) (v (i + 1)) O) →
    convexHull ℝ (Set.range v) = ⋃ i, convexHull ℝ {O, v i, v (i + 1)} ∧
    (∀ i j, i ≠ j →
      interior (convexHull ℝ {O, v i, v (i + 1)}) ∩ interior (convexHull ℝ {O, v j, v (j + 1)}) = ∅) ∧
    ∀ i, 0 < area (convexHull ℝ {O, v i, v (i + 1)})

/-- II.8.1-3: triangular numbers; the triangle of side `n` holds `1 + ⋯ + n` units. -/
def c17 : Prop :=
  (∀ n, ((range n ×ˢ range n).filter fun p => p.1 + p.2 < n).card = T n) ∧
  (List.range 7).map (fun i => T (i + 1)) = [1, 3, 6, 10, 15, 21, 28]

/-- II.9.1-4: squares are sums of the odd numbers from 1. -/
def c18 : Prop :=
  (∀ n, ∑ i ∈ range n, (2 * i + 1) = n * n) ∧
  (List.range 10).map (fun i => ∑ j ∈ range (i + 1), (2 * j + 1)) =
    [1, 4, 9, 16, 25, 36, 49, 64, 81, 100]

/-- II.10.1-4: pentagonals from the numbers differing by 3. -/
def c19 : Prop :=
  (List.range 9).map (fun i => poly 5 (i + 1)) = [1, 5, 12, 22, 35, 51, 70, 92, 117]

/-- II.11.1-4: hexagonals, heptagonals; gnomons differ by two less than the number of angles. -/
def c20 : Prop :=
  (List.range 6).map (fun i => poly 6 (i + 1)) = [1, 6, 15, 28, 45, 66] ∧
  (List.range 8).map (fun i => poly 7 (i + 1)) = [1, 7, 18, 34, 55, 81, 112, 148] ∧
  ∀ k n, 3 ≤ k → poly k (n + 2) - poly k (n + 1) - (poly k (n + 1) - poly k n) = k - 2

/-- II.12.2: every square is the sum of two successive triangles. -/
def c21 : Prop := ∀ n, 1 ≤ n → T n + T (n + 1) = (n + 1) ^ 2

/-- II.12.3-4: triangle added to square makes pentagon, to pentagon hexagon, and so on. -/
def c22 : Prop := ∀ k n, 4 ≤ k → 1 ≤ n → poly (k + 1) (n + 1) = poly k (n + 1) + T n

/-- II.12.6-8: each polygon is the polygon of one fewer angles plus the preceding triangle. -/
def c23 : Prop := ∀ k n, 3 ≤ k → 1 ≤ n → poly (k + 1) (n + 1) = poly k (n + 1) + T n

/-- II.13.3-5: pyramids with equilateral faces on an equilateral triangle and on a square. -/
def c24 : Prop :=
  (∀ (A B C : EuclideanSpace ℝ (Fin 3)) (s : ℝ), 0 < s →
      dist A B = s → dist B C = s → dist C A = s →
      ∃ P, P ∉ affineSpan ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        dist P A = s ∧ dist P B = s ∧ dist P C = s) ∧
  (∀ (A B C D : EuclideanSpace ℝ (Fin 3)) (s : ℝ), 0 < s →
      dist A B = s → dist B C = s → dist C D = s → dist D A = s →
      dist A C = s * Real.sqrt 2 → dist B D = s * Real.sqrt 2 →
      D ∈ affineSpan ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) →
      ∃ P, P ∉ affineSpan ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 3))) ∧
        dist P A = s ∧ dist P B = s ∧ dist P C = s ∧ dist P D = s)

/-- II.13.7-8: triangular pyramidal numbers. -/
def c25 : Prop := (List.range 7).map (fun i => pyr (i + 1)) = [1, 4, 10, 20, 35, 56, 84]

/-- II.15.2-3: squares times their sides are cubes; the cube has 8 vertices, 12 edges equal to
the side, 6 faces each a square on that side, each vertex on three edges. -/
def c27 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    n ^ 2 * n = n ^ 3 ∧ Fintype.card (Fin 3 → Bool) = 8 ∧
    (univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) => cubeAdj p.1 p.2).card = 2 * 12 ∧
    (∀ v w, cubeAdj v w → cubeDist n v w = n) ∧
    (∀ v, (univ.filter fun w => cubeAdj v w).card = 3) ∧
    Fintype.card (Fin 3 × Bool) = 6 ∧
    ∀ f : Fin 3 × Bool, (univ.filter fun v : Fin 3 → Bool => v f.1 = f.2).card = 4 ∧
      (univ.filter fun p : (Fin 3 → Bool) × (Fin 3 → Bool) =>
        p.1 f.1 = f.2 ∧ p.2 f.1 = f.2 ∧ cubeAdj p.1 p.2).card = 2 * 4

/-- II.17.4-6: odds sum to squares, evens to heteromecics; unity does not alter, the dyad does. -/
def c28 : Prop :=
  (∀ n, 1 ≤ n → ∑ i ∈ range n, (2 * i + 1) = n ^ 2) ∧
  (∀ n, 1 ≤ n → ∑ i ∈ range n, (2 * i + 2) = n * (n + 1)) ∧
  1 * 1 = 1 ∧ 1 * 1 * 1 = 1 ∧ (∀ m, 1 * m = m) ∧
  (∀ k, 2 ≤ k → k * k ≠ k ∧ k * k * k ≠ k ∧ ∀ m, 1 ≤ m → k * m ≠ m)

/-- II.17.7-8: among sides 1..9 only 1, 5, 6 have every power ending in themselves. -/
def c29 : Prop := ∀ d, 1 ≤ d → d ≤ 9 → ((∀ k, 1 ≤ k → d ^ k % 10 = d) ↔ d = 1 ∨ d = 5 ∨ d = 6)

/-- II.19.3-5: heteromecic to square in the same place, square to the preceding heteromecic;
differences of squares odd, of heteromecics even. -/
def c30 : Prop :=
  ∀ n, 1 ≤ n →
    n * (n * (n + 1)) = (n + 1) * n ^ 2 ∧ n * (n + 1) - n ^ 2 = n ∧
    n * (n + 1) ^ 2 = (n + 1) * (n * (n + 1)) ∧ (n + 1) ^ 2 - n * (n + 1) = n + 1 ∧
    (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 ∧ (n + 1) * (n + 2) - n * (n + 1) = 2 * (n + 1)

/-- II.19.6-7: heteromecic between successive squares: continued proportion with varying
ratios, product of extremes = square of mean, extremes + twice mean a square, and successive
terms summing to triangles. -/
def c31 : Prop :=
  (∀ n, 1 ≤ n →
    n * (n * (n + 1)) = (n + 1) * n ^ 2 ∧ n * (n + 1) ^ 2 = (n + 1) * (n * (n + 1)) ∧
    n ^ 2 * (n + 1) ^ 2 = (n * (n + 1)) ^ 2 ∧
    n ^ 2 + (n + 1) ^ 2 + 2 * (n * (n + 1)) = (2 * n + 1) ^ 2 ∧
    n ^ 2 + n * (n + 1) = T (2 * n) ∧ n * (n + 1) + (n + 1) ^ 2 = T (2 * n + 1)) ∧
  ∀ n m, 1 ≤ n → 1 ≤ m → n ≠ m → (n + 1) * m ≠ (m + 1) * n

/-- II.20.1: every square plus or minus its side is heteromecic. -/
def c32 : Prop := ∀ n, 2 ≤ n → IsHeteromecic (n ^ 2 + n) ∧ IsHeteromecic (n ^ 2 - n)

/-- II.20.3: the same difference of neighbouring terms is the `k`-th part of one and the
`(k+1)`-th part of the other. -/
def c33 : Prop :=
  ∀ n, 2 ≤ n →
    (n * (n + 1) - n ^ 2 = n ∧ n ^ 2 = n * n ∧ n * (n + 1) = (n + 1) * n) ∧
    ((n + 1) ^ 2 - n * (n + 1) = n + 1 ∧ n * (n + 1) = n * (n + 1) ∧ (n + 1) ^ 2 = (n + 1) * (n + 1))

/-- II.20.4: in every geometric series from unity the squares are exactly the odd places. -/
def c34 : Prop := ∀ r, 2 ≤ r → ∀ k, IsSquare (r ^ k) ↔ Even k

/-- II.20.5: cubes are sums of successive blocks of odd numbers. -/
def c35 : Prop := ∀ n, 1 ≤ n → ∑ i ∈ range n, (2 * (n * (n - 1) / 2 + i) + 1) = n ^ 3

/-- II.23.2-3: natural series: equal differences, never the same ratios. -/
def c36 : Prop :=
  ∀ n k, 1 ≤ n → 1 ≤ k → (n + k) - n = k ∧ (n + 2 * k) - (n + k) = k ∧ (n + k) * (n + k) ≠ n * (n + 2 * k)

/-- II.23.4: in arithmetic proportion the extremes sum to twice the mean or to the two means;
the geometric and harmonic means lack this. -/
def c37 : Prop :=
  (∀ a b c, Arith a b c → a + c = 2 * b) ∧
  (∀ a b c d, 0 < a → a < b → c < d → b - a = d - c → a + d = b + c) ∧
  (∀ a b c, Geom a b c → a + c ≠ 2 * b) ∧ (∀ a b c, Harm a b c → a + c ≠ 2 * b)

/-- II.23.6: product of extremes is less than the square of the mean by the square of the
difference. -/
def c38 : Prop := ∀ a b c, Arith a b c → a * c + (b - a) * (b - a) = b * b

/-- II.23.7: ratios of the smaller terms are greater in the arithmetic, smaller in the harmonic,
equal in the geometric. -/
def c39 : Prop :=
  (∀ a b c, Arith a b c → a * c < b * b) ∧ (∀ a b c, Harm a b c → b * b < a * c) ∧
  ∀ a b c, Geom a b c → b * b = a * c

/-- II.24.1-2: geometric series from unity: consecutive terms proportional, also mixed. -/
def c40 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ i,
    let a : ℚ := r ^ i; let b : ℚ := r ^ (i + 1); let c : ℚ := r ^ (i + 2); let d : ℚ := r ^ (i + 3)
    b / a = c / b ∧ c / b = d / c ∧ d / b = c / a ∧ a / c = b / d ∧ a / b = c / d ∧ d / c = b / a ∧
    b - a ≠ c - b

/-- II.24.3: differences in the ratio of the terms; in `r`-fold ratio the difference is `r-1`
times the lesser. -/
def c41 : Prop :=
  (∀ a b c, Geom a b c → (c - b) * a = (b - a) * b) ∧
  ∀ a r, 1 ≤ a → 2 ≤ r →
    r * a - a = (r - 1) * a ∧ (r * r * a - r * a) - (r * a - a) = (r - 1) * (r * a - a)

/-- II.24.4: geometric proportions in every kind of ratio; extremes' product equals the
mean's square, or the product of the means with an even number of terms. -/
def c42 : Prop :=
  (∀ p q, 0 < q → q < p → ∃ a b c : ℕ, 0 < a ∧ b * q = a * p ∧ c * q = b * p) ∧
  (∀ (x : ℕ → ℕ) (p q : ℕ), 0 < q → (∀ i, 0 < x i) → (∀ i, x (i + 1) * q = x i * p) →
    x 0 * x 2 = x 1 * x 1 ∧ ∀ k, 1 ≤ k → x 0 * x (2 * k - 1) = x (k - 1) * x k) ∧
  ∀ a b c d : ℕ, 0 < b → 0 < d → (a : ℚ) / b = c / d → a * d = b * c

/-- II.24.5: triples of the merged series of squares and heteromecics, ratio `(n+1)/n`. -/
def c43 : Prop :=
  ∀ n, 1 ≤ n → n * (n * (n + 1)) = (n + 1) * n ^ 2 ∧ n * (n + 1) ^ 2 = (n + 1) * (n * (n + 1))

/-- II.24.6-7: one and only one mean between successive squares, two between successive cubes,
never more. -/
def c44 : Prop :=
  ∀ n, 1 ≤ n →
    (∃! m, ∃ x, x 0 = n ^ 2 ∧ x 1 = m ∧ x 2 = (n + 1) ^ 2 ∧ ContProp x 3) ∧
    (∀ k, 2 ≤ k → ¬ ∃ x, x 0 = n ^ 2 ∧ x (k + 1) = (n + 1) ^ 2 ∧ ContProp x (k + 2)) ∧
    (∃ x, x 0 = n ^ 3 ∧ x 3 = (n + 1) ^ 3 ∧ ContProp x 4) ∧
    (∀ x, x 0 = n ^ 3 → x 3 = (n + 1) ^ 3 → ContProp x 4 →
      x 1 = n ^ 2 * (n + 1) ∧ x 2 = n * (n + 1) ^ 2) ∧
    (∀ k, 3 ≤ k → ¬ ∃ x, x 0 = n ^ 3 ∧ x (k + 1) = (n + 1) ^ 3 ∧ ContProp x (k + 2))

/-- II.24.10-11: products of squares, cubes, heteromecics; parity of products. -/
def c45 : Prop :=
  (∀ a b : ℕ, IsSquare a → IsSquare b → IsSquare (a * b)) ∧
  (∀ a h, 1 ≤ a → IsSquare a → IsHeteromecic h → ¬ IsSquare (a * h) ∧ ¬ IsSquare (h * a)) ∧
  (∀ a b : ℕ, ∃ d, a ^ 3 * b ^ 3 = d ^ 3) ∧
  (∀ a h, 1 ≤ a → IsHeteromecic h → (¬ ∃ d, h * a ^ 3 = d ^ 3) ∧ ¬ ∃ d, a ^ 3 * h = d ^ 3) ∧
  (∀ a b : ℕ, Even a → Even b → Even (a * b)) ∧ (∀ a b : ℕ, Odd a → Odd b → Odd (a * b)) ∧
  (∀ a b : ℕ, Odd a → Even b → Even (a * b) ∧ Even (b * a))

/-- II.25.2-3: ratios in the harmonic opposite to the arithmetic; the arithmetic mean differs
from the extremes by the same part of itself, different parts of them; the harmonic the
reverse; the geometric by the same part of mean and extreme. -/
def c46 : Prop :=
  (∀ a h b, Harm a h b → h * h < a * b ∧ h - a ≠ b - h) ∧
  (∀ a m b, Arith a m b → a * b < m * m ∧ (m - a) * b ≠ (b - m) * a) ∧
  ∀ a g b, Geom a g b → (g - a) * g = (b - g) * a

/-- II.25.4: in harmonic proportion, (sum of extremes) × mean = twice the product of extremes. -/
def c47 : Prop := ∀ a h b, Harm a h b → (a + b) * h = 2 * (a * b)

/-- II.26.1: the consonant ratios in the harmonic proportions 3, 4, 6 and 2, 3, 6
(fourth 4:3, fifth 3:2, octave 2:1, octave-and-fifth 3:1, double octave 4:1). -/
def c48 : Prop :=
  Harm 3 4 6 ∧ Harm 2 3 6 ∧
  4 * 3 = 3 * 4 ∧ (6 - 2) * 3 = (6 - 3) * 4 ∧
  3 * 2 = 2 * 3 ∧ 6 * 2 = 4 * 3 ∧
  6 = 2 * 3 ∧
  6 = 3 * 2 ∧ 6 - 3 = 3 * (3 - 2) ∧ 6 = 3 * (6 - 4) ∧ 6 - 3 = 3 * (4 - 3) ∧
  4 = 4 * (4 - 3) ∧ 6 - 2 = 4 * (3 - 2)

/-- II.27.1-2: between two numbers both odd or both even all three means can be inserted. -/
def c49 : Prop :=
  ∀ a b, 0 < a → a < b → a % 2 = b % 2 →
    (∃ m, Arith a m b) ∧ (∃ g, Geom a g b) ∧ ∃ h, Harm a h b

/-- II.27.6: the rules for finding the three means. -/
def c50 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    ((a + b) / 2 - a = b - (a + b) / 2 ∧ (a + b) / 2 = a + (b - a) / 2) ∧
    (Real.sqrt (a * b) / a = b / Real.sqrt (a * b)) ∧
    (∀ r, 0 < r → b = r ^ 2 * a → Real.sqrt (a * b) = r * a) ∧
    (let h := a + (b - a) * a / (a + b); (h - a) / a = (b - h) / b)

end OldestOpen.Listed.r3u40.Blind
