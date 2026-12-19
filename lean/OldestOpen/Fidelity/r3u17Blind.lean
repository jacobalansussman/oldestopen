import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u17, blind statements

Conventions not fixed by the rules:
* Suàn shù shū fraction rules (c01-c14, c21-c25): numerators and denominators are positive whole numbers, values are
  computed in `ℚ`. "Diminished half" (少半) is a third. Units: 1 lǐ = 300 bù, 1 mǔ = 240 square bù, 1 qǐng = 100 mǔ.
* Solids (c15-c20, c46-c50) live in `E3 := EuclideanSpace ℝ (Fin 3)`, placed anywhere by an orthonormal frame
  `O, u, v, w`; volume is Lebesgue measure `vol`. Yán chú: three parallel horizontal edges (lower mouth width `a` at depth
  `h`, upper mouth width `b`, end width `c` with no depth at distance `l`), each centred on the common mid-plane; the solid
  is their convex hull. Chú tóng: convex hull of two centred, aligned rectangles in parallel planes. Cone, frustum and
  cylinder are right circular; circumference is `2πr`.
* Conchoid (c26-c33): ruler = line `AB`, pole `E` off it, interval `a > 0`; the first conchoid is the set of points
  `D + (a / |DE|)(D - E)` for `D` on the ruler (the branch on the far side of the ruler from the pole). The space
  between ruler and conchoid is the set of points `D + μ (a/|DE|)(D - E)` with `0 < μ < 1`.
* Quadratrix (c36-c37): square with vertex `A`, sides `AB = AD = s`; at time `t ∈ [0,1)` the turning radius makes angle
  `(π/2)(1 - t)` with `AD` and the moving side is at height `s(1 - t)` above `AD`; arcs of the quadrant are measured by
  their angles at `A`.
* Apollonius' numbers (c38-c43): a hundreds-number is `100 h` with base `1 ≤ h ≤ 9`, a tens-number `10 t` with base
  `1 ≤ t ≤ 9`, a unit `1 ≤ u ≤ 9`; "myriads of order K, as many as N" is `N * 10000 ^ K`.
* Regular solids (c46-c47): the regular dodecahedron / icosahedron inscribed in the sphere `(O, R)` is the image of the
  standard vertex set (coordinates with the golden ratio) scaled to circumradius `R` in some orthonormal frame at `O`.
  A face of a finite vertex set `V` is a subset cut out by a supporting plane and containing at least three vertices.
  Surface = Hausdorff 2-measure of the boundary of the hull (only ratios are asserted, so its normalisation is
  irrelevant).
* Conic surface (c48-c50, Apollonius I def. 1): a circle (centre `O`, radius `r`, orthonormal `u, v`) and a vertex `V`
  off its plane; the surface is the union of the full lines through `V` and the circle; the two vertically opposite
  surfaces are the parts with parameter `λ > 0` and `λ < 0`. "Within the surface" = on a line through `V` and a point
  of the open disk, other than `V`; "outside" = neither on the surface nor within it.
-/

namespace OldestOpen.Listed.r3u17.Blind

open OldestOpen.Euclid EuclideanGeometry MeasureTheory Real

/-! ## Suàn shù shū: fractions -/

/-- `zhangjiashan-suan-shu-shu-1h`, the independent statement. -/
def c01 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

/-- `zhangjiashan-suan-shu-shu-2`, the independent statement. -/
def c02 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

/-- `zhangjiashan-suan-shu-shu-4`, the independent statement. -/
def c03 : Prop :=
  ∀ a b k : ℕ, 0 < a → 0 < b → 0 < k →
    (a : ℚ) / b < ((a + k : ℕ) : ℚ) / b ∧ ((a : ℚ) / ((b + k : ℕ) : ℚ)) < (a : ℚ) / b

/-- `zhangjiashan-suan-shu-shu-5`, the independent statement. -/
def c04 : Prop :=
  ∀ a b k : ℕ, 0 < a → 0 < b → k ∈ ({2, 3, 4, 5, 10, 100} : Set ℕ) →
    ((a : ℚ) / b) / k = (a : ℚ) / ((k * b : ℕ) : ℚ)

/-- `zhangjiashan-suan-shu-shu-6`, the independent statement. -/
def c05 : Prop :=
  ∀ a b k : ℕ, 0 < a → 0 < b → 0 < k → ((a : ℚ) / b) / k = (a : ℚ) / ((k * b : ℕ) : ℚ)

/-- One step of mutual subtraction of numerator and denominator. -/
def subStep (p q : ℕ × ℕ) : Prop :=
  (p.1 < p.2 ∧ q = (p.1, p.2 - p.1)) ∨ (p.2 < p.1 ∧ q = (p.1 - p.2, p.2))

/-- `zhangjiashan-suan-shu-shu-7a`, the independent statement. -/
def c06 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (∃ g, Relation.ReflTransGen subStep (a, b) (g, g)) ∧
    ∀ g, Relation.ReflTransGen subStep (a, b) (g, g) → g ∣ a ∧ g ∣ b

/-- `zhangjiashan-suan-shu-shu-7b`, the independent statement. -/
def c07 : Prop :=
  ∀ a b k : ℕ, 0 < a → 0 < b → 2 ≤ k → k ∣ a → k ∣ b →
    (((a / k : ℕ) : ℚ) / ((b / k : ℕ) : ℚ)) = (a : ℚ) / b

/-- `zhangjiashan-suan-shu-shu-7c`, the independent statement. -/
def c08 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    ∀ g, Relation.ReflTransGen subStep (a, b) (g, g) →
      g ∣ a ∧ g ∣ b ∧ (((a / g : ℕ) : ℚ) / ((b / g : ℕ) : ℚ)) = (a : ℚ) / b

/-- `zhangjiashan-suan-shu-shu-8a`, the independent statement. -/
def c09 : Prop :=
  (∀ a c d : ℕ, 0 < a → 0 < c → 0 < d → (a : ℚ) / d + (c : ℚ) / d = ((a + c : ℕ) : ℚ) / d) ∧
  (∀ a b k : ℕ, 0 < a → 0 < b → 2 ≤ k → k ≤ 6 → ((k * a : ℕ) : ℚ) / ((k * b : ℕ) : ℚ) = (a : ℚ) / b)

/-- `zhangjiashan-suan-shu-shu-8b`, the independent statement. -/
def c10 : Prop :=
  (∀ a c d : ℕ, 0 < a → 0 < c → 0 < d → (a : ℚ) / d + (c : ℚ) / d = ((a + c : ℕ) : ℚ) / d) ∧
  (∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ))

/-- `zhangjiashan-suan-shu-shu-8e`, the independent statement. -/
def c11 : Prop :=
  ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a : ℚ) / b + (c : ℚ) / d = ((a * d + c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

/-- `zhangjiashan-suan-shu-shu-8f`, the independent statement. -/
def c12 : Prop :=
  (∀ a b k : ℕ, 0 < a → 0 < b → 2 ≤ k → k ≤ 10 → ((k * a : ℕ) : ℚ) / ((k * b : ℕ) : ℚ) = (a : ℚ) / b) ∧
  (∀ a c d : ℕ, 0 < a → 0 < c → 0 < d → (a : ℚ) / d + (c : ℚ) / d = ((a + c : ℕ) : ℚ) / d)

/-- `zhangjiashan-suan-shu-shu-9b`, the independent statement. -/
def c13 : Prop :=
  ∀ n k : ℕ, k ∈ ({2, 3, 4} : Set ℕ) → ∃ m : ℕ, (k : ℚ) * ((n : ℚ) + 1 / k) = m

/-- `zhangjiashan-suan-shu-shu-30`, the independent statement. -/
def c14 : Prop :=
  ∀ q N m : ℚ, 0 < q → 0 < N → 0 < m →
    (∀ x : ℚ, x / N = m / q ↔ x = N * m / q) ∧
    ∀ k : ℚ, (k = 2 ∨ k = 3) → (k * (N * m)) / (k * q) = N * m / q

/-! ## Suàn shù shū: solids -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

def Orth (u v w : E3) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ u v = 0 ∧ inner ℝ u w = 0 ∧ inner ℝ v w = 0

noncomputable def at3 (O u v w : E3) (x y z : ℝ) : E3 := O + x • u + y • v + z • w

/-- Yán chú with lower width `a` (depth `h`), upper width `b`, end width `c` (no depth), length `l`. -/
noncomputable def yanchu (O u v w : E3) (a b c h l : ℝ) : Set E3 :=
  convexHull ℝ {at3 O u v w (-a / 2) 0 (-h), at3 O u v w (a / 2) 0 (-h), at3 O u v w (-b / 2) 0 0,
    at3 O u v w (b / 2) 0 0, at3 O u v w (-c / 2) l 0, at3 O u v w (c / 2) l 0}

/-- `zhangjiashan-suan-shu-shu-55r`, the independent statement. -/
def c15 : Prop :=
  ∀ (O u v w : E3) (a b c h l : ℝ), Orth u v w → 0 < a → 0 < b → 0 < c → 0 < h → 0 < l →
    vol (yanchu O u v w a b c h l) = (a + b + c) * h * l / 6

/-- Chú tóng: upper rectangle `w₁ × l₁` at height `h`, lower rectangle `w₂ × l₂`. -/
noncomputable def chutong (O u v w : E3) (w₁ l₁ w₂ l₂ h : ℝ) : Set E3 :=
  convexHull ℝ ({p | ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ p = at3 O u v w (s * w₁ / 2) (t * l₁ / 2) h} ∪
    {p | ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ p = at3 O u v w (s * w₂ / 2) (t * l₂ / 2) 0})

/-- `zhangjiashan-suan-shu-shu-57r`, the independent statement. -/
def c16 : Prop :=
  ∀ (O u v w : E3) (w₁ l₁ w₂ l₂ h : ℝ), Orth u v w → 0 < w₁ → 0 < l₁ → 0 < w₂ → 0 < l₂ → 0 < h →
    vol (chutong O u v w w₁ l₁ w₂ l₂ h) =
      (w₁ * l₁ + w₂ * l₂ + (l₁ + l₂) * w₁ + (l₂ + l₁) * w₂) * h / 6

def disk3 (O u v w : E3) (r z : ℝ) : Set E3 := {p | ∃ x y : ℝ, x ^ 2 + y ^ 2 ≤ r ^ 2 ∧ p = at3 O u v w x y z}

/-- `zhangjiashan-suan-shu-shu-58r`, the independent statement. -/
def c17 : Prop :=
  ∀ (O u v w : E3) (r h : ℝ), Orth u v w → 0 < r → 0 < h →
    vol (convexHull ℝ (disk3 O u v w r 0 ∪ {at3 O u v w 0 0 h})) = (2 * π * r) ^ 2 * h / 36

/-- `zhangjiashan-suan-shu-shu-60r`, the independent statement. -/
def c18 : Prop :=
  ∀ (O u v w : E3) (r₁ r₂ h : ℝ), Orth u v w → 0 < r₁ → r₁ < r₂ → 0 < h →
    vol (convexHull ℝ (disk3 O u v w r₂ 0 ∪ disk3 O u v w r₁ h)) =
      ((2 * π * r₁) * (2 * π * r₂) + (2 * π * r₁) ^ 2 + (2 * π * r₂) ^ 2) * h / 36

def cyl (O u v w : E3) (r d : ℝ) : Set E3 :=
  {p | ∃ x y z : ℝ, x ^ 2 + y ^ 2 ≤ r ^ 2 ∧ 0 ≤ z ∧ z ≤ d ∧ p = at3 O u v w x y z}

/-- `zhangjiashan-suan-shu-shu-61r1`, the independent statement. -/
def c19 : Prop :=
  ∀ (O u v w : E3) (r d : ℝ), Orth u v w → 0 < r → 0 < d →
    vol (cyl O u v w r d) = (2 * π * r) ^ 2 * d / 12

/-- `zhangjiashan-suan-shu-shu-61r2`, the independent statement. -/
def c20 : Prop :=
  ∀ (O u v w : E3) (r d : ℝ), Orth u v w → 0 < r → 0 < d →
    vol (cyl O u v w r d) = (2 * π * r) * (2 * r) / 4 * d

/-! ## Suàn shù shū: fields -/

/-- `zhangjiashan-suan-shu-shu-66a`, the independent statement. -/
def c21 : Prop := {L : ℚ | 0 < L ∧ 23 * L = 4 * 240} = {41 + 17 / 23}

/-- `zhangjiashan-suan-shu-shu-66d`, the independent statement. -/
def c22 : Prop :=
  ∀ p q r s : ℕ, 0 < p → 0 < q → 0 < r → 0 < s →
    ((r * q : ℕ) : ℚ) / ((p * s : ℕ) : ℚ) * ((p : ℚ) / q) = (r : ℚ) / s ∧
    ((r * q : ℕ) : ℚ) / ((p * s : ℕ) : ℚ) * ((p : ℚ) / q) =
      ((r * q * p : ℕ) : ℚ) / ((p * s * q : ℕ) : ℚ)

/-- `zhangjiashan-suan-shu-shu-67a`, the independent statement. -/
def c23 : Prop :=
  ∀ n M : ℕ, 1 ≤ n → 0 < M → (∀ k ∈ Finset.Icc 1 n, k ∣ M) →
    let d : ℕ := ∑ k ∈ Finset.Icc 1 n, M / k
    (d : ℚ) = M * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k ∧
    ((240 * M : ℕ) : ℚ) / d * (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k) = 240

/-- `zhangjiashan-suan-shu-shu-68`, the independent statement. -/
def c24 : Prop :=
  ∀ a b c d e f : ℕ, 0 < c → 0 < f →
    ((a : ℚ) + b / c) * ((d : ℚ) + e / f) = ((a * c + b) * (d * f + e) : ℕ) / ((c * f : ℕ) : ℚ)

/-- `zhangjiashan-suan-shu-shu-69b`, the independent statement. -/
def c25 : Prop :=
  (300 * 300 : ℕ) = 240 * (3 * 100 + 75) ∧ 1 * 3 * 5 * 5 * 5 = 3 * 100 + 75 ∧ 25 * 3 = 75

/-! ## Nicomedes: conchoid, Pappus: quadratrix -/

def conch (A B E : Pt) (a : ℝ) : Set Pt :=
  {P | ∃ D ∈ line[ℝ, A, B], P = D + (a / dist D E) • (D - E)}

def between (A B E : Pt) (a : ℝ) : Set Pt :=
  {P | ∃ D ∈ line[ℝ, A, B], ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ P = D + (μ * a / dist D E) • (D - E)}

/-- c26: every line from the pole to the curve cuts off between ruler and curve a segment equal to the interval. -/
def c26 : Prop :=
  ∀ (A B E : Pt) (a : ℝ), A ≠ B → E ∉ line[ℝ, A, B] → 0 < a →
    ∀ P ∈ conch A B E a, ∃ D ∈ line[ℝ, A, B], Sbtw ℝ E D P ∧ dist D P = a

/-- c28: of the perpendiculars from the curve to the ruler the one at the axis is greatest, and one nearer the axis
exceeds one farther away. `F` is the foot of the pole. -/
def c28 : Prop :=
  ∀ (A B E F : Pt) (a : ℝ), A ≠ B → E ∉ line[ℝ, A, B] → 0 < a →
    F ∈ line[ℝ, A, B] → inner ℝ (E - F) (B - A) = 0 →
    (∀ P ∈ conch A B E a,
      Metric.infDist P (line[ℝ, A, B] : Set Pt) ≤
        Metric.infDist (F + (a / dist F E) • (F - E)) (line[ℝ, A, B] : Set Pt)) ∧
    ∀ P ∈ conch A B E a, ∀ Q ∈ conch A B E a, ∀ P' ∈ line[ℝ, A, B], ∀ Q' ∈ line[ℝ, A, B],
      inner ℝ (P - P') (B - A) = 0 → inner ℝ (Q - Q') (B - A) = 0 → dist P' F < dist Q' F →
      Metric.infDist Q (line[ℝ, A, B] : Set Pt) < Metric.infDist P (line[ℝ, A, B] : Set Pt)

/-- c29: any straight line through the space between ruler and conchoid is cut by the conchoid. -/
def c29 : Prop :=
  ∀ (A B E : Pt) (a : ℝ), A ≠ B → E ∉ line[ℝ, A, B] → 0 < a →
    ∀ X ∈ between A B E a, ∀ Y : Pt, Y ≠ X → ∃ P ∈ conch A B E a, P ∈ line[ℝ, X, Y]

/-- c31: given an angle HAB, a point C (on the other side of AB from H, as in the proof) and a length, a line through
C meets AB at K and AH at H' with KH' equal to the given length. -/
def c31 : Prop :=
  ∀ (A B H C : Pt) (ℓ : ℝ), AffineIndependent ℝ ![A, B, H] → (line[ℝ, A, B]).SOppSide C H → 0 < ℓ →
    ∃ K H' : Pt, K ∈ line[ℝ, A, B] ∧ (∃ t : ℝ, 0 < t ∧ H' = A + t • (H - A)) ∧ Sbtw ℝ C K H' ∧
      dist K H' = ℓ

/-- c33: Nicomedes' two mean proportionals between CL and LA (at right angles). -/
def c33 : Prop :=
  ∀ (L C A H Z : Pt), C ≠ L → A ≠ L → ∠ C L A = π / 2 →
    let B := A + C - L
    let D := midpoint ℝ A B
    let E := midpoint ℝ B C
    H ∈ line[ℝ, D, L] → H ∈ line[ℝ, C, B] → Z ≠ E → ∠ Z E C = π / 2 → dist C Z = dist A D →
    ∃ K Θ M : Pt, Sbtw ℝ B C K ∧ Θ ∈ AffineSubspace.mk' C (line[ℝ, Z, H]).direction ∧ Sbtw ℝ Z Θ K ∧
      dist Θ K = dist A D ∧ M ∈ line[ℝ, K, L] ∧ M ∈ line[ℝ, A, B] ∧
      dist L C / dist C K = dist C K / dist M A ∧ dist C K / dist M A = dist M A / dist A L

/-- c34: if C, D are two mean proportionals between A and B, then A : B as the cube on A to the cube on C. -/
def c34 : Prop :=
  ∀ A B C D : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → A / C = C / D → C / D = D / B → A / B = A ^ 3 / C ^ 3

def quadratrix (A B D : Pt) (s : ℝ) : Set Pt :=
  {P | ∃ t ∈ Set.Ico (0 : ℝ) 1,
    P = A + (s * (1 - t) * cos (π / 2 * (1 - t)) / sin (π / 2 * (1 - t)) / s) • (D - A) + (1 - t) • (B - A)}

/-- c36: the quadratrix lies in the space between BA, AD and the arc BED, and is concave toward one side. -/
def c36 : Prop :=
  ∀ (A B D : Pt) (s : ℝ), 0 < s → dist A B = s → dist A D = s → ∠ B A D = π / 2 →
    (∀ P ∈ quadratrix A B D s,
      dist A P ≤ s ∧ 0 ≤ inner ℝ (P - A) (B - A) ∧ 0 ≤ inner ℝ (P - A) (D - A)) ∧
    (ConcaveOn ℝ (Set.Ioc 0 s) (fun y => y * cos (π * y / (2 * s)) / sin (π * y / (2 * s))) ∨
      ConvexOn ℝ (Set.Ioc 0 s) (fun y => y * cos (π * y / (2 * s)) / sin (π * y / (2 * s))))

/-- c37: for any AZE to the arc, arc BED : arc ED = BA : ZΘ (ZΘ the perpendicular to AD). -/
def c37 : Prop :=
  ∀ (A B D E Z : Pt) (s : ℝ), 0 < s → dist A B = s → dist A D = s → ∠ B A D = π / 2 →
    dist A E = s → 0 ≤ inner ℝ (E - A) (B - A) → 0 ≤ inner ℝ (E - A) (D - A) → E ≠ D →
    Z ∈ quadratrix A B D s → Wbtw ℝ A Z E →
    ∠ B A D / ∠ E A D = dist B A / Metric.infDist Z (line[ℝ, A, D] : Set Pt)

/-! ## Apollonius: multiplication of large numbers (Pappus II) -/

/-- c38: hundreds-numbers, twice their count divisible by 4. -/
def c38 : Prop :=
  ∀ (n : ℕ) (h : Fin n → ℕ), (∀ i, 1 ≤ h i ∧ h i ≤ 9) → 4 ∣ 2 * n →
    ∏ i, 100 * h i = 100 ^ n * ∏ i, h i ∧ 100 ^ n = 10000 ^ (2 * n / 4)

/-- c39: twice the count not divisible by 4: it leaves 2, the count of hundreds leaves 1 on halving, and the product
is 100 myriads of the order times the product of the bases. -/
def c39 : Prop :=
  ∀ (n : ℕ) (h : Fin n → ℕ), (∀ i, 1 ≤ h i ∧ h i ≤ 9) → ¬ 4 ∣ 2 * n →
    2 * n % 4 = 2 ∧ n % 2 = 1 ∧ 100 ^ n = 100 * 10000 ^ (2 * n / 4) ∧
    ∏ i, 100 * h i = 100 * 10000 ^ (2 * n / 4) * ∏ i, h i

/-- c40: tens-numbers `t` and hundreds-numbers `h`; count of tens + twice count of hundreds leaves `r ∈ {1,2,3}`. -/
def c40 : Prop :=
  ∀ (m n : ℕ) (t : Fin m → ℕ) (h : Fin n → ℕ), (∀ i, 1 ≤ t i ∧ t i ≤ 9) → (∀ i, 1 ≤ h i ∧ h i ≤ 9) →
    ∀ r ∈ ({1, 2, 3} : Set ℕ), (m + 2 * n) % 4 = r →
      (∏ i, 10 * t i) * (∏ i, 100 * h i) = 10 ^ r * ((∏ i, t i) * ∏ i, h i) * 10000 ^ ((m + 2 * n) / 4)

/-- c41: tens-numbers `t` and units `u`; count of tens leaves `r ∈ {1,2,3}`. -/
def c41 : Prop :=
  ∀ (m k : ℕ) (t : Fin m → ℕ) (u : Fin k → ℕ), (∀ i, 1 ≤ t i ∧ t i ≤ 9) → (∀ i, 1 ≤ u i ∧ u i ≤ 9) →
    ∀ r ∈ ({1, 2, 3} : Set ℕ), m % 4 = r →
      (∏ i, 10 * t i) * (∏ i, u i) = 10 ^ r * ((∏ i, t i) * ∏ i, u i) * 10000 ^ (m / 4)

/-- c42: two or more hundreds-numbers, any tens-numbers and units; twice the count of hundreds plus the count of tens
divisible by 4 (K times). -/
def c42 : Prop :=
  ∀ (n m k : ℕ) (h : Fin n → ℕ) (t : Fin m → ℕ) (u : Fin k → ℕ), 2 ≤ n →
    (∀ i, 1 ≤ h i ∧ h i ≤ 9) → (∀ i, 1 ≤ t i ∧ t i ≤ 9) → (∀ i, 1 ≤ u i ∧ u i ≤ 9) → 4 ∣ 2 * n + m →
      (∏ i, 100 * h i) * (∏ i, 10 * t i) = (100 ^ n * 10 ^ m) * ((∏ i, h i) * ∏ i, t i) ∧
      (∏ i, 100 * h i) * (∏ i, 10 * t i) * (∏ i, u i) =
        ((∏ i, h i) * (∏ i, t i) * ∏ i, u i) * 10000 ^ ((2 * n + m) / 4)

/-- c43: the same count leaving `r ∈ {1,2,3}` on division by 4. -/
def c43 : Prop :=
  ∀ (n m k : ℕ) (h : Fin n → ℕ) (t : Fin m → ℕ) (u : Fin k → ℕ), 2 ≤ n →
    (∀ i, 1 ≤ h i ∧ h i ≤ 9) → (∀ i, 1 ≤ t i ∧ t i ≤ 9) → (∀ i, 1 ≤ u i ∧ u i ≤ 9) →
    ∀ r ∈ ({1, 2, 3} : Set ℕ), (2 * n + m) % 4 = r →
      100 ^ n * 10 ^ m = 10 ^ r * 10000 ^ ((2 * n + m) / 4) ∧
      (∏ i, 100 * h i) * (∏ i, 10 * t i) * (∏ i, u i) =
        10 ^ r * ((∏ i, h i) * (∏ i, t i) * ∏ i, u i) * 10000 ^ ((2 * n + m) / 4)

/-- c45: nine-fold myriads times four-, three-, two-fold make thirteen-, twelve-, eleven-fold. -/
def c45 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (a * 10000 ^ 9) * (b * 10000 ^ 4) = a * b * 10000 ^ 13 ∧
    (a * 10000 ^ 9) * (b * 10000 ^ 3) = a * b * 10000 ^ 12 ∧
    (a * 10000 ^ 9) * (b * 10000 ^ 2) = a * b * 10000 ^ 11

/-! ## Regular dodecahedron and icosahedron in one sphere -/

noncomputable def gold : ℝ := (1 + √5) / 2

def sgn1 (s : ℝ) : Prop := s = 1 ∨ s = -1

def stdDodeca : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ a b c : ℝ, sgn1 a ∧ sgn1 b ∧ sgn1 c ∧
    (p = (a, b, c) ∨ p = (0, a / gold, b * gold) ∨ p = (a / gold, b * gold, 0) ∨ p = (a * gold, 0, b / gold))}

def stdIcosa : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ a b : ℝ, sgn1 a ∧ sgn1 b ∧ (p = (0, a, b * gold) ∨ p = (a, b * gold, 0) ∨ p = (a * gold, 0, b))}

/-- The standard set, scaled by `k` and placed by the frame `O, u, v, w`. -/
def placed (S : Set (ℝ × ℝ × ℝ)) (O u v w : E3) (k : ℝ) : Set E3 :=
  {x | ∃ p ∈ S, x = at3 O u v w (k * p.1) (k * p.2.1) (k * p.2.2)}

/-- Dodecahedron inscribed in the sphere `(O, R)` (standard circumradius √3). -/
noncomputable def dodeca (O u v w : E3) (R : ℝ) : Set E3 := placed stdDodeca O u v w (R / √3)

/-- Icosahedron inscribed in the sphere `(O, R)` (standard circumradius √(φ+2)). -/
noncomputable def icosa (O u v w : E3) (R : ℝ) : Set E3 := placed stdIcosa O u v w (R / √(gold + 2))

def IsFace (V F : Set E3) : Prop :=
  F ⊆ V ∧ 3 ≤ F.encard ∧
    ∃ (n : E3) (c : ℝ), n ≠ 0 ∧ (∀ x ∈ V, inner ℝ n x ≤ c) ∧ F = {x ∈ V | inner ℝ n x = c}

/-- c46: the same circle circumscribes the pentagon of the dodecahedron and the triangle of the icosahedron inscribed
in the same sphere. -/
def c46 : Prop :=
  ∀ (O u v w u' v' w' : E3) (R : ℝ), Orth u v w → Orth u' v' w' → 0 < R →
    ∃ ρ : ℝ, (∀ F, IsFace (dodeca O u v w R) F → ∃ c ∈ affineSpan ℝ F, ∀ x ∈ F, dist x c = ρ) ∧
      (∀ G, IsFace (icosa O u' v' w' R) G → ∃ c ∈ affineSpan ℝ G, ∀ x ∈ G, dist x c = ρ)

noncomputable def surf (V : Set E3) : ℝ := (μH[2] (frontier (convexHull ℝ V))).toReal

/-- c47: surface of dodecahedron : surface of icosahedron = dodecahedron : icosahedron, because the perpendicular from
the centre to the pentagon and to the triangle is the same. -/
def c47 : Prop :=
  ∀ (O u v w u' v' w' : E3) (R : ℝ), Orth u v w → Orth u' v' w' → 0 < R →
    (∃ d : ℝ, ∀ F, (IsFace (dodeca O u v w R) F ∨ IsFace (icosa O u' v' w' R) F) →
      Metric.infDist O (affineSpan ℝ F : Set E3) = d) ∧
    surf (dodeca O u v w R) / surf (icosa O u' v' w' R) =
      vol (convexHull ℝ (dodeca O u v w R)) / vol (convexHull ℝ (icosa O u' v' w' R))

/-! ## Apollonius, Conics I.1-2 -/

def circ (O u v : E3) (r : ℝ) : Set E3 := {p | ∃ θ : ℝ, p = O + (r * cos θ) • u + (r * sin θ) • v}

def conicSurf (V O u v : E3) (r : ℝ) : Set E3 := {X | ∃ P ∈ circ O u v r, ∃ l : ℝ, X = V + l • (P - V)}

def nappe (V O u v : E3) (r σ : ℝ) : Set E3 :=
  {X | ∃ P ∈ circ O u v r, ∃ l : ℝ, 0 < σ * l ∧ X = V + l • (P - V)}

def inside (V O u v : E3) (r : ℝ) : Set E3 :=
  {X | ∃ x y : ℝ, x ^ 2 + y ^ 2 < r ^ 2 ∧ ∃ l : ℝ, l ≠ 0 ∧ X = V + l • ((O + x • u + y • v) - V)}

def outside (V O u v : E3) (r : ℝ) : Set E3 := {X | X ∉ conicSurf V O u v r ∧ X ∉ inside V O u v r}

def ConeData (V O u v : E3) (r : ℝ) : Prop :=
  ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧ 0 < r ∧ ∀ x y : ℝ, V ≠ O + x • u + y • v

/-- c48 (I.1): lines from the vertex to points of the surface lie in the surface. -/
def c48 : Prop :=
  ∀ (V O u v : E3) (r : ℝ), ConeData V O u v r →
    ∀ X ∈ conicSurf V O u v r, segment ℝ V X ⊆ conicSurf V O u v r

/-- c49 (I.1 corollary): to a point within, the line falls within; to a point outside, outside. -/
def c49 : Prop :=
  ∀ (V O u v : E3) (r : ℝ), ConeData V O u v r →
    (∀ X ∈ inside V O u v r, ∀ Y ∈ segment ℝ V X, Y ≠ V → Y ∈ inside V O u v r) ∧
    (∀ X ∈ outside V O u v r, ∀ Y ∈ segment ℝ V X, Y ≠ V → Y ∈ outside V O u v r)

/-- c50 (I.2): two points on one of the vertically opposite surfaces, joined by a line not through the vertex: the
line between them falls within the surface, and produced falls outside. -/
def c50 : Prop :=
  ∀ (V O u v : E3) (r σ : ℝ), ConeData V O u v r → (σ = 1 ∨ σ = -1) →
    ∀ X ∈ nappe V O u v r σ, ∀ Y ∈ nappe V O u v r σ, X ≠ Y → V ∉ line[ℝ, X, Y] →
      openSegment ℝ X Y ⊆ inside V O u v r ∧
      ∀ Z ∈ line[ℝ, X, Y], Z ∉ segment ℝ X Y → Z ∈ outside V O u v r

end OldestOpen.Listed.r3u17.Blind
