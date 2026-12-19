import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Jiuzhang suanshu, unit r3u44 (blind statements)

Conventions (not fixed by the rules):
* The circumference of a circle of radius `r` is its length `2πr`; its diameter is `2r`.
* Plane areas are `OldestOpen.Euclid.area` (Lebesgue measure on `Pt`).
* Volumes are Lebesgue measure on `Fin 3 → ℝ` (coordinates x = width, y = length, z = height).
  Solids are placed in a coordinate frame; Lebesgue measure is invariant under isometries,
  so this loses no generality.  Free offsets are kept where the shape allows oblique positions.
* Curved-surface area (c06) is the 2-dimensional Hausdorff measure normalised to agree with
  area (factor π/4, since Mathlib's `μH[2]` uses diameter^2 without the constant).
* Rules ("術") are stated as: the quantity the procedure computes is the sought quantity.
  Commercial / transport rules are rule-of-three claims over ℚ; the stated physical
  conversions (25 hu per cart, 6 men per cart, ramp 2 = flat 5, etc.) are taken as definitions.
-/

namespace OldestOpen.Listed.r3u44.Blind

open OldestOpen.Euclid MeasureTheory Finset

/-- Volume of a region of space. -/
noncomputable def vol3 (s : Set (Fin 3 → ℝ)) : ℝ := (volume s).toReal

/-- Circumference of a circle of radius `r`. -/
noncomputable def circ (r : ℝ) : ℝ := 2 * Real.pi * r

/-- c01: the circle data: diameter 10 goes with circumference 30, diameter 60 1/3 with 181. -/
def c01 : Prop :=
  ∀ r : ℝ, 0 < r → (2 * r = 10 → circ r = 30) ∧ (2 * r = 181 / 3 → circ r = 181)

/-- c02: circle area = half circumference times half diameter. -/
def c02 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (circ r / 2) * (2 * r / 2)

/-- c03: circle area = circumference times diameter, divided by 4. -/
def c03 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = circ r * (2 * r) / 4

/-- c04: circle area = diameter squared, times 3, divided by 4. -/
def c04 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * r) ^ 2 * 3 / 4

/-- c05: circle area = circumference squared divided by 12. -/
def c05 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = circ r ^ 2 / 12

/-- Normalised 2-dimensional surface area in space. -/
noncomputable def surf (s : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  Real.pi / 4 * (μH[2] s).toReal

/-- c06: domed field, read as a spherical cap of sphere radius `R`, half-angle `θ`;
its "diameter" is the arc across the dome `2Rθ`, its base circumference `2πR sin θ`.
Area = diameter × circumference / 4. -/
def c06 : Prop :=
  ∀ (R θ : ℝ), 0 < R → 0 < θ → θ < Real.pi →
    surf {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = R ∧ R * Real.cos θ ≤ x 2}
      = (2 * R * θ) * circ (R * Real.sin θ) / 4

/-- c07: segment of a circle with chord `c` and sagitta `s`: area = (c·s + s²)/2. -/
def c07 : Prop :=
  ∀ (O : Pt) (r s u0 u1 : ℝ), 0 < r → 0 < s → s < 2 * r → u0 ^ 2 + u1 ^ 2 = 1 →
    area {x : Pt | dist x O ≤ r ∧ r - s ≤ (x 0 - O 0) * u0 + (x 1 - O 1) * u1}
      = (2 * Real.sqrt (s * (2 * r - s)) * s + s ^ 2) / 2

/-- The annulus between radii `r < R`. -/
def annulus (O : Pt) (r R : ℝ) : Set Pt := {x | r ≤ dist x O ∧ dist x O ≤ R}

/-- c08: annulus area = half the sum of inner and outer circumferences times the width. -/
def c08 : Prop :=
  ∀ (O : Pt) (r R : ℝ), 0 < r → r < R →
    area (annulus O r R) = (circ r + circ R) / 2 * (R - r)

/-- c09: annulus with fractional data (precise method): with circumferences `p₁/q₁`,
`p₂/q₂` and width `p₃/q₃`, the area is the half-sum of the cross-multiplied numerators
times the width numerator, over the product of denominators; or half the difference
added to the inner one. -/
def c09 : Prop :=
  ∀ (O : Pt) (r R : ℝ) (p₁ q₁ p₂ q₂ p₃ q₃ : ℕ), 0 < r → r < R →
    0 < q₁ → 0 < q₂ → 0 < q₃ →
    circ r = (p₁ : ℝ) / q₁ → circ R = (p₂ : ℝ) / q₂ → R - r = (p₃ : ℝ) / q₃ →
    area (annulus O r R) = ((p₁ * q₂ + p₂ * q₁ : ℝ) / 2 * p₃) / (q₁ * q₂ * q₃) ∧
    area (annulus O r R) =
      ((((p₂ * q₁ : ℝ) - p₁ * q₂) / 2 + p₁ * q₂) * p₃) / (q₁ * q₂ * q₃)

/-- c10: rule of three: sought = given quantity × sought rate / given rate. -/
def c10 : Prop :=
  ∀ a b n x : ℚ, 0 < a → 0 < b → 0 < n → 0 < x → x / n = b / a → x = n * b / a

/-- c11: unit price = money paid / number bought. -/
def c11 : Prop :=
  ∀ m n p : ℚ, 0 < m → 0 < n → 0 < p → p * n = m → p = m / n

/-- c12: price of a unit measure `u` = money × unit / quantity bought. -/
def c12 : Prop :=
  ∀ m q u p : ℚ, 0 < m → 0 < q → 0 < u → 0 < p → p / u = m / q → p = u * m / q

/-- c13: two prices: divide money × rate unit by quantity; the remainder (of the divisor's
units) goes at the dearer price `k+1`, the divisor less it at the cheaper price `k`. -/
def c13 : Prop :=
  ∀ m q u : ℕ, 0 < m → 0 < q → 0 < u →
    m * u % q < q ∧
    (m * u % q) * (m * u / q + 1) + (q - m * u % q) * (m * u / q) = m * u

/-- c14: inverse two rates: divide quantity × rate unit by money; the remainder is the money
at the higher rate `k+1`, the divisor less it the money at the lower rate `k`. -/
def c14 : Prop :=
  ∀ m q u : ℕ, 0 < m → 0 < q → 0 < u →
    q * u % m < m ∧
    (q * u % m) * (q * u / m + 1) + (m - q * u % m) * (q * u / m) = q * u

/-- c15: proportional distribution: share `i` = amount × weight `i` / sum of weights;
the shares exhaust the amount and are in the ratio of the weights. -/
def c15 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℚ) (A : ℚ), 0 < n → (∀ i, 0 < w i) → 0 < A →
    (∑ i, A * w i / ∑ j, w j) = A ∧
    ∀ i j, (A * w i / ∑ k, w k) / w i = (A * w j / ∑ k, w k) / w j

/-- c16: inverse proportion: the product of the other weights is inversely proportional
to each weight. -/
def c16 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℚ), (∀ i, 0 < w i) →
    ∀ i j, (∏ k ∈ univ.erase i, w k) * w i = (∏ k ∈ univ.erase j, w k) * w j

/-- c17: shao guang: width `1 + 1/2 + … + 1/n`, area `A`; clearing denominators by a common
multiple `M`, the length is `A·M / Σ M/k`. -/
def c17 : Prop :=
  ∀ (n M : ℕ) (A L : ℚ), 1 ≤ n → 0 < M → (∀ k ∈ Icc 1 n, k ∣ M) → 0 < A →
    (L * ∑ k ∈ Icc 1 n, (1 : ℚ) / k = A ↔ L = A * M / ∑ k ∈ Icc 1 n, ((M / k : ℕ) : ℚ))

/-- One step of square-root extraction on the counting board: bring down the next pair of
digits; the new digit `d` is the largest with `(2·10a + d)·d` (fixed divisor doubled) not
exceeding the dividend. -/
def sqrtStep (st : ℕ × ℕ) (g : ℕ) : ℕ × ℕ :=
  let R := 100 * st.2 + g
  let a := st.1
  let d := Nat.findGreatest (fun d => (20 * a + d) * d ≤ R) 9
  (10 * a + d, R - (20 * a + d) * d)

/-- Kai fang: (root, remainder). -/
def kaiFang (N : ℕ) : ℕ × ℕ := (Nat.digits 100 N).reverse.foldl sqrtStep (0, 0)

/-- c18: square-root extraction gives the integer root, exact iff the number is a square;
fractions: root numerator and denominator when the denominator is a square, otherwise
multiply by the denominator, extract and divide by the denominator. -/
def c18 : Prop :=
  (∀ N : ℕ, (kaiFang N).1 * (kaiFang N).1 ≤ N ∧ N < ((kaiFang N).1 + 1) * ((kaiFang N).1 + 1) ∧
      ((kaiFang N).2 = 0 ↔ ∃ m, m * m = N)) ∧
  (∀ n b c : ℕ, 0 < n → 0 < b → c * c = b →
      Real.sqrt ((n : ℝ) / b) = Real.sqrt n / c) ∧
  (∀ n b : ℕ, 0 < n → 0 < b → (¬ ∃ c, c * c = b) →
      Real.sqrt ((n : ℝ) / b) = Real.sqrt ((n : ℝ) * b) / b)

/-- c19: circumference from area: multiply the area by 12 and take the square root. -/
def c19 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → circ r = Real.sqrt (12 * area (Metric.closedBall O r))

/-- One step of cube-root extraction: bring down the next three digits; the new digit `d`
is the largest with `(3(10a)² + 3(10a)d + d²)·d` not exceeding the dividend. -/
def cbrtStep (st : ℕ × ℕ) (g : ℕ) : ℕ × ℕ :=
  let R := 1000 * st.2 + g
  let a := st.1
  let d := Nat.findGreatest (fun d => (300 * a * a + 30 * a * d + d * d) * d ≤ R) 9
  (10 * a + d, R - (300 * a * a + 30 * a * d + d * d) * d)

/-- Kai li fang: (root, remainder). -/
def kaiLiFang (N : ℕ) : ℕ × ℕ := (Nat.digits 1000 N).reverse.foldl cbrtStep (0, 0)

/-- c20: cube-root extraction; fractions as in the text. -/
def c20 : Prop :=
  (∀ N : ℕ, (kaiLiFang N).1 ^ 3 ≤ N ∧ N < ((kaiLiFang N).1 + 1) ^ 3 ∧
      ((kaiLiFang N).2 = 0 ↔ ∃ m, m ^ 3 = N)) ∧
  (∀ n b c : ℕ, 0 < n → 0 < b → c ^ 3 = b →
      ((n : ℝ) / b) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) / c) ∧
  (∀ n b : ℕ, 0 < n → 0 < b → (¬ ∃ c, c ^ 3 = b) →
      ((n : ℝ) / b) ^ ((1 : ℝ) / 3) = ((n : ℝ) * b * b) ^ ((1 : ℝ) / 3) / b)

/-- c21: sphere: volume × 16 / 9, cube-rooted, is the diameter. -/
def c21 : Prop :=
  ∀ d : ℝ, 0 < d →
    d ^ 3 = 16 * vol3 {p | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ (d / 2) ^ 2} / 9

/-- Prism of length `L`, cross-section a trapezoid of bottom width `b` (left end `o₀`),
top width `a` (left end `o₁`), height `h`. -/
def trapPrism (a b h L o₀ o₁ : ℝ) : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ L ∧ 0 ≤ p 2 ∧ p 2 ≤ h ∧
    o₀ + (o₁ - o₀) * (p 2 / h) ≤ p 0 ∧
    p 0 ≤ o₀ + (o₁ - o₀) * (p 2 / h) + b + (a - b) * (p 2 / h)}

/-- c22: walls, dikes, ditches, canals: half the sum of top and bottom widths, times height
(or depth), times length. -/
def c22 : Prop :=
  ∀ a b h L o₀ o₁ : ℝ, 0 < a → 0 < b → 0 < h → 0 < L →
    vol3 (trapPrism a b h L o₀ o₁) = (a + b) / 2 * h * L

/-- c23: number of workers = volume / daily quota per man. -/
def c23 : Prop :=
  ∀ V q n : ℚ, 0 < V → 0 < q → 0 < n → n * q = V → n = V / q

/-- c24: length assigned to `N` early arrivals with quota `q`: q·N divided by the
cross-section (half the sum of widths times depth). -/
def c24 : Prop :=
  ∀ a b d q N L o₀ o₁ : ℝ, 0 < a → 0 < b → 0 < d → 0 < q → 0 < N → 0 < L →
    (vol3 (trapPrism a b d L o₀ o₁) = q * N ↔ L = q * N / ((a + b) / 2 * d))

/-- c25: square prism: side squared times height. -/
def c25 : Prop :=
  ∀ s h : ℝ, 0 < s → 0 < h →
    vol3 {p | 0 ≤ p 0 ∧ p 0 ≤ s ∧ 0 ≤ p 1 ∧ p 1 ≤ s ∧ 0 ≤ p 2 ∧ p 2 ≤ h} = s ^ 2 * h

/-- c26: cylinder: circumference squared times height / 12. -/
def c26 : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h →
    vol3 {p | p 0 ^ 2 + p 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ h} = circ r ^ 2 * h / 12

/-- c27: square frustum, lower side `a`, upper side `b`: (ab + a² + b²)h/3. -/
def c27 : Prop :=
  ∀ a b h : ℝ, 0 < a → 0 < b → 0 < h →
    vol3 {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ |p 0| ≤ (a + (b - a) * (p 2 / h)) / 2 ∧
        |p 1| ≤ (a + (b - a) * (p 2 / h)) / 2} = (a * b + a ^ 2 + b ^ 2) * h / 3

/-- c28: circular frustum: (c₁c₂ + c₁² + c₂²)h/36. -/
def c28 : Prop :=
  ∀ r₁ r₂ h : ℝ, 0 < r₁ → 0 < r₂ → 0 < h →
    vol3 {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (r₁ + (r₂ - r₁) * (p 2 / h)) ^ 2}
      = (circ r₁ * circ r₂ + circ r₁ ^ 2 + circ r₂ ^ 2) * h / 36

/-- c29: square pyramid: base side squared times height / 3. -/
def c29 : Prop :=
  ∀ a h : ℝ, 0 < a → 0 < h →
    vol3 {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ |p 0| ≤ a * (1 - p 2 / h) / 2 ∧
        |p 1| ≤ a * (1 - p 2 / h) / 2} = a ^ 2 * h / 3

/-- c30: cone: base circumference squared times height / 36. -/
def c30 : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h →
    vol3 {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (r * (1 - p 2 / h)) ^ 2}
      = circ r ^ 2 * h / 36

/-- c31: qiandu (right triangular prism, half a box cut diagonally): w·l·h/2. -/
def c31 : Prop :=
  ∀ w l h : ℝ, 0 < w → 0 < l → 0 < h →
    vol3 {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ l ∧ 0 ≤ p 2 ∧ p 0 / w + p 2 / h ≤ 1}
      = w * l * h / 2

/-- c32: yangma (pyramid on a w×l rectangle, apex over a corner): w·l·h/3. -/
def c32 : Prop :=
  ∀ w l h : ℝ, 0 < w → 0 < l → 0 < h →
    vol3 {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ 0 ≤ p 0 ∧ p 0 ≤ w * (1 - p 2 / h) ∧
        0 ≤ p 1 ∧ p 1 ≤ l * (1 - p 2 / h)} = w * l * h / 3

/-- c33: bienao (tetrahedron with a lower edge of width `w`, no length, and an upper edge
of length `l`, no width, at height `h`): w·l·h/6. -/
def c33 : Prop :=
  ∀ w l h x₀ y₀ x₁ y₁ : ℝ, 0 < w → 0 < l → 0 < h →
    vol3 (convexHull ℝ {![x₀, y₀, 0], ![x₀ + w, y₀, 0], ![x₁, y₁, h], ![x₁, y₁ + l, h]})
      = w * l * h / 6

/-- c34: xianchu: lower width `a` and upper width `b` at the mouth (depth `h` apart),
end width `c` with no depth at length `l`: (a + b + c)·h·l/6. -/
def c34 : Prop :=
  ∀ a b c h l u₁ u₂ u₃ : ℝ, 0 < a → 0 < b → 0 < c → 0 < h → 0 < l →
    vol3 (convexHull ℝ {![u₁, 0, 0], ![u₁ + a, 0, 0], ![u₂, 0, h], ![u₂ + b, 0, h],
        ![u₃, l, h], ![u₃ + c, l, h]}) = (a + b + c) * h * l / 6

/-- c35: chumeng: base `w × L`, top ridge of length `m` (no width) at height `h`:
(2L + m)·w·h/6. -/
def c35 : Prop :=
  ∀ w L m h x₀ y₀ : ℝ, 0 < w → 0 < L → 0 < m → 0 < h →
    vol3 (convexHull ℝ {![0, 0, 0], ![0, L, 0], ![w, 0, 0], ![w, L, 0],
        ![x₀, y₀, h], ![x₀, y₀ + m, h]}) = (2 * L + m) * w * h / 6

/-- c36: chutong (and basin pond, dark valley — same shape): upper rectangle width `a₁`,
length `b₁`; lower width `a₂`, length `b₂`; height `h`:
((2b₁ + b₂)a₁ + (2b₂ + b₁)a₂)h/6.  The curved-pond clause is omitted: its shape is not
fixed by the cited words. -/
def c36 : Prop :=
  ∀ a₁ b₁ a₂ b₂ h x₁ y₁ x₂ y₂ : ℝ, 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ → 0 < h →
    vol3 (convexHull ℝ {![x₂, y₂, 0], ![x₂ + a₂, y₂, 0], ![x₂, y₂ + b₂, 0],
        ![x₂ + a₂, y₂ + b₂, 0], ![x₁, y₁, h], ![x₁ + a₁, y₁, h], ![x₁, y₁ + b₁, h],
        ![x₁ + a₁, y₁ + b₁, h]})
      = ((2 * b₁ + b₂) * a₁ + (2 * b₂ + b₁) * a₂) * h / 6

/-- c37: carrying earth: the effective round trip is the flat steps plus ramp steps counted
5 for 2, plus a tenth, plus 30 steps for loading; earth per man is in the ratio of the daily
distance to that round trip, times the basket; men = volume / earth per man. -/
def c37 : Prop :=
  ∀ v D f r V e n : ℚ, 0 < v → 0 < D → 0 < f → 0 < r → 0 < V → 0 < e → 0 < n →
    let T := (f + r * 5 / 2) * (1 + 1 / 10) + 30
    (e / v = D / T → e = v * D / T) ∧ (n * e = V → n = V / e)

/-- c38: carting earth: load × daily distance / ((trip + 1 li loading) × 6 men) is the earth
per man; men = volume / earth per man. -/
def c38 : Prop :=
  ∀ v D t V e n : ℚ, 0 < v → 0 < D → 0 < t → 0 < V → 0 < e → 0 < n →
    (e / v = D / ((t + 300) * 6) → e = v * D / ((t + 300) * 6)) ∧ (n * e = V → n = V / e)

/-- Cone of base radius `r`, height `h`. -/
def cone (r h : ℝ) : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (r * (1 - p 2 / h)) ^ 2}

/-- c39: heaps: base circumference squared × height / 36; against a wall (half cone, base
arc `πr`) / 18; in an inner corner (quarter cone, base arc `πr/2`) / 9. -/
def c39 : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h →
    vol3 (cone r h) = circ r ^ 2 * h / 36 ∧
    vol3 (cone r h ∩ {p | 0 ≤ p 1}) = (Real.pi * r) ^ 2 * h / 18 ∧
    vol3 (cone r h ∩ {p | 0 ≤ p 0 ∧ 0 ≤ p 1}) = (Real.pi * r / 2) ^ 2 * h / 9

/-- c40: round granary: volume × 12 / height, square-rooted, is the circumference. -/
def c40 : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h →
    circ r = Real.sqrt (12 * vol3 {p | p 0 ^ 2 + p 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ h} / h)

/-- Distribution of `G` by weights `w`. -/
def share {n : ℕ} (G : ℚ) (w : Fin n → ℚ) (i : Fin n) : ℚ := G * w i / ∑ j, w j

/-- c41: fair transport: weights = households / travel days; the carts distributed by them
exhaust the levy and give every household the same cart-days.  (Rounding of fractional
carts, the numeric weights, and the 25-hu conversion are not stated.) -/
def c41 : Prop :=
  ∀ (n : ℕ) (hh d : Fin n → ℚ) (N : ℚ), 0 < n → (∀ i, 0 < hh i) → (∀ i, 0 < d i) → 0 < N →
    (∑ i, share N (fun i => hh i / d i) i) = N ∧
    ∀ i j, share N (fun i => hh i / d i) i * d i / hh i
      = share N (fun i => hh i / d i) j * d j / hh j

/-- c42: equal burden: cost of 1 hu = hire per li × distance / 25 + price of 1 hu; weights =
households / cost; the distribution exhausts the levy and equalises cost per household. -/
def c42 : Prop :=
  ∀ (n : ℕ) (hh L q : Fin n → ℚ) (p G : ℚ), 0 < n → (∀ i, 0 < hh i) → (∀ i, 0 ≤ L i) →
    (∀ i, 0 < q i) → 0 < p → 0 < G →
    let f := fun i => p * L i / 25 + q i
    (∑ i, share G (fun i => hh i / f i) i) = G ∧
    ∀ i j, share G (fun i => hh i / f i) i * f i / hh i
      = share G (fun i => hh i / f i) j * f j / hh j

/-- c43: days for a round trip = (empty + loaded speed) × distance / their product, plus 2;
cost of 1 hu = days × 6 men × wage / 25 + price; the distribution by taxpayers / cost
exhausts the levy and equalises cost per taxpayer. -/
def c43 : Prop :=
  ∀ (n : ℕ) (hh L q : Fin n → ℚ) (e l p G : ℚ), 0 < n → (∀ i, 0 < hh i) → (∀ i, 0 < L i) →
    (∀ i, 0 < q i) → 0 < e → 0 < l → 0 < p → 0 < G →
    let days := fun i => (e + l) * L i / (e * l) + 2
    let f := fun i => days i * 6 * p / 25 + q i
    (∀ i, days i = L i / l + L i / e + 2) ∧
    (∑ i, share G (fun i => hh i / f i) i) = G ∧
    ∀ i j, share G (fun i => hh i / f i) i * f i / hh i
      = share G (fun i => hh i / f i) j * f j / hh j

/-- c44: golden rod of 5 feet, base foot `B`, tip foot `T`: difference rate `B − T`, first
weight `4B`, subtract the rate successively; foot `k` = `B` × weight `k` / first weight;
these are the arithmetic progression from `B` to `T`. -/
def c44 : Prop :=
  ∀ B T : ℚ, 0 < B → 0 < T →
    ∀ k : ℕ, k ≤ 4 → B * (4 * B - k * (B - T)) / (4 * B) = B - k * (B - T) / 4

/-- c45: bamboo of 9 nodes in arithmetic progression (node 0 at the bottom, decreasing by
`d`): bottom three hold 4, top four hold 3; then `d` is the difference of the averages over
(9 − 4/2 − 3/2), and the lower average is the second node's content. -/
def c45 : Prop :=
  ∀ a₀ d : ℚ, (a₀ + (a₀ - d) + (a₀ - 2 * d) = 4) →
    ((a₀ - 5 * d) + (a₀ - 6 * d) + (a₀ - 7 * d) + (a₀ - 8 * d) = 3) →
    d = (4 / 3 - 3 / 4) / (9 - 4 / 2 - 3 / 2) ∧ a₀ - d = 4 / 3

/-- c46: duck and goose: meeting time = product of the times / their sum. -/
def c46 : Prop :=
  ∀ a b t : ℚ, 0 < a → 0 < b → 0 < t → (t / a + t / b = 1 ↔ t = a * b / (a + b))

/-- c47: pool: channel `i` fills `f i` pools in `d i` days; the time to fill with all open is
one day / the sum of daily fillings, or the product of days over the sum of the fillings
each times the other channels' days. -/
def c47 : Prop :=
  ∀ (n : ℕ) (d f : Fin n → ℚ) (t : ℚ), 0 < n → (∀ i, 0 < d i) → (∀ i, 0 < f i) →
    t * (∑ i, f i / d i) = 1 →
    t = 1 / (∑ i, f i / d i) ∧
    t = (∏ i, d i) / ∑ i, f i * ∏ j ∈ univ.erase i, d j

/-- c48: gates taxing 1/2, 1/3, 1/4, 1/5, 1/6 of what is carried: if the taxes total 1 jin,
the original amount is 1 × (2·3·4·5·6) / (2·3·4·5·6 − 1·2·3·4·5). -/
def c48 : Prop :=
  ∀ x : ℚ, 0 < x →
    (x - x * (1 / 2) * (2 / 3) * (3 / 4) * (4 / 5) * (5 / 6) = 1 ↔
      x = 1 * (2 * 3 * 4 * 5 * 6) / (2 * 3 * 4 * 5 * 6 - 1 * 2 * 3 * 4 * 5))

/-- c49: excess and deficit: `n` people paying `a` each leave excess `e`, paying `b` each
fall short `f`; price = (a f + b e)/|a − b|, people = (e + f)/|a − b|; or price = people ×
rate less the excess (plus the deficit). -/
def c49 : Prop :=
  ∀ a b e f n P : ℚ, 0 < a → 0 < b → 0 < e → 0 < f → 0 < n → 0 < P →
    n * a = P + e → n * b = P - f →
    n = (e + f) / |a - b| ∧ P = (a * f + b * e) / |a - b| ∧ P = n * a - e ∧ P = n * b + f

/-- c50: two excesses or two deficits. -/
def c50 : Prop :=
  (∀ a b e₁ e₂ n P : ℚ, 0 < a → 0 < b → a ≠ b → 0 < e₁ → 0 < e₂ → 0 < n → 0 < P →
    n * a = P + e₁ → n * b = P + e₂ →
    n = |e₁ - e₂| / |a - b| ∧ P = |a * e₂ - b * e₁| / |a - b| ∧ P = n * a - e₁) ∧
  (∀ a b f₁ f₂ n P : ℚ, 0 < a → 0 < b → a ≠ b → 0 < f₁ → 0 < f₂ → 0 < n → 0 < P →
    n * a = P - f₁ → n * b = P - f₂ →
    n = |f₁ - f₂| / |a - b| ∧ P = |a * f₂ - b * f₁| / |a - b| ∧ P = n * a + f₁)

end OldestOpen.Listed.r3u44.Blind
