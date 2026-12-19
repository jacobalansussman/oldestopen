import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u15, blind statements (Archimedes, Quadrature of the Parabola 16; Qin mathematical texts: Peking
# University *Suan shu* jia, yi, bing; Yuelu *Shu*)

Conventions not fixed by the rules:
- Plane figures in `Pt`, solids in `E3`; area/volume = Lebesgue measure. A figure "in any position" is the image
  of a standard coordinate region under an arbitrary isometry `f`. Named solids (cone, frustums, stacks, wedges,
  walls) are taken right and symmetric about their axis; the volume does not depend on this.
- Circumference = curve length (`eVariationOn`) of `t ↦ O + r (cos t, sin t)` on `[0, 2π]`; diameter `2r`.
- Units: 1 mu = 240 square bu; 1 zhang = 10 chi = 100 cun; 1 shi = 100 sheng. Unit names in the rules are labels;
  only the arithmetic relation is stated.
- Fractions: "numbers" are positive naturals, fractions computed in `ℚ`. "Dividing, the remainder named over the
  divisor" is the quotient-remainder identity.
- Mutual subtraction ("subtract the lesser from the greater until equal") is the relation `MSub`.
- Parabola (section of a right-angled cone): `pp s = V + (s²/c) u + s w` (vertex `V`, unit axis `u`, unit `w ⊥ u`,
  `c > 0`); the segment on chord `pp s, pp t` is the convex hull of the arc; the tangent at `pp t` has direction
  `(2t/c) u + w`.
- R7: c04 follows the scribe's "十三" (divide by 13; editor corrects to 12). c26 and c37 follow the scribe's text
  without the editor's inserted "以高乘之" / "幷、以高乘之" (c37 takes the two products as added). Insertions of a
  bare verb (乘) and readings of illegible characters are kept as the edition gives them.
- c08: the three-cornered field described by a single side is read as equilateral. c20: the "middle" is the line
  from the apex to the midpoint of the base of an isosceles triangle. c43: the winnowing-basket field is an
  isosceles trapezoid (the line joining the middles of the two widths is perpendicular to them) (R8).
- c26: the tax on 1 mu is the rule of problem [18]: field bu × factor × height / (15 × bu per bundle) liang.
- c27: the amount of hemp in a bundle is proportional to the area of its cross-section (a disc of the given girth).
- c25, c28: the shrunk rate was obtained as in problems [14], [22]: rate = (amount × tax field) / tally.
-/

namespace OldestOpen.Listed.r3u15.Blind

open EuclideanGeometry MeasureTheory OldestOpen.Euclid Real

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid. -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- Point of the circle of centre `O`, radius `r`, at angle `t`. -/
noncomputable def circlePt (O : Pt) (r t : ℝ) : Pt := O + r • !₂[Real.cos t, Real.sin t]

/-- Circumference of the circle `(O, r)` (curve length). -/
noncomputable def circumference (O : Pt) (r : ℝ) : ℝ :=
  (eVariationOn (fun t => circlePt O r t) (Set.Icc 0 (2 * π))).toReal

/-- Circumference of a circle of radius `r`. -/
noncomputable def circ (r : ℝ) : ℝ := circumference 0 r

/-! ## Parabola (c01) -/

noncomputable def pp (V u w : Pt) (c s : ℝ) : Pt := V + (s ^ 2 / c) • u + s • w

def Frame (u w : Pt) : Prop := ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ u w = 0

/-! ## Standard regions -/

/-- Rectangle `[0,a] × [0,b]`. -/
def rectR (a b : ℝ) : Set Pt := {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ a ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ b}

/-- Trapezoid with lower width `a` (at height 0), upper width `b` (at height `L`), upper side shifted by `e`. -/
def trapR (a b L e : ℝ) : Set Pt :=
  {x | 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ L ∧ e * x.ofLp 1 / L ≤ x.ofLp 0 ∧
    x.ofLp 0 ≤ e * x.ofLp 1 / L + a + (b - a) * x.ofLp 1 / L}

/-- Right circular frustum, bottom radius `r₁`, top radius `r₂`, height `h` (a cone when `r₂ = 0`). -/
def circFrustum (r₁ r₂ h : ℝ) : Set E3 :=
  {x | 0 ≤ x.ofLp 2 ∧ x.ofLp 2 ≤ h ∧
    x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ (r₁ + (r₂ - r₁) * x.ofLp 2 / h) ^ 2}

/-- Stack (rectangular frustum): bottom `w₁ × l₁`, top `w₂ × l₂`, height `h`; width along axis 1, length along
axis 0. A square frustum has `w = l`; a wedge (chumeng) has top width `0`. -/
def stack (w₁ l₁ w₂ l₂ h : ℝ) : Set E3 :=
  {x | 0 ≤ x.ofLp 2 ∧ x.ofLp 2 ≤ h ∧
    |x.ofLp 0| ≤ (l₁ + (l₂ - l₁) * x.ofLp 2 / h) / 2 ∧ |x.ofLp 1| ≤ (w₁ + (w₂ - w₁) * x.ofLp 2 / h) / 2}

/-- Prism of length `L` (axis 0), height `h`, trapezoidal section with bottom width `b`, top width `a`. -/
def wallR (a b L h : ℝ) : Set E3 :=
  {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ L ∧ 0 ≤ x.ofLp 2 ∧ x.ofLp 2 ≤ h ∧
    |x.ofLp 1| ≤ (b + (a - b) * x.ofLp 2 / h) / 2}

/-- Cuboid `[0,w] × [0,l] × [0,h]`. -/
def cuboid (w l h : ℝ) : Set E3 :=
  {x | 0 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ w ∧ 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ l ∧ 0 ≤ x.ofLp 2 ∧ x.ofLp 2 ≤ h}

/-- Corner `i` of the square `[-k, s+k]²`. -/
noncomputable def sqC (s k : ℝ) (i : Fin 4) : Pt :=
  ![!₂[-k, -k], !₂[s + k, -k], !₂[s + k, s + k], !₂[-k, s + k]] i

/-- Perimeter of the image of the square `[-k, s+k]²` under `f`. -/
noncomputable def sqPerim (f : Pt ≃ᵃⁱ[ℝ] Pt) (s k : ℝ) : ℝ :=
  ∑ i : Fin 4, dist (f (sqC s k i)) (f (sqC s k (finRotate 4 i)))

/-- One step of mutual subtraction. -/
def MSub (p q : ℕ × ℕ) : Prop :=
  (p.1 < p.2 ∧ q = (p.1, p.2 - p.1)) ∨ (p.2 < p.1 ∧ q = (p.1 - p.2, p.2))

/-! ## Statements -/

/-- `archimedes-quadrature-of-the-parabola-16`, the independent statement. -/
def c01 : Prop :=
  ∀ (V u w Δ : Pt) (c s t : ℝ), Frame u w → 0 < c → s ≠ t →
    (∃ l : ℝ, Δ = pp V u w c s + l • u) → (∃ m : ℝ, Δ = pp V u w c t + m • ((2 * t / c) • u + w)) →
    area (convexHull ℝ (pp V u w c '' Set.uIcc s t)) =
      area (convexHull ℝ {pp V u w c s, Δ, pp V u w c t}) / 3

/-- `pku-qin-suan-shu-bing-p03`, the independent statement. -/
def c02 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ), 0 < a → 0 < b →
    area (f '' rectR a b) = a * b ∧ (a = 240 → area (f '' rectR a b) / 240 = b) ∧
      (b = 240 → area (f '' rectR a b) / 240 = a)

/-- `pku-qin-suan-shu-bing-p04-r1`, the independent statement. -/
def c03 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r / 2 * (2 * r / 2)

/-- `pku-qin-suan-shu-bing-p04-r2`, the independent statement. -/
def c04 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r * circumference O r / 13

/-- `pku-qin-suan-shu-bing-p04-r3`, the independent statement. -/
def c05 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = 2 * r * circumference O r / 4

/-- `pku-qin-suan-shu-bing-p04-r4`, the independent statement. -/
def c06 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r / 3 * (circumference O r / 4)

/-- `pku-qin-suan-shu-bing-p04-r5`, the independent statement. -/
def c07 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = 2 * r * (2 * r) * 3 / 4

/-- `pku-qin-suan-shu-bing-p05-r2`, the independent statement. -/
def c08 : Prop := ∀ (A B C : Pt) (s : ℝ), 0 < s → dist A B = s → dist B C = s → dist C A = s →
  area (convexHull ℝ {A, B, C}) = s / 2 * (4 * s / 5)

/-- `pku-qin-suan-shu-bing-p06-r`, the independent statement. -/
def c09 : Prop :=
  ∀ (n : ℕ) (num den : Fin n → ℕ), (∀ i, 0 < num i) → (∀ i, 0 < den i) →
    let D := ∏ i, den i
    let N := ∑ i, num i * ∏ j ∈ Finset.univ.erase i, den j
    (∑ i, (num i : ℚ) / den i = ((N / D : ℕ) : ℚ) + ((N % D : ℕ) : ℚ) / D) ∧
      ∀ i, (num i : ℚ) / den i = ((num i * ∏ j ∈ Finset.univ.erase i, den j : ℕ) : ℚ) / D

/-- `pku-qin-suan-shu-bing-p07-r`, the independent statement. -/
def c10 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (∃ g, Relation.ReflTransGen MSub (a, b) (g, g)) ∧
      ∀ g, Relation.ReflTransGen MSub (a, b) (g, g) →
        g ∣ a ∧ g ∣ b ∧ ((a / g : ℕ) : ℚ) / (b / g : ℕ) = (a : ℚ) / b

/-- `pku-qin-suan-shu-bing-p11`, the independent statement. -/
def c11 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (r h : ℝ), 0 < r → 0 < h →
  vol (f '' circFrustum r 0 h) = circ r ^ 2 * h / 36

/-- `pku-qin-suan-shu-bing-p12-r`, the independent statement. -/
def c12 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (a b h : ℝ), 0 < a → 0 < b → 0 < h →
  vol (f '' stack b b a a h) = (a ^ 2 + b ^ 2 + b * a) * h / 3

/-- `pku-qin-suan-shu-bing-p13-r`, the independent statement. -/
def c13 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (r₁ r₂ h : ℝ), 0 < r₁ → 0 < r₂ → 0 < h →
  vol (f '' circFrustum r₁ r₂ h) = (circ r₂ ^ 2 + circ r₁ ^ 2 + circ r₁ * circ r₂) * h / 36

/-- `pku-qin-suan-shu-bing-p14-r`, the independent statement. -/
def c14 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (a b L h : ℝ), 0 < a → 0 < b → 0 < L → 0 < h →
  vol (f '' wallR a b L h) = (a + b) / 2 * L * h

/-- `pku-qin-suan-shu-bing-p15-r1`, the independent statement. -/
def c15 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (w₁ l₁ w₂ l₂ h : ℝ), 0 < w₁ → 0 < l₁ → 0 < w₂ → 0 < l₂ → 0 < h →
  vol (f '' stack w₁ l₁ w₂ l₂ h) = ((2 * w₁ + w₂) * l₁ + (2 * w₂ + w₁) * l₂) / 6 * h

/-- `pku-qin-suan-shu-bing-p15-r2`, the independent statement. -/
def c16 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (w₁ l₁ l₂ h : ℝ), 0 < w₁ → 0 < l₁ → 0 < l₂ → 0 < h →
  vol (f '' stack w₁ l₁ 0 l₂ h) = (l₂ / 2 + l₁) * w₁ * h / 3

/-- `pku-qin-suan-shu-jia-r03`, the independent statement. -/
def c17 : Prop :=
  (∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (L w : ℝ), 0 < L → 0 < w → (area (f '' rectR L w) = 240 ↔ w = 240 / L)) ∧
    ∀ L : ℕ, 0 < L → (240 : ℚ) / L = ((240 / L : ℕ) : ℚ) + ((240 % L : ℕ) : ℚ) / L

/-- `pku-qin-suan-shu-jia-r04`, the independent statement. -/
def c18 : Prop :=
  (∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (L w : ℝ), 0 < L → 0 < w → (area (f '' rectR L w) = 240 ↔ L = 240 / w)) ∧
    ∀ w : ℕ, 0 < w → (240 : ℚ) / w = ((240 / w : ℕ) : ℚ) + ((240 % w : ℕ) : ℚ) / w

/-- `pku-qin-suan-shu-jia-r05`, the independent statement. -/
def c19 : Prop := ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b L e : ℝ), 0 < a → 0 < b → 0 < L →
  area (f '' trapR a b L e) = (a + b) / 2 * L

/-- `pku-qin-suan-shu-jia-r06`, the independent statement. -/
def c20 : Prop := ∀ (A B C : Pt), AffineIndependent ℝ ![A, B, C] → dist A B = dist A C →
  area (convexHull ℝ {A, B, C}) = dist A (midpoint ℝ B C) * (dist B C / 2)

/-- `pku-qin-suan-shu-jia-r07a`, the independent statement. -/
def c21 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r / 2 * (2 * r / 2)

/-- `pku-qin-suan-shu-jia-r07b`, the independent statement. -/
def c22 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r * circumference O r / 12

/-- `pku-qin-suan-shu-jia-r07c`, the independent statement. -/
def c23 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r / 2 * (circumference O r / 2) / 3

/-- `pku-qin-suan-shu-jia-r10`, the independent statement. -/
def c24 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ) (q : ℕ) (r : ℝ), 0 < b → 0 ≤ r → r < 240 → a = 240 * q + r → 0 < a →
    area (f '' rectR a b) / 240 = q * b + r * b / 240 ∧ area (f '' rectR b a) / 240 = q * b + b * r / 240

/-- `pku-qin-suan-shu-jia-r15`, the independent statement. -/
def c25 : Prop :=
  ∀ (T m : ℚ) (n k : ℕ), 0 < T → 0 < m → (n : ℚ) + k / 51 = 10 * T / m →
    10 * T * 51 / (51 * n + k) = m

/-- `pku-qin-suan-shu-jia-r19`, the independent statement. -/
def c26 : Prop :=
  ∀ (fac h b : ℚ), fac ∈ ({5, 6, 7} : Set ℚ) → 0 < h → 0 < b →
    16 * fac / b = 240 * fac * h / (15 * b)

/-- `pku-qin-suan-shu-jia-p21`, the independent statement. -/
def c27 : Prop :=
  ∀ (O : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → circumference O r₁ = 30 → circumference O r₂ = 28 →
    {x : ℝ | 0 < x ∧ x * area (Metric.closedBall O r₂) = 10 * area (Metric.closedBall O r₁)} = {75 / 7}

/-- `pku-qin-suan-shu-jia-r23`, the independent statement. -/
def c28 : Prop :=
  ∀ (B T m : ℚ) (n k : ℕ), 0 < B → 0 < T → 0 < m → (n : ℚ) + k / 81 = B * T / m →
    B * T * 81 / (81 * n + k) = m

/-- `pku-qin-suan-shu-jia-r27a`, the independent statement. -/
def c29 : Prop := ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (s : ℝ), 0 < s →
  sqPerim f s 1 - sqPerim f s 0 = 8 ∧ (2 < s → sqPerim f s 0 - sqPerim f s (-1) = 8)

/-- `pku-qin-suan-shu-jia-r27b`, the independent statement. -/
def c30 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  circumference O (r + 1) - circumference O r = 6 ∧ (1 < r → circumference O r - circumference O (r - 1) = 6)

/-- `pku-qin-suan-shu-jia-r34`, the independent statement. -/
def c31 : Prop := ∀ (L : ℝ) (n : ℕ), 0 < L → 0 < n → ∀ x : ℝ, (n : ℝ) * x = L ↔ x = L / n

/-- `pku-qin-suan-shu-jia-r36`, the independent statement. -/
def c32 : Prop := ∀ (A T P : Pt) (e : ℝ), 0 < e → A ≠ T → A ≠ P → ∠ T A P = π / 2 →
  dist T P = dist T A + e → dist T P = (dist A P ^ 2 + e ^ 2) / (2 * e)

/-- `pku-qin-suan-shu-jia-r38`, the independent statement. -/
def c33 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  (a : ℚ) / b + c / d = (((a * d + c * b) / (b * d) : ℕ) : ℚ) + (((a * d + c * b) % (b * d) : ℕ) : ℚ) / (b * d)

/-- `pku-qin-suan-shu-jia-r39`, the independent statement. -/
def c34 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    (∃ g, Relation.ReflTransGen MSub (a, b) (g, g)) ∧
      ∀ g, Relation.ReflTransGen MSub (a, b) (g, g) →
        g ∣ a ∧ g ∣ b ∧ ((a / g : ℕ) : ℚ) / (b / g : ℕ) = (a : ℚ) / b

/-- `pku-qin-suan-shu-jia-r41`, the independent statement. -/
def c35 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / (b * d : ℕ)

/-- `pku-qin-suan-shu-jia-r44`, the independent statement. -/
def c37 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (a b L h : ℝ), 0 < a → 0 < b → 0 < L → 0 < h →
  vol (f '' wallR a b L h) = ((b / 2 + a) * L + (a / 2 + b) * L) / 3

/-- `pku-qin-suan-shu-jia-r49`, the independent statement. -/
def c38 : Prop := ∀ (m k T a b p q : ℝ), 0 < p → 0 < q →
  m * a + k = T + p → m * b + k = T - q → m * ((p * b + q * a) / (p + q)) + k = T

/-- `pku-qin-suan-shu-yi-p1`, the independent statement. -/
def c39 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (w₁ l₁ l₂ h : ℝ), 0 < w₁ → 0 < l₁ → 0 < l₂ → 0 < h →
  vol (f '' stack w₁ l₁ 0 l₂ h) = (l₂ / 2 + l₁) * w₁ * h / 3

/-- `pku-qin-suan-shu-yi-p6`, the independent statement. -/
def c40 : Prop := ∀ V D : ℕ, 0 < V → 0 < D →
  (V : ℚ) / D = ((V / D : ℕ) : ℚ) + ((10 * (V % D) / D : ℕ) : ℚ) / 10 + ((10 * (V % D) % D : ℕ) : ℚ) / D / 10

/-- `pku-qin-suan-shu-yi-p8-rule`, the independent statement. -/
def c41 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (w l h : ℝ), 0 < w → 0 < l → 0 < h →
  vol (f '' cuboid w l h) = w * l * h

/-- c42: same denominator: numerators added; product: numerators and denominators multiplied. -/
def c42 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  (a : ℚ) / b + c / b = ((a + c : ℕ) : ℚ) / b ∧ ((a : ℚ) / b) * ((c : ℚ) / d) = ((a * c : ℕ) : ℚ) / (b * d : ℕ)

/-- c43: winnowing-basket field: (tongue + heel)/2 × distance from middle of tongue to middle of heel. -/
def c43 : Prop := ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b L : ℝ), 0 < a → 0 < b → 0 < L →
  area (f '' trapR a b L ((a - b) / 2)) = (a + b) / 2 * dist (f !₂[a / 2, 0]) (f !₂[a / 2, L])

/-- c44: circle area = circumference² / 12. -/
def c44 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r * circumference O r / 12

/-- c45: circle area = half circumference × half diameter = diameter × circumference / 4
= half diameter × circumference / 2. -/
def c45 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = circumference O r / 2 * (2 * r / 2) ∧
    area (Metric.closedBall O r) = 2 * r * circumference O r / 4 ∧
    area (Metric.closedBall O r) = 2 * r / 2 * circumference O r / 2

/-- c46: a/b + c/d = (ad + cb)/(bd), divided out with the remainder named over the divisor. -/
def c46 : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  (a : ℚ) / b + c / d = (((a * d + c * b) / (b * d) : ℕ) : ℚ) + (((a * d + c * b) % (b * d) : ℕ) : ℚ) / (b * d)

/-- c47: work / people in zhang, remainder × 10 in chi, again × 10 in cun, rest as a fraction. -/
def c47 : Prop := ∀ W n : ℕ, 0 < W → 0 < n →
  let r₁ := W % n
  let r₂ := 10 * r₁ % n
  (W : ℚ) / n = ((W / n : ℕ) : ℚ) + ((10 * r₁ / n : ℕ) : ℚ) / 10 + ((10 * r₂ / n : ℕ) : ℚ) / 100 +
    ((10 * r₂ % n : ℕ) : ℚ) / n / 100

/-- c48: rice bought with `m` coins at `p` coins per shi is m × 100 / p sheng. -/
def c48 : Prop := ∀ p m : ℚ, 0 < p → 0 < m → ∀ x : ℚ, x / 100 * p = m ↔ x = m * 100 / p

/-- c49: wall: (top + bottom thickness)/2 × height × length. -/
def c49 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (a b L h : ℝ), 0 < a → 0 < b → 0 < L → 0 < h →
  vol (f '' wallR a b L h) = (a + b) / 2 * h * L

/-- c50: stack: (top w × top l + bottom w × bottom l + (sum of w)(sum of l)) × height / 6. -/
def c50 : Prop := ∀ (f : E3 ≃ᵃⁱ[ℝ] E3) (w₁ l₁ w₂ l₂ h : ℝ), 0 < w₁ → 0 < l₁ → 0 < w₂ → 0 < l₂ → 0 < h →
  vol (f '' stack w₁ l₁ w₂ l₂ h) = (w₂ * l₂ + w₁ * l₁ + (w₂ + w₁) * (l₂ + l₁)) * h / 6

end OldestOpen.Listed.r3u15.Blind
