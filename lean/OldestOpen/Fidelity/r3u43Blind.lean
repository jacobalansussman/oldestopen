import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u43, independent (blind) statements

Conventions not fixed by the rules:
* Planetary models (c03-c06, c08-c10) are stated in the complex plane `ℂ`, observer / centre of the
  universe at `0`. The epicycle's centre moves uniformly on the concentric circle (radius `R`), angle `θ₀ + t`;
  the body's angle on the epicycle (radius `r`) is measured from the epicycle's radius line through the centre
  of the universe, and is `φ₀ - t` ("in the sense of the universe", same period: `epiOpp`) or `φ₀ + t`
  ("in the same sense as its carrier": `epiSame`). Positive `t` is the carrier's sense.
* The apparent angular speed of a moving point `z` seen from `0` is `Im (z' / z)`
  (the derivative of its argument).
* The arc "appearing to be traversed" between two times is the signed angle `arg (z t₂ / z t₁)`.
* c11 (R8): the sun's and moon's circles are read as concentric (about the centre of the universe);
  then the common section of their planes is a line through the common centre.
* c12-c14: space is `EuclideanSpace ℝ (Fin 3)`; the shadow of a ball is the region (outside that ball)
  that no ray from the luminous ball reaches, i.e. every segment from a luminous point to it meets the
  opaque ball (umbra). The two spheres are separate (`a + b < dist A B`).
* c18: "semitone" is read by the text's own definition (p. 53): a melodic interval smaller than the tone.
* c21: the author's value of the semitone, "the half of the epogdoon", is 17:16 (additive halving of 1/8);
  the claim is stated with that value; the clause is the author's definition, not a squaring claim.
* c38, c39, c49, c50: 1 mu = 240 square bu, 1 li = 300 bu; trapezoid fields are stated for any trapezoid
  (R3), the "straight length" being the distance between the parallel sides.
-/

namespace OldestOpen.Listed.r3u43.Blind

open Complex Real OldestOpen.Euclid

/-! ## Planetary models (Theon / Adrastus) -/

/-- Epicycle model, the body turning on the epicycle in the sense of the universe, in the same time. -/
noncomputable def epiOpp (R r θ₀ φ₀ : ℝ) (t : ℝ) : ℂ :=
  R * exp ((θ₀ + t) * I) + r * exp ((θ₀ + t) * I) * exp ((φ₀ - t) * I)

/-- Epicycle model, the body turning on the epicycle in the same sense as the carrier, in the same time. -/
noncomputable def epiSame (R r θ₀ φ₀ : ℝ) (t : ℝ) : ℂ :=
  R * exp ((θ₀ + t) * I) + r * exp ((θ₀ + t) * I) * exp ((φ₀ + t) * I)

/-- Eccentric model: uniform motion on the circle of centre `c`, radius `R`. -/
noncomputable def ecc (c : ℂ) (R α : ℝ) (t : ℝ) : ℂ := c + R * exp ((α + t) * I)

/-- Apparent angular speed of `z` as seen from `0`. -/
noncomputable def appSpeed (z : ℝ → ℂ) (t : ℝ) : ℝ := (deriv z t / z t).im

/-- Real inner product on `ℂ`. -/
def ip (a b : ℂ) : ℝ := (a * (starRingEnd ℂ) b).re

/-- c03: epicycle carried against the universe, sun on it in the same sense, starting at the apogee:
the four quarters appear greater, less, less, greater than a quadrant; fastest at the apogee,
slowest at the perigee. -/
def c03 : Prop :=
  ∀ R r θ₀ : ℝ, 0 < r → r < R →
    let z := epiSame R r θ₀ 0
    π / 2 < arg (z (π / 2) / z 0) ∧ arg (z π / z (π / 2)) < π / 2 ∧
    arg (z (3 * π / 2) / z π) < π / 2 ∧ π / 2 < arg (z (2 * π) / z (3 * π / 2)) ∧
    ∀ t, appSpeed z t ≤ appSpeed z 0 ∧ appSpeed z π ≤ appSpeed z t

/-- c04: epicycle carried against the universe, sun on it in the sense of the fixed stars, starting at the
apogee: quarters appear less, greater, greater, less than a quadrant; slowest and farthest (smallest)
at the apogee, fastest and nearest (largest) at the perigee. -/
def c04 : Prop :=
  ∀ R r θ₀ : ℝ, 0 < r → r < R →
    let z := epiOpp R r θ₀ 0
    arg (z (π / 2) / z 0) < π / 2 ∧ π / 2 < arg (z π / z (π / 2)) ∧
    π / 2 < arg (z (3 * π / 2) / z π) ∧ arg (z (2 * π) / z (3 * π / 2)) < π / 2 ∧
    (∀ t, appSpeed z 0 ≤ appSpeed z t ∧ appSpeed z t ≤ appSpeed z π) ∧
    (∀ t, ‖z π‖ ≤ ‖z t‖ ∧ ‖z t‖ ≤ ‖z 0‖)

/-- c05: the epicycle motion (body in the sense of the universe, same time) is a uniform motion on an
eccentric circle equal to the concentric, whose centre is at the distance of the epicycle's radius. -/
def c05 : Prop :=
  ∀ R r θ₀ φ₀ : ℝ, 0 < r → r < R →
    ∃ (c : ℂ) (α : ℝ), ‖c‖ = r ∧ ∀ t, epiOpp R r θ₀ φ₀ t = ecc c R α t

/-- c06: conversely, uniform motion on an eccentric is the motion on an epicycle (radius the distance
between the centres) carried uniformly in the same time on the concentric equal to the eccentric. -/
def c06 : Prop :=
  ∀ (c : ℂ) (R α : ℝ), 0 < ‖c‖ → ‖c‖ < R →
    ∃ θ₀ φ₀ : ℝ, ∀ t, ecc c R α t = epiOpp R ‖c‖ θ₀ φ₀ t

/-- c08: the sphere model with equal periods: the body describes an eccentric equal to the concentric,
and its greatest (and least) distance is always at the same place. -/
def c08 : Prop :=
  ∀ R r θ₀ φ₀ : ℝ, 0 < r → r < R →
    let z := epiOpp R r θ₀ φ₀
    (∃ (c : ℂ) (α : ℝ), ‖c‖ = r ∧ ∀ t, z t = ecc c R α t) ∧
    (∃ P : ℂ, (∃ t, z t = P) ∧ ∀ t, ‖z t‖ ≤ R + r ∧ (‖z t‖ = R + r → z t = P)) ∧
    (∃ Q : ℂ, (∃ t, z t = Q) ∧ ∀ t, R - r ≤ ‖z t‖ ∧ (‖z t‖ = R - r → z t = Q))

/-- c09: stations and retrogradations. A body moving on a circle (centre `m`, radius `r`, observer
outside) appears to move in its own sense exactly on the far arc between the tangent points
(`ip (p - m) p > 0`), backwards exactly on the near arc, and stands at the tangent points. -/
def c09 : Prop :=
  ∀ (m : ℂ) (r : ℝ), 0 < r → r < ‖m‖ →
    let p : ℝ → ℂ := fun φ => m + r * exp (φ * I)
    ∀ φ : ℝ, (0 < appSpeed p φ ↔ 0 < ip (p φ - m) (p φ)) ∧
      (appSpeed p φ < 0 ↔ ip (p φ - m) (p φ) < 0) ∧
      (appSpeed p φ = 0 ↔ ip (p φ - m) (p φ) = 0)

/-- c10: greatest, least and mean distances on both hypotheses; the mean (half the sum of greatest and
least) is attained where the epicycle (or eccentric) cuts the concentric. -/
def c10 : Prop :=
  (∀ (M : ℂ) (a r : ℝ), ‖M‖ = a → 0 < r → r < a →
    IsGreatest ((fun P : ℂ => ‖P‖) '' Metric.sphere M r) (a + r) ∧
    IsLeast ((fun P : ℂ => ‖P‖) '' Metric.sphere M r) (a - r) ∧
    (Metric.sphere M r ∩ Metric.sphere 0 a).Nonempty ∧
    ∀ P ∈ Metric.sphere M r ∩ Metric.sphere 0 a, ‖P‖ = ((a + r) + (a - r)) / 2) ∧
  (∀ (K : ℂ) (R : ℝ), 0 < ‖K‖ → ‖K‖ < R →
    IsGreatest ((fun P : ℂ => ‖P‖) '' Metric.sphere K R) (R + ‖K‖) ∧
    IsLeast ((fun P : ℂ => ‖P‖) '' Metric.sphere K R) (R - ‖K‖) ∧
    (Metric.sphere K R ∩ Metric.sphere 0 R).Nonempty ∧
    ∀ P ∈ Metric.sphere K R ∩ Metric.sphere 0 R, ‖P‖ = ((R + ‖K‖) + (R - ‖K‖)) / 2)

/-! ## Space: planes of circles, shadows -/

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- c11: the planes of two (concentric) circles meet in a straight line through the common centre. -/
def c11 : Prop :=
  ∀ (O : E3) (P₁ P₂ : AffineSubspace ℝ E3),
    Module.finrank ℝ P₁.direction = 2 → Module.finrank ℝ P₂.direction = 2 →
    O ∈ P₁ → O ∈ P₂ → P₁ ≠ P₂ →
    O ∈ P₁ ⊓ P₂ ∧ Module.finrank ℝ (P₁ ⊓ P₂).direction = 1

/-- The shadow (umbra) cast by the ball of centre `B`, radius `b`, lit by the ball of centre `A`,
radius `a`. -/
def shadow (A : E3) (a : ℝ) (B : E3) (b : ℝ) : Set E3 :=
  {X | X ∉ Metric.closedBall B b ∧
    ∀ L ∈ Metric.closedBall A a, ∃ Y ∈ Metric.closedBall B b, Y ∈ segment ℝ L X}

/-- c12: equal spheres: the shadow is cylindrical and infinite. -/
def c12 : Prop :=
  ∀ (A B : E3) (a b : ℝ), 0 < a → a = b → a + b < dist A B →
    (∀ X ∈ shadow A a B b, Metric.infDist X (line[ℝ, A, B] : Set E3) ≤ b) ∧
    (∀ X : E3, X ∉ Metric.closedBall B b → 0 < @inner ℝ E3 _ (X - B) (B - A) →
      Metric.infDist X (line[ℝ, A, B] : Set E3) < b → X ∈ shadow A a B b) ∧
    ¬ Bornology.IsBounded (shadow A a B b)

/-- c13: smaller light: the shadow widens without bound and is infinite. -/
def c13 : Prop :=
  ∀ (A B : E3) (a b : ℝ), 0 < a → a < b → a + b < dist A B →
    ¬ Bornology.IsBounded (shadow A a B b) ∧
    ∀ ρ : ℝ, ∃ X ∈ shadow A a B b, ρ < Metric.infDist X (line[ℝ, A, B] : Set E3)

/-- c14: larger light: the shadow is a finite cone, the tangent rays meeting at a point beyond. -/
def c14 : Prop :=
  ∀ (A B : E3) (a b : ℝ), 0 < b → b < a → a + b < dist A B →
    Bornology.IsBounded (shadow A a B b) ∧
    ∃ S : E3, Sbtw ℝ A B S ∧ S ∈ shadow A a B b ∧
      shadow A a B b ⊆ convexHull ℝ (insert S (Metric.closedBall B b))

/-! ## Harmonics and ratios -/

/-- c16: the fifth exceeds the fourth by the tone 9:8. -/
def c16 : Prop := (3 / 2 : ℚ) / (4 / 3) = 9 / 8

/-- c17: no superparticular ratio (in particular 9:8) has a rational half. -/
def c17 : Prop := ∀ n : ℕ, 0 < n → ¬ ∃ q : ℚ, 0 < q ∧ q * q = ((n : ℚ) + 1) / n

/-- c18: the fourth is two tones and a semitone (an interval less than a tone). -/
def c18 : Prop := ∃ s : ℚ, 1 < s ∧ s < 9 / 8 ∧ (9 / 8 : ℚ) ^ 2 * s = 4 / 3

/-- c19: the fifth differs from the fourth by a tone; the octave is fourth and fifth. -/
def c19 : Prop := (4 / 3 : ℚ) * (9 / 8) = 3 / 2 ∧ (4 / 3 : ℚ) * (3 / 2) = 2

/-- c20: the fourth is more than two tones, less than three; it is two tones and the leimma 256:243,
whose excess is 13. -/
def c20 : Prop :=
  (9 / 8 : ℚ) ^ 2 < 4 / 3 ∧ (4 / 3 : ℚ) < (9 / 8) ^ 3 ∧ (9 / 8 : ℚ) ^ 2 * (256 / 243) = 4 / 3 ∧
    (256 : ℕ) - 243 = 13

/-- c21: the leimma is less than the semitone 17:16, since 13 is less than an eighteenth of 243,
which is less than a sixteenth; the epogdoon cannot be halved; the leimma is what the fourth lacks of
two tones. -/
def c21 : Prop :=
  (256 / 243 : ℚ) < 17 / 16 ∧ (13 : ℚ) / 243 < 1 / 18 ∧ (1 : ℚ) / 18 < 1 / 16 ∧
    ¬ (∃ q : ℚ, 0 < q ∧ q * q = 9 / 8) ∧ (9 / 8 : ℚ) ^ 2 * (256 / 243) = 4 / 3

/-- `a : b` is the base (pythmen): least among the pairs of numbers in that ratio. -/
def IsPythmen (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ c d : ℕ, 0 < c → 0 < d → c * b = d * a → a ≤ c ∧ b ≤ d

/-- c22: every ratio has a base, the one in least numbers prime to each other; 2:1, 3:1, 3:2, 4:3, 5:4
are bases; the pairs in the same ratio are infinitely many. -/
def c22 : Prop :=
  (∀ c d : ℕ, 0 < c → 0 < d → ∃ a b, IsPythmen a b ∧ Nat.Coprime a b ∧ c * b = d * a) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → IsPythmen a b) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 * b = p.2 * a}.Infinite) ∧
  IsPythmen 2 1 ∧ IsPythmen 3 1 ∧ IsPythmen 3 2 ∧ IsPythmen 4 3 ∧ IsPythmen 5 4

/-- c24: from three terms in proportion, first, first + second, first + 2·second + third are in
proportion. -/
def c24 : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a / b = b / c → a / (a + b) = (a + b) / (a + 2 * b + c)

/-- Arrange a (monotone) triple in increasing order. -/
def asc (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := if t.1 ≤ t.2.2 then t else (t.2.2, t.2.1, t.1)

/-- One step of the resolution: least, middle − least, greatest − least − 2·(middle − least). -/
def resolveStep (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let s := asc t
  (s.1, s.2.1 - s.1, s.2.2 - s.1 - 2 * (s.2.1 - s.1))

/-- c25: the resolution of a proportion of three unequal numbers gives again a proportion, the one from
which it arose (by c24's rule); repeating, one reaches the proportion of equality. -/
def c25 : Prop :=
  (∀ x y z : ℕ, 0 < x → x < y → y < z → x * z = y * y →
    0 < y - x ∧ 0 < z - x - 2 * (y - x) ∧ x * (z - x - 2 * (y - x)) = (y - x) * (y - x) ∧
    x + (y - x) = y ∧ x + 2 * (y - x) + (z - x - 2 * (y - x)) = z) ∧
  (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a * c = b * b →
    ∃ n : ℕ, 0 < (resolveStep^[n] (a, b, c)).1 ∧
      (resolveStep^[n] (a, b, c)).1 = (resolveStep^[n] (a, b, c)).2.1 ∧
      (resolveStep^[n] (a, b, c)).2.1 = (resolveStep^[n] (a, b, c)).2.2)

/-! ## Jiuzhang suanshu, chapter I -/

/-- A rectangle `ABCD` (right angle at `A`, `C = B + D - A`). -/
def IsRect (A B C D : Pt) : Prop :=
  A ≠ B ∧ A ≠ D ∧ EuclideanGeometry.angle B A D = π / 2 ∧ C = B + D - A

/-- c38: the area of a rectangular field is width times length. -/
def c38 : Prop :=
  ∀ A B C D : Pt, IsRect A B C D → area (convexHull ℝ {A, B, C, D}) = dist A B * dist A D

/-- c39: sides in li (300 bu): width × length × 375 gives mu (240 square bu). -/
def c39 : Prop :=
  ∀ (A B C D : Pt) (w l : ℝ), IsRect A B C D → dist A B = 300 * w → dist A D = 300 * l →
    area (convexHull ℝ {A, B, C, D}) / 240 = w * l * 375

/-- The "equal number" found by mutual subtraction. -/
def eqNum (a b : ℕ) : ℕ :=
  if h : a = 0 ∨ b = 0 then a + b
  else if a = b then a
  else if a < b then eqNum a (b - a) else eqNum (a - b) b
termination_by a + b
decreasing_by all_goals omega

/-- c40: reducing a fraction: halving both terms when possible keeps it; the equal number found by
mutual subtraction measures both terms, and dividing by it keeps the fraction. -/
def c40 : Prop :=
  (∀ n d : ℕ, 0 < n → 0 < d → 2 ∣ n → 2 ∣ d → ((n / 2 : ℕ) : ℚ) / ((d / 2 : ℕ) : ℚ) = n / d) ∧
  (∀ n d : ℕ, 0 < n → 0 < d → eqNum n d ∣ n ∧ eqNum n d ∣ d ∧
    ((n / eqNum n d : ℕ) : ℚ) / ((d / eqNum n d : ℕ) : ℚ) = n / d)

/-- c41: adding fractions by cross-multiplying; equal denominators are added directly. -/
def c41 : Prop :=
  (∀ (k : ℕ) (n d : Fin k → ℕ), (∀ i, 0 < d i) →
    ∑ i, (n i : ℚ) / d i =
      (∑ i, (n i : ℚ) * ∏ j ∈ Finset.univ.erase i, (d j : ℚ)) / ∏ i, (d i : ℚ)) ∧
  (∀ a c d : ℕ, 0 < d → (a : ℚ) / d + (c : ℚ) / d = ((a : ℚ) + c) / d)

/-- c42: subtracting fractions. -/
def c42 : Prop :=
  ∀ a b c d : ℕ, 0 < b → 0 < d → c * b ≤ a * d →
    (a : ℚ) / b - (c : ℚ) / d = ((a * d - c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)

/-- c43: comparing fractions: the larger and the excess. -/
def c43 : Prop :=
  ∀ a b c d : ℕ, 0 < b → 0 < d →
    (((c : ℚ) / d < (a : ℚ) / b ↔ c * b < a * d) ∧
     (c * b < a * d → (a : ℚ) / b - (c : ℚ) / d = ((a * d - c * b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)))

/-- c44: averaging fractions: with `s i` the cross-multiplied numerators, `S` their sum and `D` the
product of denominators, `S / (k D)` is the average, and taking `(k s i - S) / (k D)` from each brings
it to the average, what is taken equalling what is given. -/
def c44 : Prop :=
  ∀ (k : ℕ) (n d : Fin k → ℕ), 0 < k → (∀ i, 0 < d i) →
    let s : Fin k → ℚ := fun i => (n i : ℚ) * ∏ j ∈ Finset.univ.erase i, (d j : ℚ)
    let S : ℚ := ∑ i, s i
    let D : ℚ := ∏ i, (d i : ℚ)
    S / (k * D) = (∑ i, (n i : ℚ) / d i) / k ∧
    (∀ i, (n i : ℚ) / d i - (k * s i - S) / (k * D) = S / (k * D)) ∧
    ∑ i, (k * s i - S) = 0

/-- c45: division with fractions: convert the whole and fraction to parts; when both have fractions,
bring to a common denominator. -/
def c45 : Prop :=
  (∀ W p q m : ℕ, 0 < q → 0 < m → ((W : ℚ) + (p : ℚ) / q) / m = ((W : ℚ) * q + p) / ((q : ℚ) * m)) ∧
  (∀ a b c d : ℕ, 0 < b → 0 < c → 0 < d →
    ((a : ℚ) / b) / ((c : ℚ) / d) = ((a : ℚ) * d) / ((b : ℚ) * c))

/-- c46: multiplying fractions. -/
def c46 : Prop :=
  ∀ a b c d : ℕ, 0 < b → 0 < d → ((a : ℚ) / b) * ((c : ℚ) / d) = ((a : ℚ) * c) / ((b : ℚ) * d)

/-- c47: multiplying mixed numbers. -/
def c47 : Prop :=
  ∀ W₁ p₁ q₁ W₂ p₂ q₂ : ℕ, 0 < q₁ → 0 < q₂ →
    ((W₁ : ℚ) + (p₁ : ℚ) / q₁) * ((W₂ : ℚ) + (p₂ : ℚ) / q₂) =
      (((W₁ : ℚ) * q₁ + p₁) * ((W₂ : ℚ) * q₂ + p₂)) / ((q₁ : ℚ) * q₂)

/-- c48: triangle: half the base times the height. -/
def c48 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    area (convexHull ℝ {A, B, C}) = dist B C / 2 * Metric.infDist A (line[ℝ, B, C] : Set Pt)

/-- A trapezoid `ABCD`: `DC` parallel to and in the same sense as `AB`, `D` off the line `AB`. -/
def IsTrap (A B C D : Pt) : Prop :=
  A ≠ B ∧ D ∉ (line[ℝ, A, B] : Set Pt) ∧ ∃ t : ℝ, 0 < t ∧ C - D = t • (B - A)

/-- c49: slanted field: half the sum of the parallel sides times the height, or half the height times
the sum. -/
def c49 : Prop :=
  ∀ A B C D : Pt, IsTrap A B C D →
    area (convexHull ℝ {A, B, C, D}) =
        (dist A B + dist D C) / 2 * Metric.infDist D (line[ℝ, A, B] : Set Pt) ∧
    area (convexHull ℝ {A, B, C, D}) =
        Metric.infDist D (line[ℝ, A, B] : Set Pt) / 2 * (dist A B + dist D C)

/-- c50: dustpan field: half the sum of the two widths times the length. -/
def c50 : Prop :=
  ∀ A B C D : Pt, IsTrap A B C D →
    area (convexHull ℝ {A, B, C, D}) =
        (dist A B + dist D C) / 2 * Metric.infDist D (line[ℝ, A, B] : Set Pt)

end OldestOpen.Listed.r3u43.Blind
