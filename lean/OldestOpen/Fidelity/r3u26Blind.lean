import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u26, independent statements (blind)

Conventions not fixed by the rules:
* Plane geometry in `Pt` (OldestOpen.Euclid.Basic); space is `E3 := EuclideanSpace ℝ (Fin 3)` with Lebesgue
  `volume`; arc length is `μH[1]`.
* c01: a "four-sided field" is a convex quadrilateral `abcd` (vertices in order); the triangle clause is the rule
  applied with one side `0`.
* c16: the perpendiculars from the point `lineMap a b t` of one line to the other line are `Metric.infDist`.
* c25: the place value is the one the summary gives (`0;9,30`, its square `0;1,30,15`).
* c26: the torus is placed with axis the third coordinate axis (any torus is congruent to such a one); the
  generating circle has radius `r`, its centre is at distance `R > r` from the axis; the parallelogram of the text is
  the rectangle with sides `2r` (the vertical diameter) and `R` (from that diameter to the axis).
* c37-c50 (Theodosius): model sky `Sky`. The sun moves uniformly (rate `n`) eastward along the ecliptic (obliquity
  `ε`) while the sphere turns uniformly (rate `ω > n`); latitude `φ` with `0 < φ`, `φ + ε < π/2` (the horizon is
  oblique and cuts both tropics). Ecliptic longitude `lon t`; summer solstitial point (contact with the summer
  tropic) at `π/2 + 2πk`, winter at `3π/2 + 2πk`; equinoctial points at `πk`. Declination satisfies
  `sin δ = sin ε * sin lon`, so "on the same parallel" is `sin lon` equal, "equally distant from the equator on
  opposite sides" is `sin lon` opposite, and the semicircle of the ecliptic nearer the summer contact is
  `0 < sin lon`. A day is the time from a rising to the next setting, a night from a setting to the next rising.
  A year around a solstice `σ` is the stretch of longitudes `[σ - π, σ + π]`.
-/

namespace OldestOpen.Listed.r3u26.Blind

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory RealInnerProductSpace

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Edfu rule: area of a four-sided field = product of the means of the opposite sides; a triangle is the case of
a side `0`. -/
def c01 : Prop :=
  (∀ a b c d : Pt, line[ℝ, b, d].SOppSide a c → line[ℝ, a, c].SOppSide b d →
    area (convexHull ℝ {a, b, c, d}) = ((dist a b + dist c d) / 2) * ((dist b c + dist d a) / 2)) ∧
  (∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    area (convexHull ℝ {a, b, c}) = ((dist a b + 0) / 2) * ((dist b c + dist c a) / 2))

/-- Halving a line again and again: the diminution goes on without end and every piece is still something. -/
def c06 : Prop :=
  ∀ L : ℝ, 0 < L → StrictAnti (fun n : ℕ => L / 2 ^ n) ∧ ∀ n : ℕ, 0 < L / 2 ^ n

/-- Given two unequal straight lines, one can cut off from the greater a line equal to the less (Elements I.3). -/
def c07 : Prop :=
  ∀ a b c d : Pt, c ≠ d → dist c d < dist a b →
    ∃ e : Pt, Constructible {a, b, c, d} e ∧ Wbtw ℝ a e b ∧ dist a e = dist c d

/-- Bisecting the angle `BAC` (Elements I.9), with the clauses of the proof. -/
def c08 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] → Wbtw ℝ a d b → d ≠ a → dist a d ≤ dist a c →
    ∃ e z : Pt, Constructible {a, b, c, d} e ∧ Constructible {a, b, c, d} z ∧
      Wbtw ℝ a e c ∧ dist a e = dist a d ∧
      dist d z = dist d e ∧ dist e z = dist d e ∧ line[ℝ, d, e].SOppSide a z ∧
      dist z d = dist z e ∧ ∠ d a z = ∠ z a e ∧ ∠ b a z = ∠ z a c

/-- Bisecting the line `MN` (Elements I.10): equilateral triangle `XMN`, bisect the angle at `X`. -/
def c09 : Prop :=
  ∀ m n : Pt, m ≠ n →
    ∃ x r : Pt, Constructible {m, n} x ∧ Constructible {m, n} r ∧
      dist x m = dist m n ∧ dist x n = dist m n ∧ dist x m = dist x n ∧
      Wbtw ℝ m r n ∧ ∠ m x r = ∠ r x n ∧ dist m r = dist r n

/-- Every triangle has (any) two sides greater than the remaining one. -/
def c12 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    dist a c < dist a b + dist b c ∧ dist b a < dist b c + dist c a ∧ dist c b < dist c a + dist a b

/-- In every isosceles triangle the angles at the base are equal. -/
def c13 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → dist a b = dist a c → ∠ a b c = ∠ a c b

/-- The seven species of quadrilateral `abcd` (sides `ab, bc, cd, da`), by the text's division. -/
def quadKind (a b c d : Pt) : Fin 7 → Prop :=
  let p1 := (line[ℝ, a, b]).Parallel line[ℝ, c, d]
  let p2 := (line[ℝ, b, c]).Parallel line[ℝ, d, a]
  let eqs := dist a b = dist b c ∧ dist b c = dist c d ∧ dist c d = dist d a
  let rt := ∠ d a b = π / 2 ∧ ∠ a b c = π / 2 ∧ ∠ b c d = π / 2 ∧ ∠ c d a = π / 2
  ![p1 ∧ p2 ∧ eqs ∧ rt,                       -- square
    p1 ∧ p2 ∧ ¬ eqs ∧ rt,                     -- oblong
    p1 ∧ p2 ∧ eqs ∧ ¬ rt,                     -- rhombus
    p1 ∧ p2 ∧ ¬ eqs ∧ ¬ rt,                   -- rhomboid
    (p1 ∧ ¬ p2 ∧ dist b c = dist d a) ∨ (p2 ∧ ¬ p1 ∧ dist a b = dist c d),   -- isosceles trapezium
    (p1 ∧ ¬ p2 ∧ dist b c ≠ dist d a) ∨ (p2 ∧ ¬ p1 ∧ dist a b ≠ dist c d),   -- scalene trapezium
    ¬ p1 ∧ ¬ p2]                              -- trapezoid

/-- Every rectilinear quadrilateral is of exactly one of the seven species. -/
def c14 : Prop :=
  ∀ a b c d : Pt,
    AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![b, c, d] →
    AffineIndependent ℝ ![c, d, a] → AffineIndependent ℝ ![d, a, b] →
    segment ℝ a b ∩ segment ℝ c d = ∅ → segment ℝ b c ∩ segment ℝ d a = ∅ →
    ∃! i : Fin 7, quadKind a b c d i

/-- Lines whose perpendiculars grow ever smaller converge on the side of the smaller perpendiculars; lines with all
perpendiculars equal stay at equal distance (never meet). -/
def c16 : Prop :=
  ∀ a b c d : Pt, a ≠ b → c ≠ d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
    let P : ℝ → Pt := fun t => AffineMap.lineMap a b t
    let δ : ℝ → ℝ := fun t => Metric.infDist (P t) (line[ℝ, c, d] : Set Pt)
    (∀ s t : ℝ, s < t → StrictAntiOn δ (Set.Icc s t) → ∃ u, t < u ∧ P u ∈ line[ℝ, c, d]) ∧
    ((∀ s t : ℝ, δ s = δ t) → ∀ u, P u ∉ line[ℝ, c, d])

/-- Two straight lines cannot have a common segment. -/
def c20 : Prop :=
  ∀ a b c d : Pt, a ≠ b → Wbtw ℝ a b c → Wbtw ℝ a b d → Wbtw ℝ a c d ∨ Wbtw ℝ a d c

/-- There is always some line at right angles to a given straight line. -/
def c21 : Prop :=
  ∀ a b : Pt, a ≠ b → ∃ e : Pt, e ≠ b ∧ ∠ a b e = π / 2

/-- Great circle of the sphere `(c, r)` in the plane through `c` with normal `v`. -/
def greatCircle (c : E3) (r : ℝ) (v : E3) : Set E3 :=
  Metric.sphere c r ∩ {p | ⟪p - c, v⟫ = 0}

/-- Great circles bisect the sphere and are equal; equal magnitudes divided into the same number of equal parts
have equal parts, so a 48th of one equals a 48th of the other. -/
def c22 : Prop :=
  (∀ (c : E3) (r : ℝ) (v : E3), 0 < r → v ≠ 0 →
    volume {p | p ∈ Metric.closedBall c r ∧ 0 < ⟪p - c, v⟫} =
      volume {p | p ∈ Metric.closedBall c r ∧ ⟪p - c, v⟫ < 0}) ∧
  (∀ (c : E3) (r : ℝ) (v w : E3), 0 < r → v ≠ 0 → w ≠ 0 →
    μH[1] (greatCircle c r v) = μH[1] (greatCircle c r w) ∧
    (μH[1] (greatCircle c r v)).toReal / 48 = (μH[1] (greatCircle c r w)).toReal / 48) ∧
  (∀ (x y p q : ℝ) (k : ℕ), 0 < x → 0 < k → x = y → x = k * p → y = k * q → p = q)

/-- Midnight `m`, computed night `N` (sunrise at `m + N/2`), lunation at `m + d`: if half the night exceeds the
duration, their difference is the time from the lunation until sunrise; if less, the time from sunrise. -/
def c24 : Prop :=
  ∀ m N d : ℝ, 0 < N → 0 < d →
    let sunrise := m + N / 2
    let lunation := m + d
    (d < N / 2 → lunation < sunrise ∧ sunrise - lunation = N / 2 - d) ∧
    (N / 2 < d → sunrise < lunation ∧ lunation - sunrise = d - N / 2)

/-- `0;9,30` squared is `0;1,30,15`. -/
def c25 : Prop :=
  ((9 : ℚ) / 60 + 30 / 60 ^ 2) ^ 2 = 1 / 60 + 30 / 60 ^ 2 + 15 / 60 ^ 3

/-- Solid torus with axis the third axis, centre circle radius `R`, generating circle radius `r`. -/
def torus (R r : ℝ) : Set E3 :=
  {p | (√(p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2) - R) ^ 2 + p.ofLp 2 ^ 2 ≤ r ^ 2}

/-- Cylinder with axis the diameter `2r` on the axis and base radius `R`. -/
def cyl (R r : ℝ) : Set E3 :=
  {p | p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 ≤ R ^ 2 ∧ |p.ofLp 2| ≤ r}

/-- Dionysodorus: torus : cylinder = generating circle : half the parallelogram. -/
def c26 : Prop :=
  ∀ R r : ℝ, 0 < r → r < R →
    (volume (torus R r)).toReal / (volume (cyl R r)).toReal =
      area (Metric.closedBall (0 : Pt) r) /
        (area {q : Pt | 0 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ R ∧ |q.ofLp 1| ≤ r} / 2)

/-! ### Theodosius, On Days and Nights: the model sky -/

structure Sky where
  ε : ℝ
  φ : ℝ
  ω : ℝ
  n : ℝ
  l0 : ℝ
  hε : 0 < ε ∧ ε < π / 2
  hφ : 0 < φ ∧ φ + ε < π / 2
  hn : 0 < n ∧ n < ω

namespace Sky
variable (S : Sky)

/-- Ecliptic longitude of the sun at time `t`. -/
def lon (t : ℝ) : ℝ := S.l0 + S.n * t

/-- Sine of the sun's altitude at time `t` (zenith turning eastward among the stars at rate `ω`). -/
noncomputable def sinAlt (t : ℝ) : ℝ :=
  cos S.φ * cos (S.ω * t) * cos (S.lon t) + cos S.φ * sin (S.ω * t) * cos S.ε * sin (S.lon t) +
    sin S.φ * sin S.ε * sin (S.lon t)

def Rises (t : ℝ) : Prop :=
  S.sinAlt t = 0 ∧ ∃ δ > 0, (∀ s, t - δ < s → s < t → S.sinAlt s < 0) ∧ ∀ s, t < s → s < t + δ → 0 < S.sinAlt s

def Sets (t : ℝ) : Prop :=
  S.sinAlt t = 0 ∧ ∃ δ > 0, (∀ s, t - δ < s → s < t → 0 < S.sinAlt s) ∧ ∀ s, t < s → s < t + δ → S.sinAlt s < 0

/-- A day: from a rising `r` to the next setting `s`. -/
def IsDay (r s : ℝ) : Prop := S.Rises r ∧ S.Sets s ∧ r < s ∧ ∀ u, r < u → u < s → 0 < S.sinAlt u

/-- A night: from a setting `a` to the next rising `b`. -/
def IsNight (a b : ℝ) : Prop := S.Sets a ∧ S.Rises b ∧ a < b ∧ ∀ u, a < u → u < b → S.sinAlt u < 0

/-- The sun is on the meridian above the earth (midday). -/
def UpperMeridian (t : ℝ) : Prop :=
  ∃ c > 0, cos (S.lon t) = c * cos (S.ω * t) ∧ cos S.ε * sin (S.lon t) = c * sin (S.ω * t)

/-- The sun is on the meridian below the earth (midnight). -/
def LowerMeridian (t : ℝ) : Prop :=
  ∃ c < 0, cos (S.lon t) = c * cos (S.ω * t) ∧ cos S.ε * sin (S.lon t) = c * sin (S.ω * t)

end Sky

/-- Solstitial points (contact of the ecliptic with either tropic). -/
def IsSolstice (σ : ℝ) : Prop := ∃ k : ℤ, σ = π / 2 + k * π

/-- I.1: from the summer solstice, an earlier day is longer than a later, an earlier night shorter. -/
def c37 : Prop :=
  ∀ (S : Sky) (k : ℤ), let σ := π / 2 + 2 * π * k
    (∀ r₁ s₁ r₂ s₂, S.IsDay r₁ s₁ → S.IsDay r₂ s₂ → r₁ < r₂ → σ ≤ S.lon r₁ → S.lon s₂ ≤ σ + π →
      s₂ - r₂ < s₁ - r₁) ∧
    (∀ a₁ b₁ a₂ b₂, S.IsNight a₁ b₁ → S.IsNight a₂ b₂ → a₁ < a₂ → σ ≤ S.lon a₁ → S.lon b₂ ≤ σ + π →
      b₁ - a₁ < b₂ - a₂)

/-- I.1: from the winter solstice, an earlier day is shorter than a later, an earlier night longer. -/
def c38 : Prop :=
  ∀ (S : Sky) (k : ℤ), let σ := 3 * π / 2 + 2 * π * k
    (∀ r₁ s₁ r₂ s₂, S.IsDay r₁ s₁ → S.IsDay r₂ s₂ → r₁ < r₂ → σ ≤ S.lon r₁ → S.lon s₂ ≤ σ + π →
      s₁ - r₁ < s₂ - r₂) ∧
    (∀ a₁ b₁ a₂ b₂, S.IsNight a₁ b₁ → S.IsNight a₂ b₂ → a₁ < a₂ → σ ≤ S.lon a₁ → S.lon b₂ ≤ σ + π →
      b₂ - a₂ < b₁ - a₁)

/-- I.2: rising and setting equally distant from a tropic contact ⇒ the solstice is at midday on the meridian. -/
def c39 : Prop :=
  ∀ (S : Sky) (r s σ : ℝ), S.IsDay r s → IsSolstice σ → S.lon r < σ → σ - S.lon r = S.lon s - σ →
    ∃ t, r < t ∧ t < s ∧ S.lon t = σ ∧ S.UpperMeridian t

/-- I.2: if that solstice is the summer one, that day is the longest of the year. -/
def c40 : Prop :=
  ∀ (S : Sky) (r s : ℝ) (k : ℤ), let σ := π / 2 + 2 * π * k
    S.IsDay r s → S.lon r < σ → σ - S.lon r = S.lon s - σ →
    ∀ r' s', S.IsDay r' s' → r' ≠ r → σ - π ≤ S.lon r' → S.lon s' ≤ σ + π → s' - r' < s - r

/-- I.2: in that case days and nights before and after it, equally distant from it, are equal. -/
def c41 : Prop :=
  ∀ (S : Sky) (r s : ℝ) (k : ℤ), let σ := π / 2 + 2 * π * k
    S.IsDay r s → S.lon r < σ → σ - S.lon r = S.lon s - σ →
    (∀ r₁ s₁ r₂ s₂, S.IsDay r₁ s₁ → S.IsDay r₂ s₂ → s₁ ≤ r → s ≤ r₂ → σ - π ≤ S.lon r₁ →
      S.lon s₂ ≤ σ + π → r₂ - s = r - s₁ → s₂ - r₂ = s₁ - r₁) ∧
    (∀ a₁ b₁ a₂ b₂, S.IsNight a₁ b₁ → S.IsNight a₂ b₂ → b₁ ≤ r → s ≤ a₂ → σ - π ≤ S.lon a₁ →
      S.lon b₂ ≤ σ + π → a₂ - s = r - b₁ → b₂ - a₂ = b₁ - a₁)

/-- I.2: if either solstice falls at midnight, the setting and rising of that night are on the same parallel. -/
def c42 : Prop :=
  ∀ (S : Sky) (a b : ℝ), S.IsNight a b →
    (∃ t, a < t ∧ t < b ∧ IsSolstice (S.lon t) ∧ S.LowerMeridian t) → sin (S.lon a) = sin (S.lon b)

/-- I.3: rising on a parallel before the summer solstice and setting on the same parallel after it (another day):
those days are equal, and days and nights equally distant from them (before the one, after the other) are equal. -/
def c43 : Prop :=
  ∀ (S : Sky) (k : ℤ), let σ := π / 2 + 2 * π * k
    ∀ r₁ s₁ r₂ s₂, S.IsDay r₁ s₁ → S.IsDay r₂ s₂ → r₁ < r₂ →
      σ - π < S.lon r₁ → S.lon r₁ < σ → σ < S.lon s₂ → S.lon s₂ < σ + π →
      sin (S.lon r₁) = sin (S.lon s₂) →
      s₁ - r₁ = s₂ - r₂ ∧
      (∀ p q p' q', S.IsDay p q → S.IsDay p' q' → q ≤ r₁ → s₂ ≤ p' → σ - π ≤ S.lon p →
        S.lon q' ≤ σ + π → p' - s₂ = r₁ - q → q - p = q' - p') ∧
      (∀ p q p' q', S.IsNight p q → S.IsNight p' q' → q ≤ r₁ → s₂ ≤ p' → σ - π ≤ S.lon p →
        S.lon q' ≤ σ + π → p' - s₂ = r₁ - q → q - p = q' - p')

/-- I.4: rising and setting not equally distant from a tropic contact ⇒ the solstice is not at midday. -/
def c45 : Prop :=
  ∀ (S : Sky) (r s : ℝ), S.IsDay r s →
    (¬ ∃ σ, IsSolstice σ ∧ S.lon r < σ ∧ σ - S.lon r = S.lon s - σ) →
    ¬ ∃ t, r < t ∧ t < s ∧ IsSolstice (S.lon t) ∧ S.UpperMeridian t

/-- I.4: the day of a summer solstice is the longest of the year; days with rising or setting in the semicircle
nearer the summer contact are longer than days in the other, nights shorter; the winter-solstice day the shortest. -/
def c46 : Prop :=
  ∀ S : Sky,
    (∀ (k : ℤ) (r s : ℝ), let σ := π / 2 + 2 * π * k
      S.IsDay r s → (∃ t, r ≤ t ∧ t ≤ s ∧ S.lon t = σ) →
      ∀ r' s', S.IsDay r' s' → r' ≠ r → σ - π ≤ S.lon r' → S.lon s' ≤ σ + π → s' - r' < s - r) ∧
    (∀ r₁ s₁ r₂ s₂, S.IsDay r₁ s₁ → S.IsDay r₂ s₂ → (0 < sin (S.lon r₁) ∨ 0 < sin (S.lon s₁)) →
      sin (S.lon r₂) < 0 → sin (S.lon s₂) < 0 → s₂ - r₂ < s₁ - r₁) ∧
    (∀ a₁ b₁ a₂ b₂, S.IsNight a₁ b₁ → S.IsNight a₂ b₂ → (0 < sin (S.lon a₁) ∨ 0 < sin (S.lon b₁)) →
      sin (S.lon a₂) < 0 → sin (S.lon b₂) < 0 → b₁ - a₁ < b₂ - a₂) ∧
    (∀ (k : ℤ) (r s : ℝ), let τ := 3 * π / 2 + 2 * π * k
      S.IsDay r s → (∃ t, r ≤ t ∧ t ≤ s ∧ S.lon t = τ) →
      ∀ r' s', S.IsDay r' s' → r' ≠ r → τ - π ≤ S.lon r' → S.lon s' ≤ τ + π → s - r < s' - r')

/-- I.5: from the summer solstice, a rising on the equator: the night before it equals the day after it. -/
def c47 : Prop :=
  ∀ (S : Sky) (k : ℤ) (a r s : ℝ), S.lon r = π + 2 * π * k → S.IsNight a r → S.IsDay r s → r - a = s - r

/-- I.5: likewise for a setting on the equator (day before = night after), and from the winter solstice for a
rising or setting on the equator (the day equals the adjacent night). -/
def c48 : Prop :=
  ∀ (S : Sky) (k : ℤ),
    (∀ r s b, S.lon s = π + 2 * π * k → S.IsDay r s → S.IsNight s b → s - r = b - s) ∧
    (∀ a r s, S.lon r = 2 * π * k → S.IsNight a r → S.IsDay r s → s - r = r - a) ∧
    (∀ r s b, S.lon s = 2 * π * k → S.IsDay r s → S.IsNight s b → s - r = b - s)

/-- I.6: a day and a night equally distant from the equator (risings and settings equally distant) are equal. -/
def c49 : Prop :=
  ∀ (S : Sky) (r s a b : ℝ), S.IsDay r s → S.IsNight a b →
    sin (S.lon r) + sin (S.lon b) = 0 → sin (S.lon s) + sin (S.lon a) = 0 → s - r = b - a

/-- I.7: rising and setting diametrically opposite: the night half a year later equals the day. -/
def c50 : Prop :=
  ∀ (S : Sky) (r s a b : ℝ), S.IsDay r s → S.IsNight a b → S.lon a = S.lon r + π → s - r = b - a

end
end OldestOpen.Listed.r3u26.Blind
