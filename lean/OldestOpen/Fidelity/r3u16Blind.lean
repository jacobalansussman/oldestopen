import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u16: independent (blind) statements

Conventions not fixed by the rules:
* Solids live in `Fin 3 → ℝ` with Lebesgue measure `MeasureTheory.volume`; the third coordinate is height.
  A solid is placed with its base on `z = 0`; volume is invariant under rigid motions, so this loses no generality.
  The top rectangle of a frustum/embankment may sit at any horizontal offset `(x0, y0)` (sides parallel to the base).
* "Circle of circumference `C`" has radius `C / (2π)` (the true circle, not π = 3).
* Qin computational rules (c09–c13) are stated as the proportion they compute (the quotient "dividend / divisor"),
  over `ℚ` since the source computes with fractions. Tax multipliers (c11: ×5, ×6, ×7) are administrative and left out.
* Side of the regular `n`-gon inscribed in a circle of radius `r`: `2 r sin (π / n)` (`polySide`).
  The icosahedron construction of Elements XIII.16 (c14–c17) is placed in standard coordinates (up to congruence):
  lower pentagon `P k` on the circle of radius `r` in `z = 0`, upper pentagon `Q k` (the other decagon vertices)
  raised by the hexagon side `r`, apex `Ψ` above the upper centre by a decagon side, `Ω` below the lower centre by a
  decagon side.
* c20: the regular icosahedron and dodecahedron are given by their standard coordinates (golden ratio `φ`);
  "inscribed in the same sphere" is expressed by comparing face-circumradius / sphere-radius.
* Sieve (c30–c41): the row is the odd numbers from 3, `row i = 2 i + 3` (place `i + 1`); a term `m` "measures" `n`
  in the sieve when `m` is an earlier term of the row dividing `n`. The measurer in place `k` is `row (k-1) = 2k+1`;
  its `j`-th measured term (`j ≥ 1`) has index `pos k j = (k-1) + (2k+1) j`.
* c37: the "heteronymous parts" of `n` are counted as the divisors `d` with `1 < d < n`.
* c49: I.29 with the transversal `BC`, `A` on one parallel, `D` on the other, on opposite sides of `BC`.
* c50: arcs on central angles; arc length is the 1-dimensional Hausdorff measure.
-/

namespace OldestOpen.Listed.r3u16.Blind

open Real EuclideanGeometry OldestOpen.Euclid MeasureTheory

/-! ## Solids (Qin) -/

/-- Horizontal rectangle `[x0, x0+a] × [y0, y0+b]` at height `z`. -/
def hrect (x0 y0 a b z : ℝ) : Set (Fin 3 → ℝ) :=
  {p | x0 ≤ p 0 ∧ p 0 ≤ x0 + a ∧ y0 ≤ p 1 ∧ p 1 ≤ y0 + b ∧ p 2 = z}

/-- Embankment / frustum: convex hull of a bottom rectangle `a2 × b2` and a parallel top rectangle `a1 × b1`
at height `h`. -/
def prismatoid (a2 b2 x0 y0 a1 b1 h : ℝ) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (hrect 0 0 a2 b2 0 ∪ hrect x0 y0 a1 b1 h)

/-- c01: average lengths, average widths, multiply, times height; if equal, multiply directly. -/
def c01 : Prop :=
  ∀ a1 b1 a2 b2 h x0 y0 : ℝ, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 → 0 < h →
    volume (prismatoid a2 b2 x0 y0 a1 b1 h) = ENNReal.ofReal ((a1 + a2) / 2 * ((b1 + b2) / 2) * h) ∧
    (a1 = a2 → b1 = b2 → volume (prismatoid a2 b2 x0 y0 a1 b1 h) = ENNReal.ofReal (a1 * b1 * h))

/-- c02: square frustum, top side `a`, bottom side `b`: `(a² + b² + ab) h / 3`. -/
def c02 : Prop :=
  ∀ a b h x0 y0 : ℝ, 0 < a → 0 < b → 0 < h →
    volume (prismatoid b b x0 y0 a a h) = ENNReal.ofReal ((a ^ 2 + b ^ 2 + b * a) * h / 3)

/-- c03: square frustum: `(a² + b² + (a+b)²) h / 6`. -/
def c03 : Prop :=
  ∀ a b h x0 y0 : ℝ, 0 < a → 0 < b → 0 < h →
    volume (prismatoid b b x0 y0 a a h) = ENNReal.ofReal ((a ^ 2 + b ^ 2 + (a + b) ^ 2) * h / 6)

/-- Circular frustum: bottom radius `r2` at `z = 0`, top radius `r1` at `z = h`. -/
def roundFrustum (r1 r2 h : ℝ) : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ p 2 ∧ p 2 ≤ h ∧ p 0 ^ 2 + p 1 ^ 2 ≤ (r2 + (r1 - r2) * (p 2 / h)) ^ 2}

/-- c04: circular frustum with top circumference `C1`, bottom `C2`: `(C2² + C1² + C1 C2) h / 36`. -/
def c04 : Prop :=
  ∀ C1 C2 h : ℝ, 0 < C1 → 0 < C2 → 0 < h →
    volume (roundFrustum (C1 / (2 * π)) (C2 / (2 * π)) h) =
      ENNReal.ofReal ((C2 ^ 2 + C1 ^ 2 + C1 * C2) * h / 36)

/-- Right triangular prism (ramp / half a box): width `w`, length `l`, height `h` falling to 0 along the length. -/
def wedge (w l h : ℝ) : Set (Fin 3 → ℝ) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ l ∧ 0 ≤ p 2 ∧ p 2 ≤ h * (1 - p 1 / l)}

/-- c05: ramp: half the length times width times height. -/
def c05 : Prop :=
  ∀ w l h : ℝ, 0 < w → 0 < l → 0 < h → volume (wedge w l h) = ENNReal.ofReal (l / 2 * w * h)

/-- c06: qiandu: width times length times height, divided by 2. -/
def c06 : Prop :=
  ∀ w l h : ℝ, 0 < w → 0 < l → 0 < h → volume (wedge w l h) = ENNReal.ofReal (w * l * h / 2)

/-- c07: pyramid on an `a × b` rectangle, apex at height `h`: `a b h / 3`. -/
def c07 : Prop :=
  ∀ a b h x y : ℝ, 0 < a → 0 < b → 0 < h →
    volume (convexHull ℝ (hrect 0 0 a b 0 ∪ {![x, y, h]})) = ENNReal.ofReal (a * b * h / 3)

/-- c08: a log cut 1 cun deep gives a flat 10 cun wide; the diameter is `5²/1 + 1` (= 26) cun, and it is the only
diameter fitting the data. (The question asks the circumference; the rule answers the diameter.) -/
def c08 : Prop :=
  {d : ℝ | 0 < d ∧ ∃ O A B : Pt, dist O A = d / 2 ∧ dist O B = d / 2 ∧ dist A B = 10 ∧
      d / 2 - dist O (midpoint ℝ A B) = 1} = {(10 / 2) ^ 2 / 1 + 1}

/-- c09: field bu per norm amount after drying: `fresh × bu / dried`, the fourth proportional. -/
def c09 : Prop := ∀ f d b : ℚ, 0 < f → 0 < d → 0 < b → (f * b / d) / b = f / d

/-- c10: `10 sheng × norm bu / received rice`. -/
def c10 : Prop := ∀ m b : ℚ, 0 < m → 0 < b → (10 * b / m) / b = 10 / m

/-- c11: bundle bu scale with the cross-section of the bundle: `G² b / g²` stands to `b` as the disk of
circumference `G` to the disk of circumference `g`. -/
def c11 : Prop :=
  ∀ G g b : ℝ, 0 < G → 0 < g → 0 < b →
    (G ^ 2 * b / g ^ 2) / b =
      area (Metric.closedBall (0 : Pt) (G / (2 * π))) / area (Metric.closedBall (0 : Pt) (g / (2 * π)))

/-- c12: hemp field `= 15 × bundle bu × tax liang / bundle liang`. -/
def c12 : Prop := ∀ w b T : ℚ, 0 < w → 0 < b → 0 < T → (15 * b * T / w) / (15 * b) = T / w

/-- c13: bu per bundle `= tax field × bundle liang / tax liang`. -/
def c13 : Prop := ∀ F w T : ℚ, 0 < F → 0 < w → 0 < T → (F * w / T) / F = w / T

/-! ## Icosahedron (P. 12609, P. 12002) -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Side of the regular `n`-gon inscribed in a circle of radius `r`. -/
noncomputable def polySide (n : ℕ) (r : ℝ) : ℝ := 2 * r * Real.sin (π / n)

noncomputable def P (r : ℝ) (k : ℕ) : E3 := !₂[r * cos (2 * π * k / 5), r * sin (2 * π * k / 5), 0]
noncomputable def Q (r : ℝ) (k : ℕ) : E3 :=
  !₂[r * cos (2 * π * k / 5 + π / 5), r * sin (2 * π * k / 5 + π / 5), r]
noncomputable def Ψ (r : ℝ) : E3 := !₂[0, 0, r + polySide 10 r]
noncomputable def Ω (r : ℝ) : E3 := !₂[0, 0, -polySide 10 r]

def Equilateral (X Y Z : E3) (s : ℝ) : Prop := dist X Y = s ∧ dist Y Z = s ∧ dist Z X = s

/-- c14: the triangles between the two pentagon circles are equilateral, and `Ψ` is a pentagon side from the upper
vertices, so the triangles with apex `Ψ` are equilateral. -/
def c14 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ k : ℕ,
    Equilateral (P r k) (Q r k) (P r (k + 1)) (polySide 5 r) ∧
    Equilateral (Q r k) (P r (k + 1)) (Q r (k + 1)) (polySide 5 r) ∧
    dist (Ψ r) (Q r k) = polySide 5 r ∧ Equilateral (Ψ r) (Q r k) (Q r (k + 1)) (polySide 5 r)

/-- c15: `Ω` (a decagon side below the lower centre) is a pentagon side from each lower vertex, and the five
triangles at `Ω` are equilateral. -/
def c15 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ k : ℕ,
    dist (Ω r) (P r k) = polySide 5 r ∧ Equilateral (Ω r) (P r k) (P r (k + 1)) (polySide 5 r)

/-- c16: two decagon sides and one hexagon side make up the diameter `ΨΩ` of the sphere through the icosahedron. -/
def c16 : Prop :=
  ∀ r : ℝ, 0 < r →
    dist (Ψ r) (Ω r) = 2 * polySide 10 r + polySide 6 r ∧
    ∀ k : ℕ, dist (midpoint ℝ (Ψ r) (Ω r)) (P r k) = dist (Ψ r) (Ω r) / 2 ∧
      dist (midpoint ℝ (Ψ r) (Ω r)) (Q r k) = dist (Ψ r) (Ω r) / 2

/-- c17: the square on the sphere's diameter is five times the square on the radius of the pentagon's circle. -/
def c17 : Prop := ∀ r : ℝ, 0 < r → dist (Ψ r) (Ω r) ^ 2 = 5 * r ^ 2

/-- c18 (Elements XIII.10): pentagon side squared = hexagon side squared + decagon side squared, same circle. -/
def c18 : Prop := ∀ r : ℝ, 0 < r → polySide 5 r ^ 2 = polySide 6 r ^ 2 + polySide 10 r ^ 2

/-! ## c20: same circle about the dodecahedron's pentagon and the icosahedron's triangle -/

noncomputable def φg : ℝ := goldenRatio

/-- A face of the standard icosahedron (vertices: cyclic permutations of `(0, ±1, ±φ)`). -/
noncomputable def icoFace : Fin 3 → E3 := ![!₂[0, 1, φg], !₂[0, -1, φg], !₂[φg, 0, 1]]
/-- A face of the standard dodecahedron (vertices `(±1,±1,±1)` and cyclic permutations of `(0, ±1/φ, ±φ)`). -/
noncomputable def dodFace : Fin 5 → E3 :=
  ![!₂[1, 1, 1], !₂[1 / φg, φg, 0], !₂[-1 / φg, φg, 0], !₂[-1, 1, 1], !₂[0, 1 / φg, φg]]

def c20 : Prop :=
  ∃ ci cd : E3, ∃ ρi ρd : ℝ,
    (∀ i, dist ci (icoFace i) = ρi) ∧ (∀ i, dist cd (dodFace i) = ρd) ∧
    ρi / dist (0 : E3) (icoFace 0) = ρd / dist (0 : E3) (dodFace 0)

/-! ## Philo -/

/-- c21: from one diameter `d` any other is found for a given weight ratio by multiplying the cube. -/
def c21 : Prop := ∀ d w w' : ℝ, 0 < d → 0 < w → 0 < w' → ∃ x : ℝ, 0 < x ∧ x ^ 3 / d ^ 3 = w' / w

/-- Philo's configuration (Eutocius' letters): `AB ⟂ BC`, `D` on the perpendicular to `BA` at `A`, `Z` on the
perpendicular to `BC` at `C`, the ruler `DBEZ` through `B` meeting the circle on `AC` again at `E`, with `DB = EZ`. -/
def PhiloCfg (A B C D E Z : Pt) : Prop :=
  inner ℝ (D -ᵥ A) (B -ᵥ A) = 0 ∧ inner ℝ (Z -ᵥ C) (B -ᵥ C) = 0 ∧
  dist E (midpoint ℝ A C) = dist A C / 2 ∧ Sbtw ℝ D B E ∧ Sbtw ℝ B E Z ∧ dist D B = dist E Z

/-- c22: with the double line `BC = 2 AB` at right angles, the ruler can be turned into position, and then
`AD³ = 2 AB³`, the means being found (`BC : CZ = CZ : DA = DA : AB`). Mechanical: existence only. -/
def c22 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 → dist B C = 2 * dist A B →
    (∃ D E Z, PhiloCfg A B C D E Z) ∧
    ∀ D E Z, PhiloCfg A B C D E Z →
      dist D A ^ 3 = 2 * dist A B ^ 3 ∧
      dist B C / dist C Z = dist C Z / dist D A ∧ dist C Z / dist D A = dist D A / dist A B

/-- `philo-of-byzantium-belopoeica-eut-26`, the independent statement. -/
def c23 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ B → ∠ A B C = π / 2 →
    (∃ D E Z, PhiloCfg A B C D E Z) ∧
    ∀ D E Z, PhiloCfg A B C D E Z →
      dist B C / dist C Z = dist C Z / dist D A ∧ dist C Z / dist D A = dist D A / dist A B

/-- c24: measuring every part of the model in units fixed by its missile `L` and transferring them in the same
units of the full missile `L'` keeps every part in proportion. -/
def c24 : Prop :=
  ∀ L L' : ℝ, 0 < L → 0 < L' → ∀ x y : ℝ, 0 < x → 0 < y →
    (x / L * L') / (y / L * L') = x / y ∧ (x / L * L') / L' = x / L

/-! ## Eratosthenes, Platonicus (Theon) -/

/-- c29: the unit times itself is the unit (unlike other numbers), the unit grows by addition without limit, and
the ratio of equals compounded stays the ratio of equality. -/
def c29 : Prop :=
  (1 : ℕ) * 1 = 1 ∧ (∀ n : ℕ, 2 ≤ n → n < n * n) ∧ (∀ N : ℕ, ∃ n : ℕ, N < n • (1 : ℕ)) ∧
    ∀ a : ℝ, 0 < a → ∀ n : ℕ, 1 ≤ n → (a / a) ^ n = a / a

/-! ## Sieve of Eratosthenes (Nicomachus, Iamblichus) -/

def row (i : ℕ) : ℕ := 2 * i + 3
def InRow (n : ℕ) : Prop := Odd n ∧ 3 ≤ n
/-- `m` measures `n` in the sieve: an earlier term of the row dividing `n`. -/
def Meas (m n : ℕ) : Prop := InRow m ∧ m < n ∧ m ∣ n
/-- Index of the `j`-th term measured by the measurer in place `k` (`j = 0`: the measurer itself). -/
def pos (k j : ℕ) : ℕ := (k - 1) + (2 * k + 1) * j

def c30 : Prop := ∀ n, InRow n → (Nat.Prime n ↔ ¬∃ m, Meas m n)

def c31 : Prop := ∀ j, 1 ≤ j → row (pos 1 j) = row 0 * row (j - 1) ∧ pos 1 (j + 1) = pos 1 j + 3

def c32 : Prop := ∀ j, 1 ≤ j → row (pos 2 j) = row 1 * row (j - 1) ∧ pos 2 (j + 1) = pos 2 j + 5

def c33 : Prop := ∀ j, 1 ≤ j → row (pos 3 j) = row 2 * row (j - 1) ∧ pos 3 (j + 1) = pos 3 j + 7

/-- c34: the measurer in place `k` skips `2k` terms (even numbers from 2), and measures its `j`-th term `2j+1`
times (odd numbers from 3). -/
def c34 : Prop :=
  ∀ k, 1 ≤ k → ∀ j, pos k (j + 1) = pos k j + 2 * k + 1 ∧
    row (pos k (j + 1)) = row (k - 1) * (2 * (j + 1) + 1)

def c35 : Prop :=
  (∀ n, InRow n → ∃ m, InRow m ∧ ¬ m ∣ n) ∧
  (∃ n, InRow n ∧ ¬∃ m m', m ≠ m' ∧ Meas m n ∧ Meas m' n) ∧
  (∃ n, InRow n ∧ ¬∃ m, Meas m n) ∧
  (∃ n, InRow n ∧ ∃! m, Meas m n) ∧
  (∃ n, InRow n ∧ ∃ m m', m ≠ m' ∧ Meas m n ∧ Meas m' n)

def c36 : Prop := ∀ n, InRow n → (¬∃ m, Meas m n) → Nat.Prime n

/-- Number of parts of `n` other than the one named from itself (divisors `d`, `1 < d < n`). -/
def heteroParts (n : ℕ) : ℕ := ((Finset.Ioo 1 n).filter (· ∣ n)).card

def c37 : Prop :=
  (∀ n m, InRow n → Meas m n → (∀ m', Meas m' n → m' = m) → m * m = n → heteroParts n = 1) ∧
  (∀ n, InRow n →
    ((∃ m, Meas m n ∧ (∀ m', Meas m' n → m' = m) ∧ m * m ≠ n) ∨
      (∃ m m', m ≠ m' ∧ Meas m n ∧ Meas m' n)) → 2 ≤ heteroParts n) ∧
  (∀ n, InRow n → (∃ m, Meas m n) → ¬ Nat.Prime n)

def c38 : Prop :=
  (∀ p q, Nat.Prime p → Nat.Prime q → InRow p → InRow q → p ≠ q →
    Nat.Coprime (p * p) (q * q) ∧ ¬ Nat.Prime (p * p) ∧ ¬ Nat.Prime (q * q)) ∧ Nat.gcd 9 25 = 1

def c39 : Prop :=
  ∀ k, 1 ≤ k → ∀ j, pos k (j + 1) = pos k j + 2 * k + 1 ∧ row (k - 1) ∣ row (pos k j) ∧
    row (pos k (j + 1)) = row (k - 1) * row j

def c40 : Prop := ∀ k, 1 ≤ k → row (pos k k) = row (k - 1) * row (k - 1)

def c41 : Prop :=
  ∀ n, InRow n →
    ((∃ m, Meas m n) → ¬ Nat.Prime n ∧ ∀ m, Meas m n → m ∣ n) ∧ ((¬∃ m, Meas m n) → Nat.Prime n)

/-! ## Geography and Cleomedes -/

/-- c44: on a sphere a parallel is a circle (about the axis) returning on itself. -/
def c44 : Prop :=
  ∀ R lat : ℝ, 0 < R → |lat| < π / 2 →
    0 < R * cos lat ∧
    {p : E3 | ‖p‖ = R ∧ p 2 = R * sin lat} =
      {p : E3 | p 2 = R * sin lat ∧ p 0 ^ 2 + p 1 ^ 2 = (R * cos lat) ^ 2}

/-- c49 (Elements I.29): a line falling on parallels makes the alternate angles equal. -/
def c49 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D → B ≠ C → (line[ℝ, A, B]).Parallel (line[ℝ, C, D]) → line[ℝ, A, B] ≠ line[ℝ, C, D] →
    (line[ℝ, B, C]).SOppSide A D → ∠ A B C = ∠ B C D

/-- The arc `AB` of the circle about `O` through `A` standing on the angle `AOB`. -/
def arc (O A B : Pt) : Set Pt := {X | dist X O = dist A O ∧ ∠ A O X + ∠ X O B = ∠ A O B}

noncomputable def arcFrac (O A B : Pt) : ℝ :=
  (Measure.hausdorffMeasure 1 (arc O A B)).toReal /
    (Measure.hausdorffMeasure 1 (Metric.sphere O (dist A O))).toReal

/-- c50: arcs on equal angles have the same ratio to their circles; if one is a tenth, so are the others. -/
def c50 : Prop :=
  ∀ O₁ A₁ B₁ O₂ A₂ B₂ : Pt, A₁ ≠ O₁ → A₂ ≠ O₂ → dist B₁ O₁ = dist A₁ O₁ → dist B₂ O₂ = dist A₂ O₂ →
    0 < ∠ A₁ O₁ B₁ → ∠ A₁ O₁ B₁ < π → ∠ A₁ O₁ B₁ = ∠ A₂ O₂ B₂ →
    arcFrac O₁ A₁ B₁ = arcFrac O₂ A₂ B₂ ∧ (arcFrac O₁ A₁ B₁ = 1 / 10 → arcFrac O₂ A₂ B₂ = 1 / 10)

end OldestOpen.Listed.r3u16.Blind
