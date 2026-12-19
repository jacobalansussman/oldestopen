import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u29: independent (blind) statements

Conventions not fixed by the rules:

* Theodosius, *Sphaerica* III (c01-c05). A sphere with centre `O`, radius `R > 0` and an orthonormal frame
  `e, f, n` (`n` points to the pole of the parallels). Every oblique great circle is `gc β ε` for some frame,
  `β` and `ε ∈ (0, π/2)`: `gc β ε t` runs from its ascending node `O + R • eβ β` (t = 0) to its highest point
  (t = π/2), where it touches the parallel at height `R sin ε`. Parallel circles are `par h`; "touches" means
  meeting in exactly one point (Theodosius' own sense). Arcs of great circles are `R` times the central angle
  (minor arc); the arc of the greatest parallel between the meridians through `x` and `y` is `R` times the angle
  between the projections of `x - O`, `y - O` on the equator plane. The "original great circle" of III.9-11 is the
  circle through the poles at right angles to the oblique circle (the plane of `f, n` for `gc 0 ε`); following the
  proofs, the points are taken in one quadrant of the oblique circle, between its node and that circle.
  In III.12 the oblique circle is taken to cut the tangent circles on their ascending branches (between node and
  point of contact) and the arc of the greatest parallel is the one between their ascending nodes; in III.13 each
  tangent great circle is taken through its point on the branch within a quadrant of its equator crossing.
* Vedanga Jyotisa (c19-c32): the yuga model (5 years, 62 synodic months = 124 parvas = 1860 tithis = 1830 days,
  the Sun 135 naksatras, each naksatra 124 parts, the day 124 parts or 603 kalas, intercalary months after the
  30th and 60th ordinary month). Where the claim is only the editor's per-unit shift (c21/c28 -73 kalas per part,
  c27 7 parts per parva) the rule is stated as congruent to that uniform shift.
* San tong li (c42): pipe lengths in units with Huangzhong = 81 (the same 3-adic content as 9 cun or 810 fen);
  the four answering notes of a gong `x` are `x·2/3, x·8/9, x·16/27, x·64/81`; "no remainder" = whole number.
* Taixuan (c36, c37): the head number is the ordinal 1..81; appraisals alternate daytime, night from the daytime
  of the first day after the winter solstice.
-/

namespace OldestOpen.Listed.r3u29.Blind

open Real EuclideanGeometry OldestOpen.Euclid
open scoped RealInnerProductSpace

noncomputable section

/-! ## Spherics (Theodosius, Book III) -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A sphere with centre `O`, radius `R`, and an orthonormal frame; `n` points to a pole of the parallels. -/
structure SphFrame where
  O : E3
  R : ℝ
  e : E3
  f : E3
  n : E3
  hR : 0 < R
  hon : Orthonormal ℝ ![e, f, n]

namespace SphFrame
variable (F : SphFrame)

def eβ (β : ℝ) : E3 := Real.cos β • F.e + Real.sin β • F.f
def fβ (β : ℝ) : E3 := (-Real.sin β) • F.e + Real.cos β • F.f
/-- The oblique great circle with ascending node in direction `eβ β` and inclination `ε`. -/
def gc (β ε t : ℝ) : E3 :=
  F.O + F.R • (Real.cos t • F.eβ β + Real.sin t • (Real.cos ε • F.fβ β + Real.sin ε • F.n))
/-- The parallel circle at height `h` (the greatest parallel is `par 0`). -/
def par (h : ℝ) : Set E3 := {x | dist x F.O = F.R ∧ ⟪x - F.O, F.n⟫ = h}
/-- A circle on the sphere touches the parallel at height `h`: they meet in exactly one point. -/
def Touches (C : Set E3) (h : ℝ) : Prop := ∃! x, x ∈ C ∧ x ∈ F.par h
/-- Diameter of the parallel at height `h`. -/
def parDiam (h : ℝ) : ℝ := 2 * Real.sqrt (F.R ^ 2 - h ^ 2)
/-- Projection on the plane of the greatest parallel. -/
def proj (v : E3) : E3 := v - ⟪v, F.n⟫ • F.n
/-- Arc of a great circle between two of its points. -/
def grArc (x y : E3) : ℝ := F.R * InnerProductGeometry.angle (x - F.O) (y - F.O)
/-- Arc of the greatest parallel between the great circles through the poles and `x`, `y`. -/
def eqArc (x y : E3) : ℝ :=
  F.R * InnerProductGeometry.angle (F.proj (x - F.O)) (F.proj (y - F.O))
/-- Arc of the greatest parallel between the original circle (through the poles and `f`) and the
great circle through the poles and `x`. -/
def eqArcOrig (x : E3) : ℝ := F.R * InnerProductGeometry.angle F.f (F.proj (x - F.O))

end SphFrame

/-- III.9: equal, not successive, arcs of the oblique circle on one side of the greatest parallel: the great
circles through the poles and their ends cut unequal arcs of the greatest parallel, the one nearer the original
great circle always greater. -/
def c01 : Prop :=
  ∀ (F : SphFrame) (ε : ℝ), 0 < ε → ε < π / 2 →
    ∀ t₁ t₂ t₃ t₄ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t₄ ≤ π / 2 → t₂ - t₁ = t₄ - t₃ →
      F.eqArc (F.gc 0 ε t₁) (F.gc 0 ε t₂) < F.eqArc (F.gc 0 ε t₃) (F.gc 0 ε t₄)

/-- III.10: two points of the oblique circle; as the arc of the greatest parallel between the original circle and
the next meridian is to the oblique arc between them, so is the next arc of the greatest parallel to some arc less
than the oblique arc between the two points. -/
def c02 : Prop :=
  ∀ (F : SphFrame) (ε : ℝ), 0 < ε → ε < π / 2 → ∀ s₁ s₂ : ℝ, 0 < s₂ → s₂ < s₁ → s₁ < π / 2 →
    ∃ X : ℝ, 0 < X ∧ X < F.grArc (F.gc 0 ε s₁) (F.gc 0 ε s₂) ∧
      F.eqArcOrig (F.gc 0 ε s₁) / F.grArc (F.gc 0 ε s₁) (F.gc 0 ε (π / 2)) =
        F.eqArc (F.gc 0 ε s₁) (F.gc 0 ε s₂) / X

/-- III.11: a meridian cutting the oblique circle between the greatest parallel and the circle it touches:
sphere diameter : diameter of the touched circle > arc of greatest parallel : oblique arc (between the original
circle and the meridian). -/
def c03 : Prop :=
  ∀ (F : SphFrame) (ε : ℝ), 0 < ε → ε < π / 2 → ∀ s : ℝ, 0 < s → s < π / 2 →
    ∀ h : ℝ, F.Touches (Set.range (F.gc 0 ε)) h →
      F.eqArcOrig (F.gc 0 ε s) / F.grArc (F.gc 0 ε s) (F.gc 0 ε (π / 2)) < 2 * F.R / F.parDiam h

/-- III.12: two great circles touching the same parallel; an oblique great circle touching greater parallels cuts
them between the greatest parallel and the touched one; twice the sphere's diameter : diameter of the circle the
oblique touches > arc of the greatest parallel between the two : oblique arc between them. -/
def c04 : Prop :=
  ∀ (F : SphFrame) (β₁ β₂ ε₀ γ ε t₁ t₂ : ℝ), 0 < ε → ε < ε₀ → ε₀ < π / 2 →
    F.eβ β₁ ≠ F.eβ β₂ → 0 < t₁ → t₁ < π / 2 → 0 < t₂ → t₂ < π / 2 →
    F.gc β₁ ε₀ t₁ ∈ Set.range (F.gc γ ε) → F.gc β₂ ε₀ t₂ ∈ Set.range (F.gc γ ε) →
    ∀ h : ℝ, F.Touches (Set.range (F.gc γ ε)) h →
      F.R * InnerProductGeometry.angle (F.eβ β₁) (F.eβ β₂) / F.grArc (F.gc β₁ ε₀ t₁) (F.gc β₂ ε₀ t₂)
        < 2 * (2 * F.R) / F.parDiam h

/-- III.13: parallels cut off equal arcs `AE = EΔ` of a great circle at the greatest parallel (`E` on it); great
circles through `A, E, Δ`, either through the poles or all touching the same parallel, cut off equal arcs `ZE = EH`
of the greatest parallel. -/
def c05 : Prop :=
  ∀ (F : SphFrame) (A E D : E3), dist A F.O = F.R → dist E F.O = F.R → dist D F.O = F.R →
    ⟪E - F.O, F.n⟫ = 0 → ⟪A - F.O, F.n⟫ ≠ 0 → F.proj (A - F.O) ≠ 0 → F.proj (D - F.O) ≠ 0 → A ≠ D →
    F.grArc A E = F.grArc E D → F.grArc A D = F.grArc A E + F.grArc E D →
    (F.R * InnerProductGeometry.angle (F.proj (A - F.O)) (E - F.O) =
        F.R * InnerProductGeometry.angle (E - F.O) (F.proj (D - F.O))) ∧
    (∀ ε₀ βA βE βD tA tD : ℝ, 0 < ε₀ → ε₀ < π / 2 → |tA| < π / 2 → |tD| < π / 2 →
      A = F.gc βA ε₀ tA → E = F.gc βE ε₀ 0 → D = F.gc βD ε₀ tD →
      F.R * InnerProductGeometry.angle (F.eβ βA) (F.eβ βE) =
        F.R * InnerProductGeometry.angle (F.eβ βE) (F.eβ βD))

/-! ## Vitruvius -/

/-- I.6.7: a sixteenth each side of south (north) gives an eighth; the rest of each side in three equal parts
gives eighths too: eight equal divisions. -/
def c09 : Prop :=
  (1 / 16 + 1 / 16 : ℚ) = 1 / 8 ∧ ((1 - 2 * (1 / 8 : ℚ)) / 2) / 3 = 1 / 8 ∧ 8 * (1 / 8 : ℚ) = 1

/-- III.1.6: six (the as) and its parts: sextans 1, triens 2, semis 3, bes 4, quintarius 5; then 7 = 6 + 1,
8 = 6 + a third, 9 = 6 + a half, 10 = 6 + two thirds, 11 = 6 + five, 12 = double. -/
def c10 : Prop :=
  (6 : ℚ) / 6 = 1 ∧ (6 : ℚ) / 3 = 2 ∧ (6 : ℚ) / 2 = 3 ∧ (6 : ℚ) * (2 / 3) = 4 ∧ (6 : ℚ) * (5 / 6) = 5 ∧
  (6 : ℚ) + 6 / 6 = 7 ∧ (6 : ℚ) + 6 / 3 = 8 ∧ (6 : ℚ) + 6 / 2 = 9 ∧ (6 : ℚ) + 6 * (2 / 3) = 10 ∧
  (6 : ℚ) + 6 * (5 / 6) = 11 ∧ (2 : ℚ) * 6 = 12

/-- V.6.1: four equilateral triangles inscribed in a circle at equal intervals give the twelve divisions of the
circle (constructible from the centre and one point). -/
def c11 : Prop :=
  ∀ c A : Pt, c ≠ A → ∃ Q : Fin 12 → Pt, Q 0 = A ∧ (∀ i, Constructible {c, A} (Q i)) ∧
    (∀ i, dist (Q i) c = dist A c) ∧ Function.Injective Q ∧
    (∀ i : Fin 12, ∠ (Q i) c (Q (i + 1)) = π / 6) ∧
    (∀ j : Fin 12, j.val < 4 →
      dist (Q j) (Q (j + 4)) = dist (Q (j + 4)) (Q (j + 8)) ∧
      dist (Q (j + 4)) (Q (j + 8)) = dist (Q (j + 8)) (Q j))

/-- A square `ABCD` with side `s`. -/
def IsSq (A B C D : Pt) (s : ℝ) : Prop :=
  0 < s ∧ dist A B = s ∧ dist B C = s ∧ ∠ A B C = π / 2 ∧ D = A + (C - B)

/-- IX.pr.4: no number squared gives 200 (14 gives 196, 15 gives 225); the side is found by a line, the diagonal
of the square of 10. -/
def c12 : Prop :=
  (¬ ∃ m : ℕ, m * m = 200) ∧ 14 * 14 = 196 ∧ 15 * 15 = 225 ∧
  ∀ A B C D : Pt, IsSq A B C D 10 → dist A C ^ 2 = 200

/-- IX.pr.5: the diagonal of the 10-foot square cuts two triangles of 50 feet; the square on the diagonal holds four
of them, double the first square. -/
def c13 : Prop :=
  ∀ A B C D : Pt, IsSq A B C D 10 →
    area (convexHull ℝ {A, B, C}) = 50 ∧ area (convexHull ℝ {A, C, D}) = 50 ∧
    ∀ X Y : Pt, IsSq A C X Y (dist A C) →
      area (convexHull ℝ {A, C, X, Y}) = 4 * 50 ∧
      area (convexHull ℝ {A, C, X, Y}) = 2 * area (convexHull ℝ {A, B, C, D})

/-- IX.pr.6: rules of 3, 4, 5 feet joined in a triangle make a right angle; squares on them are 9, 16, 25. -/
def c14 : Prop :=
  (∀ a b c : Pt, dist a b = 3 → dist b c = 4 → dist a c = 5 → ∠ a b c = π / 2) ∧
  ∀ s : ℝ, (s = 3 ∨ s = 4 ∨ s = 5) → ∀ A B C D : Pt, IsSq A B C D s →
    area (convexHull ℝ {A, B, C, D}) = s ^ 2

/-- IX.7.4-5: with `G, H` a fifteenth of the circle either side of `F` on the equinoctial ray, `M, L` opposite
`G, H` through the centre `A`, the line through the midpoints `O, P` of `GL, HM` and `A` (the axis) is at right
angles to the equinoctial ray. -/
def c17 : Prop :=
  ∀ A F G H : Pt, A ≠ F → dist G A = dist F A → dist H A = dist F A → G ≠ H →
    ∠ G A F = 2 * π / 15 → ∠ H A F = 2 * π / 15 →
    let M : Pt := A + (A - G)
    let L : Pt := A + (A - H)
    let O : Pt := midpoint ℝ G L
    let P : Pt := midpoint ℝ H M
    O ≠ A ∧ P ∈ line[ℝ, A, O] ∧ ⟪O - A, F - A⟫ = 0

/-! ## Vedanga Jyotisa (both recensions) -/

/-- The parva-count rule: (year − 1)·12·2 + parvas gone, plus 2 for every 60. -/
def parvaRule (y p : ℕ) : ℕ := let m := (y - 1) * 12 * 2 + p; m + 2 * (m / 60)

/-- Model: parvas elapsed when `m` ordinary parvas have passed, with an intercalary month after the 30th
ordinary month. -/
def parvaModel (m : ℕ) : ℕ := 2 * (m / 2 + if 30 ≤ m / 2 then 1 else 0) + m % 2

def parvaClaim : Prop :=
  ∀ y p : ℕ, 1 ≤ y → y ≤ 5 → p < 24 → parvaRule y p = parvaModel ((y - 1) * 24 + p)

/-- `vedanga-jyotisa-rk-recension-v4`, the independent statement. -/
def c19 : Prop := parvaClaim
/-- `vedanga-jyotisa-yajus-recension-y13`, the independent statement. -/
def c25 : Prop := parvaClaim

/-- Naksatra parts: 8 per 12 parvas plus 11 per remaining parva is the Sun's part (135·n/124 naksatras, in 124ths);
the Moon at full moon is half a circle (13½ naksatras) on: add 62. -/
def bhamsaClaim : Prop :=
  ∀ n : ℕ, (8 * (n / 12) + 11 * (n % 12)) % 124 = (135 * n) % 124 ∧
    (8 * (n / 12) + 11 * (n % 12) + 62) % 124 = (135 * n + 124 * 27 / 2) % 124

def c20 : Prop := bhamsaClaim
def c26 : Prop := bhamsaClaim

/-- 19 kalas per 8 parts, minus 73 kalas per remaining part: the uniform shift of −73 kalas per part, mod 603. -/
def kalaClaim : Prop :=
  ∀ b : ℕ, (19 * ((b / 8 : ℕ) : ℤ) - 73 * ((b % 8 : ℕ) : ℤ)) ≡ -73 * (b : ℤ) [ZMOD 603]

def c21 : Prop := kalaClaim
def c28 : Prop := kalaClaim

/-- Each tithi (1830/1860 day) is 2 day-parts (of 124) less than a day. -/
def tithiClaim : Prop := ∀ t : ℕ, (t : ℚ) * (124 * (1830 / 1860)) = 124 * t - 2 * t

def c22 : Prop := tithiClaim
def c29 : Prop := tithiClaim

/-- Rule of three. -/
def ruleOfThree : Prop := ∀ k a b : ℚ, 0 < k → 0 < a → 0 < b → (k * a) * b / a = k * b

def c23 : Prop := ruleOfThree
def c32 : Prop := ruleOfThree

/-- The n-th equinox (at (2n−1)·124/20 parvas): 6(2n−1) parvas and half that many tithis. -/
def visuvaClaim : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (2 * (n : ℚ) - 1) * (124 / 20) = 6 * (2 * n - 1) + (6 * (2 * (n : ℚ) - 1) / 2) / 15

def c24 : Prop := visuvaClaim
def c30 : Prop := visuvaClaim

/-- `vedanga-jyotisa-yajus-recension-y16`, the independent statement. -/
def c27 : Prop :=
  ∀ n : ℕ, (n / 9 + 7 * (n % 9) + (if n / 9 % 2 = 1 then 62 else 0)) % 124 = (7 * n) % 124

/-- `vedanga-jyotisa-yajus-recension-y25`, the independent statement. -/
def c31 : Prop :=
  ∀ n t : ℕ, (n : ℚ) + (((11 * n + 9 * t) / 124 : ℕ) : ℚ) + (((11 * n + 9 * t) % 124 : ℕ) : ℚ) / 124 =
    n * (135 / 124) + t * (135 / 1860)

/-! ## Eudorus (Plutarch, De an. procr.) -/

def c33 : Prop :=
  ∀ a b : ℚ, 0 < a → (b = 2 * a ∨ b = 3 * a) → (a / 2 + b / 2) - a = b - (a / 2 + b / 2)

def c34 : Prop :=
  ∀ a b : ℚ, 0 < a → b = 2 * a → ((a / 3 + b / 2) - a) / a = (b - (a / 3 + b / 2)) / b

def c35 : Prop :=
  (∀ a b : ℚ, 0 < a → b = 3 * a → ((a / 2 + b / 3) - a) / a = (b - (a / 2 + b / 3)) / b) ∧
  (6 : ℚ) / 2 + 18 / 3 = 9 ∧ ((9 : ℚ) - 6) / 6 = (18 - 9) / 18

/-! ## Taixuan -/

def addTab (k step : ℕ) : ℕ := if k = 1 then 0 else if k = 2 then step else 2 * step

/-- The head number from the four places (jia, bu, zhou, fang), each 1, 2 or 3. -/
def headNum (j b z f : ℕ) : ℕ := j + addTab b 3 + addTab z 9 + addTab f 27

def c36 : Prop :=
  (∀ j b z f : ℕ, j ∈ Finset.Icc 1 3 → b ∈ Finset.Icc 1 3 → z ∈ Finset.Icc 1 3 → f ∈ Finset.Icc 1 3 →
      headNum j b z f ∈ Finset.Icc 1 81) ∧
  ∀ N ∈ Finset.Icc 1 81, ∃! q : ℕ × ℕ × ℕ × ℕ,
    q.1 ∈ Finset.Icc 1 3 ∧ q.2.1 ∈ Finset.Icc 1 3 ∧ q.2.2.1 ∈ Finset.Icc 1 3 ∧ q.2.2.2 ∈ Finset.Icc 1 3 ∧
      headNum q.1 q.2.1 q.2.2.1 q.2.2.2 = N

/-- The appraisal's day: ((head − 1)·9 + appraisal), halved; even: that day's night, odd: next day's daytime
(`true` = daytime); model: appraisals alternate daytime, night from day 1. -/
def c37 : Prop :=
  ∀ N k : ℕ, 1 ≤ N → N ≤ 81 → 1 ≤ k → k ≤ 9 →
    let A := (N - 1) * 9 + k
    (if A % 2 = 0 then (A / 2, false) else (A / 2 + 1, true)) = ((A + 1) / 2, decide (A % 2 = 1))

/-! ## San tong li (Hanshu 21) -/

/-- 271 rods make a hexagon: a centred hexagonal number. -/
def c41 : Prop := ∃ k : ℕ, 3 * k * (k + 1) + 1 = 271

/-- Pipe lengths by alternate loss and gain of a third from Huangzhong = 81 (Hanshu's order). -/
def lu : ℕ → ℚ
  | 0 => 81
  | k + 1 => if k % 2 = 0 then lu k * (2 / 3) else lu k * (4 / 3)

def answerRatios : List ℚ := [2 / 3, 8 / 9, 16 / 27, 64 / 81]

def IsWhole (q : ℚ) : Prop := ∃ z : ℤ, q = z

def c42 : Prop :=
  (lu 1 = lu 0 * (2 / 3) ∧ lu 2 = lu 0 * (8 / 9) ∧ lu 3 = lu 0 * (16 / 27) ∧ lu 4 = lu 0 * (64 / 81)) ∧
  (∀ r ∈ answerRatios, IsWhole (lu 0 * r)) ∧
  ∀ g : ℕ, 0 < g → g < 12 → ∃ r ∈ answerRatios, ¬ IsWhole (lu g * r)

def c43 : Prop := (9 : ℚ) * (2 / 3) = 6 ∧ (6 : ℚ) * (4 / 3) = 8

/-- Tong year: the tong containing year `y` begins on jiazi (0), jiachen (40) or jiashen (20) as the remainder
mod 4617 is in the first, second or third 1539 (year = 365 385/1539 days, epoch day jiazi). -/
def c45 : Prop :=
  ∀ y : ℕ, ∃ D : ℕ, (D : ℚ) = ((y / 1539 * 1539 : ℕ) : ℚ) * (365 + 385 / 1539) ∧
    D % 60 = (if (y % 4617) / 1539 = 0 then 0 else if (y % 4617) / 1539 = 1 then 40 else 20) ∧
    y - y / 1539 * 1539 = (y % 4617) % 1539

/-- Leap remainder 12 or more: the year holds 13 month starts (month = 19/235 year). -/
def c46 : Prop := ∀ y : ℕ, 12 ≤ 235 * y % 19 → 235 * (y + 1) / 19 - 235 * y / 19 = 13

/-- Month = 2392/81 days = 29 43/81; small remainder ≥ 38: a 30-day month; quarter 7 31/81; full moon twice. -/
def c47 : Prop :=
  (2392 : ℚ) / 81 = 29 + 43 / 81 ∧ (2392 : ℚ) / 81 / 4 = 7 + 31 / 81 ∧
  2 * ((7 : ℚ) + 31 / 81) = (2392 : ℚ) / 81 / 2 ∧
  ∀ m : ℕ, 38 ≤ 2392 * m % 81 → 2392 * (m + 1) / 81 - 2392 * m / 81 = 30

/-- Winter solstice: years × 8080 over 1539, counted mod 60 (year = 365 385/1539 days). -/
def c48 : Prop :=
  ∀ y : ℕ, ⌊(y : ℚ) * (365 + 385 / 1539)⌋ % 60 = (((8080 * y / 1539 : ℕ) : ℤ)) % 60 ∧
    ((y : ℚ) * (365 + 385 / 1539) - ⌊(y : ℚ) * (365 + 385 / 1539)⌋) * 1539 = ((8080 * y % 1539 : ℕ) : ℚ)

/-- Lodge of conjunction at day `D` + `s`/81: the Sun (1 du a day from Qianniu, circuit 562120/1539 du) is at
((D·1539 + 19 s) mod 562120)/1539 du; at midnight the Sun is 19 s/1539 du back and the Moon (254/19 du a day)
254 s/1539 du back. -/
def c49 : Prop :=
  ∀ D s : ℕ, s < 81 →
    let p : ℚ := D + s / 81
    let c : ℚ := 562120 / 1539
    p - c * ⌊p / c⌋ = (((D * 1539 + 19 * s) % 562120 : ℕ) : ℚ) / 1539 ∧
    (s : ℚ) / 81 = 19 * s / 1539 ∧ (254 / 19 : ℚ) * (s / 81) = 254 * s / 1539

/-- Double-hour: 12 × small remainder over its denominator, counted from zi. -/
def c50 : Prop :=
  ∀ s d : ℕ, 0 < d → s < d → ⌊(12 : ℚ) * (s / d)⌋ = ((12 * s / d : ℕ) : ℤ)

end

end OldestOpen.Listed.r3u29.Blind
