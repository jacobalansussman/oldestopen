import Mathlib

/-!
# r3u37 — blind statements (Plutarch: De animae procreatione, De communibus notitiis,
De facie, Delphic dialogues)

Conventions:
* "Numbers" are positive whole numbers (R2), so the unit counts unless the cited text itself sets
  it apart (De E 8 calls the unit "common to both" even and odd, so in c42 the beginnings of the
  even and the odd are sought among numbers ≥ 2).
* Ratios of numbers (musical intervals) are in ℚ; "dividing a ratio into two equal parts" means
  finding a rational ratio whose square is it.
* Triangular number: `n` with `2 n = k (k+1)` for some `k ≥ 1` ("triangular from k").
* Space is `E3 = EuclideanSpace ℝ (Fin 3)`.
* Solid cone (c21): apex `V`, base the closed disk of centre `c`, radius `r` in the plane through `c`
  normal to `n`, `V` off that plane; the cone is the union of segments from `V` to the base disk.
* Shadow (c25, c38): a luminous closed ball (centre `c1`, radius `R`) and a smaller opaque ball
  (centre `c2`, radius `r < R`), disjoint. The shadow (umbra) is the set of points outside the
  opaque ball such that every segment from a point of the luminous ball to them meets the opaque
  ball.
-/

namespace OldestOpen.Listed.r3u37.Blind

open Finset

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- triangular number ("triangular from k") -/
def Triangular (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ 2 * n = k * (k + 1)

/-- solid circular cone, apex `V`, base disk centre `c`, radius `r`, base plane normal `n` -/
def solidCone (V c n : E3) (r : ℝ) : Set E3 :=
  {x | ∃ q : E3, inner ℝ (q - c) n = 0 ∧ dist q c ≤ r ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = V + t • (q - V)}

/-- the shadow of the opaque ball `(c2, r)` lit by the luminous ball `(c1, R)` -/
def umbra (c1 c2 : E3) (R r : ℝ) : Set E3 :=
  {x | r < dist x c2 ∧ ∀ y : E3, dist y c1 ≤ R → ∃ z ∈ segment ℝ y x, dist z c2 ≤ r}

/-- c05 (1018c): 36 is square from 6, triangular from 8, and the first number both square and
triangular. With the unit counted as a number (R2) this is false, since 1 is both. -/
def c05 : Prop :=
  36 = 6 ^ 2 ∧ 2 * 36 = 8 * (8 + 1) ∧
    IsLeast {n : ℕ | 0 < n ∧ IsSquare n ∧ Triangular n} 36

/-- c06 (1018d): 216 is the cube of its root 6, and "equal to its own perimeter", read as
returning to its root in its last place (a spherical / recurrent number). -/
def c06 : Prop := 216 = 6 ^ 3 ∧ 216 % 10 = 6

/-- c07 (1019d): Eudorus: in duple or triple ratio the arithmetic middle is half of each extreme
added together. -/
def c07 : Prop :=
  ∀ a b m : ℝ, 0 < a → (b = 2 * a ∨ b = 3 * a) → m - a = b - m → m = a / 2 + b / 2

/-- c08 (1019d): the subcontrary (harmonic) middle, exceeding and exceeded by the same parts of
the extremes: duple — a third of the lesser plus half the greater; triple — half the lesser plus
a third of the greater. -/
def c08 : Prop :=
  ∀ a b m : ℝ, 0 < a → 0 < m → (m - a) / a = (b - m) / b →
    (b = 2 * a → m = a / 3 + b / 2) ∧ (b = 3 * a → m = a / 2 + b / 3)

/-- c09 (1019e): six is the first number having both a half and a third. -/
def c09 : Prop := IsLeast {n : ℕ | 0 < n ∧ 2 ∣ n ∧ 3 ∣ n} 6

/-- c10 (1020f): the tone is the excess of the fifth (3:2) over the fourth (4:3); it cannot be
divided into two equal parts; the leimma (fourth less two tones) is less than half a tone. -/
def c10 : Prop :=
  ((3 : ℚ) / 2) / (4 / 3) = 9 / 8 ∧ (¬ ∃ q : ℚ, 0 < q ∧ q ^ 2 = 9 / 8) ∧
    (((4 : ℚ) / 3) / ((9 / 8) ^ 2)) ^ 2 < 9 / 8

/-- c13 (1021c): 9 and 8 have no number between; doubled to 18 and 16 the middle 17 gives the
greater interval 18:17 and the lesser 17:16; so the sesquioctave (tone) has no equal division. -/
def c13 : Prop :=
  (¬ ∃ n : ℕ, 8 < n ∧ n < 9) ∧ 2 * 9 = 18 ∧ 2 * 8 = 16 ∧ (16 < 17 ∧ 17 < 18) ∧
    (17 : ℚ) / 16 < 18 / 17 ∧ ¬ ∃ q : ℚ, 0 < q ∧ q ^ 2 = 9 / 8

/-- c14 (1021f): fourth 288:216; 243:216 and 288:256 are tones; the residue 256:243; 32, 27 and 13
the excesses, 13 less than half of the former; so the fourth is two tones and the residue, not two
and a half tones. -/
def c14 : Prop :=
  (288 : ℚ) / 216 = 4 / 3 ∧ (243 : ℚ) / 216 = 9 / 8 ∧ (288 : ℚ) / 256 = 9 / 8 ∧
    288 - 256 = 32 ∧ 243 - 216 = 27 ∧ 256 - 243 = 13 ∧ 2 * 13 < 27 ∧
    (4 : ℚ) / 3 = (9 / 8) ^ 2 * (256 / 243) ∧ ((256 : ℚ) / 243) ^ 2 < 9 / 8

/-- c21 (1080B): the sections of a cone by planes parallel to the base are circles (disks). -/
def c21 : Prop :=
  ∀ (V c n : E3) (r s : ℝ), n ≠ 0 → 0 < r → inner ℝ (V - c) n ≠ 0 → 0 < s → s < 1 →
    ∃ (c' : E3) (r' : ℝ), 0 < r' ∧ inner ℝ (c' - c) n = s * inner ℝ (V - c) n ∧
      solidCone V c n r ∩ {x | inner ℝ (x - c) n = s * inner ℝ (V - c) n} =
        {x | inner ℝ (x - c) n = s * inner ℝ (V - c) n ∧ dist x c' ≤ r'}

/-- c22 (1080C): magnitudes not equal to one another are unequal to one another; and it is not
the case that they are not equal and yet not unequal. -/
def c22 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    (a ≠ b → a < b ∨ b < a) ∧ ¬ (a ≠ b ∧ ¬ (a < b ∨ b < a))

/-- c25 (923b): a sphere lit by a larger luminous sphere casts a shadow that is smaller than the
body (within its radius of the axis) and narrows to an end (bounded). -/
def c25 : Prop :=
  ∀ (c1 c2 : E3) (R r : ℝ), 0 < r → r < R → R + r < dist c1 c2 →
    (umbra c1 c2 R r).Nonempty ∧ Bornology.IsBounded (umbra c1 c2 R r) ∧
      ∀ x ∈ umbra c1 c2 R r, Metric.infDist x (line[ℝ, c1, c2] : Set E3) < r

/-- c38 (932e-f): the shadow of a smaller sphere lit by a larger spherical light is a cone
(apex `p`, half-angle `θ`, closed off by the body). The following clause on round boundaries in
eclipses is too vague to state ("περιφερεῖς"). -/
def c38 : Prop :=
  ∀ (c1 c2 : E3) (R r : ℝ), 0 < r → r < R → R + r < dist c1 c2 →
    ∃ (p : E3) (θ L : ℝ), 0 < θ ∧ θ < Real.pi / 2 ∧ 0 < L ∧
      umbra c1 c2 R r =
        {x | r < dist x c2 ∧ (x = p ∨ EuclideanGeometry.angle x p c2 ≤ θ) ∧ dist x p ≤ L}

/-- c41 (388a): unity added to an odd number makes it even, to an even number odd. -/
def c41 : Prop := ∀ n : ℕ, 0 < n → (Odd n → Even (n + 1)) ∧ (Even n → Odd (n + 1))

/-- c42 (388a): two is the beginning of the even, three of the odd (the unit being common to
both), and five is made from them, first from firsts. -/
def c42 : Prop :=
  IsLeast {n : ℕ | 2 ≤ n ∧ Even n} 2 ∧ IsLeast {n : ℕ | 2 ≤ n ∧ Odd n} 3 ∧ 2 + 3 = 5

/-- c43 (388b): even and odd combined never give an even number but always an odd one. -/
def c43 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Even a → Odd b → ¬ Even (a + b) ∧ Odd (a + b)

/-- c44 (388b): no even added to an even yields an odd. -/
def c44 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → Even a → Even b → ¬ Odd (a + b)

/-- c45 (388c): odds added to odds produce evens. -/
def c45 : Prop := ∀ a b : ℕ, Odd a → Odd b → Even (a + b)

/-- c46 (388c-d): of the numbers (up to ten), only five and six, multiplied by themselves, end in
themselves: 6·6 = 36, 5·5 = 25. With the unit counted (R2) this is false, since 1·1 = 1. -/
def c46 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 9 → (n * n % 10 = n ↔ n = 5 ∨ n = 6)) ∧ 6 * 6 = 36 ∧ 5 * 5 = 25

/-- c47 (388d-e): five added to itself repeatedly makes alternately itself (ends in 5) or the
decad (ends in 0), without end. -/
def c47 : Prop := ∀ k : ℕ, 1 ≤ k → 5 * k % 10 = if k % 2 = 1 then 5 else 0

/-- c49 (391a): five comes from the unit and four, the first square; and if the unit is a square,
from the first two squares. -/
def c49 : Prop :=
  1 + 4 = 5 ∧ IsLeast {n : ℕ | 1 < n ∧ IsSquare n} 4 ∧
    (IsSquare 1 → IsLeast {n : ℕ | 0 < n ∧ IsSquare n} 1 ∧
      IsLeast {n : ℕ | 1 < n ∧ IsSquare n} 4 ∧ 1 + 4 = 5)

/-- c50 (426f): five is neither triangular nor square, neither perfect nor cubic. -/
def c50 : Prop :=
  ¬ Triangular 5 ∧ ¬ IsSquare 5 ∧ (∑ i ∈ Nat.properDivisors 5, i) ≠ 5 ∧ ¬ ∃ k : ℕ, 5 = k ^ 3

end OldestOpen.Listed.r3u37.Blind
