import Mathlib
import OldestOpen.Euclid.Basic

/-!
Blind statements for unit r1u01 (statements only, no proofs).

Conventions:
* A problem that asks for unknowns from given data (with no answer written) is stated as the
  existence of a positive solution of its conditions; where an answer is recorded, as
  "the conditions hold exactly for the recorded answer".
* Babylonian metrology: 1 iku = 100 sar (square ninda); 1 bur = 1800 sar, 1 eše = 600 sar;
  1 ninda = 12 cubits; a volume (in volume-sar) is area (sar) times depth in cubits;
  1 mina = 60 shekels; 1 ban2 = 10 sila.
* Sexagesimal numbers with no absolute place (TMS 6) are read in floating notation:
  digits N stand for N * 60^e for some integer e.
* "Regular" (has a reciprocal, igi) means of the form 2^a 3^b 5^c.
* Triangles of Str 364: the upper width sits on top, the apex at the bottom, a dividing line is
  parallel to the upper width, and lengths are measured perpendicular to it; c18's "8" is 8,00.
-/

namespace OldestOpen.Listed.r1u01.Blind

open OldestOpen.Euclid

/-- n has a finite sexagesimal reciprocal. -/
def Regular (n : ℕ) : Prop := ∃ a b c : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c

/-- DPA 39: rectangle of length 4,03 ninda and area 1 iku; its front is to be found. -/
def c01 : Prop := ∃ w : ℚ, 0 < w ∧ 243 * w = 100

/-- ITT 4 7375: these numbers are entered "igi nu". -/
def c06 : Prop :=
  ∀ n ∈ ([7, 11, 13, 14, 17, 19, 21, 22, 23, 26, 28, 29, 31, 33, 34, 35, 37, 38, 39, 41, 42,
    43, 44, 46, 47, 49, 51, 52, 53, 55, 56, 57, 58, 59] : List ℕ), ¬ Regular n

/-- HS 201: these numbers are entered "igi nu". -/
def c07 : Prop :=
  ∀ n ∈ ([7, 11, 13, 14, 17, 19, 21, 22, 23, 26, 28, 29, 31] : List ℕ), ¬ Regular n

/-- Ist Ni 374: these numbers are entered "nu". -/
def c08 : Prop :=
  ∀ n ∈ ([7, 11, 13, 14, 17, 19, 21, 22, 23, 26, 28, 29, 31, 33, 34, 35, 37, 38, 39, 41, 42,
    43, 44, 46, 47, 49, 51, 52, 53, 55, 56, 57, 58, 59] : List ℕ), ¬ Regular n

/-- RMP 61B: two-thirds of 1/n is (1/n doubled-denominator) plus (1/n six-times-denominator),
for any aliquot part. -/
def c09 : Prop := ∀ n : ℕ, 0 < n → (2 / 3 : ℚ) * (1 / n) = 1 / (2 * n) + 1 / (6 * n)

/-- RMP 64: shares in arithmetic progression with common difference d; the largest share is the
mean share plus half the difference times (number of men less one). -/
def c10 : Prop :=
  ∀ (n : ℕ) (a d : ℚ), 1 ≤ n →
    a = (∑ k ∈ Finset.range n, (a - k * d)) / n + (n - 1) * (d / 2)

/-- RMP 50: area of a circle of diameter d is (d - d/9)^2. -/
def c11 : Prop := ∀ d : ℝ, 0 < d → Real.pi * (d / 2) ^ 2 = (d - d / 9) ^ 2

/-- Db2-146: diagonal of a rectangle = sqrt(length^2 + width^2). -/
def c12 : Prop :=
  ∀ A B C : Pt, EuclideanGeometry.angle A B C = Real.pi / 2 →
    dist A C = Real.sqrt (dist A B ^ 2 + dist B C ^ 2)

/-- Harmal: circle constant 0;05 (area = 0;05 times circumference squared). -/
def c13 : Prop := ∀ r : ℝ, 0 < r → Real.pi * r ^ 2 = (5 / 60) * (2 * Real.pi * r) ^ 2

/-- Harmal: diameter of a circle constant 0;20 (diameter = 0;20 times circumference). -/
def c14 : Prop := ∀ r : ℝ, 0 < r → 2 * r = (20 / 60) * (2 * Real.pi * r)

/-- Harmal: "diagonal" (height) of an (equilateral) triangle constant 0;52,30 times the side. -/
def c15 : Prop :=
  ∀ s : ℝ, 0 < s → Real.sqrt (s ^ 2 - (s / 2) ^ 2) = (52 / 60 + 30 / 3600) * s

/-- Str 364: triangle, area 1 bur 2 eše = 3000 sar; 33;20 down from the upper width the
dividing line is 40; length and upper width are to be found. -/
def c16 : Prop :=
  ∃ L w : ℝ, 0 < L ∧ 0 < w ∧ w * L / 2 = 3000 ∧ 100 / 3 < L ∧ w * (L - 100 / 3) / L = 40

/-- Str 364: triangle with 2 strips, upper width 30, lower area 4,30; lower length exceeds
upper length by 10. -/
def c17 : Prop :=
  ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧ L₂ = L₁ + 10 ∧ (30 * L₂ / (L₁ + L₂)) * L₂ / 2 = 270

/-- Str 364: triangle with 2 strips, upper width 30, upper area 8,00; lower length exceeds
upper length by 10. -/
def c18 : Prop :=
  ∃ L₁ L₂ : ℝ, 0 < L₁ ∧ 0 < L₂ ∧ L₂ = L₁ + 10 ∧
    (30 + 30 * L₂ / (L₁ + L₂)) / 2 * L₁ = 480

/-- AO 8862: length times width is the area, length plus width equals the area, and length,
width and area together are 9. -/
def c19 : Prop :=
  ∃ l w A : ℚ, 0 < l ∧ 0 < w ∧ l * w = A ∧ l + w = A ∧ l + w + A = 9

/-- `ishchali-im-31247-s7`, the independent statement. -/
def c20 : Prop :=
  ∀ L w : ℚ, (0 < L ∧ w = 2 / 3 * L ∧ L * w + (1 / 3) * (L * w) = 800) ↔ (L = 30 ∧ w = 20)

/-- `ishchali-im-31247-s8`, the independent statement. -/
def c21 : Prop :=
  ∀ L w : ℚ, (w = 2 / 3 * L ∧ L + w = 50) ↔ (L = 30 ∧ w = 20)

/-- `diyala-im-31210-s6`, the independent statement. -/
def c22 : Prop :=
  ∃ a d : ℚ, (∀ k : ℕ, k < 10 → 0 < a - k * d) ∧
    ∑ k ∈ Finset.range 10, (a - k * d) = 100 ∧ a + (a - d) + (a - 2 * d) = 46 + 48 / 60

/-- YBC 4657: area plus volume 52;30, depth 1/2 ninda, length plus width 6 1/2 ninda. -/
def c30 : Prop :=
  ∃ l w : ℚ, 0 < l ∧ 0 < w ∧ l * w + l * w * (12 * (1 / 2)) = 105 / 2 ∧ l + w = 13 / 2

/-- YBC 4657: area plus volume 52;30, depth 1/2 ninda, length exceeds width by 3 1/2 ninda. -/
def c31 : Prop :=
  ∃ l w : ℚ, 0 < l ∧ 0 < w ∧ l * w + l * w * (12 * (1 / 2)) = 105 / 2 ∧ l - w = 7 / 2

/-- YBC 4698: 3 sila of first-quality oil and 12 sila of common oil per shekel; 1 shekel spent
buying equal amounts of both. -/
def c33 : Prop := ∃ q : ℚ, 0 < q ∧ q / 3 + q / 12 = 1

/-- TMS 2: area of a regular heptagon = 4 s^2 less a twelfth of it. -/
def c34 : Prop :=
  ∀ s : ℝ, 0 < s → 7 / 4 * s ^ 2 / Real.tan (Real.pi / 7) = 4 * s ^ 2 - 4 * s ^ 2 / 12

/-- TMS 2: heptagon of side 0;30 has radius 0;35. -/
def c35 : Prop := (1 / 2 : ℝ) / (2 * Real.sin (Real.pi / 7)) = 35 / 60

/-- TMS 6 pattern: area of the square plus k sides is the floating number N; what is the side. -/
def tms6 (k : ℚ) (N : ℕ) : Prop :=
  ∃ (e : ℤ) (x : ℚ), 0 < x ∧ x ^ 2 + k * x = N * (60 : ℚ) ^ e

def c36 : Prop := tms6 1 45
def c37 : Prop := tms6 2 (1 * 60 + 15)
def c38 : Prop := tms6 3 (1 * 60 + 45)
def c39 : Prop := tms6 4 (2 * 60 + 15)
def c40 : Prop := tms6 (2 / 3) 35
def c41 : Prop := tms6 (1 / 2) 30
def c42 : Prop := tms6 (1 / 3) 25
def c43 : Prop := tms6 (1 / 4) (22 * 60 + 30)
def c44 : Prop := tms6 (1 / 3 * (1 / 4)) (17 * 60 + 30)
def c45 : Prop := tms6 (1 / 7) (25 * 60 + 25)
def c46 : Prop := tms6 (2 / 7) (30 * 60 + 25)
def c47 : Prop := tms6 (1 / 7 * (1 / 7)) ((16 * 60 + 45) * 60 + 25)
def c48 : Prop := tms6 (2 * (1 / 7 * (1 / 7))) ((16 * 60 + 50) * 60 + 25)
def c49 : Prop := tms6 (1 / 11) (55 * 60 + 25)
def c50 : Prop := tms6 (1 / 11 * (1 / 11)) (((1 * 60 + 41) * 60 + 45) * 60 + 25)

end OldestOpen.Listed.r1u01.Blind
