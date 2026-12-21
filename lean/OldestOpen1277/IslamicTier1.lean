import Mathlib

/-!
# Islamic Classical & Postclassical Tier 1 Sources (c. 820–1277 CE)

Formal statements and verified resolutions for Wave 3A Islamic mathematical sources in
`survey-100-1277/problems/`:

1. **Muḥammad ibn Mūsā al-Khwārizmī, *al-Kitāb al-mukhtaṣar fī ḥisāb al-jabr wa-l-muqābala* (c. 820 CE)**
   — all 6 canonical linear/quadratic equation types (`KhwarizmiType1`–`KhwarizmiType6`),
   all 6 "Six Problems" (`KhwarizmiSixProblems01`–`KhwarizmiSixProblems06`),
   and 6 classic division-of-ten worked problems (`KhwarizmiDiv10*`).
2. **Ibn al-Haytham, *Maqāla fī masʾala ʿadadiyya* (c. 1000–1038 CE)**
   — Wilson's theorem criterion (`IbnAlHaythamWilson`), canonical and minimal solutions for `p = 7`
   (`721` and `301`), the complete infinite family `301 + 420t`, and his general prime construction.
3. **Ibn al-Haytham, *Qawl fī masʾala ʿadadiyya mujassama* (c. 1000–1040 CE)**
   — unique positive real solution to `x³ + x = k`, his continued-proportion reduction,
   his hyperbola–parabola intersection theorem, and rational/irrational instances.
4. **Abū al-Qāsim al-Anṭākī, *Fī al-awfāq* (c. 970–987 CE)**
   — 3×3 magic square (sum 15), 5×5 bordered magic square (sum 65, inner 3×3 sum 39),
   impossibility of 2×2 magic squares, and 4×4 magic square (sum 34).
5. **Abū al-Wafāʾ al-Būzjānī, *Fī tartīb al-ʿadad al-wafq fī al-murabbaʿāt* (c. 970–998 CE)**
   — general magic constant formula `2·Mₙ = n(n² + 1)` and bordered subsquare sums,
   3×3 structural theorem (sum 15, center 5, even corners), 4×4 magic square (sum 34),
   and 5×5 magic square by displacement (sum 65).
6. **Ibn al-Khawwām al-Baghdādī, *al-Fawāʾid al-Bahāʾiyya* (1277 CE)**
   — 7 resolved entries from the closing 33-problem chapter (including #1 via self-contained
   Fermat infinite descent, #3 via FLT `n = 4`, #9, #16 mod 7, #19 `x = 34/15`, #20 `x = 3`,
   #24 via FLT `n = 3`), plus the 2 flagship `contested` (`open`) classification statements
   #26 (`IbnAlKhawwam26CubeAndSquare`) and #27 (`IbnAlKhawwam27TwoCubes`).

Every resolution is proved without `sorry`, `native_decide`, `push_neg`, or custom axioms.
-/

namespace OldestOpen1277.IslamicTier1

/-! ==========================================================================
## 1. al-Khwārizmī, *al-Jabr wa-l-Muqābala* (c. 820 CE)
========================================================================== -/

/-- **khwarizmi-type1-squares-eq-roots** (OpenITI pp. 16–17; Rosen pp. 5–6).
Canonical Type 1: squares equal to roots (`a·x² = b·x`, with worked examples `x² = 5x`,
`(1/3)x² = 4x`, `5x² = 10x`). -/
def KhwarizmiType1SquaresEqRoots : Prop :=
  (∀ a b x : ℝ, 0 < a → 0 < b → 0 < x → (a * x ^ 2 = b * x ↔ x = b / a)) ∧
  ((5 : ℝ) ^ 2 = 5 * 5) ∧
  ((1 / 3 : ℝ) * 12 ^ 2 = 4 * 12) ∧
  ((5 : ℝ) * 2 ^ 2 = 10 * 2)

theorem KhwarizmiType1SquaresEqRoots_true : KhwarizmiType1SquaresEqRoots := by
  refine ⟨fun a b x ha _ hx => ?_, by norm_num, by norm_num, by norm_num⟩
  constructor
  · intro h
    have h1 : a * x = b := mul_right_cancel₀ hx.ne' (by linarith)
    field_simp [ha.ne']
    linarith
  · intro h
    rw [h]
    field_simp [ha.ne']

/-- **khwarizmi-type2-squares-eq-number** (OpenITI p. 17; Rosen p. 6).
Canonical Type 2: squares equal to number (`a·x² = c`, with worked examples `x² = 9`,
`5x² = 80`, `(1/2)x² = 18`). -/
def KhwarizmiType2SquaresEqNumber : Prop :=
  (∀ a c x : ℝ, 0 < a → 0 < c → 0 < x → (a * x ^ 2 = c ↔ x = Real.sqrt (c / a))) ∧
  ((3 : ℝ) ^ 2 = 9) ∧
  ((5 : ℝ) * 4 ^ 2 = 80) ∧
  ((1 / 2 : ℝ) * 6 ^ 2 = 18)

theorem KhwarizmiType2SquaresEqNumber_true : KhwarizmiType2SquaresEqNumber := by
  refine ⟨fun a c x ha hc hx => ?_, by norm_num, by norm_num, by norm_num⟩
  constructor
  · intro h
    have h1 : x ^ 2 = c / a := by
      field_simp [ha.ne']
      linarith
    rw [← h1, Real.sqrt_sq hx.le]
  · intro h
    rw [h, Real.sq_sqrt (div_nonneg hc.le ha.le)]
    field_simp [ha.ne']

/-- **khwarizmi-type3-roots-eq-number** (OpenITI p. 17; Rosen p. 7).
Canonical Type 3: roots equal to number (`b·x = c`, with worked examples `x = 3`,
`4x = 20`, `(1/2)x = 10`). -/
def KhwarizmiType3RootsEqNumber : Prop :=
  (∀ b c x : ℝ, 0 < b → 0 < c → (b * x = c ↔ x = c / b)) ∧
  ((1 : ℝ) * 3 = 3) ∧
  ((4 : ℝ) * 5 = 20) ∧
  ((1 / 2 : ℝ) * 20 = 10)

theorem KhwarizmiType3RootsEqNumber_true : KhwarizmiType3RootsEqNumber := by
  refine ⟨fun b c x hb _ => ?_, by norm_num, by norm_num, by norm_num⟩
  constructor
  · intro h
    field_simp [hb.ne']
    linarith
  · intro h
    rw [h]
    field_simp [hb.ne']

/-- **khwarizmi-type4-squares-roots-eq-number** (OpenITI pp. 17–19; Rosen pp. 8–10).
Canonical Type 4: squares and roots equal to number (`x² + bx = c`, with classic worked
examples `x² + 10x = 39 ⇒ x = 3`, `2x² + 10x = 48 ⇒ x = 3`, `(1/2)x² + 5x = 28 ⇒ x = 4`). -/
def KhwarizmiType4SquaresRootsEqNumber : Prop :=
  (∀ b c x : ℝ, 0 < b → 0 < c → 0 < x →
    (x ^ 2 + b * x = c ↔ x = Real.sqrt ((b / 2) ^ 2 + c) - b / 2)) ∧
  (∀ x : ℝ, 0 < x → (x ^ 2 + 10 * x = 39 ↔ x = 3)) ∧
  (∀ x : ℝ, 0 < x → (2 * x ^ 2 + 10 * x = 48 ↔ x = 3)) ∧
  (∀ x : ℝ, 0 < x → ((1 / 2 : ℝ) * x ^ 2 + 5 * x = 28 ↔ x = 4))

theorem KhwarizmiType4SquaresRootsEqNumber_true : KhwarizmiType4SquaresRootsEqNumber := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c x hb hc hx
    constructor
    · intro h
      have hsq : (x + b / 2) ^ 2 = (b / 2) ^ 2 + c := by linarith
      have hrt : Real.sqrt ((b / 2) ^ 2 + c) = x + b / 2 := by
        rw [← hsq, Real.sqrt_sq (by linarith)]
      linarith
    · intro h
      have hnn : 0 ≤ (b / 2) ^ 2 + c := by positivity
      have hsq : (Real.sqrt ((b / 2) ^ 2 + c)) ^ 2 = (b / 2) ^ 2 + c := Real.sq_sqrt hnn
      rw [h]
      nlinarith
  · intro x hx
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num
  · intro x hx
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num
  · intro x hx
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num

/-- **khwarizmi-type5-squares-number-eq-roots** (OpenITI pp. 19–20; Rosen pp. 11–12).
Canonical Type 5: squares and number equal to roots (`x² + c = bx`), including al-Khwārizmī's
exact three-case discriminant classification (`(b/2)² < c` impossible, `(b/2)² = c` unique root
`b/2`, `(b/2)² > c` two roots `b/2 ± √((b/2)² - c)`) and worked example `x² + 21 = 10x ⇒ x ∈ {3, 7}`. -/
def KhwarizmiType5SquaresNumberEqRoots : Prop :=
  (∀ b c : ℝ, 0 < b → 0 < c → (b / 2) ^ 2 < c → ¬ ∃ x : ℝ, x ^ 2 + c = b * x) ∧
  (∀ b c x : ℝ, 0 < b → 0 < c → (b / 2) ^ 2 = c → (x ^ 2 + c = b * x ↔ x = b / 2)) ∧
  (∀ b c x : ℝ, 0 < b → 0 < c → c < (b / 2) ^ 2 →
    (x ^ 2 + c = b * x ↔
      x = b / 2 - Real.sqrt ((b / 2) ^ 2 - c) ∨ x = b / 2 + Real.sqrt ((b / 2) ^ 2 - c))) ∧
  (∀ x : ℝ, x ^ 2 + 21 = 10 * x ↔ x = 3 ∨ x = 7)

theorem KhwarizmiType5SquaresNumberEqRoots_true : KhwarizmiType5SquaresNumberEqRoots := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c _ _ hlt ⟨x, hx⟩
    nlinarith [sq_nonneg (x - b / 2)]
  · intro b c x _ _ heq
    constructor
    · intro h
      have hsq : (x - b / 2) ^ 2 = 0 := by linarith
      nlinarith
    · intro h
      rw [h]
      linarith
  · intro b c x _ _ hlt
    have hnn : 0 ≤ (b / 2) ^ 2 - c := by linarith
    have hsq : (Real.sqrt ((b / 2) ^ 2 - c)) ^ 2 = (b / 2) ^ 2 - c := Real.sq_sqrt hnn
    constructor
    · intro h
      have hfac :
          (x - (b / 2 - Real.sqrt ((b / 2) ^ 2 - c))) *
            (x - (b / 2 + Real.sqrt ((b / 2) ^ 2 - c))) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> nlinarith
  · intro x
    constructor
    · intro h
      have hfac : (x - 3) * (x - 7) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> norm_num

/-- **khwarizmi-type6-roots-number-eq-squares** (OpenITI p. 20; Rosen p. 12).
Canonical Type 6: roots and number equal to squares (`bx + c = x²`, with classic worked
example `3x + 4 = x² ⇒ x = 4`). -/
def KhwarizmiType6RootsNumberEqSquares : Prop :=
  (∀ b c x : ℝ, 0 < b → 0 < c → 0 < x →
    (b * x + c = x ^ 2 ↔ x = b / 2 + Real.sqrt ((b / 2) ^ 2 + c))) ∧
  (∀ x : ℝ, 0 < x → (3 * x + 4 = x ^ 2 ↔ x = 4))

theorem KhwarizmiType6RootsNumberEqSquares_true : KhwarizmiType6RootsNumberEqSquares := by
  refine ⟨?_, ?_⟩
  · intro b c x hb hc hx
    have hnn : 0 ≤ (b / 2) ^ 2 + c := by positivity
    have hsq : (Real.sqrt ((b / 2) ^ 2 + c)) ^ 2 = (b / 2) ^ 2 + c := Real.sq_sqrt hnn
    have hs_nonneg : 0 ≤ Real.sqrt ((b / 2) ^ 2 + c) := Real.sqrt_nonneg _
    have hs_gt : b / 2 < Real.sqrt ((b / 2) ^ 2 + c) := by nlinarith
    constructor
    · intro h
      have hfac :
          (x - (b / 2 + Real.sqrt ((b / 2) ^ 2 + c))) *
            (x - (b / 2 - Real.sqrt ((b / 2) ^ 2 + c))) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · intro h
      rw [h]
      nlinarith
  · intro x hx
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num

/-- **khwarizmi-six-problems-01** (Six Problems #1, OpenITI pp. 33–34; Rosen pp. 35–36).
Divide 10 into two parts so that the square of one equals four times their product: `x = 8`, `10 - x = 2`. -/
def KhwarizmiSixProblems01 : Prop :=
  ∀ x : ℚ, 0 < x → x < 10 → (x ^ 2 = 4 * (x * (10 - x)) ↔ x = 8)

theorem KhwarizmiSixProblems01_true : KhwarizmiSixProblems01 := by
  intro x hx _
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-six-problems-02** (Six Problems #2, OpenITI pp. 34–35; Rosen pp. 36–37).
Divide 10 into two parts so that `10² = (2 + 7/9)·x²` (and `10² = (6 + 1/4)·(10 - x)²`): `x = 6`, `10 - x = 4`. -/
def KhwarizmiSixProblems02 : Prop :=
  (∀ x : ℚ, 0 < x → x < 10 → ((10 : ℚ) ^ 2 = (2 + 7 / 9) * x ^ 2 ↔ x = 6)) ∧
  ((10 : ℚ) ^ 2 = (6 + 1 / 4) * (10 - 6) ^ 2)

theorem KhwarizmiSixProblems02_true : KhwarizmiSixProblems02 := by
  refine ⟨fun x hx _ => ?_, by norm_num⟩
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-six-problems-03** (Six Problems #3, OpenITI p. 35; Rosen p. 37).
Divide 10 into two parts so that dividing one by the other yields 4: `x = 2`, `10 - x = 8`. -/
def KhwarizmiSixProblems03 : Prop :=
  ∀ x : ℚ, 0 < x → x < 10 → ((10 - x) / x = 4 ↔ x = 2)

theorem KhwarizmiSixProblems03_true : KhwarizmiSixProblems03 := by
  intro x hx _
  constructor
  · intro h
    have h1 : 10 - x = 4 * x := by
      field_simp [hx.ne'] at h
      linarith
    linarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-six-problems-04** (Six Problems #4, OpenITI pp. 35–36; Rosen pp. 37–38).
Find a quantity `x > 0` such that `((1/3)x + 1)·((1/4)x + 1) = 20`: `x = 12`. -/
def KhwarizmiSixProblems04 : Prop :=
  ∀ x : ℚ, 0 < x → ((x / 3 + 1) * (x / 4 + 1) = 20 ↔ x = 12)

theorem KhwarizmiSixProblems04_true : KhwarizmiSixProblems04 := by
  intro x hx
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-six-problems-05** (Six Problems #5, OpenITI pp. 36–37; Rosen pp. 38–39).
Divide 10 into two parts whose squares sum to 58: `x ∈ {3, 7}`. -/
def KhwarizmiSixProblems05 : Prop :=
  ∀ x : ℚ, 0 < x → x < 10 → (x ^ 2 + (10 - x) ^ 2 = 58 ↔ x = 3 ∨ x = 7)

theorem KhwarizmiSixProblems05_true : KhwarizmiSixProblems05 := by
  intro x _ _
  constructor
  · intro h
    have hfac : (x - 3) * (x - 7) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- **khwarizmi-six-problems-06** (Six Problems #6, OpenITI p. 37; Rosen p. 39).
Find a quantity `x > 0` such that `(x / 3) * (x / 4) = x + 24`: `x = 24`. -/
def KhwarizmiSixProblems06 : Prop :=
  ∀ x : ℚ, 0 < x → ((x / 3) * (x / 4) = x + 24 ↔ x = 24)

theorem KhwarizmiSixProblems06_true : KhwarizmiSixProblems06 := by
  intro x hx
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-div10-product-21** (Miscellaneous Problems #1, OpenITI pp. 37–38; Rosen p. 40).
Divide 10 into two parts whose product is 21: `x ∈ {3, 7}`. -/
def KhwarizmiDiv10Product21 : Prop :=
  ∀ x : ℚ, x * (10 - x) = 21 ↔ x = 3 ∨ x = 7

theorem KhwarizmiDiv10Product21_true : KhwarizmiDiv10Product21 := by
  intro x
  constructor
  · intro h
    have hfac : (x - 3) * (x - 7) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- **khwarizmi-div10-diff-squares-40** (Miscellaneous Problems #2, OpenITI p. 38; Rosen p. 40).
Divide 10 into two parts such that the difference of their squares is 40: `x = 3`, `10 - x = 7`. -/
def KhwarizmiDiv10DiffSquares40 : Prop :=
  ∀ x : ℚ, (10 - x) ^ 2 - x ^ 2 = 40 ↔ x = 3

theorem KhwarizmiDiv10DiffSquares40_true : KhwarizmiDiv10DiffSquares40 := by
  intro x
  constructor
  · intro h; linarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-div10-sum-squares-plus-diff-54** (Miscellaneous Problems #3, OpenITI pp. 38–39; Rosen p. 41).
Divide 10 into two parts `x < 10 - x` such that `x² + (10 - x)² + ((10 - x) - x) = 54`: `x = 4`, `10 - x = 6`. -/
def KhwarizmiDiv10SumSquaresPlusDiff54 : Prop :=
  ∀ x : ℚ, 0 < x → x < 5 → (x ^ 2 + (10 - x) ^ 2 + ((10 - x) - x) = 54 ↔ x = 4)

theorem KhwarizmiDiv10SumSquaresPlusDiff54_true : KhwarizmiDiv10SumSquaresPlusDiff54 := by
  intro x _ hx5
  constructor
  · intro h
    have hfac : (x - 4) * (x - 7) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-div10-sum-quotients-2-1-6** (Miscellaneous Problems #4, OpenITI pp. 39–40; Rosen pp. 41–43).
Divide 10 into two parts such that `x/(10-x) + (10-x)/x = 2 + 1/6`: `x ∈ {4, 6}`, together with
al-Khwārizmī's general reciprocal-quotient identity `(a/b)·(b/a) = 1`. -/
def KhwarizmiDiv10SumQuotients : Prop :=
  (∀ x : ℚ, 0 < x → x < 10 → (x / (10 - x) + (10 - x) / x = 2 + 1 / 6 ↔ x = 4 ∨ x = 6)) ∧
  (∀ a b : ℚ, a ≠ 0 → b ≠ 0 → (a / b) * (b / a) = 1)

theorem KhwarizmiDiv10SumQuotients_true : KhwarizmiDiv10SumQuotients := by
  refine ⟨?_, ?_⟩
  · intro x hx hx10
    have h10x : 10 - x ≠ 0 := by linarith
    constructor
    · intro h
      have hclear : 6 * (x ^ 2 + (10 - x) ^ 2) = 13 * (x * (10 - x)) := by
        field_simp [hx.ne', h10x] at h
        linarith
      have hfac : (x - 4) * (x - 6) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> norm_num
  · intro a b ha hb
    field_simp [ha, hb]

/-- **khwarizmi-div10-five-times-quotient-50** (Miscellaneous Problems #5, OpenITI pp. 40–41; Rosen pp. 43–44).
Divide 10 into two parts such that `5x + (1/2)·(5x/(10-x)) = 50`: `x = 8`, `10 - x = 2`. -/
def KhwarizmiDiv10FiveTimesQuotient50 : Prop :=
  ∀ x : ℚ, 0 < x → x < 10 → (5 * x + ((5 * x) / (10 - x)) / 2 = 50 ↔ x = 8)

theorem KhwarizmiDiv10FiveTimesQuotient50_true : KhwarizmiDiv10FiveTimesQuotient50 := by
  intro x _ hx10
  have h10x : 10 - x ≠ 0 := by linarith
  constructor
  · intro h
    have hclear : 10 * x * (10 - x) + 5 * x = 100 * (10 - x) := by
      field_simp [h10x] at h
      linarith
    have hfac : (x - 8) * (2 * x - 25) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · intro h; rw [h]; norm_num

/-- **khwarizmi-div10-square-eq-81-other** (Miscellaneous Problems #6, OpenITI pp. 41–42; Rosen pp. 44–45).
Divide 10 into two parts such that `(10 - x)² = 81·x`: `x = 1`, `10 - x = 9`. -/
def KhwarizmiDiv10SquareEq81Other : Prop :=
  ∀ x : ℚ, 0 < x → x < 10 → ((10 - x) ^ 2 = 81 * x ↔ x = 1)

theorem KhwarizmiDiv10SquareEq81Other_true : KhwarizmiDiv10SquareEq81Other := by
  intro x _ hx10
  constructor
  · intro h
    have hfac : (x - 1) * (x - 100) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · intro h; rw [h]; norm_num


/-! ==========================================================================
## 2. Ibn al-Haytham, *Maqāla fī masʾala ʿadadiyya* (c. 1000–1038 CE)
========================================================================== -/

/-- **ibn-al-haytham-wilson-theorem** (Rashed 1980, Arabic p. 318, trans. p. 320).
Ibn al-Haytham's Wilson's theorem criterion: for every prime `p`, `p ∣ (p - 1)! + 1`,
and `(p - 1)! + 1 ≡ 1 (mod k)` for every `2 ≤ k ≤ p - 1`. -/
def IbnAlHaythamWilson : Prop :=
  ∀ p : ℕ, p.Prime →
    p ∣ (Nat.factorial (p - 1) + 1) ∧
    ∀ k : ℕ, 2 ≤ k → k ≤ p - 1 → (Nat.factorial (p - 1) + 1) % k = 1

theorem IbnAlHaythamWilson_true : IbnAlHaythamWilson := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · have hw : ((Nat.factorial (p - 1) : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
    have hzero : ((Nat.factorial (p - 1) + 1 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [hw]
      ring
    exact (ZMod.natCast_eq_zero_iff (Nat.factorial (p - 1) + 1) p).mp hzero
  · intro k hk2 hkp
    rcases Nat.dvd_factorial (by omega) hkp with ⟨q, hq⟩
    rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- **ibn-al-haytham-congruence-p7-canonical** (Rashed 1980, Arabic p. 317, trans. p. 316).
Ibn al-Haytham's canonical (Wilson) solution for `p = 7`: `6! + 1 = 721` is divisible by 7
and leaves remainder 1 upon division by 2, 3, 4, 5, and 6. -/
def IbnAlHaythamCongruenceP7Canonical : Prop :=
  Nat.factorial 6 + 1 = 721 ∧
  7 ∣ 721 ∧
  ∀ k : ℕ, 2 ≤ k → k ≤ 6 → 721 % k = 1

theorem IbnAlHaythamCongruenceP7Canonical_true : IbnAlHaythamCongruenceP7Canonical := by
  refine ⟨by norm_num [Nat.factorial], ⟨103, by norm_num⟩, ?_⟩
  intro k hk2 hk6
  interval_cases k <;> norm_num

/-- **ibn-al-haytham-congruence-p7-minimal** (Rashed 1980, Arabic pp. 317–318, trans. pp. 316, 319).
Ibn al-Haytham's second method for `p = 7` via `lcm(2,3,4,5,6) = 60`: `301 = 5·60 + 1` is the
smallest positive integer divisible by 7 that leaves remainder 1 upon division by 2, 3, 4, 5, and 6. -/
def IbnAlHaythamCongruenceP7Minimal : Prop :=
  (7 ∣ 301 ∧ ∀ k : ℕ, 2 ≤ k → k ≤ 6 → 301 % k = 1) ∧
  ∀ n : ℕ, 0 < n → 7 ∣ n → (∀ k : ℕ, 2 ≤ k → k ≤ 6 → n % k = 1) → 301 ≤ n

theorem IbnAlHaythamCongruenceP7Minimal_true : IbnAlHaythamCongruenceP7Minimal := by
  refine ⟨⟨⟨43, by norm_num⟩, ?_⟩, ?_⟩
  · intro k hk2 hk6
    interval_cases k <;> norm_num
  · intro n _ h7 hrem
    have h2 := hrem 2 (by omega) (by omega)
    have h3 := hrem 3 (by omega) (by omega)
    have h4 := hrem 4 (by omega) (by omega)
    have h5 := hrem 5 (by omega) (by omega)
    rcases h7 with ⟨q, hq⟩
    omega

/-- **ibn-al-haytham-congruence-p7-infinite-family** (Rashed 1980, Arabic p. 318, trans. pp. 319–320).
Complete infinite arithmetic progression of solutions for `p = 7`: `n = 60(5 + 7t) + 1 = 301 + 420t`,
generating Ibn al-Haytham's explicit sequence `301, 721, 1141, 1561, ...`. -/
def IbnAlHaythamCongruenceP7InfiniteFamily : Prop :=
  (∀ t : ℕ, let n := 60 * (5 + 7 * t) + 1
    7 ∣ n ∧ ∀ k : ℕ, 2 ≤ k → k ≤ 6 → n % k = 1) ∧
  (∀ n : ℕ, 0 < n → 7 ∣ n → (∀ k : ℕ, 2 ≤ k → k ≤ 6 → n % k = 1) →
    ∃ t : ℕ, n = 60 * (5 + 7 * t) + 1) ∧
  (60 * 5 + 1 = 301 ∧ 60 * 12 + 1 = 721 ∧ 60 * 19 + 1 = 1141 ∧ 60 * 26 + 1 = 1561)

theorem IbnAlHaythamCongruenceP7InfiniteFamily_true : IbnAlHaythamCongruenceP7InfiniteFamily := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro t
    dsimp only
    refine ⟨⟨43 + 60 * t, by ring⟩, ?_⟩
    intro k hk2 hk6
    interval_cases k <;> omega
  · intro n _ h7 hrem
    have h3 := hrem 3 (by omega) (by omega)
    have h4 := hrem 4 (by omega) (by omega)
    have h5 := hrem 5 (by omega) (by omega)
    rcases h7 with ⟨q, hq⟩
    refine ⟨(n - 301) / 420, ?_⟩
    omega

/-- **ibn-al-haytham-congruence-general-prime** (Rashed 1980, Arabic pp. 318–319, trans. pp. 320–321).
General second method for any prime `p`: letting `m = lcm(2, ..., p - 1)`, `m` is coprime to `p`
and there exists `h₀ < p` such that every `n = m·(h₀ + t·p) + 1` (`t ∈ ℕ`) is divisible by `p`
and leaves remainder 1 upon division by every `2 ≤ k ≤ p - 1`. -/
def IbnAlHaythamCongruenceGeneralPrime : Prop :=
  ∀ p : ℕ, p.Prime →
    let m := (Finset.Icc 2 (p - 1)).lcm id
    Nat.Coprime m p ∧
    ∃ h₀ : ℕ, h₀ < p ∧
      ∀ t : ℕ, let n := m * (h₀ + t * p) + 1
        p ∣ n ∧ ∀ k : ℕ, 2 ≤ k → k ≤ p - 1 → n % k = 1

theorem IbnAlHaythamCongruenceGeneralPrime_true : IbnAlHaythamCongruenceGeneralPrime := by
  intro p hp
  dsimp only
  set m := (Finset.Icc 2 (p - 1)).lcm id
  have hwil := IbnAlHaythamWilson_true p hp
  have hm_dvd_fac : m ∣ Nat.factorial (p - 1) := by
    refine Finset.lcm_dvd fun k hk => ?_
    simp only [Finset.mem_Icc, id_eq] at hk ⊢
    exact Nat.dvd_factorial (by omega) hk.2
  have hcop_fac : Nat.Coprime p (Nat.factorial (p - 1)) :=
    hp.coprime_iff_not_dvd.mpr fun h =>
      hp.not_dvd_one ((Nat.dvd_add_right h).mp hwil.1)
  have hcop_m : Nat.Coprime m p := (hcop_fac.coprime_dvd_right hm_dvd_fac).symm
  refine ⟨hcop_m, ?_⟩
  rcases hm_dvd_fac with ⟨q, hq⟩
  refine ⟨q % p, Nat.mod_lt q hp.pos, ?_⟩
  have hp_dvd_base : p ∣ m * (q % p) + 1 := by
    have hsplit : m * q + 1 = (m * (q % p) + 1) + p * (m * (q / p)) := by
      have hdm : p * (q / p) + q % p = q := Nat.div_add_mod q p
      calc m * q + 1 = m * (p * (q / p) + q % p) + 1 := by rw [hdm]
        _ = (m * (q % p) + 1) + p * (m * (q / p)) := by ring
    have hfac_dvd : p ∣ m * q + 1 := by rw [← hq]; exact hwil.1
    rw [hsplit] at hfac_dvd
    exact (Nat.dvd_add_left ⟨m * (q / p), rfl⟩).mp hfac_dvd
  intro t
  constructor
  · have hstep : m * (q % p + t * p) + 1 = (m * (q % p) + 1) + p * (m * t) := by ring
    rw [hstep]
    exact dvd_add hp_dvd_base ⟨m * t, rfl⟩
  · intro k hk2 hkp
    have hk_dvd_m : k ∣ m :=
      Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hk2, hkp⟩)
    rcases hk_dvd_m with ⟨r, hr⟩
    have hmul : m * (q % p + t * p) + 1 = k * (r * (q % p + t * p)) + 1 := by
      rw [hr]; ring
    rw [hmul, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]


/-! ==========================================================================
## 3. Ibn al-Haytham, *Qawl fī masʾala ʿadadiyya mujassama* (c. 1000–1040 CE)
========================================================================== -/

/-- **ibn-al-haytham-solid-cubic-existence** (Sesiano 1976, fol. 118v, pp. 190–191).
Every given positive number `k > 0` can be uniquely divided into two positive parts `x` and `y`
such that one is the cube of the other (`x³ + x = k`, `y = x³`). -/
def IbnAlHaythamSolidCubicExistence : Prop :=
  ∀ k : ℝ, 0 < k → ∃! x : ℝ, 0 < x ∧ x ^ 3 + x = k

theorem IbnAlHaythamSolidCubicExistence_true : IbnAlHaythamSolidCubicExistence := by
  intro k hk
  let g : ℝ → ℝ := fun x => x ^ 3 + x
  have hcont : ContinuousOn g (Set.Icc 0 k) :=
    ((continuous_id.pow 3).add continuous_id).continuousOn
  have hmem : k ∈ Set.Icc (g 0) (g k) := by
    refine ⟨?_, ?_⟩
    · dsimp only [g]; linarith
    · dsimp only [g]; nlinarith [sq_nonneg k]
  rcases intermediate_value_Icc hk.le hcont hmem with ⟨x, hxIcc, hxEq⟩
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with h0 | hpos
    · exfalso
      rw [← h0] at hxEq
      dsimp only [g] at hxEq
      linarith
    · exact hpos
  refine ⟨x, ⟨hxpos, hxEq⟩, ?_⟩
  rintro x' ⟨_, hx'Eq⟩
  have hdiff : (x' - x) * (x' ^ 2 + x' * x + x ^ 2 + 1) = 0 := by
    dsimp only [g] at hxEq
    linear_combination hx'Eq - hxEq
  have hpos2 : 0 < x' ^ 2 + x' * x + x ^ 2 + 1 := by
    nlinarith [sq_nonneg (x' + x)]
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · linarith
  · linarith

/-- **ibn-al-haytham-solid-continued-proportion-reduction** (Sesiano 1976, fol. 118v, pp. 190–191).
Ibn al-Haytham's reduction: given `k > 0` and four positive magnitudes `a, b, c, d` in continued
proportion (`a·c = b²`, `b·d = c²`) with `(a - b) / d = k²`, dividing `k` in the ratio
`(a - b) : b` gives `x = k·b/a` and `y = k·(a - b)/a` satisfying `x + y = k` and `y = x³`. -/
def IbnAlHaythamSolidProportionReduction : Prop :=
  ∀ k a b c d : ℝ, 0 < k → 0 < a → 0 < b → 0 < c → 0 < d →
    a * c = b ^ 2 → b * d = c ^ 2 → a - b = k ^ 2 * d →
    let x := k * b / a
    let y := k * (a - b) / a
    x + y = k ∧ y = x ^ 3

theorem IbnAlHaythamSolidProportionReduction_true : IbnAlHaythamSolidProportionReduction := by
  intro k a b c d _ ha hb _ _ hac hbd hab
  dsimp only
  constructor
  · field_simp [ha.ne']
    ring
  · have hcube : b ^ 3 = a ^ 2 * d := by
      have h4 : b ^ 3 * b = a ^ 2 * d * b := by
        calc b ^ 3 * b = (b ^ 2) ^ 2 := by ring
          _ = (a * c) ^ 2 := by rw [hac]
          _ = a ^ 2 * c ^ 2 := by ring
          _ = a ^ 2 * (b * d) := by rw [hbd]
          _ = a ^ 2 * d * b := by ring
      exact mul_right_cancel₀ hb.ne' h4
    field_simp [ha.ne']
    rw [hab, hcube]
    ring

/-- **ibn-al-haytham-solid-conic-intersection** (Sesiano 1976, fol. 118v–119r, pp. 192–194).
Ibn al-Haytham's conic construction: for every given positive ratio `R > 0`, the rectangular
hyperbola `x·y = R` and parabola `(y + 1)² = x` intersect in the first quadrant (`x > 0, y > 0`),
yielding four magnitudes `a = R + x > b = x > c = y + 1 > d = 1` in continued proportion with
`(a - b) / d = R`. -/
def IbnAlHaythamSolidConicIntersection : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x * y = R ∧ (y + 1) ^ 2 = x ∧
      let a := R + x
      let b := x
      let c := y + 1
      let d := (1 : ℝ)
      d < c ∧ c < b ∧ b < a ∧ a * c = b ^ 2 ∧ b * d = c ^ 2 ∧ a - b = R * d

theorem IbnAlHaythamSolidConicIntersection_true : IbnAlHaythamSolidConicIntersection := by
  intro R hR
  let f : ℝ → ℝ := fun y => y * (y + 1) ^ 2
  have hcont : ContinuousOn f (Set.Icc 0 (R + 1)) :=
    (continuous_id.mul ((continuous_id.add continuous_const).pow 2)).continuousOn
  have hmem : R ∈ Set.Icc (f 0) (f (R + 1)) := by
    refine ⟨?_, ?_⟩
    · dsimp only [f]; linarith
    · dsimp only [f]; nlinarith
  rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R + 1) hcont hmem with ⟨y, hyIcc, hyEq⟩
  have hypos : 0 < y := by
    rcases eq_or_lt_of_le hyIcc.1 with h0 | hpos
    · exfalso
      rw [← h0] at hyEq
      dsimp only [f] at hyEq
      linarith
    · exact hpos
  refine ⟨(y + 1) ^ 2, y, by positivity, hypos, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [f] at hyEq
    rw [mul_comm]
    exact hyEq
  · linarith
  · nlinarith
  · linarith
  · dsimp only [f] at hyEq
    rw [← hyEq]
    ring
  · ring
  · ring

/-- **ibn-al-haytham-solid-cubic-rational-instances** (Sesiano 1976, pp. 189–191).
Concrete integer solutions to `x³ + x = k` (`k = 2, 10, 30`), contrasted with `k = 1`, which has
no rational solution (explaining why dividing a given number into a part and its cube is a
"solid" conic problem rather than a rational arithmetic problem). -/
def IbnAlHaythamSolidCubicRationalCases : Prop :=
  ((1 : ℚ) ^ 3 + 1 = 2) ∧
  ((2 : ℚ) ^ 3 + 2 = 10) ∧
  ((3 : ℚ) ^ 3 + 3 = 30) ∧
  ¬ ∃ x : ℚ, x ^ 3 + x = 1

theorem IbnAlHaythamSolidCubicRationalCases_true : IbnAlHaythamSolidCubicRationalCases := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨x, hx⟩
  have hqpos : 0 < x.den := x.pos
  have hqne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hxdiv : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  rw [hxdiv] at hx
  have hrat : (x.num : ℚ) ^ 3 + (x.num : ℚ) * (x.den : ℚ) ^ 2 = (x.den : ℚ) ^ 3 := by
    field_simp [hqne] at hx
    linarith
  have hint : x.num ^ 3 + x.num * (x.den : ℤ) ^ 2 = (x.den : ℤ) ^ 3 := by
    exact_mod_cast hrat
  have hqdvd_z : (x.den : ℤ) ∣ x.num ^ 3 :=
    ⟨(x.den : ℤ) ^ 2 - x.num * (x.den : ℤ), by linarith⟩
  have hqdvd : x.den ∣ x.num.natAbs ^ 3 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr hqdvd_z
    simpa [Int.natAbs_pow] using h1
  have hcop : Nat.Coprime x.den (x.num.natAbs ^ 3) := x.reduced.symm.pow_right 3
  have hq1 : x.den = 1 := by
    have hg : Nat.gcd x.den (x.num.natAbs ^ 3) = x.den := Nat.gcd_eq_left hqdvd
    rw [← hg]
    exact hcop
  rw [hq1] at hint
  have hp : x.num ^ 3 + x.num = 1 := by simpa using hint
  rcases le_or_gt x.num 0 with hle | hgt
  · nlinarith [sq_nonneg x.num]
  · have hge1 : 1 ≤ x.num := hgt
    nlinarith [sq_nonneg x.num]


/-! ==========================================================================
## 4 & 5. Magic Squares: al-Anṭākī (d. 987) & Abū al-Wafāʾ al-Būzjānī (d. 998)
========================================================================== -/

/-- An `n × n` square `M` has magic sum `S` if every row, column, and both main diagonals sum to `S`. -/
def IsMagicSquare (n : ℕ) (M : Fin n → Fin n → ℕ) (S : ℕ) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, M i j = S) ∧
  (∀ j : Fin n, ∑ i : Fin n, M i j = S) ∧
  (∑ i : Fin n, M i i = S) ∧
  (∑ i : Fin n, M i ⟨n - 1 - i.val, by omega⟩ = S)

/-- A normal magic square of order `n` fills its `n²` cells bijectively with `1, ..., n²`. -/
def IsNormalMagicSquare (n : ℕ) (M : Fin n → Fin n → ℕ) (S : ℕ) : Prop :=
  IsMagicSquare n M S ∧
  (∀ i j : Fin n, 1 ≤ M i j ∧ M i j ≤ n * n) ∧
  (∀ i₁ j₁ i₂ j₂ : Fin n, M i₁ j₁ = M i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂)

private lemma two_mul_sum_Icc_one (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 : 2 * (m + 1 + ∑ k ∈ Finset.Icc 1 m, k) =
        2 * (m + 1) + 2 * ∑ k ∈ Finset.Icc 1 m, k := by ring
    rw [h1, ih]
    ring

private lemma normalMagicSquare_image_eq {n : ℕ} {M : Fin n → Fin n → ℕ} {S : ℕ}
    (hM : IsNormalMagicSquare n M S) :
    Finset.univ.image (fun p : Fin n × Fin n => M p.1 p.2) = Finset.Icc 1 (n * n) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, _, rfl⟩
    exact Finset.mem_Icc.mpr (hM.2.1 i j)
  · rw [Finset.card_image_of_injective]
    · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.card_Icc]
      omega
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      rcases hM.2.2 i₁ j₁ i₂ j₂ heq with ⟨rfl, rfl⟩
      rfl

/-! ### 4. Abū al-Qāsim al-Anṭākī, *Fī al-awfāq* (Sesiano 2017, Text A) -/

/-- Al-Anṭākī's 3×3 magic square (A.II.3, Fig. a1, Sesiano 2017 pp. 144, 283). -/
def antakiSquare3 : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 4 | 0, 1 => 9 | 0, 2 => 2
  | 1, 0 => 3 | 1, 1 => 5 | 1, 2 => 7
  | 2, 0 => 8 | 2, 1 => 1 | 2, 2 => 6

/-- **antaki-magic-square-3x3** (A.II.3, Fig. a1, Sesiano 2017 pp. 143–144, 282–283).
Al-Anṭākī's bordered-origin 3×3 square `[[4,9,2],[3,5,7],[8,1,6]]` is a normal magic square with sum 15. -/
def AntakiMagicSquare3x3 : Prop :=
  IsNormalMagicSquare 3 antakiSquare3 15

theorem AntakiMagicSquare3x3_true : AntakiMagicSquare3x3 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i₁ j₁ i₂ j₂ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [antakiSquare3]

/-- Al-Anṭākī's 5×5 bordered magic square (A.II.4, Fig. a2, Sesiano 2017 pp. 144–145, 283). -/
def antakiSquare5 : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 6  | 0, 1 => 8  | 0, 2 => 23 | 0, 3 => 24 | 0, 4 => 4
  | 1, 0 => 7  | 1, 1 => 12 | 1, 2 => 17 | 1, 3 => 10 | 1, 4 => 19
  | 2, 0 => 5  | 2, 1 => 11 | 2, 2 => 13 | 2, 3 => 15 | 2, 4 => 21
  | 3, 0 => 25 | 3, 1 => 16 | 3, 2 => 9  | 3, 3 => 14 | 3, 4 => 1
  | 4, 0 => 22 | 4, 1 => 18 | 4, 2 => 3  | 4, 3 => 2  | 4, 4 => 20

private def antakiSquare5Inv : ℕ → Fin 5 × Fin 5
  | 6  => (0, 0) | 8  => (0, 1) | 23 => (0, 2) | 24 => (0, 3) | 4  => (0, 4)
  | 7  => (1, 0) | 12 => (1, 1) | 17 => (1, 2) | 10 => (1, 3) | 19 => (1, 4)
  | 5  => (2, 0) | 11 => (2, 1) | 13 => (2, 2) | 15 => (2, 3) | 21 => (2, 4)
  | 25 => (3, 0) | 16 => (3, 1) | 9  => (3, 2) | 14 => (3, 3) | 1  => (3, 4)
  | 22 => (4, 0) | 18 => (4, 1) | 3  => (4, 2) | 2  => (4, 3) | 20 => (4, 4)
  | _  => (0, 0)

/-- The inner 3×3 subsquare of al-Anṭākī's 5×5 bordered square (magic sum 39 = 3·13). -/
def antakiSquare5Inner3 : Fin 3 → Fin 3 → ℕ :=
  fun i j => antakiSquare5 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

/-- **antaki-magic-square-5x5-bordered** (A.II.4, Fig. a2, Sesiano 2017 pp. 144–145, 283).
Al-Anṭākī's 5×5 bordered square is a normal magic square with sum 65 whose inner 3×3 core is
itself a magic square with sum 39. -/
def AntakiMagicSquare5x5Bordered : Prop :=
  IsNormalMagicSquare 5 antakiSquare5 65 ∧
  IsMagicSquare 3 antakiSquare5Inner3 39

theorem AntakiMagicSquare5x5Bordered_true : AntakiMagicSquare5x5Bordered := by
  have hinv : ∀ i j : Fin 5, antakiSquare5Inv (antakiSquare5 i j) = (i, j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i₁ j₁ i₂ j₂ h
    have h1 := congrArg antakiSquare5Inv h
    rw [hinv, hinv] at h1
    exact Prod.mk.inj h1
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · decide

/-- **antaki-magic-square-2x2-impossible** (A.II.36, Sesiano 2017 pp. 165, 299; cf. Būzjānī B.7).
No 2×2 magic square with distinct entries exists (in particular, no normal 2×2 magic square exists). -/
def AntakiMagicSquare2x2Impossible : Prop :=
  ¬ ∃ (M : Fin 2 → Fin 2 → ℕ) (S : ℕ),
    IsMagicSquare 2 M S ∧
    ∀ i₁ j₁ i₂ j₂ : Fin 2, M i₁ j₁ = M i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂

theorem AntakiMagicSquare2x2Impossible_true : AntakiMagicSquare2x2Impossible := by
  rintro ⟨M, S, ⟨hrow, hcol, _, _⟩, hinj⟩
  have hr0 : M 0 0 + M 0 1 = S := by
    have h := hrow 0
    simpa [Fin.sum_univ_two] using h
  have hc0 : M 0 0 + M 1 0 = S := by
    have h := hcol 0
    simpa [Fin.sum_univ_two] using h
  have heq : M 0 1 = M 1 0 := by omega
  have hidx := hinj 0 1 1 0 heq
  exact absurd hidx.1 (by decide)

/-- Al-Anṭākī's 4×4 magic square constructed step-by-step in A.II.37 (Fig. a21*, Sesiano 2017 p. 165). -/
def antakiSquare4 : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 9  | 0, 1 => 7  | 0, 2 => 14 | 0, 3 => 4
  | 1, 0 => 6  | 1, 1 => 12 | 1, 2 => 1  | 1, 3 => 15
  | 2, 0 => 3  | 2, 1 => 13 | 2, 2 => 8  | 2, 3 => 10
  | 3, 0 => 16 | 3, 1 => 2  | 3, 2 => 11 | 3, 3 => 5

private def antakiSquare4Inv : ℕ → Fin 4 × Fin 4
  | 9  => (0, 0) | 7  => (0, 1) | 14 => (0, 2) | 4  => (0, 3)
  | 6  => (1, 0) | 12 => (1, 1) | 1  => (1, 2) | 15 => (1, 3)
  | 3  => (2, 0) | 13 => (2, 1) | 8  => (2, 2) | 10 => (2, 3)
  | 16 => (3, 0) | 2  => (3, 1) | 11 => (3, 2) | 5  => (3, 3)
  | _  => (0, 0)

/-- **antaki-magic-square-4x4** (A.II.37, Fig. a21*, Sesiano 2017 pp. 165, 299–300).
Al-Anṭākī's 4×4 bishop-move construction yields a normal magic square with sum 34. -/
def AntakiMagicSquare4x4 : Prop :=
  IsNormalMagicSquare 4 antakiSquare4 34

theorem AntakiMagicSquare4x4_true : AntakiMagicSquare4x4 := by
  have hinv : ∀ i j : Fin 4, antakiSquare4Inv (antakiSquare4 i j) = (i, j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i₁ j₁ i₂ j₂ h
    have h1 := congrArg antakiSquare4Inv h
    rw [hinv, hinv] at h1
    exact Prod.mk.inj h1

/-! ### 5. Abū al-Wafāʾ al-Būzjānī, *Fī tartīb al-ʿadad al-wafq* (Sesiano 2017, Text B) -/

/-- **abu-al-wafa-magic-constant-formula** (B.2(ii), Sesiano 2017 pp. 209, 336).
In any normal magic square of order `n ≥ 1`, the magic constant `S` satisfies
`2·S = n·(n² + 1)` (i.e., `S = n·(n² + 1)/2`), together with Abū al-Wafāʾ's two explicit
bordered-subsquare worked examples (`m = 5` inside `n = 9` gives `5·41 = 205`, and
`m = 6` inside `n = 10` gives `3·101 = 303`). -/
def AbuAlWafaMagicConstant : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ M : Fin n → Fin n → ℕ, ∀ S : ℕ,
    IsNormalMagicSquare n M S → 2 * S = n * (n ^ 2 + 1)) ∧
  (5 * ((9 ^ 2 + 1) / 2) = 205) ∧
  ((6 / 2) * (10 ^ 2 + 1) = 303)

theorem AbuAlWafaMagicConstant_true : AbuAlWafaMagicConstant := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro n hn M S hM
  have hrow_sum : ∑ i : Fin n, ∑ j : Fin n, M i j = n * S := by
    calc ∑ i : Fin n, ∑ j : Fin n, M i j
        = ∑ _i : Fin n, S := Finset.sum_congr rfl fun i _ => hM.1.1 i
      _ = n * S := by simp
  have hprod_sum : ∑ i : Fin n, ∑ j : Fin n, M i j = ∑ k ∈ Finset.Icc 1 (n * n), k := by
    rw [← Fintype.sum_prod_type']
    have himg := normalMagicSquare_image_eq hM
    rw [← himg, Finset.sum_image]
    rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    rcases hM.2.2 i₁ j₁ i₂ j₂ heq with ⟨rfl, rfl⟩
    rfl
  have h2 := two_mul_sum_Icc_one (n * n)
  rw [← hprod_sum, hrow_sum] at h2
  have hmul : n * (2 * S) = n * (n * (n ^ 2 + 1)) := by
    calc n * (2 * S) = 2 * (n * S) := by ring
      _ = (n * n) * (n * n + 1) := h2
      _ = n * (n * (n ^ 2 + 1)) := by ring
  exact mul_left_cancel₀ (by omega) hmul

/-- **abu-al-wafa-3x3-center-and-corners** (B.3(i)–(ii), Sesiano 2017 pp. 210–211, 337–338).
Abū al-Wafāʾ's structural theorem on 3×3 normal magic squares: the magic sum must be 15,
the central cell must be 5, and all four corner cells must be even (`2, 4, 6, 8`). -/
def AbuAlWafa3x3CenterAndCorners : Prop :=
  ∀ M : Fin 3 → Fin 3 → ℕ, ∀ S : ℕ,
    IsNormalMagicSquare 3 M S →
      S = 15 ∧ M 1 1 = 5 ∧
      Even (M 0 0) ∧ Even (M 0 2) ∧ Even (M 2 0) ∧ Even (M 2 2)

theorem AbuAlWafa3x3CenterAndCorners_true : AbuAlWafa3x3CenterAndCorners := by
  intro M S hM
  have h2S : 2 * S = 3 * (3 ^ 2 + 1) :=
    AbuAlWafaMagicConstant_true.1 3 (by norm_num) M S hM
  have hS : S = 15 := by omega
  subst hS
  set a := M 0 0
  set b := M 0 1
  set c := M 0 2
  set d := M 1 0
  set e := M 1 1
  set f := M 1 2
  set g := M 2 0
  set h := M 2 1
  set i := M 2 2
  have hr0 : a + b + c = 15 := by simpa [Fin.sum_univ_three, a, b, c] using hM.1.1 0
  have hr1 : d + e + f = 15 := by simpa [Fin.sum_univ_three, d, e, f] using hM.1.1 1
  have hr2 : g + h + i = 15 := by simpa [Fin.sum_univ_three, g, h, i] using hM.1.1 2
  have hc0 : a + d + g = 15 := by simpa [Fin.sum_univ_three, a, d, g] using hM.1.2.1 0
  have hc1 : b + e + h = 15 := by simpa [Fin.sum_univ_three, b, e, h] using hM.1.2.1 1
  have hc2 : c + f + i = 15 := by simpa [Fin.sum_univ_three, c, f, i] using hM.1.2.1 2
  have hd1 : a + e + i = 15 := by simpa [Fin.sum_univ_three, a, e, i] using hM.1.2.2.1
  have hd2 : c + e + g = 15 := by simpa [Fin.sum_univ_three, c, e, g] using hM.1.2.2.2
  have he : e = 5 := by omega
  have hne : ∀ x₁ y₁ x₂ y₂ : Fin 3, (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → M x₁ y₁ ≠ M x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ hxy heq
    rcases hM.2.2 x₁ y₁ x₂ y₂ heq with ⟨rfl, rfl⟩
    exact hxy.elim (fun h => h rfl) (fun h => h rfl)
  have ha_b : 1 ≤ a ∧ a ≤ 9 := hM.2.1 0 0
  have hb_b : 1 ≤ b ∧ b ≤ 9 := hM.2.1 0 1
  have hc_b : 1 ≤ c ∧ c ≤ 9 := hM.2.1 0 2
  have hd_b : 1 ≤ d ∧ d ≤ 9 := hM.2.1 1 0
  have hf_b : 1 ≤ f ∧ f ≤ 9 := hM.2.1 1 2
  have hg_b : 1 ≤ g ∧ g ≤ 9 := hM.2.1 2 0
  have hh_b : 1 ≤ h ∧ h ≤ 9 := hM.2.1 2 1
  have hi_b : 1 ≤ i ∧ i ≤ 9 := hM.2.1 2 2
  have hab : a ≠ b := hne 0 0 0 1 (by decide)
  have hac : a ≠ c := hne 0 0 0 2 (by decide)
  have had : a ≠ d := hne 0 0 1 0 (by decide)
  have haf : a ≠ f := hne 0 0 1 2 (by decide)
  have hag : a ≠ g := hne 0 0 2 0 (by decide)
  have hah : a ≠ h := hne 0 0 2 1 (by decide)
  have hai : a ≠ i := hne 0 0 2 2 (by decide)
  have hbc : b ≠ c := hne 0 1 0 2 (by decide)
  have hbd' : b ≠ d := hne 0 1 1 0 (by decide)
  have hbf : b ≠ f := hne 0 1 1 2 (by decide)
  have hbg : b ≠ g := hne 0 1 2 0 (by decide)
  have hbh : b ≠ h := hne 0 1 2 1 (by decide)
  have hbi : b ≠ i := hne 0 1 2 2 (by decide)
  have hcd : c ≠ d := hne 0 2 1 0 (by decide)
  have hcf : c ≠ f := hne 0 2 1 2 (by decide)
  have hcg : c ≠ g := hne 0 2 2 0 (by decide)
  have hch : c ≠ h := hne 0 2 2 1 (by decide)
  have hci : c ≠ i := hne 0 2 2 2 (by decide)
  have hdf : d ≠ f := hne 1 0 1 2 (by decide)
  have hdg : d ≠ g := hne 1 0 2 0 (by decide)
  have hdh : d ≠ h := hne 1 0 2 1 (by decide)
  have hdi : d ≠ i := hne 1 0 2 2 (by decide)
  have hfg : f ≠ g := hne 1 2 2 0 (by decide)
  have hfh : f ≠ h := hne 1 2 2 1 (by decide)
  have hfi : f ≠ i := hne 1 2 2 2 (by decide)
  have hgh : g ≠ h := hne 2 0 2 1 (by decide)
  have hgi : g ≠ i := hne 2 0 2 2 (by decide)
  have hhi : h ≠ i := hne 2 1 2 2 (by decide)
  have hpair6 : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x ≠ y → x + y = 6 →
      (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) := by
    intro x y _ _ _ _; omega
  have h9mem : 9 ∈ Finset.univ.image (fun p : Fin 3 × Fin 3 => M p.1 p.2) := by
    rw [normalMagicSquare_image_eq hM]
    simp
  rcases Finset.mem_image.mp h9mem with ⟨⟨r9, c9⟩, _, h9eq⟩
  have h9cases : a = 9 ∨ b = 9 ∨ c = 9 ∨ d = 9 ∨ e = 9 ∨ f = 9 ∨ g = 9 ∨ h = 9 ∨ i = 9 := by
    fin_cases r9 <;> fin_cases c9
    · exact Or.inl h9eq
    · exact Or.inr (Or.inl h9eq)
    · exact Or.inr (Or.inr (Or.inl h9eq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h9eq)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9eq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9eq)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9eq))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9eq)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h9eq)))))))
  have heven : a % 2 = 0 ∧ c % 2 = 0 ∧ g % 2 = 0 ∧ i % 2 = 0 := by
    rcases h9cases with h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9 | h9
    · exfalso
      have hi1 : i = 1 := by omega
      have hbc6 := hpair6 b c (by omega) (by omega) hbc (by omega)
      have hdg6 := hpair6 d g (by omega) (by omega) hdg (by omega)
      rcases hbc6 with ⟨hb2, hc4⟩ | ⟨hb4, hc2⟩ <;> rcases hdg6 with ⟨hd2, hg4⟩ | ⟨hd4, hg2⟩ <;> omega
    · have hh1 : h = 1 := by omega
      have hac6 := hpair6 a c (by omega) (by omega) hac (by omega)
      rcases hac6 with ⟨ha2, hc4⟩ | ⟨ha4, hc2⟩ <;> omega
    · exfalso
      have hg1 : g = 1 := by omega
      have hba6 := hpair6 b a (by omega) (by omega) hab.symm (by omega)
      have hfi6 := hpair6 f i (by omega) (by omega) hfi (by omega)
      rcases hba6 with ⟨hb2, ha4⟩ | ⟨hb4, ha2⟩ <;> rcases hfi6 with ⟨hf2, hi4⟩ | ⟨hf4, hi2⟩ <;> omega
    · have hf1 : f = 1 := by omega
      have hag6 := hpair6 a g (by omega) (by omega) hag (by omega)
      rcases hag6 with ⟨ha2, hg4⟩ | ⟨ha4, hg2⟩ <;> omega
    · omega
    · have hd1 : d = 1 := by omega
      have hci6 := hpair6 c i (by omega) (by omega) hci (by omega)
      rcases hci6 with ⟨hc2, hi4⟩ | ⟨hc4, hi2⟩ <;> omega
    · exfalso
      have hc1 : c = 1 := by omega
      have hda6 := hpair6 d a (by omega) (by omega) had.symm (by omega)
      have hhi6 := hpair6 h i (by omega) (by omega) hhi (by omega)
      rcases hda6 with ⟨hd2, ha4⟩ | ⟨hd4, ha2⟩ <;> rcases hhi6 with ⟨hh2, hi4⟩ | ⟨hh4, hi2⟩ <;> omega
    · have hb1 : b = 1 := by omega
      have hgi6 := hpair6 g i (by omega) (by omega) hgi (by omega)
      rcases hgi6 with ⟨hg2, hi4⟩ | ⟨hg4, hi2⟩ <;> omega
    · exfalso
      have ha1 : a = 1 := by omega
      have hhg6 := hpair6 h g (by omega) (by omega) hgh.symm (by omega)
      have hfc6 := hpair6 f c (by omega) (by omega) hcf.symm (by omega)
      rcases hhg6 with ⟨hh2, hg4⟩ | ⟨hh4, hg2⟩ <;> rcases hfc6 with ⟨hf2, hc4⟩ | ⟨hf4, hc2⟩ <;> omega
  refine ⟨rfl, he, ?_, ?_, ?_, ?_⟩
  · exact Nat.even_iff.mpr heven.1
  · exact Nat.even_iff.mpr heven.2.1
  · exact Nat.even_iff.mpr heven.2.2.1
  · exact Nat.even_iff.mpr heven.2.2.2

/-- Abū al-Wafāʾ's 4×4 magic square (B.8, Fig. b18 / Fig. B.8c, Sesiano 2017 pp. 215, 342). -/
def buzjaniSquare4 : Fin 4 → Fin 4 → ℕ
  | 0, 0 => 4  | 0, 1 => 14 | 0, 2 => 15 | 0, 3 => 1
  | 1, 0 => 9  | 1, 1 => 7  | 1, 2 => 6  | 1, 3 => 12
  | 2, 0 => 5  | 2, 1 => 11 | 2, 2 => 10 | 2, 3 => 8
  | 3, 0 => 16 | 3, 1 => 2  | 3, 2 => 3  | 3, 3 => 13

private def buzjaniSquare4Inv : ℕ → Fin 4 × Fin 4
  | 4  => (0, 0) | 14 => (0, 1) | 15 => (0, 2) | 1  => (0, 3)
  | 9  => (1, 0) | 7  => (1, 1) | 6  => (1, 2) | 12 => (1, 3)
  | 5  => (2, 0) | 11 => (2, 1) | 10 => (2, 2) | 8  => (2, 3)
  | 16 => (3, 0) | 2  => (3, 1) | 3  => (3, 2) | 13 => (3, 3)
  | _  => (0, 0)

/-- **abu-al-wafa-4x4-magic-square** (B.8, Fig. b18, Sesiano 2017 pp. 215–216, 342).
Abū al-Wafāʾ's 4×4 magic square by symmetric exchanges from the natural square has magic sum 34,
and both its 4 corners and its central 2×2 subsquare also sum to 34. -/
def AbuAlWafa4x4MagicSquare : Prop :=
  IsNormalMagicSquare 4 buzjaniSquare4 34 ∧
  buzjaniSquare4 0 0 + buzjaniSquare4 0 3 + buzjaniSquare4 3 0 + buzjaniSquare4 3 3 = 34 ∧
  buzjaniSquare4 1 1 + buzjaniSquare4 1 2 + buzjaniSquare4 2 1 + buzjaniSquare4 2 2 = 34

theorem AbuAlWafa4x4MagicSquare_true : AbuAlWafa4x4MagicSquare := by
  have hinv : ∀ i j : Fin 4, buzjaniSquare4Inv (buzjaniSquare4 i j) = (i, j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, by decide, by decide⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i₁ j₁ i₂ j₂ h
    have h1 := congrArg buzjaniSquare4Inv h
    rw [hinv, hinv] at h1
    exact Prod.mk.inj h1

/-- Abū al-Wafāʾ's 5×5 magic square by displacement (B.6(iii), Fig. b15 / Fig. B.6f, Sesiano 2017 pp. 214, 341). -/
def buzjaniSquare5 : Fin 5 → Fin 5 → ℕ
  | 0, 0 => 5  | 0, 1 => 23 | 0, 2 => 22 | 0, 3 => 14 | 0, 4 => 1
  | 1, 0 => 11 | 1, 1 => 9  | 1, 2 => 20 | 1, 3 => 7  | 1, 4 => 18
  | 2, 0 => 16 | 2, 1 => 2  | 2, 2 => 13 | 2, 3 => 24 | 2, 4 => 10
  | 3, 0 => 8  | 3, 1 => 19 | 3, 2 => 6  | 3, 3 => 17 | 3, 4 => 15
  | 4, 0 => 25 | 4, 1 => 12 | 4, 2 => 4  | 4, 3 => 3  | 4, 4 => 21

private def buzjaniSquare5Inv : ℕ → Fin 5 × Fin 5
  | 5  => (0, 0) | 23 => (0, 1) | 22 => (0, 2) | 14 => (0, 3) | 1  => (0, 4)
  | 11 => (1, 0) | 9  => (1, 1) | 20 => (1, 2) | 7  => (1, 3) | 18 => (1, 4)
  | 16 => (2, 0) | 2  => (2, 1) | 13 => (2, 2) | 24 => (2, 3) | 10 => (2, 4)
  | 8  => (3, 0) | 19 => (3, 1) | 6  => (3, 2) | 17 => (3, 3) | 15 => (3, 4)
  | 25 => (4, 0) | 12 => (4, 1) | 4  => (4, 2) | 3  => (4, 3) | 21 => (4, 4)
  | _  => (0, 0)

/-- **abu-al-wafa-5x5-magic-square** (B.6(iii), Fig. b15, Sesiano 2017 pp. 214, 341).
Abū al-Wafāʾ's 5×5 magic square by displacement from the natural square is a normal magic square
with sum 65. -/
def AbuAlWafa5x5MagicSquare : Prop :=
  IsNormalMagicSquare 5 buzjaniSquare5 65

theorem AbuAlWafa5x5MagicSquare_true : AbuAlWafa5x5MagicSquare := by
  have hinv : ∀ i j : Fin 5, buzjaniSquare5Inv (buzjaniSquare5 i j) = (i, j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro j; fin_cases j <;> decide
  · decide
  · decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i₁ j₁ i₂ j₂ h
    have h1 := congrArg buzjaniSquare5Inv h
    rw [hinv, hinv] at h1
    exact Prod.mk.inj h1


/-! ==========================================================================
## 6. Ibn al-Khawwām al-Baghdādī, *al-Fawāʾid al-Bahāʾiyya* (1277 CE)
========================================================================== -/

/-- Helper: if `a` and `b` are coprime and `a * b = c ^ 2`, then `a` is a square. -/
private lemma coprime_mul_eq_sq_left {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ r : ℕ, a = r ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact ⟨0, by ring⟩
  have hapos : 0 < a := Nat.pos_of_ne_zero ha0
  set r := Nat.gcd a c
  have hrpos : 0 < r := Nat.gcd_pos_of_pos_left c hapos
  set a₁ := a / r
  set c₁ := c / r
  have ha_eq : r * a₁ = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
  have hc_eq : r * c₁ = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
  have hcop_ac : Nat.Coprime a₁ c₁ := Nat.coprime_div_gcd_div_gcd hrpos
  have hrel : a₁ * b = r * c₁ ^ 2 := by
    apply mul_left_cancel₀ hrpos.ne'
    calc r * (a₁ * b) = (r * a₁) * b := by ring
      _ = a * b := by rw [ha_eq]
      _ = c ^ 2 := h
      _ = (r * c₁) ^ 2 := by rw [hc_eq]
      _ = r * (r * c₁ ^ 2) := by ring
  have ha1_dvd_r : a₁ ∣ r :=
    (hcop_ac.pow_right 2).dvd_of_dvd_mul_right ⟨b, hrel.symm⟩
  have hcop_rb : Nat.Coprime r b := hcop.coprime_dvd_left (Nat.gcd_dvd_left a c)
  have hr_dvd_a1 : r ∣ a₁ :=
    hcop_rb.dvd_of_dvd_mul_right ⟨c₁ ^ 2, hrel⟩
  have ha1_eq_r : a₁ = r := Nat.dvd_antisymm ha1_dvd_r hr_dvd_a1
  refine ⟨r, ?_⟩
  rw [← ha_eq, ha1_eq_r, sq]

private lemma coprime_mul_eq_sq {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ r s : ℕ, a = r ^ 2 ∧ b = s ^ 2 := by
  rcases coprime_mul_eq_sq_left hcop h with ⟨r, hr⟩
  rcases coprime_mul_eq_sq_left hcop.symm (by rw [mul_comm]; exact h) with ⟨s, hs⟩
  exact ⟨r, s, hr, hs⟩

private lemma coprime_mul_eq_fourth {a b c : ℕ} (hcop : Nat.Coprime a b) (h : a * b = c ^ 4) :
    ∃ r s : ℕ, a = r ^ 4 ∧ b = s ^ 4 := by
  have hsq : a * b = (c ^ 2) ^ 2 := by rw [h]; ring
  rcases coprime_mul_eq_sq hcop hsq with ⟨u, v, rfl, rfl⟩
  have hcop_uv : Nat.Coprime u v := by
    have h1 : Nat.Coprime u (v ^ 2) := hcop.coprime_dvd_left ⟨u, by ring⟩
    exact h1.coprime_dvd_right ⟨v, by ring⟩
  have huv : u * v = c ^ 2 := by
    have h1 : (u * v) ^ 2 = (c ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul]
      exact h
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h1
  rcases coprime_mul_eq_sq hcop_uv huv with ⟨r, s, rfl, rfl⟩
  exact ⟨r, s, by ring, by ring⟩

/-- Self-contained Fermat infinite descent: no positive integers `(x, y, z, w)` satisfy
`x² + y² = z²` and `w² + y² = x²` (equivalently `x² - y² = w²`). -/
private lemma no_nat_sum_diff_squares :
    ∀ x : ℕ, ∀ y z w : ℕ, 0 < x → 0 < y → 0 < z → 0 < w →
      x ^ 2 + y ^ 2 = z ^ 2 → w ^ 2 + y ^ 2 = x ^ 2 → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y z w hx hy hz hw hsum hdiff
    -- Step 1: reduce to coprime x, y
    set g := Nat.gcd x y
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    by_cases hg1 : g = 1
    · have hcop_xy : Nat.Coprime x y := hg1
      -- Step 2: parity modulo 4 forces x odd, y even, z and w odd
      have hsq_mod4 : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
        intro n
        have h := Nat.mod_lt n (by norm_num : 0 < 4)
        have hmul : n ^ 2 % 4 = ((n % 4) * (n % 4)) % 4 := by
          rw [sq, Nat.mul_mod]
        rw [hmul]
        interval_cases (n % 4) <;> norm_num
      have hx_mod4 := hsq_mod4 x
      have hy_mod4 := hsq_mod4 y
      have hz_mod4 := hsq_mod4 z
      have hw_mod4 := hsq_mod4 w
      have hnot_both_even : ¬ (2 ∣ x ∧ 2 ∣ y) := by
        rintro ⟨h2x, h2y⟩
        have h2g : 2 ∣ g := Nat.dvd_gcd h2x h2y
        rw [hg1] at h2g
        omega
      have hx_odd : x % 2 = 1 := by
        by_contra hxe
        have h2x : 2 ∣ x := ⟨x / 2, by omega⟩
        have hy_odd : y % 2 = 1 := by
          by_contra hye
          exact hnot_both_even ⟨h2x, ⟨y / 2, by omega⟩⟩
        have hx0 : x ^ 2 % 4 = 0 := by
          have : x ^ 2 = 4 * (x / 2) ^ 2 := by
            have : x = 2 * (x / 2) := by omega
            calc x ^ 2 = (2 * (x / 2)) ^ 2 := by rw [← this]
              _ = 4 * (x / 2) ^ 2 := by ring
          omega
        have hy1 : y ^ 2 % 4 = 1 := by
          have : y ^ 2 = 4 * ((y / 2) ^ 2 + y / 2) + 1 := by
            have : y = 2 * (y / 2) + 1 := by omega
            calc y ^ 2 = (2 * (y / 2) + 1) ^ 2 := by rw [← this]
              _ = 4 * ((y / 2) ^ 2 + y / 2) + 1 := by ring
          omega
        omega
      have hy_even : y % 2 = 0 := by
        by_contra hyo
        have hx1 : x ^ 2 % 4 = 1 := by
          have : x ^ 2 = 4 * ((x / 2) ^ 2 + x / 2) + 1 := by
            have : x = 2 * (x / 2) + 1 := by omega
            calc x ^ 2 = (2 * (x / 2) + 1) ^ 2 := by rw [← this]
              _ = 4 * ((x / 2) ^ 2 + x / 2) + 1 := by ring
          omega
        have hy1 : y ^ 2 % 4 = 1 := by
          have : y ^ 2 = 4 * ((y / 2) ^ 2 + y / 2) + 1 := by
            have : y = 2 * (y / 2) + 1 := by omega
            calc y ^ 2 = (2 * (y / 2) + 1) ^ 2 := by rw [← this]
              _ = 4 * ((y / 2) ^ 2 + y / 2) + 1 := by ring
          omega
        omega
      have hz_odd : z % 2 = 1 := by
        have h1 : (x ^ 2 + y ^ 2) % 2 = z ^ 2 % 2 := by rw [hsum]
        have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hx_odd]
        have hy2 : y ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hy_even]
        have hz2 : z ^ 2 % 2 = (z % 2) * (z % 2) % 2 := by rw [sq, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one z with h0 | h1'
        · rw [h0] at hz2; omega
        · exact h1'
      have hw_odd : w % 2 = 1 := by
        have h1 : (w ^ 2 + y ^ 2) % 2 = x ^ 2 % 2 := by rw [hdiff]
        have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hx_odd]
        have hy2 : y ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, hy_even]
        have hw2 : w ^ 2 % 2 = (w % 2) * (w % 2) % 2 := by rw [sq, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one w with h0 | h1'
        · rw [h0] at hw2; omega
        · exact h1'
      -- Step 3: u = (z + w)/2, v = (z - w)/2 satisfy u² + v² = x², 2uv = y², Coprime u v
      have hzw_lt : w < z := by nlinarith only [hsum, hdiff, hy, hw, hz]
      set u := (z + w) / 2
      set v := (z - w) / 2
      have huz : u + v = z := by omega
      have huv_sub : u - v = w := by omega
      have hu_pos : 0 < u := by omega
      have hv_pos : 0 < v := by omega
      have h2u : 2 * u = z + w := by omega
      have h2v : 2 * v = z - w := by omega
      have huv_sq : u ^ 2 + v ^ 2 = x ^ 2 := by
        have h4 : 4 * (u ^ 2 + v ^ 2) = 4 * x ^ 2 := by
          have hz2 : (2 * u) ^ 2 + (2 * v) ^ 2 = 2 * (z ^ 2 + w ^ 2) := by
            rw [h2u, h2v]
            zify [hzw_lt.le]
            ring
          linarith
        omega
      have h2uv : 2 * u * v = y ^ 2 := by
        have h4 : 4 * (2 * u * v) = 4 * y ^ 2 := by
          have hzw2 : w ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left hzw_lt.le 2
          have hdiff_zw : (2 * u) * (2 * v) = z ^ 2 - w ^ 2 := by
            rw [h2u, h2v]
            zify [hzw_lt.le, hzw2]
            ring
          have hzy : z ^ 2 - w ^ 2 = 2 * y ^ 2 := by omega
          linarith
        omega
      have hcop_uv : Nat.Coprime u v := by
        set d := Nat.gcd u v
        have hd_u : d ∣ u := Nat.gcd_dvd_left u v
        have hd_v : d ∣ v := Nat.gcd_dvd_right u v
        have hd_x2 : d ^ 2 ∣ x ^ 2 := by
          rcases hd_u with ⟨u', hu'⟩
          rcases hd_v with ⟨v', hv'⟩
          refine ⟨u' ^ 2 + v' ^ 2, ?_⟩
          rw [← huv_sq, hu', hv']; ring
        have hd_y2 : d ^ 2 ∣ y ^ 2 := by
          rcases hd_u with ⟨u', hu'⟩
          rcases hd_v with ⟨v', hv'⟩
          refine ⟨2 * u' * v', ?_⟩
          rw [← h2uv, hu', hv']; ring
        have hd_x : d ∣ x := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hd_x2
        have hd_y : d ∣ y := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hd_y2
        have hd_g : d ∣ g := Nat.dvd_gcd hd_x hd_y
        rw [hg1] at hd_g
        exact Nat.eq_one_of_dvd_one hd_g
      -- Step 4: one of u, v is even (E) and the other is odd (O)
      have hEO : ∃ E O : ℕ, 0 < E ∧ 0 < O ∧ E % 2 = 0 ∧ O % 2 = 1 ∧
          Nat.Coprime E O ∧ E ^ 2 + O ^ 2 = x ^ 2 ∧ 2 * E * O = y ^ 2 := by
        have hnot_uv_even : ¬ (u % 2 = 0 ∧ v % 2 = 0) := by
          rintro ⟨hu0, hv0⟩
          have h2 : 2 ∣ Nat.gcd u v := Nat.dvd_gcd ⟨u / 2, by omega⟩ ⟨v / 2, by omega⟩
          rw [hcop_uv] at h2
          omega
        rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
        · have hv1 : v % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
            · exact absurd ⟨hu0, hv0⟩ hnot_uv_even
            · exact hv1
          exact ⟨u, v, hu_pos, hv_pos, hu0, hv1, hcop_uv, huv_sq, h2uv⟩
        · have hv0 : v % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
            · exact hv0
            · exfalso
              have h1 : (u ^ 2 + v ^ 2) % 2 = x ^ 2 % 2 := by rw [huv_sq]
              have hu2 : u ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hu1]
              have hv2 : v ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hv1]
              have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hx_odd]
              omega
          exact ⟨v, u, hv_pos, hu_pos, hv0, hu1, hcop_uv.symm,
            by linarith, by rw [mul_right_comm]; exact h2uv⟩
      rcases hEO with ⟨E, O, hEpos, hOpos, hEeven, hOodd, hcop_EO, hEO_sq, h2EO⟩
      -- Step 5: (2*E) * O = y² with Coprime (2*E) O gives O = a² and E = 2*b²
      have hcop_2E_O : Nat.Coprime (2 * E) O :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hOodd)).mul_left hcop_EO
      rcases coprime_mul_eq_sq hcop_2E_O (by linarith : (2 * E) * O = y ^ 2) with ⟨k, a, hk, ha_eq⟩
      have hk_even : 2 ∣ k := by
        have h4 : 2 ∣ k ^ 2 := ⟨E, hk.symm⟩
        exact Nat.prime_two.dvd_of_dvd_pow h4
      rcases hk_even with ⟨b, rfl⟩
      have hE_eq : E = 2 * b ^ 2 := by
        have : 2 * E = 4 * b ^ 2 := by linear_combination hk
        omega
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by
        subst h0; simp at ha_eq; omega
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by
        subst h0; simp at hE_eq; omega
      have ha_odd : a % 2 = 1 := by
        have h1 : a ^ 2 % 2 = 1 := by rw [← ha_eq]; exact hOodd
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
        · rw [sq, Nat.mul_mod, ha0] at h1; omega
        · exact ha1
      -- Step 6: (x + a²)/2 * (x - a²)/2 = b⁴ with coprime factors
      have hxa_lt : a ^ 2 < x := by nlinarith only [hEO_sq, ha_eq, hEpos, hx]
      have h4b4 : (x + a ^ 2) * (x - a ^ 2) = 4 * b ^ 4 := by
        have hEO_sub : (2 * b ^ 2) ^ 2 + (a ^ 2) ^ 2 = x ^ 2 := by
          rw [← hE_eq, ← ha_eq]; exact hEO_sq
        have hpow : (2 * b ^ 2) ^ 2 = 4 * b ^ 4 := by ring
        have hx2 : x ^ 2 - (a ^ 2) ^ 2 = 4 * b ^ 4 := by omega
        zify [hxa_lt.le, Nat.pow_le_pow_left hxa_lt.le 2] at hx2 ⊢
        linear_combination hx2
      set m := (x + a ^ 2) / 2
      set n := (x - a ^ 2) / 2
      have ha2_odd : a ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, ha_odd]
      have h2m : 2 * m = x + a ^ 2 := by omega
      have h2n : 2 * n = x - a ^ 2 := by omega
      have hm_pos : 0 < m := by omega
      have hn_pos : 0 < n := by omega
      have hmn_sum : m + n = x := by omega
      have hmn_sub : m - n = a ^ 2 := by omega
      have hmn_prod : m * n = b ^ 4 := by
        have h1 : (2 * m) * (2 * n) = 4 * b ^ 4 := by rw [h2m, h2n]; exact h4b4
        have : 4 * (m * n) = 4 * b ^ 4 := by linear_combination h1
        omega
      have hcop_xO : Nat.Coprime x O := by
        set d := Nat.gcd x O
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left O hx
        have hdx : d ∣ x := Nat.gcd_dvd_left x O
        have hdO : d ∣ O := Nat.gcd_dvd_right x O
        have hdE2 : d ^ 2 ∣ E ^ 2 := by
          rcases hdx with ⟨x', hx'⟩
          rcases hdO with ⟨O', hO'⟩
          have hsub : E ^ 2 = x ^ 2 - O ^ 2 := by omega
          have hle : O' ^ 2 ≤ x' ^ 2 := by
            have h1 : d ^ 2 * O' ^ 2 ≤ d ^ 2 * x' ^ 2 := by
              have : E ^ 2 + (d * O') ^ 2 = (d * x') ^ 2 := by rw [← hx', ← hO']; exact hEO_sq
              have h2 : (d * O') ^ 2 = d ^ 2 * O' ^ 2 := by ring
              have h3 : (d * x') ^ 2 = d ^ 2 * x' ^ 2 := by ring
              omega
            exact Nat.le_of_mul_le_mul_left h1 (by positivity)
          refine ⟨x' ^ 2 - O' ^ 2, ?_⟩
          rw [hsub, hx', hO']
          have hle2 : (d * O') ^ 2 ≤ (d * x') ^ 2 := by
            rw [mul_pow, mul_pow]; exact Nat.mul_le_mul_left (d ^ 2) hle
          zify [hle, hle2]
          ring
        have hdE : d ∣ E := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdE2
        have hd1 : d ∣ Nat.gcd E O := Nat.dvd_gcd hdE hdO
        rw [hcop_EO] at hd1
        exact Nat.eq_one_of_dvd_one hd1
      have hcop_mn : Nat.Coprime m n := by
        set d := Nat.gcd m n
        have hdm : d ∣ m := Nat.gcd_dvd_left m n
        have hdn : d ∣ n := Nat.gcd_dvd_right m n
        have hdx : d ∣ x := by rw [← hmn_sum]; exact dvd_add hdm hdn
        have hdO : d ∣ O := by
          rw [ha_eq, ← hmn_sub]
          exact Nat.dvd_sub hdm hdn
        have hd1 : d ∣ Nat.gcd x O := Nat.dvd_gcd hdx hdO
        rw [hcop_xO] at hd1
        exact Nat.eq_one_of_dvd_one hd1
      -- Step 7: m = c⁴, n = d⁴, so (c² + d²)(c² - d²) = a² with coprime factors, and c < x!
      rcases coprime_mul_eq_fourth hcop_mn hmn_prod with ⟨c, d, hm_eq, hn_eq⟩
      have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => by
        subst h0; simp at hm_eq; omega
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
        subst h0; simp at hn_eq; omega
      have hdc_lt : d < c := by
        by_contra hle
        have hpow : c ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have ha2_pos : 0 < a ^ 2 := by positivity
        omega
      have hdc2 : d ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hdc_lt.le 2
      have hdc4 : d ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left hdc_lt.le 4
      have hcd_prod : (c ^ 2 + d ^ 2) * (c ^ 2 - d ^ 2) = a ^ 2 := by
        have hsub : c ^ 4 - d ^ 4 = a ^ 2 := by rw [← hm_eq, ← hn_eq]; exact hmn_sub
        zify [hdc2, hdc4] at hsub ⊢
        linear_combination hsub
      have hcop_cd : Nat.Coprime c d := by
        have h1 : Nat.Coprime c (d ^ 4) := by
          rw [← hn_eq]
          exact hcop_mn.coprime_dvd_left ⟨c ^ 3, by rw [hm_eq]; ring⟩
        exact h1.coprime_dvd_right ⟨d ^ 3, by ring⟩
      have hcop_sum_diff : Nat.Coprime (c ^ 2 + d ^ 2) (c ^ 2 - d ^ 2) := by
        set k := Nat.gcd (c ^ 2 + d ^ 2) (c ^ 2 - d ^ 2)
        have hk1 : k ∣ c ^ 2 + d ^ 2 := Nat.gcd_dvd_left _ _
        have hk2 : k ∣ c ^ 2 - d ^ 2 := Nat.gcd_dvd_right _ _
        have hk_odd : Nat.Coprime k 2 := by
          have hk_a2 : k ∣ a ^ 2 := dvd_trans hk1 ⟨c ^ 2 - d ^ 2, hcd_prod.symm⟩
          refine Nat.coprime_two_right.mpr ?_
          rw [Nat.odd_iff]
          by_contra hk_even
          have h2k : 2 ∣ k := ⟨k / 2, by omega⟩
          rcases dvd_trans h2k hk_a2 with ⟨t, ht⟩
          omega
        have hk_2c2 : k ∣ 2 * c ^ 2 := by
          have h : c ^ 2 + d ^ 2 + (c ^ 2 - d ^ 2) = 2 * c ^ 2 := by omega
          rw [← h]
          exact dvd_add hk1 hk2
        have hk_2d2 : k ∣ 2 * d ^ 2 := by
          have h : c ^ 2 + d ^ 2 - (c ^ 2 - d ^ 2) = 2 * d ^ 2 := by omega
          rw [← h]
          exact Nat.dvd_sub hk1 hk2
        have hk_c2 : k ∣ c ^ 2 := hk_odd.dvd_of_dvd_mul_left hk_2c2
        have hk_d2 : k ∣ d ^ 2 := hk_odd.dvd_of_dvd_mul_left hk_2d2
        have hcop_c2d2 : Nat.Coprime (c ^ 2) (d ^ 2) := (hcop_cd.pow_left 2).pow_right 2
        have hk1' : k ∣ Nat.gcd (c ^ 2) (d ^ 2) := Nat.dvd_gcd hk_c2 hk_d2
        rw [hcop_c2d2] at hk1'
        exact Nat.eq_one_of_dvd_one hk1'
      rcases coprime_mul_eq_sq hcop_sum_diff hcd_prod with ⟨z', w', hz', hw'⟩
      have hz'_pos : 0 < z' := Nat.pos_of_ne_zero fun h0 => by
        subst h0; simp at hz'; nlinarith only [hc_pos, hz']
      have hw'_pos : 0 < w' := by
        have h1 : 0 < c ^ 2 - d ^ 2 := by
          have : d ^ 2 < c ^ 2 := Nat.pow_lt_pow_left hdc_lt (by norm_num)
          omega
        exact Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hw'; omega
      have hdiff' : w' ^ 2 + d ^ 2 = c ^ 2 := by omega
      have hc_lt_x : c < x := by
        have hc_le_c4 : c ≤ c ^ 4 := by
          calc c = c * 1 := (mul_one c).symm
            _ ≤ c * c ^ 3 := Nat.mul_le_mul_left c (Nat.one_le_pow 3 c hc_pos)
            _ = c ^ 4 := by ring
        have hd4_pos : 0 < d ^ 4 := by positivity
        omega
      exact ih c hc_lt_x d z' w' hc_pos hd_pos hz'_pos hw'_pos hz' hdiff'
    · -- g > 1: divide x, y, z, w by g for strict descent
      have hg_gt1 : 1 < g := by omega
      have hgx : g ∣ x := Nat.gcd_dvd_left x y
      have hgy : g ∣ y := Nat.gcd_dvd_right x y
      rcases hgx with ⟨x', hx'⟩
      rcases hgy with ⟨y', hy'⟩
      have hgz2 : g ^ 2 ∣ z ^ 2 := by
        refine ⟨x' ^ 2 + y' ^ 2, ?_⟩
        rw [← hsum, hx', hy']; ring
      have hgw2 : g ^ 2 ∣ w ^ 2 := by
        have hle : y' ^ 2 ≤ x' ^ 2 := by
          have h1 : g ^ 2 * y' ^ 2 ≤ g ^ 2 * x' ^ 2 := by
            have : w ^ 2 + (g * y') ^ 2 = (g * x') ^ 2 := by rw [← hx', ← hy']; exact hdiff
            have h2 : (g * y') ^ 2 = g ^ 2 * y' ^ 2 := by ring
            have h3 : (g * x') ^ 2 = g ^ 2 * x' ^ 2 := by ring
            omega
          exact Nat.le_of_mul_le_mul_left h1 (by positivity)
        refine ⟨x' ^ 2 - y' ^ 2, ?_⟩
        have hsub : w ^ 2 = x ^ 2 - y ^ 2 := by omega
        rw [hsub, hx', hy']
        have hle2 : (g * y') ^ 2 ≤ (g * x') ^ 2 := by
          rw [mul_pow, mul_pow]; exact Nat.mul_le_mul_left (g ^ 2) hle
        zify [hle, hle2]
        ring
      have hgz : g ∣ z := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgz2
      have hgw : g ∣ w := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hgw2
      rcases hgz with ⟨z', hz'⟩
      rcases hgw with ⟨w', hw'⟩
      have hx'_pos : 0 < x' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hx'; omega
      have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hy'; omega
      have hz'_pos : 0 < z' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hz'; omega
      have hw'_pos : 0 < w' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hw'; omega
      have hsum' : x' ^ 2 + y' ^ 2 = z' ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hgpos.ne')
        calc g ^ 2 * (x' ^ 2 + y' ^ 2) = (g * x') ^ 2 + (g * y') ^ 2 := by ring
          _ = x ^ 2 + y ^ 2 := by rw [← hx', ← hy']
          _ = z ^ 2 := hsum
          _ = (g * z') ^ 2 := by rw [hz']
          _ = g ^ 2 * z' ^ 2 := by ring
      have hdiff' : w' ^ 2 + y' ^ 2 = x' ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hgpos.ne')
        calc g ^ 2 * (w' ^ 2 + y' ^ 2) = (g * w') ^ 2 + (g * y') ^ 2 := by ring
          _ = w ^ 2 + y ^ 2 := by rw [← hw', ← hy']
          _ = x ^ 2 := hdiff
          _ = (g * x') ^ 2 := by rw [hx']
          _ = g ^ 2 * x' ^ 2 := by ring
      have hx'_lt : x' < x := by nlinarith only [hx', hx'_pos, hg_gt1]
      exact ih x' hx'_lt y' z' w' hx'_pos hy'_pos hz'_pos hw'_pos hsum' hdiff'

private lemma rat_num_natAbs_cast {q : ℚ} (hq : 0 < q) : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
  have hden : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hnum_q : (0 : ℚ) < (q.num : ℚ) := by
    have h := Rat.num_div_den q
    rw [← h] at hq
    exact (div_pos_iff_of_pos_right hden).mp hq
  have hnum_z : (0 : ℤ) ≤ q.num := by exact_mod_cast hnum_q.le
  have hcast : ((q.num.natAbs : ℤ) : ℚ) = (q.num : ℚ) := by
    rw [Int.natAbs_of_nonneg hnum_z]
  simpa using hcast

private lemma rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  conv_lhs => arg 1; rw [← Rat.num_div_den q]
  exact div_mul_cancel₀ _ hne

/-- **ibn-al-khawwam-01-sum-diff-squares** (Problem 1, Fazlıoğlu 1995 Appendix 2, p. 123).
There do not exist two positive rational squares whose sum and difference are both squares
(`x² + y² = z²`, `x² - y² = w²`). -/
def IbnAlKhawwam01SumDiffSquares : Prop :=
  ¬ ∃ x y z w : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
    x ^ 2 + y ^ 2 = z ^ 2 ∧ x ^ 2 - y ^ 2 = w ^ 2

theorem IbnAlKhawwam01SumDiffSquares_true : IbnAlKhawwam01SumDiffSquares := by
  rintro ⟨x, y, z, w, hx, hy, hz, hw, hsum, hdiff⟩
  set D : ℕ := x.den * y.den * z.den * w.den
  have hDpos : 0 < D := by
    have := x.pos; have := y.pos; have := z.pos; have := w.pos
    positivity
  set a : ℕ := x.num.natAbs * (y.den * z.den * w.den)
  set b : ℕ := y.num.natAbs * (x.den * z.den * w.den)
  set c : ℕ := z.num.natAbs * (x.den * y.den * w.den)
  set d : ℕ := w.num.natAbs * (x.den * y.den * z.den)
  have ha_q : (a : ℚ) = x * (D : ℚ) := by
    dsimp only [a, D]; push_cast
    rw [rat_num_natAbs_cast hx, ← rat_mul_den_eq_num x]; ring
  have hb_q : (b : ℚ) = y * (D : ℚ) := by
    dsimp only [b, D]; push_cast
    rw [rat_num_natAbs_cast hy, ← rat_mul_den_eq_num y]; ring
  have hc_q : (c : ℚ) = z * (D : ℚ) := by
    dsimp only [c, D]; push_cast
    rw [rat_num_natAbs_cast hz, ← rat_mul_den_eq_num z]; ring
  have hd_q : (d : ℚ) = w * (D : ℚ) := by
    dsimp only [d, D]; push_cast
    rw [rat_num_natAbs_cast hw, ← rat_mul_den_eq_num w]; ring
  have hsum_nat : a ^ 2 + b ^ 2 = c ^ 2 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ha_q, hb_q, hc_q]
    linear_combination (D : ℚ) ^ 2 * hsum
  have hdiff_nat : d ^ 2 + b ^ 2 = a ^ 2 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ha_q, hb_q, hd_q]
    linear_combination -(D : ℚ) ^ 2 * hdiff
  have ha_pos : 0 < a := by
    have : 0 < (a : ℚ) := by rw [ha_q]; positivity
    exact_mod_cast this
  have hb_pos : 0 < b := by
    have : 0 < (b : ℚ) := by rw [hb_q]; positivity
    exact_mod_cast this
  have hc_pos : 0 < c := by
    have : 0 < (c : ℚ) := by rw [hc_q]; positivity
    exact_mod_cast this
  have hd_pos : 0 < d := by
    have : 0 < (d : ℚ) := by rw [hd_q]; positivity
    exact_mod_cast this
  exact no_nat_sum_diff_squares a b c d ha_pos hb_pos hc_pos hd_pos hsum_nat hdiff_nat

/-- **ibn-al-khawwam-03-right-triangle-square-sides** (Problem 3, Fazlıoğlu 1995 Appendix 2, p. 123).
There is no right triangle with positive rational sides that are all squares (`x⁴ + y⁴ = z⁴`). -/
def IbnAlKhawwam03RightTriangleSquareSides : Prop :=
  ¬ ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 + y ^ 4 = z ^ 4

theorem IbnAlKhawwam03RightTriangleSquareSides_true : IbnAlKhawwam03RightTriangleSquareSides := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  set D : ℕ := x.den * y.den * z.den
  have hDpos : 0 < D := by
    have := x.pos; have := y.pos; have := z.pos; positivity
  set a : ℕ := x.num.natAbs * (y.den * z.den)
  set b : ℕ := y.num.natAbs * (x.den * z.den)
  set c : ℕ := z.num.natAbs * (x.den * y.den)
  have ha_q : (a : ℚ) = x * (D : ℚ) := by
    dsimp only [a, D]; push_cast
    rw [rat_num_natAbs_cast hx, ← rat_mul_den_eq_num x]; ring
  have hb_q : (b : ℚ) = y * (D : ℚ) := by
    dsimp only [b, D]; push_cast
    rw [rat_num_natAbs_cast hy, ← rat_mul_den_eq_num y]; ring
  have hc_q : (c : ℚ) = z * (D : ℚ) := by
    dsimp only [c, D]; push_cast
    rw [rat_num_natAbs_cast hz, ← rat_mul_den_eq_num z]; ring
  have hnat : a ^ 4 + b ^ 4 = c ^ 4 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ha_q, hb_q, hc_q]
    linear_combination (D : ℚ) ^ 4 * heq
  have ha_ne : a ≠ 0 := by
    have : 0 < (a : ℚ) := by rw [ha_q]; positivity
    exact (Nat.cast_pos (α := ℚ).mp this).ne'
  have hb_ne : b ≠ 0 := by
    have : 0 < (b : ℚ) := by rw [hb_q]; positivity
    exact (Nat.cast_pos (α := ℚ).mp this).ne'
  have hc_ne : c ≠ 0 := by
    have : 0 < (c : ℚ) := by rw [hc_q]; positivity
    exact (Nat.cast_pos (α := ℚ).mp this).ne'
  exact fermatLastTheoremFour a b c ha_ne hb_ne hc_ne hnat

private lemma no_nat_five_sq (a : ℕ) : ∀ u : ℕ, 0 < a → 5 * a ^ 2 ≠ u ^ 2 := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro u ha heq
    have h5u2 : 5 ∣ u ^ 2 := ⟨a ^ 2, heq.symm⟩
    have h5u : 5 ∣ u := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5u2
    rcases h5u with ⟨v, rfl⟩
    have ha2 : a ^ 2 = 5 * v ^ 2 := by nlinarith
    have h5a2 : 5 ∣ a ^ 2 := ⟨v ^ 2, ha2⟩
    have h5a : 5 ∣ a := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5a2
    rcases h5a with ⟨a', rfl⟩
    have ha'_pos : 0 < a' := by omega
    have ha'_lt : a' < 5 * a' := by omega
    exact ih a' ha'_lt v ha'_pos (by nlinarith)

/-- **ibn-al-khawwam-09-golden-ratio-squares** (Problem 9, Fazlıoğlu 1995 Appendix 2, p. 124).
There do not exist two positive rational squares `X, Y` (in fact, any positive rationals `X, Y`)
such that `X · (X + Y) = Y²` (since this forces `Y / X = (1 + √5) / 2`, which is irrational). -/
def IbnAlKhawwam09GoldenRatioSquares : Prop :=
  ¬ ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ^ 2 * (x ^ 2 + y ^ 2) = (y ^ 2) ^ 2

theorem IbnAlKhawwam09GoldenRatioSquares_true : IbnAlKhawwam09GoldenRatioSquares := by
  rintro ⟨x, y, hx, hy, heq⟩
  set X : ℚ := x ^ 2
  set Y : ℚ := y ^ 2
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  set D : ℕ := X.den * Y.den
  have hDpos : 0 < D := by have := X.pos; have := Y.pos; positivity
  set a : ℕ := X.num.natAbs * Y.den
  set b : ℕ := Y.num.natAbs * X.den
  have ha_q : (a : ℚ) = X * (D : ℚ) := by
    dsimp only [a, D]; push_cast
    rw [rat_num_natAbs_cast hXpos, ← rat_mul_den_eq_num X]; ring
  have hb_q : (b : ℚ) = Y * (D : ℚ) := by
    dsimp only [b, D]; push_cast
    rw [rat_num_natAbs_cast hYpos, ← rat_mul_den_eq_num Y]; ring
  have hnat : a * (a + b) = b ^ 2 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ha_q, hb_q]
    linear_combination (D : ℚ) ^ 2 * heq
  have ha_pos : 0 < a := by
    have : 0 < (a : ℚ) := by rw [ha_q]; positivity
    exact_mod_cast this
  have hab : a < b := by nlinarith
  have h5 : 5 * a ^ 2 = (2 * b - a) ^ 2 := by
    zify [show a ≤ 2 * b by omega]
    zify at hnat
    linarith
  exact no_nat_five_sq a (2 * b - a) ha_pos h5

private lemma no_int_sq_add_sq_eq_35 (d : ℕ) :
    ∀ a b : ℤ, 0 < d → a ^ 2 + b ^ 2 ≠ 35 * (d : ℤ) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hd heq
    have hmod7 : ∀ x : ℤ, (x ^ 2) % 7 = 0 ∨ (x ^ 2) % 7 = 1 ∨ (x ^ 2) % 7 = 2 ∨ (x ^ 2) % 7 = 4 := by
      intro x
      have hr0 : 0 ≤ x % 7 := Int.emod_nonneg x (by norm_num)
      have hr7 : x % 7 < 7 := Int.emod_lt_of_pos x (by norm_num)
      have hsq : x ^ 2 % 7 = ((x % 7) * (x % 7)) % 7 := by rw [sq, Int.mul_emod]
      rw [hsq]
      interval_cases (x % 7) <;> norm_num
    have h7ab : (a ^ 2 + b ^ 2) % 7 = 0 := by
      rw [heq]
      have : 35 * (d : ℤ) ^ 2 = 7 * (5 * (d : ℤ) ^ 2) := by ring
      rw [this]
      omega
    have ha_m := hmod7 a
    have hb_m := hmod7 b
    have ha0 : a ^ 2 % 7 = 0 := by omega
    have hb0 : b ^ 2 % 7 = 0 := by omega
    have h7a_dvd : (7 : ℤ) ∣ a := by
      have h1 : (7 : ℤ) ∣ a ^ 2 := Int.dvd_of_emod_eq_zero ha0
      have h2 : 7 ∣ a.natAbs ^ 2 := by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
      rcases (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h2 with ⟨t, ht⟩
      rcases Int.natAbs_eq a with hpos | hneg
      · exact ⟨(t : ℤ), by omega⟩
      · exact ⟨-(t : ℤ), by omega⟩
    have h7b_dvd : (7 : ℤ) ∣ b := by
      have h1 : (7 : ℤ) ∣ b ^ 2 := Int.dvd_of_emod_eq_zero hb0
      have h2 : 7 ∣ b.natAbs ^ 2 := by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
      rcases (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h2 with ⟨t, ht⟩
      rcases Int.natAbs_eq b with hpos | hneg
      · exact ⟨(t : ℤ), by omega⟩
      · exact ⟨-(t : ℤ), by omega⟩
    rcases h7a_dvd with ⟨a', rfl⟩
    rcases h7b_dvd with ⟨b', rfl⟩
    have h7d2 : 7 ∣ d ^ 2 := by
      have h7z : (7 : ℤ) ∣ 5 * (d : ℤ) ^ 2 := ⟨a' ^ 2 + b' ^ 2, by linarith⟩
      rcases h7z with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by nlinarith
      have h7n : 7 ∣ 5 * d ^ 2 := by
        refine ⟨k.toNat, ?_⟩
        zify
        rw [Int.toNat_of_nonneg hk0]
        exact hk
      exact (by decide : Nat.Coprime 7 5).dvd_of_dvd_mul_left h7n
    have h7d : 7 ∣ d := (by norm_num : Nat.Prime 7).dvd_of_dvd_pow h7d2
    rcases h7d with ⟨d', rfl⟩
    have hd'_pos : 0 < d' := by omega
    have hd'_lt : d' < 7 * d' := by omega
    have heq' : a' ^ 2 + b' ^ 2 = 35 * (d' : ℤ) ^ 2 := by
      push_cast at heq
      linarith
    exact ih d' hd'_lt a' b' hd'_pos heq'

/-- **ibn-al-khawwam-16-quadratic-10x-plus-10-minus-x2** (Problem 16, Fazlıoğlu 1995 Appendix 2, p. 124).
There is no rational number `x` for which `10x + 10 - x²` is a rational square (since
`(x - 5)² + y² = 35` has no rational solution modulo 7). -/
def IbnAlKhawwam16Quadratic10xPlus10MinusX2 : Prop :=
  ¬ ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ 10 * x + 10 - x ^ 2 = y ^ 2

theorem IbnAlKhawwam16Quadratic10xPlus10MinusX2_true : IbnAlKhawwam16Quadratic10xPlus10MinusX2 := by
  rintro ⟨x, y, _, _, heq⟩
  have hsum : (x - 5) ^ 2 + y ^ 2 = 35 := by linarith
  set u : ℚ := x - 5
  set d : ℕ := u.den * y.den
  have hd_pos : 0 < d := by have := u.pos; have := y.pos; positivity
  set a : ℤ := u.num * (y.den : ℤ)
  set b : ℤ := y.num * (u.den : ℤ)
  have ha_q : (a : ℚ) = u * (d : ℚ) := by
    dsimp only [a, d]; push_cast
    rw [← rat_mul_den_eq_num u]; ring
  have hb_q : (b : ℚ) = y * (d : ℚ) := by
    dsimp only [b, d]; push_cast
    rw [← rat_mul_den_eq_num y]; ring
  have hint : a ^ 2 + b ^ 2 = 35 * (d : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha_q, hb_q]
    linear_combination (d : ℚ) ^ 2 * hsum
  exact no_int_sq_add_sq_eq_35 d a b hd_pos hint

/-- **ibn-al-khawwam-19-double-quadratic** (Problem 19, Fazlıoğlu 1995 Appendix 2, p. 125).
Solvable problem from Ibn al-Khawwām's list: find a positive rational square `x²` such that
`x² + x + 2` and `x² - x - 2` are both squares (Genocchi 1885: `x = 34/15`, giving `(46/15)²`
and `(14/15)²`). -/
def IbnAlKhawwam19DoubleQuadratic : Prop :=
  ∃ x u v : ℚ, 0 < x ∧ 0 < u ∧ 0 < v ∧
    x ^ 2 + x + 2 = u ^ 2 ∧ x ^ 2 - x - 2 = v ^ 2

theorem IbnAlKhawwam19DoubleQuadratic_true : IbnAlKhawwam19DoubleQuadratic :=
  ⟨34 / 15, 46 / 15, 14 / 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **ibn-al-khawwam-20-quartic-square** (Problem 20, Fazlıoğlu 1995 Appendix 2, p. 125).
Solvable problem from Ibn al-Khawwām's list: find a positive rational square `x²` such that
`(x²)² + 10x + 10` is a square (Libri: `x = 3`, i.e., square `9`, giving `9² + 30 + 10 = 121 = 11²`). -/
def IbnAlKhawwam20QuarticSquare : Prop :=
  ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ^ 4 + 10 * x + 10 = y ^ 2

theorem IbnAlKhawwam20QuarticSquare_true : IbnAlKhawwam20QuarticSquare :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num⟩

/-- **ibn-al-khawwam-24-cube-into-two-cubes** (Problem 24, Fazlıoğlu 1995 Appendix 2, p. 125).
Fermat's Last Theorem for `n = 3`: a positive rational cube cannot be divided into two positive
rational cubes (`x³ + y³ = z³` has no positive rational solution). -/
def IbnAlKhawwam24CubeIntoTwoCubes : Prop :=
  ¬ ∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 3 + y ^ 3 = z ^ 3

theorem IbnAlKhawwam24CubeIntoTwoCubes_true : IbnAlKhawwam24CubeIntoTwoCubes := by
  rintro ⟨x, y, z, hx, hy, hz, heq⟩
  set D : ℕ := x.den * y.den * z.den
  have hDpos : 0 < D := by
    have := x.pos; have := y.pos; have := z.pos; positivity
  set a : ℕ := x.num.natAbs * (y.den * z.den)
  set b : ℕ := y.num.natAbs * (x.den * z.den)
  set c : ℕ := z.num.natAbs * (x.den * y.den)
  have ha_q : (a : ℚ) = x * (D : ℚ) := by
    dsimp only [a, D]; push_cast
    rw [rat_num_natAbs_cast hx, ← rat_mul_den_eq_num x]; ring
  have hb_q : (b : ℚ) = y * (D : ℚ) := by
    dsimp only [b, D]; push_cast
    rw [rat_num_natAbs_cast hy, ← rat_mul_den_eq_num y]; ring
  have hc_q : (c : ℚ) = z * (D : ℚ) := by
    dsimp only [c, D]; push_cast
    rw [rat_num_natAbs_cast hz, ← rat_mul_den_eq_num z]; ring
  have hnat : a ^ 3 + b ^ 3 = c ^ 3 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [ha_q, hb_q, hc_q]
    linear_combination (D : ℚ) ^ 3 * heq
  have ha_ne : a ≠ 0 := by
    have : 0 < (a : ℚ) := by rw [ha_q]; positivity
    exact (Nat.cast_pos (α := ℚ).mp this).ne'
  have hb_ne : b ≠ 0 := by
    have : 0 < (b : ℚ) := by rw [hb_q]; positivity
    exact (Nat.cast_pos (α := ℚ).mp this).ne'
  have hc_ne : c ≠ 0 := by
    have : 0 < (c : ℚ) := by rw [hc_q]; positivity
    exact (Nat.cast_pos (α := ℚ).mp this).ne'
  exact fermatLastTheoremThree a b c ha_ne hb_ne hc_ne hnat

/-- Predicate for Ibn al-Khawwām #26: `n` can be written as `x³ + y²` with `x, y ∈ ℚ_{>0}`. -/
def IsCubePlusSquare (n : ℕ) : Prop :=
  ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 2 = n

/-- **ibn-al-khawwam-26-cube-and-square** (Problem 26, Fazlıoğlu 1995 Appendix 2, p. 125, `contested` / `open`).
Under the broad classification reading, there exists a general computable decision procedure
determining which positive integers `n` can be split into a positive rational cube plus a positive
rational square (`x³ + y² = n`). Remains unconditionally open (no resolution theorem). -/
def IbnAlKhawwam26CubeAndSquare : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ n : ℕ, 0 < n → (f n = true ↔ IsCubePlusSquare n)

/-- Predicate for Ibn al-Khawwām #27: `n` can be written as `x³ + y³` with `x, y ∈ ℚ_{>0}`. -/
def IsSumOfTwoCubes (n : ℕ) : Prop :=
  ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 3 = n

/-- **ibn-al-khawwam-27-two-cubes** (Problem 27, Fazlıoğlu 1995 Appendix 2, p. 125, `contested` / `open`).
Under the broad classification reading, there exists a general computable decision procedure
determining which positive integers `n` can be split into two positive rational cubes
(`x³ + y³ = n`). Remains unconditionally open (no resolution theorem). -/
def IbnAlKhawwam27TwoCubes : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ n : ℕ, 0 < n → (f n = true ↔ IsSumOfTwoCubes n)

end OldestOpen1277.IslamicTier1
