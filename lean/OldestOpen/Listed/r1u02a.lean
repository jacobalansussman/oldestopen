import Mathlib

/-!
# Susa TMS 6, catalogue problems (unit r1u02, half a)

Each line of the tablet is a question without an answer: "the square's area, plus (or minus) a sides,
is b; what is the side?". Each claim is stated as: the set of positive rational sides solving the
line's equation is exactly {r}, where r is the side the section is built on (worked out here, not on
the tablet). Sexagesimal place values are not written on the tablet; for each line they are fixed as
the one choice giving the section's common side (shown in each docstring). Bold *n* means 1/n;
"*7 7*" is 1/7 of 1/7; "2 *7*" is 2 times 1/7; "15" in obv. II 17 is 0;15.
-/

namespace OldestOpen.Listed.r1u02

private lemma uniq_add (a c r : ℚ) (hr : 0 < r) (hrr : r ^ 2 + a * r = c) (hc : 0 < c) :
    {x : ℚ | 0 < x ∧ x ^ 2 + a * x = c} = {r} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    have h3 : (x - r) * (x + r + a) = 0 := by linear_combination h - hrr
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · nlinarith [mul_pos hx hr]
  · rintro rfl; exact ⟨hr, hrr⟩

private lemma uniq_sub (a c r : ℚ) (hr : 0 < r) (hrr : r ^ 2 - a * r = c) (hc : 0 < c) :
    {x : ℚ | 0 < x ∧ x ^ 2 - a * x = c} = {r} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    have h3 : (x - r) * (x + r - a) = 0 := by linear_combination h - hrr
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · nlinarith [mul_pos hx hr]
  · rintro rfl; exact ⟨hr, hrr⟩

/-- susa-tms-06-oi-17 (obv. I 17): "[a-šà nigin] 2 *11 11* uš dah 1,41,50,2[5]" -- To the square's area add 2 (times 1/11 of 1/11) of the side: 1,41,50,25. Read b = 1,41;50,25; the side is 10;05. -/
def c01 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (2 * (1 / 11 * (1 / 11))) * x = 1 * 60 + 41 + 50 / 60 + 25 / 60 ^ 2} = {121 / 12}

theorem c01_true : c01 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-18 (obv. I 18): "[a-šà nig]in *11 7* uš dah 41,15,25" -- To the square's area add 1/11 of 1/7 of the side: 41,15,25. Read b = 41;15,25; the side is 6;25. -/
def c02 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 / 11 * (1 / 7)) * x = 41 + 15 / 60 + 25 / 60 ^ 2} = {77 / 12}

theorem c02_true : c02 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-19 (obv. I 19): "[a-šà nig]in 2 *11 7* uš dah-ma 41,20,25" -- To the square's area add 2 (times 1/11 of 1/7) of the side: 41,20,25. Read b = 41;20,25; the side is 6;25. -/
def c03 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (2 * (1 / 11 * (1 / 7))) * x = 41 + 20 / 60 + 25 / 60 ^ 2} = {77 / 12}

theorem c03_true : c03 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-20 (obv. I 20): "[a-šà] nigin <1> ⅔ uš dah-ma 1,5" -- The square's area, add <1> 2/3 sides: 1,5. Read b = 1;05; the side is 0;30. -/
def c04 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 2 / 3) * x = 1 + 5 / 60} = {1 / 2}

theorem c04_true : c04 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-21 (obv. I 21): "[a-šà nig]in 1 ½ uš dah-ma 1" -- The square's area, add 1 1/2 sides: 1. Read b = 1; the side is 0;30. -/
def c05 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 1 / 2) * x = 1} = {1 / 2}

theorem c05_true : c05 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-22 (obv. I 22): "[a-šà nig]in 1 ⅓ uš dah-ma 55" -- The square's area, add 1 1/3 sides: 55. Read b = 0;55; the side is 0;30. -/
def c06 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 1 / 3) * x = 55 / 60} = {1 / 2}

theorem c06_true : c06 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-23 (obv. I 23): "[a-šà nig]in 1 *4* uš dah-ma 52,30" -- The square's area, add 1 1/4 sides: 52,30. Read b = 0;52,30; the side is 0;30. -/
def c07 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 1 / 4) * x = 52 / 60 + 30 / 60 ^ 2} = {1 / 2}

theorem c07_true : c07 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-24 (obv. I 24): "[a-šà nig]in 1 ⅓ *4* uš dah-ma 47,30" -- The square's area, add 1 and 1/3 of 1/4 sides: 47,30. Read b = 0;47,30; the side is 0;30. -/
def c08 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 1 / 3 * (1 / 4)) * x = 47 / 60 + 30 / 60 ^ 2} = {1 / 2}

theorem c08_true : c08 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-25 (obv. I 25): "[a-šà] nigin 1 *7* uš dah 1,0,25" -- The square's area, add 1 1/7 sides: 1,0,25. Read b = 1;00,25; the side is 0;35. -/
def c09 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 1 / 7) * x = 1 + 0 / 60 + 25 / 60 ^ 2} = {7 / 12}

theorem c09_true : c09 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-26 (obv. I 26): "[a-šà] nigin 1 2 *7* uš dah 1,5,25" -- The square's area, add 1 and 2/7 sides: 1,5,25. Read b = 1;05,25; the side is 0;35. -/
def c10 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 2 * (1 / 7)) * x = 1 + 5 / 60 + 25 / 60 ^ 2} = {7 / 12}

theorem c10_true : c10 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-27 (obv. I 27): "[a-šà] nigin 1 *7 7* uš dah-ma 20,50,25" -- The square's area, add 1 and 1/7 of 1/7 sides: 20,50,25. Read b = 20;50,25; the side is 4;05. -/
def c11 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 1 / 7 * (1 / 7)) * x = 20 + 50 / 60 + 25 / 60 ^ 2} = {49 / 12}

theorem c11_true : c11 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-28 (obv. I 28): "[a-šà] nigin 1 2 *7 7* uš dah 20,55,25" -- The square's area, add 1 and 2 (times 1/7 of 1/7) sides: 20,55,25. Read b = 20;55,25; the side is 4;05. -/
def c12 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 2 * (1 / 7 * (1 / 7))) * x = 20 + 55 / 60 + 25 / 60 ^ 2} = {49 / 12}

theorem c12_true : c12 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-29 (obv. I 29): "[a-šà nig]in 1 *11* uš dah [1,52,40],25" -- The square's area, add 1 1/11 sides: [1,52,40],25. Read b = 1,52;40,25; the side is 10;05. -/
def c13 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 1 / 11) * x = 1 * 60 + 52 + 40 / 60 + 25 / 60 ^ 2} = {121 / 12}

theorem c13_true : c13 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oi-30 (obv. I 30): "[a-š]à nigin [1 2 *11* dah 1,53,35,25]" -- The square's area, [add 1 and 2/11 (sides): 1,53,35,25]. Read b = 1,53;35,25; the side is 10;05. -/
def c14 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 + (1 + 2 * (1 / 11)) * x = 1 * 60 + 53 + 35 / 60 + 25 / 60 ^ 2} = {121 / 12}

theorem c14_true : c14 :=
  uniq_add _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-10 (obv. II 10): "i-na a-šà nígin-ia 1 uš zi-ma 1[4,30]" -- From my square's area I took away 1 side: 1[4,30]. Read b = 14,30; the side is 30. -/
def c15 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (1) * x = 14 * 60 + 30} = {30}

theorem c15_true : c15 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-11 (obv. II 11): "i-na a-šà nigin-ia <2> uš zi-ma 1[4]" -- From my square's area I took away <2> sides: 1[4]. Read b = 14,00; the side is 30. -/
def c16 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (2) * x = 14 * 60} = {30}

theorem c16_true : c16 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-12 (obv. II 12): "i-na a-šà nigin 3 uš zi-ma 13,30" -- From the square's area I took away 3 sides: 13,30. Read b = 13,30; the side is 30. -/
def c17 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (3) * x = 13 * 60 + 30} = {30}

theorem c17_true : c17 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-13 (obv. II 13): "i-na a-šà nigin 4 uš zi-ma 13" -- From the square's area I took away 4 sides: 13. Read b = 13,00; the side is 30. -/
def c18 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (4) * x = 13 * 60} = {30}

theorem c18_true : c18 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-14 (obv. II 14): "i-na a-šà nigin ⅔ uš zi-ma 14,[40]" -- From the square's area I took away 2/3 of the side: 14,[40]. Read b = 14,40; the side is 30. -/
def c19 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (2 / 3) * x = 14 * 60 + 40} = {30}

theorem c19_true : c19 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-15 (obv. II 15): "i-na a-šà nigin ½ uš zi-ma 14,[4]5" -- From the square's area I took away 1/2 of the side: 14,[4]5. Read b = 14,45; the side is 30. -/
def c20 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (1 / 2) * x = 14 * 60 + 45} = {30}

theorem c20_true : c20 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-16 (obv. II 16): "[i]-na a-šà nigin ⅓ uš zi-ma [14,50]" -- From the square's area I took away 1/3 of the side: [14,50]. Read b = 14,50; the side is 30. -/
def c21 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (1 / 3) * x = 14 * 60 + 50} = {30}

theorem c21_true : c21 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-17 (obv. II 17): "[i]-na a-šà nigin 15 uš zi-ma 14,[5]2,30" -- From the square's area I took away 15 (= 0;15) of the side: 14,[5]2,30. Read b = 14,52;30; the side is 30. -/
def c22 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (15 / 60) * x = 14 * 60 + 52 + 30 / 60} = {30}

theorem c22_true : c22 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-18 (obv. II 18): "[i-na] a-šà nigin ⅓ *4* uš zi 14,57,30" -- From the square's area I took away 1/3 of 1/4 of the side: 14,57,30. Read b = 14,57;30; the side is 30. -/
def c23 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (1 / 3 * (1 / 4)) * x = 14 * 60 + 57 + 30 / 60} = {30}

theorem c23_true : c23 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-21 (obv. II 21): "[i-na] a-šà nigin *7 7* uš zi 16,35,25" -- From the square's area I took away 1/7 of 1/7 of the side: 16,35,25. Read b = 16;35,25; the side is 4;05. -/
def c24 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (1 / 7 * (1 / 7)) * x = 16 + 35 / 60 + 25 / 60 ^ 2} = {49 / 12}

theorem c24_true : c24 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

/-- susa-tms-06-oii-22 (obv. II 22): "i-na a-šà nigin 2 *7 7* uš zi-[ma 1]6,30,25" -- From the square's area I took away 2 (times 1/7 of 1/7) of the side: [1]6,30,25. Read b = 16;30,25; the side is 4;05. -/
def c25 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - (2 * (1 / 7 * (1 / 7))) * x = 16 + 30 / 60 + 25 / 60 ^ 2} = {49 / 12}

theorem c25_true : c25 :=
  uniq_sub _ _ _ (by norm_num) (by norm_num) (by norm_num)

end OldestOpen.Listed.r1u02
