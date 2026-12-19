import Mathlib

/-!
# Answerless Old Babylonian problems, batch 1

Catalogue problems (Susa TMS 6, BM 80209, Tell Harmal IM 52672) that the tablets state without an answer.
Each problem is the set of its positive solutions. Where no positive rational solution exists, the
claim is that the rational set is empty and the real set is the stated surd.

Reading of "7 igi-7 uš" in TMS 6: "7 (sides and) a 7th of the side", coefficient 7 + 1/7. The unmarked
entries confirm it: with side 35 (resp. 55), 35^2 + 7*35 + 35/7 = 24,35 ... and 55^2 - 11*55 - 55/11 = 40,15.
Sexagesimal place values are fixed as each section's correct entries require (see each docstring).
A circle's area in Old Babylonian practice is (circumference)^2 / 12.
-/

namespace OldestOpen.Listed.Answerless1

section Lemmas
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A quadratic `a x^2 + b x = c` with `a, c > 0` has at most one positive root. -/
theorem quad_unique (p : K → Prop) (a b c r : K) (ha : 0 < a) (hr : 0 < r)
    (hrr : a * r ^ 2 + b * r = c) (hc : 0 < c) (hp : ∀ x, p x ↔ a * x ^ 2 + b * x = c) :
    {x | 0 < x ∧ p x} = {r} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hp]
  constructor
  · rintro ⟨hx, h⟩
    have h3 : (x - r) * (a * (x + r) + b) = 0 := by linear_combination h - hrr
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · have h5 : c = -(a * r * x) := by linear_combination x * h4 - h
      nlinarith [mul_pos (mul_pos ha hr) hx]
  · rintro rfl; exact ⟨hr, hrr⟩

end Lemmas

theorem not_isSquare_nat (n k : ℕ) (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) :
    ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r k with h | h
  · have := Nat.mul_le_mul h h; omega
  · have h' : k + 1 ≤ r := h
    have := Nat.mul_le_mul h' h'; omega

theorem rat_sq_ne (n k : ℕ) (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) (q : ℚ) :
    q ^ 2 ≠ (n : ℚ) := by
  intro h
  have hirr : Irrational (√(n : ℝ)) := irrational_sqrt_natCast_iff.2 (not_isSquare_nat n k h1 h2)
  have h' : ((q : ℝ)) ^ 2 = (n : ℝ) := by exact_mod_cast h
  have : √(n : ℝ) = |(q : ℝ)| := by rw [← h', Real.sqrt_sq_eq_abs]
  rw [this] at hirr
  exact hirr ⟨|q|, by simp⟩

/-- No positive rational root when the discriminant, scaled by `m^2`, is a non-square natural `n`. -/
theorem quad_empty (p : ℚ → Prop) (a b c m : ℚ) (n k : ℕ)
    (hp : ∀ x, p x ↔ a * x ^ 2 + b * x = c) (hD : m ^ 2 * (b ^ 2 + 4 * a * c) = (n : ℚ))
    (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) : {x | 0 < x ∧ p x} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hp]
  rintro ⟨-, h⟩
  apply rat_sq_ne n k h1 h2 (m * (2 * a * x + b))
  rw [← hD]; linear_combination (4 * a * m ^ 2) * h

/-! ## Susa TMS 6 -/

/-- obv. I 15: area of the square plus 2/11 of the side is 1,11,25 (sic). Side 0;55 in this section
(e.g. obv. I 14: 0;55^2 + 0;55/11 = 0;55,25), so 1,11,25 = 1;11,25. -/
def susa_tms_06_oi_15 : Set ℚ := {x | 0 < x ∧ x ^ 2 + 2 / 11 * x = 1 + 11 / 60 + 25 / 60 ^ 2}
def susa_tms_06_oi_15_real : Set ℝ := {x | 0 < x ∧ x ^ 2 + 2 / 11 * x = 1 + 11 / 60 + 25 / 60 ^ 2}
def susa_tms_06_oi_15_answer : Prop :=
  susa_tms_06_oi_15 = ∅ ∧ susa_tms_06_oi_15_real = {-1 / 11 + √522085 / 660}

theorem susa_tms_06_oi_15_answer_true : susa_tms_06_oi_15_answer := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 522085 by norm_num)
  have h0 := Real.sqrt_nonneg (522085 : ℝ)
  refine ⟨quad_empty _ 1 (2 / 11) (857 / 720) 330 522085 722
      (fun x => by constructor <;> intro h <;> linear_combination h) (by norm_num) (by norm_num)
      (by norm_num),
    quad_unique _ 1 (2 / 11) (857 / 720) _ (by norm_num) (by nlinarith)
      (by linear_combination (1 / 435600) * hs) (by norm_num)
      (fun x => by constructor <;> intro h <;> linear_combination h)⟩

/-- obv. II 1-2: to the square's area add 7 (sides and) 1/7 of the side: 24,30 (sic). Integer
place values (side 35: 35^2 + 7*35 + 5 = 24,35). -/
def susa_tms_06_oii_1 : Set ℚ := {x | 0 < x ∧ x ^ 2 + (7 + 1 / 7) * x = 24 * 60 + 30}
def susa_tms_06_oii_1_real : Set ℝ := {x | 0 < x ∧ x ^ 2 + (7 + 1 / 7) * x = 24 * 60 + 30}
def susa_tms_06_oii_1_answer : Prop :=
  susa_tms_06_oii_1 = ∅ ∧ susa_tms_06_oii_1_real = {(-25 + √72655) / 7}

theorem susa_tms_06_oii_1_answer_true : susa_tms_06_oii_1_answer := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 72655 by norm_num)
  have h0 := Real.sqrt_nonneg (72655 : ℝ)
  refine ⟨quad_empty _ 1 (50 / 7) 1470 (7 / 2) 72655 269
      (fun x => by constructor <;> intro h <;> linear_combination h) (by norm_num) (by norm_num)
      (by norm_num),
    quad_unique _ 1 (50 / 7) 1470 _ (by norm_num) (by nlinarith)
      (by linear_combination (1 / 49) * hs) (by norm_num)
      (fun x => by constructor <;> intro h <;> linear_combination h)⟩

/-- obv. II 3-4: to my square's area add 7 (sides and) 2/7 of the side: 24,35 (sic). Integer place values. -/
def susa_tms_06_oii_3 : Set ℚ := {x | 0 < x ∧ x ^ 2 + (7 + 2 / 7) * x = 24 * 60 + 35}
def susa_tms_06_oii_3_real : Set ℝ := {x | 0 < x ∧ x ^ 2 + (7 + 2 / 7) * x = 24 * 60 + 35}
def susa_tms_06_oii_3_answer : Prop :=
  susa_tms_06_oii_3 = ∅ ∧ susa_tms_06_oii_3_real = {(-51 + √291701) / 14}

theorem susa_tms_06_oii_3_answer_true : susa_tms_06_oii_3_answer := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 291701 by norm_num)
  have h0 := Real.sqrt_nonneg (291701 : ℝ)
  refine ⟨quad_empty _ 1 (51 / 7) 1475 7 291701 540
      (fun x => by constructor <;> intro h <;> linear_combination h) (by norm_num) (by norm_num)
      (by norm_num),
    quad_unique _ 1 (51 / 7) 1475 _ (by norm_num) (by nlinarith)
      (by linear_combination (1 / 196) * hs) (by norm_num)
      (fun x => by constructor <;> intro h <;> linear_combination h)⟩

/-- obv. II 5-6: to my square's area add 11 (sides and) <1/11> of the side: 1,0,35. Integer place values. -/
def susa_tms_06_oii_5 : Set ℚ := {x | 0 < x ∧ x ^ 2 + (11 + 1 / 11) * x = 1 * 60 ^ 2 + 0 * 60 + 35}
def susa_tms_06_oii_5_answer : Prop := susa_tms_06_oii_5 = {55}

theorem susa_tms_06_oii_5_answer_true : susa_tms_06_oii_5_answer :=
  quad_unique _ 1 (11 + 1 / 11) (1 * 60 ^ 2 + 0 * 60 + 35) 55 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => by constructor <;> intro h <;> linear_combination h)

/-- obv. II 7-8: to my square's area add 11 (sides and) 2/11 of the <side>: 1,0,40. Integer place values. -/
def susa_tms_06_oii_7 : Set ℚ := {x | 0 < x ∧ x ^ 2 + (11 + 2 / 11) * x = 1 * 60 ^ 2 + 0 * 60 + 40}
def susa_tms_06_oii_7_answer : Prop := susa_tms_06_oii_7 = {55}

theorem susa_tms_06_oii_7_answer_true : susa_tms_06_oii_7_answer :=
  quad_unique _ 1 (11 + 2 / 11) (1 * 60 ^ 2 + 0 * 60 + 40) 55 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => by constructor <;> intro h <;> linear_combination h)

/-- obv. II 19: from the square's area subtract 1/7 of the side: 15,24 (sic). Side 0;35 here
(0;35^2 - 0;05 = 0;15,25; the next line 0;35^2 - 0;10 = 0;10,25 checks), so 15,24 = 0;15,24. -/
def susa_tms_06_oii_19 : Set ℚ := {x | 0 < x ∧ x ^ 2 - 1 / 7 * x = 15 / 60 + 24 / 60 ^ 2}
def susa_tms_06_oii_19_real : Set ℝ := {x | 0 < x ∧ x ^ 2 - 1 / 7 * x = 15 / 60 + 24 / 60 ^ 2}
def susa_tms_06_oii_19_answer : Prop :=
  susa_tms_06_oii_19 = ∅ ∧ susa_tms_06_oii_19_real = {1 / 14 + √2886 / 105}

theorem susa_tms_06_oii_19_answer_true : susa_tms_06_oii_19_answer := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2886 by norm_num)
  have h0 := Real.sqrt_nonneg (2886 : ℝ)
  refine ⟨quad_empty _ 1 (-1 / 7) (77 / 300) (105 / 2) 2886 53
      (fun x => by constructor <;> intro h <;> linear_combination h) (by norm_num) (by norm_num)
      (by norm_num),
    quad_unique _ 1 (-1 / 7) (77 / 300) _ (by norm_num) (by positivity)
      (by linear_combination (1 / 11025) * hs) (by norm_num)
      (fun x => by constructor <;> intro h <;> linear_combination h)⟩

/-- obv. II 20: from my square's area subtract 2/7 of the side: 10,25 = 0;10,25. -/
def susa_tms_06_oii_20 : Set ℚ := {x | 0 < x ∧ x ^ 2 - 2 / 7 * x = 10 / 60 + 25 / 60 ^ 2}
def susa_tms_06_oii_20_answer : Prop := susa_tms_06_oii_20 = {7 / 12}

theorem susa_tms_06_oii_20_answer_true : susa_tms_06_oii_20_answer :=
  quad_unique _ 1 (-(2 / 7)) (10 / 60 + 25 / 60 ^ 2) (7 / 12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => by constructor <;> intro h <;> linear_combination h)

/-- rev. I 4-5: from the square's area subtract 4 sides and 1/4 side: 12,57 (sic),30. Integer place
values as in rev. I 2-3 (30^2 - 3 1/3 * 30 = 13,20), so 12,57,30 = 12,57;30. -/
def susa_tms_06_ri_4 : Set ℚ := {x | 0 < x ∧ x ^ 2 - (4 + 1 / 4) * x = 12 * 60 + 57 + 30 / 60}
def susa_tms_06_ri_4_real : Set ℝ := {x | 0 < x ∧ x ^ 2 - (4 + 1 / 4) * x = 12 * 60 + 57 + 30 / 60}
def susa_tms_06_ri_4_answer : Prop :=
  susa_tms_06_ri_4 = ∅ ∧ susa_tms_06_ri_4_real = {(17 + √50049) / 8}

theorem susa_tms_06_ri_4_answer_true : susa_tms_06_ri_4_answer := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 50049 by norm_num)
  have h0 := Real.sqrt_nonneg (50049 : ℝ)
  refine ⟨quad_empty _ 1 (-17 / 4) (1555 / 2) 4 50049 223
      (fun x => by constructor <;> intro h <;> linear_combination h) (by norm_num) (by norm_num)
      (by norm_num),
    quad_unique _ 1 (-17 / 4) (1555 / 2) _ (by norm_num) (by positivity)
      (by linear_combination (1 / 64) * hs) (by norm_num)
      (fun x => by constructor <;> intro h <;> linear_combination h)⟩

/-- rev. I 6-7: from my square's area subtract 7 (sides and) 1/7 of the side: 16,15. Integer place values. -/
def susa_tms_06_ri_6 : Set ℚ := {x | 0 < x ∧ x ^ 2 - (7 + 1 / 7) * x = 16 * 60 + 15}
def susa_tms_06_ri_6_answer : Prop := susa_tms_06_ri_6 = {35}

theorem susa_tms_06_ri_6_answer_true : susa_tms_06_ri_6_answer :=
  quad_unique _ 1 (-(7 + 1 / 7)) (16 * 60 + 15) 35 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => by constructor <;> intro h <;> linear_combination h)

/-- rev. I 8-9: from my square's area subtract 7 (sides and) <2> sevenths of the <side>: 16,10
(the editors' restorations followed). Integer place values. -/
def susa_tms_06_ri_8 : Set ℚ := {x | 0 < x ∧ x ^ 2 - (7 + 2 / 7) * x = 16 * 60 + 10}
def susa_tms_06_ri_8_answer : Prop := susa_tms_06_ri_8 = {35}

theorem susa_tms_06_ri_8_answer_true : susa_tms_06_ri_8_answer :=
  quad_unique _ 1 (-(7 + 2 / 7)) (16 * 60 + 10) 35 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => by constructor <;> intro h <;> linear_combination h)

/-- rev. I 10-11: from my square's area subtract 11 (sides and) 1/11 (of the side): 40,1[5].
Integer place values. -/
def susa_tms_06_ri_10 : Set ℚ := {x | 0 < x ∧ x ^ 2 - (11 + 1 / 11) * x = 40 * 60 + 15}
def susa_tms_06_ri_10_answer : Prop := susa_tms_06_ri_10 = {55}

theorem susa_tms_06_ri_10_answer_true : susa_tms_06_ri_10_answer :=
  quad_unique _ 1 (-(11 + 1 / 11)) (40 * 60 + 15) 55 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => by constructor <;> intro h <;> linear_combination h)

/-- rev. I 12-13: from the square's area subtract 11 (sides and) 2/11 of the side: [40,10] (restored).
Integer place values. -/
def susa_tms_06_ri_12 : Set ℚ := {x | 0 < x ∧ x ^ 2 - (11 + 2 / 11) * x = 40 * 60 + 10}
def susa_tms_06_ri_12_answer : Prop := susa_tms_06_ri_12 = {55}

theorem susa_tms_06_ri_12_answer_true : susa_tms_06_ri_12_answer :=
  quad_unique _ 1 (-(11 + 2 / 11)) (40 * 60 + 10) 55 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x => by constructor <;> intro h <;> linear_combination h)

/-! ## BM 80209 -/

/-- rev. 8: two circles (circumferences `p.1 > p.2`), sum of areas 5,39;40, one circumference exceeds
the other by 10. Area = circumference^2/12; place values as rev. 6, 7, 9 (41;40, 3,28;20, 8,28;20). -/
def bm_80209_r8 : Set (ℚ × ℚ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 - p.2 = 10 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = 5 * 60 + 39 + 40 / 60}
def bm_80209_r8_real : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 - p.2 = 10 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = 5 * 60 + 39 + 40 / 60}
def bm_80209_r8_answer : Prop :=
  bm_80209_r8 = ∅ ∧ bm_80209_r8_real = {(5 + √2013, -5 + √2013)}

theorem bm_80209_r8_answer_true : bm_80209_r8_answer := by
  constructor
  · ext ⟨x, y⟩
    simp only [bm_80209_r8, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h1, h2⟩
    have hsq : (y + 5) ^ 2 = 2013 := by linear_combination 6 * h2 - (x + y + 10) / 2 * h1
    exact rat_sq_ne 2013 44 (by norm_num) (by norm_num) (y + 5) (by rw [hsq]; norm_num)
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2013 by norm_num)
    have h0 := Real.sqrt_nonneg (2013 : ℝ)
    ext ⟨x, y⟩
    simp only [bm_80209_r8_real, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨-, hy, h1, h2⟩
      have hsq : (y + 5) ^ 2 = 2013 := by linear_combination 6 * h2 - (x + y + 10) / 2 * h1
      have hy5 : y + 5 = √2013 := by rw [← hsq, Real.sqrt_sq (by linarith)]
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨by positivity, by nlinarith, by ring, by linear_combination (1 / 6) * hs⟩

/-- rev. 10: area of the circle + its dividing line (diameter = circumference/3) + its circumference
= 8.32.20 (transliteration; the translation has 8 33 20). Place values as rev. 11-13: 8,32;20. -/
def bm_80209_r10 : Set ℚ := {c | 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 8 * 60 + 32 + 20 / 60}
def bm_80209_r10_real : Set ℝ := {c | 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 8 * 60 + 32 + 20 / 60}
def bm_80209_r10_answer : Prop :=
  bm_80209_r10 = ∅ ∧ bm_80209_r10_real = {-8 + 2 * √1553}

theorem bm_80209_r10_answer_true : bm_80209_r10_answer := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1553 by norm_num)
  have h0 := Real.sqrt_nonneg (1553 : ℝ)
  refine ⟨quad_empty _ (1 / 12) (4 / 3) (1537 / 3) 3 1553 39
      (fun x => by constructor <;> intro h <;> linear_combination h) (by norm_num) (by norm_num)
      (by norm_num),
    quad_unique _ (1 / 12) (4 / 3) (1537 / 3) _ (by norm_num) (by nlinarith)
      (by linear_combination (1 / 3) * hs) (by norm_num)
      (fun x => by constructor <;> intro h <;> linear_combination h)⟩

/-! ## Tell Harmal IM 52672 -/

/-- obv. 6: the width is 1/3 of the length, the area is 6;40; length `p.1`, width `p.2`.
(No sexagesimal placement of 6,40 makes 3 * area a rational square.) -/
def harmal_im_52672_o6 : Set (ℚ × ℚ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 = p.1 / 3 ∧ p.1 * p.2 = 6 + 40 / 60}
def harmal_im_52672_o6_real : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 = p.1 / 3 ∧ p.1 * p.2 = 6 + 40 / 60}
def harmal_im_52672_o6_answer : Prop :=
  harmal_im_52672_o6 = ∅ ∧ harmal_im_52672_o6_real = {(√20, √20 / 3)}

theorem harmal_im_52672_o6_answer_true : harmal_im_52672_o6_answer := by
  constructor
  · ext ⟨x, y⟩
    simp only [harmal_im_52672_o6, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h1, h2⟩
    have hsq : x ^ 2 = 20 := by linear_combination 3 * h2 - 3 * x * h1
    exact rat_sq_ne 20 4 (by norm_num) (by norm_num) x (by rw [hsq]; norm_num)
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 20 by norm_num)
    ext ⟨x, y⟩
    simp only [harmal_im_52672_o6_real, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, -, h1, h2⟩
      have hsq : x ^ 2 = 20 := by linear_combination 3 * h2 - 3 * x * h1
      have hx' : x = √20 := by rw [← hsq, Real.sqrt_sq hx.le]
      exact ⟨hx', by rw [h1, hx']⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by positivity, by positivity, rfl, by linear_combination (1 / 3) * hs⟩

end OldestOpen.Listed.Answerless1
