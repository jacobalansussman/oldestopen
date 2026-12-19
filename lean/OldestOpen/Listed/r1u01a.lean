import Mathlib

/-!
Conventions.
* "x has a reciprocal" (Babylonian igi) means x has a finite sexagesimal reciprocal:
  some natural m with x * m a power of 60. "igi nu" means it has none.
* A circle of radius r has area π r² and circumference 2πr.
* Babylonian sexagesimal values are taken at the place value the editors give;
  0;05 = 5/60, 0;20 = 20/60, 0;52,30 = 52/60 + 30/3600 = 7/8.
* The "diameter" (talli) of a triangle is the height of an equilateral triangle,
  which with side s satisfies h² + (s/2)² = s².
-/

namespace OldestOpen.Listed.r1u01

private lemma noRecip (p n : ℕ) (hp : p.Prime) (hpn : p ∣ n) (h60 : ¬ p ∣ 60) :
    ¬ ∃ m k : ℕ, n * m = 60 ^ k := by
  rintro ⟨m, k, h⟩
  exact h60 (hp.dvd_of_dvd_pow (h ▸ dvd_mul_of_dvd_left hpn m))

/-- dpa-39-metric-division-assignment-p1 (DPA 39 obv. 1-4). "4 gesh2 3 the length; 1 iku the
area; its front is to be found." No answer is written. Length 4 * 60 + 3 ninda, area 1 iku =
100 sar; the only positive front is 100 / 243 ninda. -/
def c01 : Prop := ∀ w : ℝ, (0 < w ∧ (4 * 60 + 3) * w = 100) ↔ w = 100 / 243

theorem c01_true : c01 := by
  intro w
  constructor
  · rintro ⟨-, h⟩; linarith
  · rintro rfl; norm_num

/-- itt-4-7375-girsu-reciprocal-table-nu-1. "7: igi nu" ... the numbers 7, 11, 13, 14, 17, 19,
21, 22, 23, 26, 28, 29, 31, 33, 34, 35, 37, 38, 39, 41-44, 46, 47, 49, 51-53, 55-59 are each
written "igi nu": its reciprocal does not exist. -/
def c06 : Prop :=
  ∀ n ∈ [7, 11, 13, 14, 17, 19, 21, 22, 23, 26, 28, 29, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43,
    44, 46, 47, 49, 51, 52, 53, 55, 56, 57, 58, 59], ¬ ∃ m k : ℕ, n * m = 60 ^ k

/-- hs-201-nippur-reciprocal-table-igi-nu. "7: igi nu; 11: igi nu; ...": 7, 11, 13, 14, 17, 19,
21, 22, 23, 26, 28, 29, 31 have no reciprocal. -/
def c07 : Prop :=
  ∀ n ∈ [7, 11, 13, 14, 17, 19, 21, 22, 23, 26, 28, 29, 31], ¬ ∃ m k : ℕ, n * m = 60 ^ k

/-- ist-ni-374-nippur-reciprocal-table-nu-1. "[The reciprocal of 7]: nu" ... the table writes
nu (none) for 7, 11, 13, 14, 17, 19, 21-23, 26, 28, 29, 31, 33-35, 37-39, 41-44, 46, 47, 49,
51-53, 55-59. -/
def c08 : Prop :=
  ∀ n ∈ [7, 11, 13, 14, 17, 19, 21, 22, 23, 26, 28, 29, 31, 33, 34, 35, 37, 38, 39, 41, 42, 43,
    44, 46, 47, 49, 51, 52, 53, 55, 56, 57, 58, 59], ¬ ∃ m k : ℕ, n * m = 60 ^ k

macro "nonreg" : tactic => `(tactic| first
  | exact noRecip 7 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 11 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 13 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 17 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 19 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 23 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 29 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 31 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 37 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 41 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 43 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 47 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 53 _ (by norm_num) (by decide) (by decide)
  | exact noRecip 59 _ (by norm_num) (by decide) (by decide))

theorem c06_true : c06 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  repeat' rcases hn with rfl | hn
  all_goals nonreg

theorem c07_true : c07 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  repeat' rcases hn with rfl | hn
  all_goals nonreg

theorem c08_true : c08 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  repeat' rcases hn with rfl | hn
  all_goals nonreg

/-- rhind-mathematical-papyrus-p61b. "To make two-thirds of an aliquot part. ... you are to
make its double and its six times: that is two-thirds of it. Behold it is done likewise in the
case of any aliquot part which may occur." (The "double" of 1/n is 1/(2n).) -/
def c09 : Prop :=
  ∀ n : ℕ, 0 < n → (2 / 3 : ℚ) * (1 / n) = 1 / (2 * n) + 1 / (6 * n)

theorem c09_true : c09 := by
  intro n hn
  have : (n : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- rhind-mathematical-papyrus-rule-ap (No. 64). "The mean share is 1 hekat. Take 1 from 10;
the remainder is 9. A half of the common difference is taken ... Multiply it 9 times ...
add it to the mean share": the largest share of n shares in arithmetic progression is the
mean share plus (n - 1) times half the common difference. -/
def c10 : Prop :=
  ∀ (n : ℕ) (a d : ℚ), 0 < n →
    (∑ i ∈ Finset.range n, (a + i * d)) / n + (n - 1) * (d / 2) = a + (n - 1) * d

private lemma apSum (a d : ℚ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (a + i * d) = n * a + d * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem c10_true : c10 := by
  intro n a d hn
  have : (n : ℚ) ≠ 0 := by positivity
  rw [apSum]
  field_simp
  ring

/-- rhind-mathematical-papyrus-rule-circle (No. 50). "Method of reckoning a circular piece of
land of diameter 9 khet. ... You are to subtract one-ninth of it, namely 1; remainder 8.
You are to multiply 8 eight times; it becomes 64. This is its area": the area of a circle of
diameter d is (d - d/9)². -/
def c11 : Prop := ∀ d : ℝ, 0 < d → Real.pi * (d / 2) ^ 2 = (d - d / 9) ^ 2

theorem c11_false : ¬ c11 := by
  intro h
  have h1 := h 1 one_pos
  have hp : Real.pi < 3.15 := by
    exact Real.pi_lt_d2
  nlinarith

/-- dhibai-im-67118-db2-146-rule. "Square 1, your length, ... square 0;45, the width, ... add
... 1;33,45; its square root is 1;15, your diagonal": the diagonal of a rectangle is the
square root of length squared plus width squared. Stated for the right-angled corner B of a
rectangle with length AB and width BC. -/
def c12 : Prop :=
  ∀ A B C : EuclideanSpace ℝ (Fin 2), EuclideanGeometry.angle A B C = Real.pi / 2 →
    dist A C = Real.sqrt (dist A B ^ 2 + dist B C ^ 2)

theorem c12_true : c12 := by
  intro A B C h
  rw [← EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two] at h
  rw [dist_comm C B, ← sq, ← sq, ← sq] at h
  rw [← h, Real.sqrt_sq dist_nonneg]

/-- harmal-compendium-im-52916-k01. "A circle: 0;05 is its constant": the area of a circle is
0;05 times the square of its circumference. -/
def c13 : Prop := ∀ r : ℝ, 0 < r → Real.pi * r ^ 2 = 5 / 60 * (2 * Real.pi * r) ^ 2

theorem c13_false : ¬ c13 := by
  intro h
  have h1 := h 1 one_pos
  have := Real.pi_gt_three
  nlinarith [Real.pi_pos]

/-- harmal-compendium-im-52916-k02. "The diameter of a circle: 0;20 is its constant": the
diameter is 0;20 times the circumference. -/
def c14 : Prop := ∀ r : ℝ, 0 < r → 2 * r = 20 / 60 * (2 * Real.pi * r)

theorem c14_false : ¬ c14 := by
  intro h
  have h1 := h 1 one_pos
  have := Real.pi_gt_three
  linarith

/-- harmal-compendium-im-52916-k05. "The diameter of a triangle: 0;52,30 is its constant":
the height of an equilateral triangle is 0;52,30 times its side. -/
def c15 : Prop :=
  ∀ s h : ℝ, 0 < s → 0 < h → h ^ 2 + (s / 2) ^ 2 = s ^ 2 → h = (52 / 60 + 30 / 3600) * s

theorem c15_false : ¬ c15 := by
  intro H
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have := H 1 (Real.sqrt 3 / 2) one_pos (by positivity) (by nlinarith)
  nlinarith

/-- str-364-vii (Str 364 rev. 10'-13'). "A triangle: length and upper width I do not know.
1 bur 2 eshe the area. From the upper width I went down 33;20 and the dividing line is 40.
What are the length and width?" Area 1 bur 2 eshe = 1800 + 2 * 600 sar; the triangle has its
upper width w on top and length (height) L, the dividing line runs parallel to the upper width,
so at depth d it measures w (L - d) / L. The positive solutions are exactly two. -/
def c16 : Prop :=
  ∀ L w : ℝ, (0 < L ∧ 0 < w ∧ w * L / 2 = 1800 + 2 * 600 ∧ 100 / 3 < L ∧
      w * (L - 100 / 3) / L = 40) ↔ ((L = 100 ∧ w = 60) ∨ (L = 50 ∧ w = 120))

theorem c16_true : c16 := by
  intro L w
  constructor
  · rintro ⟨hL, hw, hA, hLd, hD⟩
    have hA' : w * L = 6000 := by linarith
    rw [div_eq_iff hL.ne'] at hD
    have hlin : 40 * L = 6000 - 100 / 3 * w := by linear_combination hA' - hD
    have hq : (w - 60) * (w - 120) = 0 := by
      linear_combination (-6 / 5) * hA' + (3 * w / 100) * hlin
    rcases mul_eq_zero.1 hq with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- str-364-viii (Str 364 rev. 14'-15'). "A triangle, in it 2 strips; 30 the upper width,
4,30 the lower area; the lower length exceeds the upper length by 10." The dividing line is
parallel to the upper width; the upper strip has length L₁, the lower (the triangle at the
bottom) length L₂, so the dividing line is 30 L₂ / (L₁ + L₂). The lengths are 20 and 30. -/
def c17 : Prop :=
  ∀ L₁ L₂ : ℝ, (0 < L₁ ∧ 0 < L₂ ∧ L₂ = L₁ + 10 ∧
      (30 * L₂ / (L₁ + L₂)) * L₂ / 2 = 4 * 60 + 30) ↔ (L₁ = 20 ∧ L₂ = 30)

theorem c17_true : c17 := by
  intro L₁ L₂
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hD : L₁ + L₂ ≠ 0 := (by linarith : (0 : ℝ) < L₁ + L₂).ne'
    set t := 30 * L₂ / (L₁ + L₂) with ht
    have e : t * (L₁ + L₂) = 30 * L₂ := div_mul_cancel₀ _ hD
    have hq : (L₂ - 30) * (L₂ - 6) = 0 := by
      linear_combination (-L₂ / 30) * e + ((L₁ + L₂) / 15) * h4 - 18 * h3
    rcases mul_eq_zero.1 hq with h | h
    · constructor <;> linarith
    · exfalso; linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- str-364-ix (Str 364 rev. 16'-17'). "A triangle, in it 2 strips; 30 the upper width,
8 the upper area; the lower length exceeds the upper length by 10. What are the lengths?"
The written 8 is taken as 8,00 (= 480), the place value that fits (it gives the same
triangle as the problem before). Upper strip: a trapezoid of length L₁ between the upper
width 30 and the dividing line 30 L₂ / (L₁ + L₂). The lengths are 20 and 30. -/
def c18 : Prop :=
  ∀ L₁ L₂ : ℝ, (0 < L₁ ∧ 0 < L₂ ∧ L₂ = L₁ + 10 ∧
      (30 + 30 * L₂ / (L₁ + L₂)) / 2 * L₁ = 8 * 60) ↔ (L₁ = 20 ∧ L₂ = 30)

theorem c18_true : c18 := by
  intro L₁ L₂
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    subst h3
    have hD : L₁ + (L₁ + 10) ≠ 0 := by linarith
    set t := 30 * (L₁ + 10) / (L₁ + (L₁ + 10)) with ht
    have e : t * (L₁ + (L₁ + 10)) = 30 * (L₁ + 10) := div_mul_cancel₀ _ hD
    have hq : (L₁ - 20) * (3 * L₁ + 16) = 0 := by
      linear_combination ((2 * L₁ + 10) / 15) * h4 - (L₁ / 30) * e
    rcases mul_eq_zero.1 hq with h | h
    · constructor <;> linarith
    · exfalso; linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- ao-8862-p4 (AO 8862 c 25-30). "Length, width. Length and width I multiplied and built an
area. I turned back: length and width I added; it is equal to the area. Length, width and area
I added: 9. Length, width and area, what?" No answer is written; the positive solutions are
exactly area 4;30 with length and width 3 and 1;30 (in either order, as the words do not say
which is longer). -/
def c19 : Prop :=
  ∀ l w A : ℝ, (0 < l ∧ 0 < w ∧ l * w = A ∧ l + w = A ∧ l + w + A = 9) ↔
    (A = 9 / 2 ∧ ((l = 3 ∧ w = 3 / 2) ∨ (l = 3 / 2 ∧ w = 3)))

theorem c19_true : c19 := by
  intro l w A
  constructor
  · rintro ⟨hl, hw, hP, hS, hT⟩
    have hA : A = 9 / 2 := by linarith
    have hq : (l - 3) * (l - 3 / 2) = 0 := by
      linear_combination (l / 2) * hS + (l / 2) * hT - hP - hT / 2 + hS / 2
    refine ⟨hA, ?_⟩
    rcases mul_eq_zero.1 hq with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> norm_num

/-- `ishchali-im-31247-s7`: For all rationals l, w: (l>0, w = 2/3*l, and l*w + 1/3*(l*w) = 13,20 = 800) holds exactly when l = 30 and w = 20. -/
def c20 : Prop :=
  ∀ l w : ℚ, (0 < l ∧ w = 2 / 3 * l ∧ l * w + (1 / 3) * (l * w) = 13 * 60 + 20) ↔
    (l = 30 ∧ w = 20)

theorem c20_true : c20 := by
  intro l w
  constructor
  · rintro ⟨hl, rfl, h⟩
    have h2 : (l - 30) * (l + 30) = 0 := by linear_combination (9 / 8) * h
    rcases mul_eq_zero.1 h2 with h' | h'
    · constructor <;> linarith
    · exfalso; linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- `ishchali-im-31247-s8`: For all rationals l, w: (w = 2/3*l and l + w = 50) holds exactly when l = 30 and w = 20. -/
def c21 : Prop := ∀ l w : ℚ, (w = 2 / 3 * l ∧ l + w = 50) ↔ (l = 30 ∧ w = 20)

theorem c21_true : c21 := by
  intro l w
  constructor
  · rintro ⟨hw, h⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; norm_num

/-- `diyala-im-31210-s6`: The written arithmetic steps hold: (1/10)*100 = 10, 10*3 = 30, and 46;48 - 30 = 16;48. -/
def c22 : Prop :=
  (1 / 10 : ℚ) * 100 = 10 ∧ (10 : ℚ) * 3 = 30 ∧ (46 + 48 / 60 : ℚ) - 30 = 16 + 48 / 60

theorem c22_true : c22 := by
  unfold c22; norm_num

end OldestOpen.Listed.r1u01
