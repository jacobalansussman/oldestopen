import Mathlib

/-!
Unit r1u01, half b.

Conventions:
* Old Babylonian numbers are floating sexagesimal: a written number with digits giving
  the integer `B` stands for `B * 60^k` for some unknown integer `k`. A catalogue problem
  "the area of the square plus `a` sides is `B`; what is the side?" is stated as: for some
  placement `k` the data admit an exact (rational) positive side `x` with `x^2 + a x = B * 60^k`.
* Lengths in ninda (rods), areas in sar (square ninda), volumes in volume-sar
  (sar times cubit; 1 ninda = 12 cubits). Capacity in sila (1 ban2 = 10 sila).
* The area of a regular polygon with `n` sides of length `s` is `n s^2 / (4 tan (π/n))`.
-/

namespace OldestOpen.Listed.r1u01

/-- ybc-4657-lost-procedure-tablet-problems-9-18-p17 (YBC 4657 obv. 29-30):
"Area and volume added make 52;30, its depth 1/2 rod; length and width added make
6 1/2 rods. What are length and width?" -/
def c30 : Prop :=
  ∃ L W : ℚ, 0 < L ∧ 0 < W ∧ L * W + L * W * (12 * (1 / 2)) = 105 / 2 ∧ L + W = 13 / 2

theorem c30_true : c30 := ⟨5, 3 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- ybc-4657-lost-procedure-tablet-problems-9-18-p18 (YBC 4657 obv. 31-32):
"Area and volume added make 52;30, its depth 1/2 rod; the length exceeds the width by
3 1/2 rods. What are length and width?" -/
def c31 : Prop :=
  ∃ L W : ℚ, 0 < L ∧ 0 < W ∧ L * W + L * W * (12 * (1 / 2)) = 105 / 2 ∧ L - W = 7 / 2

theorem c31_true : c31 := ⟨5, 3 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- ybc-4698-p03 (YBC 4698 obv. i 7-11): "3 sila of first-quality oil per shekel, 1 ban2
2 sila of common oil per shekel. 1 shekel of silver I gave. Common oil and first-quality
oil I made equal and I bought." (Equal quantities `q` of each cost 1 shekel in all.) -/
def c33 : Prop := ∃ q : ℚ, 0 < q ∧ q / 3 + q / 12 = 1

theorem c33_true : c33 := ⟨12 / 5, by norm_num, by norm_num⟩

/-- susa-tms-02-r1 (TMS 2 reverse L1-L3): "(The square of the side of) the 7-gon multiply
by 4, take away one twelfth, and (you see) the area." -/
def c34 : Prop :=
  ∀ s : ℝ, 0 < s → 7 * s ^ 2 / (4 * Real.tan (Real.pi / 7)) = 4 * s ^ 2 - (4 * s ^ 2) / 12

theorem c34_false : ¬ c34 := by
  intro h
  have e := h 1 one_pos
  set x := Real.pi / 7 with hxdef
  have hx1 : 0.4485 < x := by have := Real.pi_gt_d2; rw [hxdef]; linarith
  have hx2 : x < 0.45 := by have := Real.pi_lt_d2; rw [hxdef]; linarith
  have hx0 : 0 < x := by linarith
  have hxle : |x| ≤ 1 := by rw [abs_of_pos hx0]; linarith
  have hcos : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht : 0 < Real.tan x := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])) hcos
  have e2 : 44 * Real.tan x = 21 := by
    rw [div_eq_iff (by positivity)] at e; nlinarith
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff hcos.ne'] at e2
  have hs := Real.sin_bound hxle
  have hc := Real.cos_bound hxle
  rw [abs_of_pos hx0] at hs hc
  have hs' := (abs_le.mp hs).1
  have hc' := (abs_le.mp hc).2
  have h2 : 0.2011 < x ^ 2 := by nlinarith
  have h3 : x ^ 3 < 0.091125 := by
    have : x ^ 3 < 0.45 ^ 3 := by gcongr
    norm_num at this ⊢; linarith
  have h4 : x ^ 4 < 0.0411 := by
    have : x ^ 4 < 0.45 ^ 4 := by gcongr
    norm_num at this ⊢; linarith
  nlinarith

/-- susa-tms-06-oi-1 (TMS 6 obv. I 1): "The area of the square, 1 side added: 45.
The square (side) is what?" -/
def c36 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 * x = 45 * (60 : ℚ) ^ k

theorem c36_true : c36 := ⟨-1, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-2 (TMS 6 obv. I 2): "The area of the square, 2 sides added: 1,15.
The square is what?" -/
def c37 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 2 * x = 75 * (60 : ℚ) ^ k

theorem c37_true : c37 := ⟨-1, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-3 (TMS 6 obv. I 3): "The area of the square, 3 sides added: 1,45.
The square is what?" -/
def c38 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 3 * x = 105 * (60 : ℚ) ^ k

theorem c38_true : c38 := ⟨-1, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-4 (TMS 6 obv. I 4): "The area of the square, 4 sides added: 2,15.
The square is what?" -/
def c39 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 4 * x = 135 * (60 : ℚ) ^ k

theorem c39_true : c39 := ⟨-1, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-5 (TMS 6 obv. I 5): "The area of the square, 2/3 side added: 35.
The square is what?" -/
def c40 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 2 / 3 * x = 35 * (60 : ℚ) ^ k

theorem c40_true : c40 := ⟨-1, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-6 (TMS 6 obv. I 6): "The area of the square, 1/2 side added: 30.
The square is what?" -/
def c41 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 2 * x = 30 * (60 : ℚ) ^ k

theorem c41_true : c41 := ⟨-1, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-7 (TMS 6 obv. I 7): "The area of the square, 1/3 side added: 25.
The square is what?" -/
def c42 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 3 * x = 25 * (60 : ℚ) ^ k

theorem c42_true : c42 := ⟨-1, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-8 (TMS 6 obv. I 8): "The area of my square, 1/4 side added: 22,30." -/
def c43 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 4 * x = 1350 * (60 : ℚ) ^ k

theorem c43_true : c43 := ⟨-2, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-9 (TMS 6 obv. I 9): "The area of my square, 1/3 of 1/4 side added:
17,30." -/
def c44 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 3 * (1 / 4) * x = 1050 * (60 : ℚ) ^ k

theorem c44_true : c44 := ⟨-2, 1 / 2, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-10 (TMS 6 obv. I 10): "The area of my square, 1/7 side added: 25,25." -/
def c45 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 7 * x = 1525 * (60 : ℚ) ^ k

theorem c45_true : c45 := ⟨-2, 7 / 12, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-11 (TMS 6 obv. I 11): "The area of my square, 2 sevenths side added:
30,25." -/
def c46 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 2 * (1 / 7) * x = 1825 * (60 : ℚ) ^ k

theorem c46_true : c46 := ⟨-2, 7 / 12, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-12 (TMS 6 obv. I 12): "The area of my square, 1/7 of 1/7 side added:
16,45,25." -/
def c47 : Prop :=
  ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 7 * (1 / 7) * x = 60325 * (60 : ℚ) ^ k

theorem c47_true : c47 := ⟨-2, 49 / 12, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-13 (TMS 6 obv. I 13): "The area of my square, 2 (times 1/7 of 1/7)
side added: 16,50,25." -/
def c48 : Prop :=
  ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 2 * (1 / 7 * (1 / 7)) * x = 60625 * (60 : ℚ) ^ k

theorem c48_true : c48 := ⟨-2, 49 / 12, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-14 (TMS 6 obv. I 14): "The area of the square, 1/11 side added:
55,25." -/
def c49 : Prop := ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 11 * x = 3325 * (60 : ℚ) ^ k

theorem c49_true : c49 := ⟨-2, 11 / 12, by norm_num, by norm_num⟩

/-- susa-tms-06-oi-16 (TMS 6 obv. I 16): "The area of the square, 1/11 of 1/11 side added:
[1,41,45,25]" (the number is restored by the editors). -/
def c50 : Prop :=
  ∃ k : ℤ, ∃ x : ℚ, 0 < x ∧ x ^ 2 + 1 / 11 * (1 / 11) * x = 366325 * (60 : ℚ) ^ k

theorem c50_true : c50 := ⟨-2, 121 / 12, by norm_num, by norm_num⟩

end OldestOpen.Listed.r1u01
