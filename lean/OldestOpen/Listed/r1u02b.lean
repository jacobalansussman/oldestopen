import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r1u02, half b: Susa TMS 6, TMS 15 and BM 80209

Conventions.
* A catalogue problem stated without an answer is read as the claim that its data determine the
  answer: the set of positive solutions is exactly the stated value.
* A circle's area is (circumference)^2 / 12, as in Old Babylonian practice; a "length" (US₂) of a
  circle is its circumference.
* Sexagesimal numbers carry no absolute place value; each docstring fixes the place values that
  the section's own entries require.
* "*11 11* uš" in TMS 6 is read "1/11 of 1/11 of the side" (coefficient 1/121); the parallel
  entries "*7 7* uš" (side 4;05, 4;05^2 - 4;05/49 = 16;35,25) confirm it.
-/

namespace OldestOpen.Listed.r1u02

open EuclideanGeometry

/-- A quadratic `a x^2 + b x = c` with `a, c > 0` has exactly one positive root. -/
private theorem quad_unique (p : ℚ → Prop) (a b c r : ℚ) (ha : 0 < a) (hr : 0 < r)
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

/-! ## Susa TMS 6 -/

/-- susa-tms-06-oii-23 (obv. II 23): "From the square's area I subtracted 1/11 of 1/11 of the side:
1,41,35,25." Side 10;05 here, so 1,41,35,25 = 1,41;35,25. -/
def c26 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - 1 / 11 * (1 / 11) * x = 1 * 60 + 41 + 35 / 60 + 25 / 60 ^ 2} = {121 / 12}

theorem c26_true : c26 := by
  unfold c26
  refine quad_unique _ 1 (-(1 / 11 * (1 / 11))) (1 * 60 + 41 + 35 / 60 + 25 / 60 ^ 2) (121 / 12) ?_ ?_ ?_
    ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- susa-tms-06-oii-24 (obv. II 24): "From the square's area I subtracted 2 (times) 1/11 of 1/11 of
the side: 1,41,30,25." Place values as obv. II 23: 1,41;30,25. -/
def c27 : Prop :=
  {x : ℚ | 0 < x ∧ x ^ 2 - 2 * (1 / 11 * (1 / 11)) * x = 1 * 60 + 41 + 30 / 60 + 25 / 60 ^ 2} =
    {121 / 12}

theorem c27_true : c27 := by
  unfold c27
  refine quad_unique _ 1 (-(2 * (1 / 11 * (1 / 11)))) (1 * 60 + 41 + 30 / 60 + 25 / 60 ^ 2) (121 / 12) ?_ ?_
    ?_ ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- susa-tms-06-ri-2 (rev. I 2-3): "From the square's area I subtracted 3 1/3 sides: 13,20."
Integer place values: 13,20 = 800. -/
def c28 : Prop := {x : ℚ | 0 < x ∧ x ^ 2 - (3 + 1 / 3) * x = 13 * 60 + 20} = {30}

theorem c28_true : c28 := by
  unfold c28
  refine quad_unique _ 1 (-(3 + 1 / 3)) (13 * 60 + 20) 30 ?_ ?_ ?_
    ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-! ## Susa TMS 15 -/

/-- susa-tms-15-rule (obv. 7-10, 12-15): "Square 12;30 ... square 10 ... subtract 1,40 from 2,36,15:
56,15. What is the square root? 7;30." The rule used: in a right triangle the square of the
diagonal less the square of one side is the square of the other side, whose square root is that
side. -/
def c29 : Prop :=
  ∀ A B C : OldestOpen.Euclid.Pt, ∠ A B C = Real.pi / 2 →
    dist A C ^ 2 - dist A B ^ 2 = dist B C ^ 2 ∧ dist B C = √(dist A C ^ 2 - dist A B ^ 2)

theorem c29_true : c29 := by
  intro A B C h
  have h1 := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  have h2 : dist A C ^ 2 - dist A B ^ 2 = dist B C ^ 2 := by
    rw [dist_comm C B] at h1; linear_combination h1
  exact ⟨h2, by rw [h2, Real.sqrt_sq dist_nonneg]⟩

/-! ## BM 80209 -/

/-- bm-80209-o3 (obv. 3): "If it squares 20 (on each side), what is the dividing line (diagonal)?"
The diagonal `d` of a square of side 20 has d^2 = 20^2 + 20^2: no rational value; the real one is
20 √2. -/
def c30 : Prop :=
  {d : ℚ | 0 < d ∧ d ^ 2 = 20 ^ 2 + 20 ^ 2} = ∅ ∧
    {d : ℝ | 0 < d ∧ d ^ 2 = 20 ^ 2 + 20 ^ 2} = {20 * √2}

theorem c30_true : c30 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg (2 : ℝ)
  constructor
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, h⟩
    have h2 : (d / 20) ^ 2 = 2 := by rw [div_pow, h]; norm_num
    have hirr : Irrational (√2) := irrational_sqrt_two
    have : √(2 : ℝ) = |((d / 20 : ℚ) : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs]; congr 1; exact_mod_cast h2.symm
    exact hirr ⟨|d / 20|, by rw [this]; push_cast; rfl⟩
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hd, h⟩
      have h3 : (d - 20 * √2) * (d + 20 * √2) = 0 := by linear_combination h - 400 * hs
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · nlinarith
    · rintro rfl
      exact ⟨by positivity, by linear_combination 400 * hs⟩

/-- bm-80209-o5 (obv. 5): "If the area is 8,20, what is the circle (circumference)?"
Place value 8;20; area = c^2/12. -/
def c31 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 = 8 + 20 / 60} = {10}

theorem c31_true : c31 := by
  unfold c31
  refine quad_unique _ (1 / 12) 0 (8 + 20 / 60) 10 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o6 (obv. 6): "If the area is 2,13,20, what is the circle?" Place value 2,13;20. -/
def c32 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 = 2 * 60 + 13 + 20 / 60} = {40}

theorem c32_true : c32 := by
  unfold c32
  refine quad_unique _ (1 / 12) 0 (2 * 60 + 13 + 20 / 60) 40 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o7 (obv. 7): "If the area is 3,28,20, what is the circle?" Place value 3,28;20. -/
def c33 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 = 3 * 60 + 28 + 20 / 60} = {50}

theorem c33_true : c33 := by
  unfold c33
  refine quad_unique _ (1 / 12) 0 (3 * 60 + 28 + 20 / 60) 50 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o8 (obv. 8): "If the area is 5, what is the circle?" Place value 5,0 (a reading of 5
itself gives c^2 = 60, no rational circumference). -/
def c34 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 = 5 * 60} = {60}

theorem c34_true : c34 := by
  unfold c34
  refine quad_unique _ (1 / 12) 0 (5 * 60) 60 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o9 (obv. 9): "To the area of the circle I added 1/2 a length: 8,25."
Obv. 9 - rev. 5 all fit circumference 10,0 (area 8,20,0); so 8,25 = 8,25,0. -/
def c35 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 + 1 / 2 * c = 8 * 60 ^ 2 + 25 * 60} = {600}

theorem c35_true : c35 := by
  unfold c35
  refine quad_unique _ (1 / 12) (1 / 2) (8 * 60 ^ 2 + 25 * 60) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o10 (obv. 10): "From the area of the circle I <<added>> <took away> 1/2 a length: 8,15."
The tablet writes "add" (DAH; the editors emend to BA.ZI). Stated as written: c^2/12 + c/2 = 8,15,0;
its positive solution is 594 (the intended subtraction would give 600). -/
def c36 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 + 1 / 2 * c = 8 * 60 ^ 2 + 15 * 60} = {594}

theorem c36_true : c36 := by
  unfold c36
  refine quad_unique _ (1 / 12) (1 / 2) (8 * 60 ^ 2 + 15 * 60) 594 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o11 (obv. 11): "To the area of the circle I added 1 length: 8,30" (= 8,30,0). -/
def c37 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 + 1 * c = 8 * 60 ^ 2 + 30 * 60} = {600}

theorem c37_true : c37 := by
  unfold c37
  refine quad_unique _ (1 / 12) 1 (8 * 60 ^ 2 + 30 * 60) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o12 (obv. 12): "From the area of the circle I took away 1 length: 8,10" (= 8,10,0). -/
def c38 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 - 1 * c = 8 * 60 ^ 2 + 10 * 60} = {600}

theorem c38_true : c38 := by
  unfold c38
  refine quad_unique _ (1 / 12) (-1) (8 * 60 ^ 2 + 10 * 60) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o13 (obv. 13): "To the area of the circle I added 1 1/3 lengths: 8,33,20". -/
def c39 : Prop :=
  {c : ℚ | 0 < c ∧ c ^ 2 / 12 + (1 + 1 / 3) * c = 8 * 60 ^ 2 + 33 * 60 + 20} = {600}

theorem c39_true : c39 := by
  unfold c39
  refine quad_unique _ (1 / 12) (1 + 1 / 3) (8 * 60 ^ 2 + 33 * 60 + 20) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o14 (obv. 14): "From the area of the circle I took away 1 1/3 lengths: 8,06,40". -/
def c40 : Prop :=
  {c : ℚ | 0 < c ∧ c ^ 2 / 12 - (1 + 1 / 3) * c = 8 * 60 ^ 2 + 6 * 60 + 40} = {600}

theorem c40_true : c40 := by
  unfold c40
  refine quad_unique _ (1 / 12) (-(1 + 1 / 3)) (8 * 60 ^ 2 + 6 * 60 + 40) 600 ?_ ?_ ?_
    ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o15 (obv. 15): "To the area of the circle I added 1 1/2 lengths: 8,35" (= 8,35,0). -/
def c41 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 + (1 + 1 / 2) * c = 8 * 60 ^ 2 + 35 * 60} = {600}

theorem c41_true : c41 := by
  unfold c41
  refine quad_unique _ (1 / 12) (1 + 1 / 2) (8 * 60 ^ 2 + 35 * 60) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o16 (obv. 16): "From the area of the circle I took away 1 1/2 lengths: 8,05" (= 8,05,0). -/
def c42 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 - (1 + 1 / 2) * c = 8 * 60 ^ 2 + 5 * 60} = {600}

theorem c42_true : c42 := by
  unfold c42
  refine quad_unique _ (1 / 12) (-(1 + 1 / 2)) (8 * 60 ^ 2 + 5 * 60) 600 ?_ ?_ ?_
    ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-o17 (obv. 17): "To the area of the circle I added 1 2/3 lengths: 8,36,[40]". -/
def c43 : Prop :=
  {c : ℚ | 0 < c ∧ c ^ 2 / 12 + (1 + 2 / 3) * c = 8 * 60 ^ 2 + 36 * 60 + 40} = {600}

theorem c43_true : c43 := by
  unfold c43
  refine quad_unique _ (1 / 12) (1 + 2 / 3) (8 * 60 ^ 2 + 36 * 60 + 40) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-r1 (rev. 1): "From the area of the circle I took away 1 2/3 lengths: 8,03,[20]". -/
def c44 : Prop :=
  {c : ℚ | 0 < c ∧ c ^ 2 / 12 - (1 + 2 / 3) * c = 8 * 60 ^ 2 + 3 * 60 + 20} = {600}

theorem c44_true : c44 := by
  unfold c44
  refine quad_unique _ (1 / 12) (-(1 + 2 / 3)) (8 * 60 ^ 2 + 3 * 60 + 20) 600 ?_ ?_ ?_
    ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-r2 (rev. 2): "To the area of the circle I added 1 1/4 lengths: 8,32,[30]". -/
def c45 : Prop :=
  {c : ℚ | 0 < c ∧ c ^ 2 / 12 + (1 + 1 / 4) * c = 8 * 60 ^ 2 + 32 * 60 + 30} = {600}

theorem c45_true : c45 := by
  unfold c45
  refine quad_unique _ (1 / 12) (1 + 1 / 4) (8 * 60 ^ 2 + 32 * 60 + 30) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-r3 (rev. 3): "From the area of the circle I took away 1 1/4 lengths: 8,07,30". -/
def c46 : Prop :=
  {c : ℚ | 0 < c ∧ c ^ 2 / 12 - (1 + 1 / 4) * c = 8 * 60 ^ 2 + 7 * 60 + 30} = {600}

theorem c46_true : c46 := by
  unfold c46
  refine quad_unique _ (1 / 12) (-(1 + 1 / 4)) (8 * 60 ^ 2 + 7 * 60 + 30) 600 ?_ ?_ ?_
    ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-r4 (rev. 4): "To the area of the circle I added 1 1/5 lengths: 8,32" (= 8,32,0). -/
def c47 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 + (1 + 1 / 5) * c = 8 * 60 ^ 2 + 32 * 60} = {600}

theorem c47_true : c47 := by
  unfold c47
  refine quad_unique _ (1 / 12) (1 + 1 / 5) (8 * 60 ^ 2 + 32 * 60) 600 ?_ ?_ ?_ ?_
    (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- bm-80209-r5 (rev. 5): "From the area of the circle I took away 1 1/5 lengths: 8,08" (= 8,08,0). -/
def c48 : Prop := {c : ℚ | 0 < c ∧ c ^ 2 / 12 - (1 + 1 / 5) * c = 8 * 60 ^ 2 + 8 * 60} = {600}

theorem c48_true : c48 := by
  unfold c48
  refine quad_unique _ (1 / 12) (-(1 + 1 / 5)) (8 * 60 ^ 2 + 8 * 60) 600 ?_ ?_ ?_
    ?_ (fun x => ?_)
  all_goals first | (constructor <;> intro h <;> linear_combination h) | norm_num

/-- Two circles with circumferences differing by 10 and sum of areas `s`: the larger circumference
`x` satisfies `x^2 - 10 x + 50 = 6 s`. -/
private theorem two_circles (s r r' : ℚ) (hr' : r' = r - 10) (hr : 10 < r) (hrr : r ^ 2 - 10 * r + 50 = 6 * s)
    (hs : 50 < 6 * s) :
    {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = s ∧ p.1 - p.2 = 10} =
      {(r, r')} := by
  subst hr'
  have key := quad_unique (fun x => x ^ 2 - 10 * x = 6 * s - 50) 1 (-10) (6 * s - 50) r
    (by norm_num) (by linarith) (by linear_combination hrr) (by linarith)
    (fun x => by constructor <;> intro h <;> linear_combination h)
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, h1, h2⟩
    have hx' : x ∈ {x | 0 < x ∧ x ^ 2 - 10 * x = 6 * s - 50} :=
      ⟨hx, by have : y = x - 10 := by linarith
              subst this; linear_combination 6 * h1⟩
    rw [key] at hx'
    have : x = r := hx'
    exact ⟨this, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by linarith, by linarith, by linear_combination hrr / 6, by ring⟩

/-- bm-80209-r6 (rev. 6): "The areas of 2 circles I added: 41,40; circle exceeds circle by 10."
Circumferences `p.1 > p.2`; place value 41;40. -/
def c49 : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = 41 + 40 / 60 ∧ p.1 - p.2 = 10} =
    {(20, 10)}

theorem c49_true : c49 := by
  unfold c49
  exact two_circles (41 + 40 / 60) 20 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- bm-80209-r7 (rev. 7): "The areas of 2 circles I added: 3,28,20; circle exceeds circle by 10."
Place value 3,28;20. -/
def c50 : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = 3 * 60 + 28 + 20 / 60 ∧
    p.1 - p.2 = 10} = {(40, 30)}

theorem c50_true : c50 := by
  unfold c50
  exact two_circles (3 * 60 + 28 + 20 / 60) 40 30 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end OldestOpen.Listed.r1u02
