import Mathlib

/-!
# Unit r4u09, half b: Diophantus, Arithmetica IV-VI and On Polygonal Numbers (Tannery's Latin)

Conventions (not fixed by the rules):
* In the Arithmetica, Diophantus's "numbers" are positive rationals, since he computes with
  fractions (R2); "is a square" means "is the square of a rational" (`IsSquare` in ℚ). A "right
  triangle" is a triple of positive rationals a, b, c with a² + b² = c² (legs a, b, hypotenuse c),
  and its area is ab/2. "Triangular number" (IV.38) is x(x+1)/2 for a positive rational x, as
  Diophantus uses it with an unknown side.
* In On Polygonal Numbers the numbers are positive whole numbers. Text definitions used (R15):
  - `Hb.apSum d N` is the sum of the N numbers 1, 1 + d, 1 + 2d, ... ("numbers from unity in
    equal difference", counted with the unity);
  - `Hb.polygonal a N` is the polygonal number with a angles and side N, in the closed form
    N + (a - 2)·N(N-1)/2 (so that Prop. 5, which identifies the sums with polygonal numbers, is
    not true by definition);
  - an arithmetic progression of n terms is `x 0, ..., x (n-1)` with `x (i+1) = x i + d`, d > 0;
    "equal differences" (plural) needs at least three terms.
-/

namespace OldestOpen.Listed.r4u09

namespace Hb

/-- Sum of the N numbers 1, 1 + d, ..., 1 + (N-1) d (the unity counted). -/
def apSum (d N : ℕ) : ℕ := ∑ i ∈ Finset.range N, (1 + d * i)

/-- The polygonal number with `a` angles and side `N`. -/
def polygonal (a N : ℕ) : ℕ := N + (a - 2) * (N * (N - 1) / 2)

theorem apSum_eq (d N : ℕ) : apSum d N = N + d * (N * (N - 1) / 2) := by
  unfold apSum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_id]
  simp

theorem apSum_two (d N : ℕ) : 2 * (apSum d N : ℤ) = 2 * N + d * N * (N - 1) := by
  induction N with
  | zero => simp [apSum]
  | succ n ih =>
    have hs : apSum d (n + 1) = apSum d n + (1 + d * n) := Finset.sum_range_succ _ _
    rw [hs]; push_cast; linear_combination ih

theorem ap_formula (x : ℕ → ℕ) (d n : ℕ) (h : ∀ i, i + 1 < n → x (i + 1) = x i + d) :
    ∀ i, i < n → x i = x 0 + i * d := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [h i hi, ih (by omega)]; ring

theorem sq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases this with h|h|h|h|h|h|h|h <;> simp [pow_two, Int.mul_emod, h]

theorem odd_sq_mod8 (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases this with h|h|h|h <;> simp [pow_two, Int.mul_emod, h]

theorem sq_mod4 (x : ℤ) : (∃ t, x = 2 * t ∧ x ^ 2 = 4 * t ^ 2) ∨ x ^ 2 % 4 = 1 := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · left
    obtain ⟨t, rfl⟩ : ∃ t, x = 2 * t := ⟨x / 2, by omega⟩
    exact ⟨t, rfl, by ring⟩
  · right
    have : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases this with h' | h' <;> simp [pow_two, Int.mul_emod, h']

theorem sq_mod3 (x : ℤ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ x ^ 2 % 3 = 1 := by
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h|h|h <;> simp [pow_two, Int.mul_emod, h]

theorem three_sq (m : ℕ) : ∀ n : ℕ, ∀ P Q R D : ℤ, D.natAbs = n → D ≠ 0 →
    P ^ 2 + Q ^ 2 + R ^ 2 ≠ (8 * m + 7) * D ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P Q R D hn hD h
    rcases Int.emod_two_eq_zero_or_one D with hd | hd
    · obtain ⟨D1, rfl⟩ : ∃ D1, D = 2 * D1 := ⟨D / 2, by omega⟩
      have h4 : (P ^ 2 + Q ^ 2 + R ^ 2) % 4 = 0 := by
        rw [h, show (8 * (m : ℤ) + 7) * (2 * D1) ^ 2 = 4 * ((8 * m + 7) * D1 ^ 2) by ring]
        simp
      rcases sq_mod4 P with ⟨P1, rfl, hP⟩ | hP <;> rcases sq_mod4 Q with ⟨Q1, rfl, hQ⟩ | hQ <;>
        rcases sq_mod4 R with ⟨R1, rfl, hR⟩ | hR
      · have hD1 : D1 ≠ 0 := by rintro rfl; simp at hD
        have h' : P1 ^ 2 + Q1 ^ 2 + R1 ^ 2 = (8 * m + 7) * D1 ^ 2 := by
          have : (4 : ℤ) * (P1 ^ 2 + Q1 ^ 2 + R1 ^ 2) = 4 * ((8 * m + 7) * D1 ^ 2) := by
            linear_combination h
          exact mul_left_cancel₀ (by norm_num) this
        refine ih D1.natAbs ?_ P1 Q1 R1 D1 rfl hD1 h'
        rw [← hn, Int.natAbs_mul]
        have := Int.natAbs_pos.mpr hD1
        have h2 : (2 : ℤ).natAbs = 2 := rfl
        rw [h2]; omega
      all_goals omega
    · have hD8 := odd_sq_mod8 D hd
      have e : (8 * (m : ℤ) + 7) * D ^ 2 = 8 * ((m : ℤ) * D ^ 2) + 7 * D ^ 2 := by ring
      rw [e] at h
      generalize (m : ℤ) * D ^ 2 = w at h
      rcases sq_mod8 P with hP|hP|hP <;> rcases sq_mod8 Q with hQ|hQ|hQ <;>
        rcases sq_mod8 R with hR|hR|hR <;> omega

theorem two_sq : ∀ n : ℕ, ∀ P Q D : ℤ, D.natAbs = n → D ≠ 0 → P ^ 2 + Q ^ 2 ≠ 15 * D ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P Q D hn hD h
    rcases sq_mod3 P with ⟨hP0, hP⟩ | hP <;> rcases sq_mod3 Q with ⟨hQ0, hQ⟩ | hQ
    · obtain ⟨P1, rfl⟩ : ∃ t, P = 3 * t := ⟨P / 3, by omega⟩
      obtain ⟨Q1, rfl⟩ : ∃ t, Q = 3 * t := ⟨Q / 3, by omega⟩
      have h5 : 3 * (P1 ^ 2 + Q1 ^ 2) = 5 * D ^ 2 := by
        have : (3 : ℤ) * (3 * (P1 ^ 2 + Q1 ^ 2)) = 3 * (5 * D ^ 2) := by linear_combination h
        exact mul_left_cancel₀ (by norm_num) this
      have hD3 : D % 3 = 0 := by
        rcases sq_mod3 D with ⟨h0, _⟩ | h1
        · exact h0
        · omega
      obtain ⟨D1, rfl⟩ : ∃ t, D = 3 * t := ⟨D / 3, by omega⟩
      have hD1 : D1 ≠ 0 := by rintro rfl; simp at hD
      have h' : P1 ^ 2 + Q1 ^ 2 = 15 * D1 ^ 2 := by
        have : (3 : ℤ) * (P1 ^ 2 + Q1 ^ 2) = 3 * (15 * D1 ^ 2) := by linear_combination h5
        exact mul_left_cancel₀ (by norm_num) this
      refine ih D1.natAbs ?_ P1 Q1 D1 rfl hD1 h'
      rw [← hn, Int.natAbs_mul]
      have := Int.natAbs_pos.mpr hD1
      have h3 : (3 : ℤ).natAbs = 3 := rfl
      rw [h3]; omega
    all_goals omega

theorem num_eq (p : ℚ) : (p.num : ℚ) = p * p.den :=
  (div_eq_iff (Nat.cast_ne_zero.mpr p.den_nz)).mp (Rat.num_div_den p)

theorem clear3 (p q r : ℚ) : ∃ P Q R D : ℤ, D ≠ 0 ∧ (P : ℚ) = p * D ∧ (Q : ℚ) = q * D ∧
    (R : ℚ) = r * D := by
  refine ⟨p.num * q.den * r.den, q.num * p.den * r.den, r.num * p.den * q.den,
    p.den * q.den * r.den, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast mul_ne_zero (mul_ne_zero p.den_nz q.den_nz) r.den_nz
  · push_cast; rw [num_eq p]; ring
  · push_cast; rw [num_eq q]; ring
  · push_cast; rw [num_eq r]; ring

theorem clear2 (p q : ℚ) : ∃ P Q D : ℤ, D ≠ 0 ∧ (P : ℚ) = p * D ∧ (Q : ℚ) = q * D := by
  refine ⟨p.num * q.den, q.num * p.den, p.den * q.den, ?_, ?_, ?_⟩
  · exact_mod_cast mul_ne_zero p.den_nz q.den_nz
  · push_cast; rw [num_eq p]; ring
  · push_cast; rw [num_eq q]; ring

/-- No integer of the form 8m + 7 is a sum of three rational squares. -/
theorem no_three_sq_rat (m : ℕ) (p q r : ℚ) (h : p ^ 2 + q ^ 2 + r ^ 2 = 8 * m + 7) : False := by
  obtain ⟨P, Q, R, D, hD, hP, hQ, hR⟩ := clear3 p q r
  apply three_sq m D.natAbs P Q R D rfl hD
  have : ((P ^ 2 + Q ^ 2 + R ^ 2 : ℤ) : ℚ) = (((8 * m + 7) * D ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [hP, hQ, hR]; linear_combination (D : ℚ) ^ 2 * h
  exact_mod_cast this

/-- 15 is not a sum of two rational squares. -/
theorem no_two_sq_15 (p q : ℚ) (h : p ^ 2 + q ^ 2 = 15) : False := by
  obtain ⟨P, Q, D, hD, hP, hQ⟩ := clear2 p q
  apply two_sq D.natAbs P Q D rfl hD
  have : ((P ^ 2 + Q ^ 2 : ℤ) : ℚ) = ((15 * D ^ 2 : ℤ) : ℚ) := by
    push_cast; rw [hP, hQ]; linear_combination (D : ℚ) ^ 2 * h
  exact_mod_cast this

theorem c38_inj (a k u v : ℚ) (ha : 0 < a) (hk : 0 ≤ k) (hu : 0 < u) (hv : 0 < v)
    (hu2 : a < u ^ 2) (hv2 : a < v ^ 2)
    (h : (2 * (a + k * u) / (u ^ 2 - a) + 1) ^ 2 = (2 * (a + k * v) / (v ^ 2 - a) + 1) ^ 2) :
    u = v := by
  have hu' : 0 < u ^ 2 - a := by linarith
  have hv' : 0 < v ^ 2 - a := by linarith
  have hxu : 0 < 2 * (a + k * u) / (u ^ 2 - a) :=
    div_pos (by nlinarith [mul_nonneg hk hu.le]) hu'
  have hxv : 0 < 2 * (a + k * v) / (v ^ 2 - a) :=
    div_pos (by nlinarith [mul_nonneg hk hv.le]) hv'
  have h0 : ((2 * (a + k * u) / (u ^ 2 - a) + 1) - (2 * (a + k * v) / (v ^ 2 - a) + 1)) *
      ((2 * (a + k * u) / (u ^ 2 - a) + 1) + (2 * (a + k * v) / (v ^ 2 - a) + 1)) = 0 := by
    linear_combination h
  have h1 : 2 * (a + k * u) / (u ^ 2 - a) = 2 * (a + k * v) / (v ^ 2 - a) := by
    rcases mul_eq_zero.mp h0 with h2 | h2
    · linarith
    · linarith
  rw [div_eq_div_iff hu'.ne' hv'.ne'] at h1
  have h3 : (v - u) * (a * (u + v) + k * u * v + k * a) = 0 := by linear_combination h1 / 2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · nlinarith [mul_nonneg (mul_nonneg hk hu.le) hv.le, mul_nonneg hk ha.le, mul_pos ha hu,
      mul_pos ha hv]

end Hb

/-- diophantus-arithmetica-iv-21c. IV.21: "If three numbers are in proportion, the product of
the extremes is equal to the square of the mean." -/
def c26 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a / b = b / c → a * c = b ^ 2

theorem c26_true : c26 := by
  intro a b c ha hb hc h
  rw [div_eq_div_iff hb.ne' hc.ne'] at h
  linear_combination h

/-- diophantus-arithmetica-iv-28c. IV.28: "In such a question, every square number, divided
into its root and the remainder, makes two numbers whose product, plus their sum, is a cube." -/
def c27 : Prop :=
  ∀ x : ℚ, 1 < x → ∃ c : ℚ, 0 < c ∧ x * (x ^ 2 - x) + (x + (x ^ 2 - x)) = c ^ 3

theorem c27_true : c27 := fun x hx => ⟨x, by linarith, by ring⟩

/-- diophantus-arithmetica-iv-29c. IV.29: "Since every square, plus its root and 1/4, makes a
square whose root, less 1/2, makes the number which is the root of the first square ..." -/
def c28 : Prop :=
  ∀ x : ℚ, 0 < x → ∃ r : ℚ, 0 < r ∧ r ^ 2 = x ^ 2 + x + 1 / 4 ∧ r - 1 / 2 = x

theorem c28_true : c28 := fun x hx => ⟨x + 1 / 2, by linarith, by ring, by ring⟩

/-- diophantus-arithmetica-iv-31c. IV.31: "[3x + 18 = 5x², which equation is not rational.]
But 5, the coefficient of x², is a square plus one; this coefficient, multiplied into 18, with
the square of half of 3, the coefficient of x, that is 2 1/4, added, must make a square."
Stated: 5 is a square plus 1, and in general a x² = b x + c has a positive rational root only
when a·c + (b/2)² is a square. -/
def c29 : Prop :=
  (5 : ℚ) = 2 ^ 2 + 1 ∧
    ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → (∃ x : ℚ, 0 < x ∧ a * x ^ 2 = b * x + c) →
      IsSquare (a * c + (b / 2) ^ 2)

theorem c29_true : c29 := by
  refine ⟨by norm_num, ?_⟩
  rintro a b c - - - ⟨x, -, h⟩
  exact ⟨a * x - b / 2, by linear_combination (-a) * h⟩

/-- diophantus-arithmetica-iv-38c. IV.38: "Every triangular number, taken 8 times and with 1
added, becomes a square." -/
def c30 : Prop :=
  ∀ x : ℚ, 0 < x → IsSquare (8 * (x * (x + 1) / 2) + 1)

theorem c30_true : c30 := fun x _ => ⟨2 * x + 1, by ring⟩

/-- diophantus-arithmetica-v-3p. V.3, citing the Porisms: "If of two numbers each, and also
their product, plus the same given number, makes a square, they arise from two consecutive
squares." (Each number is one of two consecutive squares x², (x+1)², less the given number;
the root x is positive, as Diophantus's numbers are.) -/
def c31 : Prop :=
  ∀ n a b : ℚ, 0 < n → 0 < a → 0 < b → IsSquare (a + n) → IsSquare (b + n) →
    IsSquare (a * b + n) →
      ∃ x : ℚ, 0 < x ∧
        ((a = x ^ 2 - n ∧ b = (x + 1) ^ 2 - n) ∨ (b = x ^ 2 - n ∧ a = (x + 1) ^ 2 - n))

theorem c31_false : ¬ c31 := by
  intro h
  obtain ⟨x, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h 1 3 120 (by norm_num) (by norm_num) (by norm_num)
    ⟨2, by norm_num⟩ ⟨11, by norm_num⟩ ⟨19, by norm_num⟩
  · have hx : x = 58 := by linear_combination (h1 - h2) / 2
    subst hx; norm_num at h1
  · have hx : x = -59 := by linear_combination (h1 - h2) / 2
    subst hx; norm_num at h1

/-- diophantus-arithmetica-v-5p. V.5, citing the Porisms: "For every two consecutive squares
another number is found, namely twice the sum of both increased by 2, which becomes the greatest
of three numbers such that the product of any two, plus either the sum of both or the remaining
one, makes a square." -/
def c32 : Prop :=
  ∀ x : ℚ, 0 < x →
    let a := x ^ 2
    let b := (x + 1) ^ 2
    let c := 2 * (a + b) + 2
    a < c ∧ b < c ∧
    IsSquare (a * b + (a + b)) ∧ IsSquare (a * b + c) ∧
    IsSquare (a * c + (a + c)) ∧ IsSquare (a * c + b) ∧
    IsSquare (b * c + (b + c)) ∧ IsSquare (b * c + a)

theorem c32_true : c32 := by
  intro x hx
  refine ⟨by nlinarith, by nlinarith, ⟨x ^ 2 + x + 1, by ring⟩, ⟨x ^ 2 + x + 2, by ring⟩,
    ⟨2 * x ^ 2 + x + 2, by ring⟩, ⟨2 * x ^ 2 + x + 1, by ring⟩,
    ⟨2 * (x + 1) ^ 2 - (x + 1) + 2, by ring⟩, ⟨2 * (x + 1) ^ 2 - (x + 1) + 1, by ring⟩⟩

/-- diophantus-arithmetica-v-7c. V.7: "the square of the hypotenuse of every right triangle,
plus or minus four times the area, makes a square." -/
def c33 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    IsSquare (c ^ 2 + 4 * (a * b / 2)) ∧ IsSquare (c ^ 2 - 4 * (a * b / 2))

theorem c33_true : c33 := by
  intro a b c _ _ _ h
  exact ⟨⟨a + b, by linear_combination (-1 : ℚ) * h⟩, ⟨a - b, by linear_combination (-1 : ℚ) * h⟩⟩

/-- diophantus-arithmetica-v-11c. V.11 ("To divide unity into three numbers such that, the same
given number being added to each, each makes a square"): "The given number must be neither 2
nor any of those proceeding from 2 by the addition of 8." -/
def c34 : Prop :=
  ∀ a : ℚ, 0 < a →
    (∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 1 ∧
      IsSquare (x + a) ∧ IsSquare (y + a) ∧ IsSquare (z + a)) →
    ∀ k : ℕ, a ≠ 2 + 8 * k

theorem c34_true : c34 := by
  rintro a - ⟨x, y, z, -, -, -, hs, ⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩⟩ k rfl
  exact Hb.no_three_sq_rat (3 * k) p q r (by push_cast; linear_combination hs - hp - hq - hr)

/-- diophantus-arithmetica-v-16p. V.16, citing the Porisms: "The difference of any two cubes is
a sum of two cubes." -/
def c35 : Prop :=
  ∀ a b : ℚ, 0 < b → b < a → ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ a ^ 3 - b ^ 3 = x ^ 3 + y ^ 3

/-- diophantus-arithmetica-v-21c. V.21: "We seek three squares each of which plus 1 makes a
square. This comes from every right triangle: taking the square of one perpendicular, I divide
it by the square of the other perpendicular." -/
def c36 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    IsSquare (b ^ 2 / a ^ 2) ∧ IsSquare (b ^ 2 / a ^ 2 + 1)

theorem c36_true : c36 := by
  intro a b c ha _ _ h
  refine ⟨⟨b / a, by ring⟩, ⟨c / a, ?_⟩⟩
  field_simp
  linear_combination h

/-- diophantus-arithmetica-vi-l12c. VI.12, first lemma: "We must find two numbers such that
twice their product is a square, and the excess by which twice their product exceeds the
difference of their squares makes a square. But this happens with any two numbers whatever,
when the greater is twice the lesser." -/
def c37 : Prop :=
  ∀ m n : ℚ, 0 < m → 0 < n → m = 2 * n →
    IsSquare (2 * m * n) ∧ m ^ 2 - n ^ 2 < 2 * m * n ∧ IsSquare (2 * m * n - (m ^ 2 - n ^ 2))

theorem c37_true : c37 := by
  rintro m n - hn rfl
  exact ⟨⟨2 * n, by ring⟩, by nlinarith, ⟨n, by ring⟩⟩

/-- diophantus-arithmetica-vi-l12b. VI.12, second lemma: "Two numbers being given whose sum
makes a square, infinitely many squares will be found, each of which, multiplied into one of the
given numbers, with the other added, makes a square." -/
def c38 : Prop :=
  ∀ a b : ℚ, 0 < a → 0 < b → IsSquare (a + b) →
    Set.Infinite {s : ℚ | 0 < s ∧ IsSquare s ∧ IsSquare (a * s + b)}

theorem c38_true : c38 := by
  rintro a b ha hb ⟨k0, hk0⟩
  have hk : a + b = |k0| * |k0| := by rw [abs_mul_abs_self]; exact hk0
  have hk0' : 0 ≤ |k0| := abs_nonneg _
  generalize |k0| = k at hk hk0'
  let μ : ℕ → ℚ := fun n => (n : ℚ) + a + 1
  have hμ : ∀ n, 0 < μ n := fun n => by show 0 < (n : ℚ) + a + 1; positivity
  have hμ2 : ∀ n, a < (μ n) ^ 2 := fun n => by
    show a < ((n : ℚ) + a + 1) ^ 2
    nlinarith [(Nat.cast_nonneg n : (0 : ℚ) ≤ n)]
  let x : ℕ → ℚ := fun n => 2 * (a + k * μ n) / ((μ n) ^ 2 - a)
  refine Set.infinite_of_injective_forall_mem (f := fun n => (x n + 1) ^ 2) ?_ ?_
  · intro n1 n2 h
    have := Hb.c38_inj a k (μ n1) (μ n2) ha hk0' (hμ n1) (hμ n2) (hμ2 n1) (hμ2 n2) h
    simpa [μ] using this
  · intro n
    have hd : 0 < (μ n) ^ 2 - a := by linarith [hμ2 n]
    have hxpos : 0 < x n := div_pos (by nlinarith [mul_nonneg hk0' (hμ n).le]) hd
    have hx : x n * ((μ n) ^ 2 - a) = 2 * (a + k * μ n) := div_mul_cancel₀ _ hd.ne'
    show 0 < (x n + 1) ^ 2 ∧ IsSquare ((x n + 1) ^ 2) ∧ IsSquare (a * (x n + 1) ^ 2 + b)
    exact ⟨pow_pos (by linarith) 2, ⟨x n + 1, by ring⟩,
      ⟨k - μ n * x n, by linear_combination hk - x n * hx⟩⟩

/-- diophantus-arithmetica-vi-14c. VI.14: "and the denominator is a square; therefore
15x² - 36 = square, which equation is impossible because 15 is not divided into two squares." -/
def c39 : Prop :=
  (¬ ∃ u v : ℚ, u ^ 2 + v ^ 2 = 15) ∧ ¬ ∃ z : ℚ, 0 < z ∧ IsSquare (15 * z ^ 2 - 36)

theorem c39_true : c39 := by
  refine ⟨fun ⟨u, v, h⟩ => Hb.no_two_sq_15 u v h, ?_⟩
  rintro ⟨z, hz, y, hy⟩
  apply Hb.no_two_sq_15 (y / z) (6 / z)
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_pos hz 2).ne']
  linear_combination (-1 : ℚ) * hy

/-- diophantus-arithmetica-vi-19c. VI.19: "Let a right triangle be formed from some
indeterminate odd number, say 2x + 1. Then the height = 2x + 1, the base = 2x² + 2x, the
hypotenuse = 2x² + 2x + 1." -/
def c40 : Prop :=
  ∀ x : ℚ, 0 < x → (2 * x + 1) ^ 2 + (2 * x ^ 2 + 2 * x) ^ 2 = (2 * x ^ 2 + 2 * x + 1) ^ 2

theorem c40_true : c40 := fun x _ => by ring

/-- diophantus-arithmetica-vi-22c. VI.22 (a right triangle with given perimeter and area):
"Which is not always possible, unless half the coefficient of x multiplied into itself, less the
product of the coefficients of x² and of the unit, makes a square. ... The coefficient of x
comes from the sum of the square of the perimeter and 4 times the area; the product of the
coefficients of x² and of the unit from 8 times the product of the square of the perimeter and
the area." -/
def c41 : Prop :=
  ∀ p A : ℚ, 0 < p → 0 < A →
    (∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a + b + c = p ∧
      a * b / 2 = A) →
    IsSquare (((p ^ 2 + 4 * A) / 2) ^ 2 - 8 * p ^ 2 * A)

theorem c41_true : c41 := by
  rintro p A - - ⟨a, b, c, -, -, -, h1, h2, h3⟩
  have hc : c = p - a - b := by linarith
  subst hc
  have hE : 2 * p * a ^ 2 - (p ^ 2 + 4 * A) * a + 4 * p * A = 0 := by
    linear_combination a * h1 + (4 * a - 4 * p) * h3
  exact ⟨2 * p * a - (p ^ 2 + 4 * A) / 2, by linear_combination (-2 * p) * hE⟩

/-- diophantus-on-polygonal-numbers-intro. Preface: "it is known that every polygonal number,
multiplied into a certain number depending on the number of its angles, with a certain square
depending on the number of its angles added, appears as a square." Stated with the multiplier
8(a-2) and the square (a-4)² that the author's proof supplies (R17). The polygonal numbers
are those of side at least 2: the preface calls 3, 4, 5, ... the first polygonals after unity. -/
def c42 : Prop :=
  ∀ a N : ℕ, 3 ≤ a → 2 ≤ N →
    ∃ r : ℤ, 8 * ((a : ℤ) - 2) * (Hb.polygonal a N : ℤ) + ((a : ℤ) - 4) ^ 2 = r ^ 2

theorem c42_true : c42 := by
  intro a N ha _
  have hp : (Hb.polygonal a N : ℤ) = (Hb.apSum (a - 2) N : ℤ) := by rw [Hb.apSum_eq]; rfl
  have h := Hb.apSum_two (a - 2) N
  push_cast [Nat.cast_sub (by omega : 2 ≤ a)] at h
  refine ⟨((a : ℤ) - 2) * (2 * N - 1) + 2, ?_⟩
  rw [hp]
  linear_combination 4 * ((a : ℤ) - 2) * h

/-- diophantus-on-polygonal-numbers-i. Prop. 1: "If three numbers proceed by equal differences,
eight times the product of the greatest and the middle, plus the square of the least, becomes a
square whose root is equal to the sum of the greatest and twice the middle." -/
def c43 : Prop :=
  ∀ a b c : ℕ, 0 < c → c < b → b < a → a + c = 2 * b →
    8 * (a * b) + c ^ 2 = (a + 2 * b) ^ 2

theorem c43_true : c43 := by
  intro a b c _ _ _ h
  have h' : (a : ℤ) + c = 2 * b := by exact_mod_cast h
  have : ((8 * (a * b) + c ^ 2 : ℕ) : ℤ) = (((a + 2 * b) ^ 2 : ℕ) : ℤ) := by
    push_cast; linear_combination ((c : ℤ) - a + 2 * b) * h'
  exact_mod_cast this

/-- diophantus-on-polygonal-numbers-ii. Prop. 2: "If there are any numbers whatever in equal
difference, the difference of the greatest and the least will be a multiple of the difference of
the progression by a number one less than the count of the numbers set out." -/
def c44 : Prop :=
  ∀ (n d : ℕ) (x : ℕ → ℕ), 3 ≤ n → 0 < x 0 → 0 < d →
    (∀ i, i + 1 < n → x (i + 1) = x i + d) → x (n - 1) - x 0 = d * (n - 1)

theorem c44_true : c44 := by
  intro n d x hn _ _ h
  rw [Hb.ap_formula x d n h (n - 1) (by omega), Nat.add_sub_cancel_left, mul_comm]

/-- diophantus-on-polygonal-numbers-iii. Prop. 3: "If there are any numbers whatever in equal
difference, the sum of the greatest and the least, multiplied into the count of the numbers,
makes double the sum of the numbers set out." -/
def c45 : Prop :=
  ∀ (n d : ℕ) (x : ℕ → ℕ), 3 ≤ n → 0 < x 0 → 0 < d →
    (∀ i, i + 1 < n → x (i + 1) = x i + d) →
    (x 0 + x (n - 1)) * n = 2 * ∑ i ∈ Finset.range n, x i

theorem c45_true : c45 := by
  intro n d x hn _ _ h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_congr rfl (fun i hi => Hb.ap_formula x d (m + 1) h i (Finset.mem_range.mp hi)),
    Nat.add_sub_cancel, Hb.ap_formula x d (m + 1) h m (by omega), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, ← Finset.sum_mul, smul_eq_mul]
  have hS := Finset.sum_range_id_mul_two (m + 1)
  rw [Nat.add_sub_cancel] at hS
  generalize ∑ i ∈ Finset.range (m + 1), i = S at hS ⊢
  have hS' : (S : ℤ) * 2 = ((m : ℤ) + 1) * m := by exact_mod_cast hS
  zify
  linear_combination (-(d : ℤ)) * hS'

/-- diophantus-on-polygonal-numbers-iv. Prop. 4: "If there are any numbers from unity in equal
difference, the sum of all, multiplied into eight times their difference, with the square of the
number two less than the difference added, becomes a square, whose root, diminished by two, will
be a multiple of the difference by a number which, increased by one, becomes double the count of
all the numbers set out with the unity." -/
def c46 : Prop :=
  ∀ d N : ℕ, 1 ≤ d → 2 ≤ N →
    ∃ r : ℤ, 0 < r ∧ 8 * (d : ℤ) * (Hb.apSum d N : ℤ) + ((d : ℤ) - 2) ^ 2 = r ^ 2 ∧
      ∃ m : ℕ, r - 2 = d * m ∧ m + 1 = 2 * N

theorem c46_true : c46 := by
  intro d N hd hN
  have h := Hb.apSum_two d N
  refine ⟨(d : ℤ) * (2 * N - 1) + 2, ?_, by linear_combination 4 * (d : ℤ) * h, 2 * N - 1, ?_,
    by omega⟩
  · have : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have : (2 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  · push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; ring

/-- diophantus-on-polygonal-numbers-iv-lem. The lemma deferred in Prop. 4: "Let A be equal to
ηθ + θμ, B to κβ, and Γ to the product of ηθ + θμ and κβ; I say that the square of ηθ + θμ (that
is, of A) into the square of κβ (that is, of B) is equal to the square of Γ." -/
def c47 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → C = A * B → A ^ 2 * B ^ 2 = C ^ 2

theorem c47_true : c47 := by
  rintro A B C - - rfl; ring

/-- diophantus-on-polygonal-numbers-v. Prop. 5: "If there are numbers from unity, any number of
them, in any difference, the sum of all is a polygonal number; for it has as many angles as the
number two greater than their difference, and its side is the count of the numbers set out with
the unity." -/
def c48 : Prop :=
  ∀ d N : ℕ, 1 ≤ d → 2 ≤ N → Hb.apSum d N = Hb.polygonal (d + 2) N

theorem c48_true : c48 := by
  intro d N _ _
  rw [Hb.apSum_eq, Hb.polygonal, Nat.add_sub_cancel]

/-- diophantus-on-polygonal-numbers-hyps. "It is also proved what Hypsicles said in his
definition: 'If there are numbers from unity in equal difference, any number of them, and the
difference is unity, the sum of all is triangular; if the difference is two, square; if three,
pentagonal; the number of angles is called after the number two greater than the difference,
and the side is the count of the numbers set out with the unity.'" -/
def c49 : Prop :=
  (∀ N : ℕ, 2 ≤ N → Hb.apSum 1 N = Hb.polygonal 3 N) ∧
  (∀ N : ℕ, 2 ≤ N → Hb.apSum 2 N = Hb.polygonal 4 N) ∧
  (∀ N : ℕ, 2 ≤ N → Hb.apSum 3 N = Hb.polygonal 5 N) ∧
  ∀ d N : ℕ, 1 ≤ d → 2 ≤ N → Hb.apSum d N = Hb.polygonal (d + 2) N

theorem c49_true : c49 :=
  ⟨fun N hN => c48_true 1 N le_rfl hN, fun N hN => c48_true 2 N (by norm_num) hN,
    fun N hN => c48_true 3 N (by norm_num) hN, c48_true⟩

/-- diophantus-on-polygonal-numbers-tri. "Whence, since triangles arise if the difference is
unity, and their sides are the greatest of the numbers set out, the product of the greatest of
the numbers set out and the number greater by unity is double the indicated triangle." -/
def c50 : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    Hb.apSum 1 N = Hb.polygonal 3 N ∧ 1 + 1 * (N - 1) = N ∧
    (1 + 1 * (N - 1)) * (1 + 1 * (N - 1) + 1) = 2 * Hb.polygonal 3 N

theorem c50_true : c50 := by
  intro N hN
  have h1 := c48_true 1 N le_rfl hN
  refine ⟨h1, by omega, ?_⟩
  rw [← h1]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h := Hb.apSum_two 1 (M + 1)
  rw [Nat.add_sub_cancel]
  push_cast at h
  zify
  linear_combination -h

end OldestOpen.Listed.r4u09
