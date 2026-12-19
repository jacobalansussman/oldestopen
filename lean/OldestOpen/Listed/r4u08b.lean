import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r4u08, half b: Nipsus' *Podismus* (bracketed additions) and Diophantus, *Arithmetica* I

Conventions.
* Space for solids is `Pt × ℝ` (a horizontal plane times the vertical); volume is Lebesgue measure.
  A solid stands with its base horizontal; positions in the plane are arbitrary.
* A round solid (cask, kiln) is the union of horizontal closed disks about one vertical, of radius
  `ρ z` at height `z ∈ [0, h]`; "built evenly to the top" is a cylinder (constant radius).
* Diophantus' numbers (unknowns, data, solutions) are positive rationals, since he computes with
  fractions. His species are the powers `x ^ n` of a positive rational `x`, `-6 ≤ n ≤ 6`.
* A diorismos ("it is necessary that ...") is stated as a necessary condition: if the problem has a
  solution in positive rationals, the condition holds (R4: no converse).
* "Exceeds by a square" means the difference is the square of a positive rational; in I.27 and I.28
  the two numbers sought are distinct, as in the author's method (half-sum plus and minus a number).
-/

namespace OldestOpen.Listed.r4u08

open MeasureTheory OldestOpen.Euclid EuclideanGeometry Real

namespace Hb

/-- A round solid: horizontal closed disks about the vertical through `O`, of radius `ρ z` at
height `z ∈ [0, h]`. -/
def rsolid (O : Pt) (ρ : ℝ → ℝ) (h : ℝ) : Set (Pt × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧ dist q.1 O ≤ ρ q.2}

lemma cball_vol (O : Pt) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall O r) = ENNReal.ofReal (π * r ^ 2) := by
  have h : (volume (Metric.closedBall O r)).toReal = π * r ^ 2 := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,
      InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
    simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
    try ring
  have hfin : volume (Metric.closedBall O r) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, h]

lemma cyl_vol (O : Pt) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h) :
    (volume (rsolid O (fun _ => r) h)).toReal = π * r ^ 2 * h := by
  have hs : rsolid O (fun _ => r) h = Metric.closedBall O r ×ˢ Set.Icc 0 h := by
    ext q; simp only [rsolid, Set.mem_setOf_eq, Set.mem_prod, Metric.mem_closedBall, Set.mem_Icc]
    tauto
  rw [hs, Measure.volume_eq_prod, Measure.prod_prod, cball_vol O hr, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith)]
  ring

lemma pi_ne : π ≠ 22 / 7 := by
  have := Real.pi_lt_d4
  intro h; rw [h] at this; norm_num at this

end Hb

open Hb

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-amph` (Podismus, bracketed, Lachmann
296,4-8): "[A cubic foot holds an amphora.] To state the cubic feet of a pond or lake: measure the
length by the breadth, the result by the depth: they will be cubic feet. If there are so many, so
many amphorae has the pond or lake." Stated: the mathematics, that the volume of a rectangular
box (any rectangle `PQRS` of length `PQ` and breadth `PS` as base, of depth `h`) is
length × breadth × depth. The amphora-to-cubic-foot equivalence is a unit of measure (R9). -/
def c26 : Prop :=
  ∀ (P Q R S : Pt) (z h : ℝ), P ≠ Q → P ≠ S → dist P Q = dist R S → ∠ S P Q = π / 2 →
    ∠ P Q R = π / 2 → 0 < h →
    (volume (convexHull ℝ {P, Q, R, S} ×ˢ Set.Icc z (z + h))).toReal = dist P Q * dist P S * h

theorem c26_true : c26 := by
  intro P Q R S z h _ _ h1 hP hQ hh
  have hA := OldestOpen.Euclid.BookI.Prop47to48Aux.area_rectangle h1 hP hQ
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith)]
  unfold area at hA
  rw [hA]; ring

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-dol` (Podismus, bracketed, Lachmann
296,9-15): "To state the cubic feet of a cask: measure the diameter of the bottom from the outside,
likewise the diameter [of the middle] and the diameter of the top, ... join the three into one, take
a third; what it makes multiplied into itself, eleven times, take the fourteenth part of this; lead
this by the height: they will be the cubic feet of the cask." Stated: for every round solid of
height `h` whose radius varies continuously and positively, the volume is
`((d_bottom + d_middle + d_top) / 3)² · 11 / 14 · h`. False: a cylinder would make `π = 22/7`. -/
def c27 : Prop :=
  ∀ (O : Pt) (ρ : ℝ → ℝ) (h : ℝ), 0 < h → Continuous ρ → (∀ z, 0 < ρ z) →
    (volume (rsolid O ρ h)).toReal =
      ((2 * ρ 0 + 2 * ρ (h / 2) + 2 * ρ h) / 3) ^ 2 * 11 / 14 * h

theorem c27_false : ¬ c27 := by
  intro H
  have e := H 0 (fun _ => 1) 1 one_pos continuous_const (fun _ => one_pos)
  rw [cyl_vol 0 zero_le_one zero_le_one] at e
  exact pi_ne (by norm_num at e; linarith)

/-- `marcus-junius-nipsus-fluminis-varatio-and-podismus-kiln` (Podismus, bracketed, Lachmann
296,17-26): "A cubic foot of lime weighs a hundred pounds. A lime kiln, if it is not built evenly
in the shape of a cask, you will measure as you do casks ... But if it is built evenly up to the top
of the building, you will take the diameter, multiply it into itself eleven times, take the
fourteenth part and lead it by the height: you have the cubic feet." Stated: the cask rule (as in
`c27`) for an uneven kiln, and for an even one (a cylinder of diameter `d`, height `h`) volume
`d² · 11 / 14 · h`. The weight of lime and the loads are physical (R9). False: `π ≠ 22/7`. -/
def c28 : Prop :=
  (∀ (O : Pt) (ρ : ℝ → ℝ) (h : ℝ), 0 < h → Continuous ρ → (∀ z, 0 < ρ z) →
    (volume (rsolid O ρ h)).toReal =
      ((2 * ρ 0 + 2 * ρ (h / 2) + 2 * ρ h) / 3) ^ 2 * 11 / 14 * h) ∧
  ∀ (O : Pt) (d h : ℝ), 0 < d → 0 < h →
    (volume (rsolid O (fun _ => d / 2) h)).toReal = d ^ 2 * 11 / 14 * h

theorem c28_false : ¬ c28 := by
  rintro ⟨-, H⟩
  have e := H 0 2 1 two_pos one_pos
  rw [cyl_vol 0 (by norm_num) zero_le_one] at e
  exact pi_ne (by norm_num at e; linarith)

/-- `diophantus-arithmetica-pref-mult` (I praef.): "A number multiplied by a number makes a square;
by a square, a cube; by a cube, a square-square; by a square-square, a square-cube; by a
square-cube, a cube-cube. A square by a square makes a square-square; by a cube, a square-cube; by a
square-square, a cube-cube. A cube by a cube makes a cube-cube." -/
def c29 : Prop :=
  ∀ x : ℚ, 0 < x → x * x = x ^ 2 ∧ x * x ^ 2 = x ^ 3 ∧ x * x ^ 3 = x ^ 4 ∧ x * x ^ 4 = x ^ 5 ∧
    x * x ^ 5 = x ^ 6 ∧ x ^ 2 * x ^ 2 = x ^ 4 ∧ x ^ 2 * x ^ 3 = x ^ 5 ∧ x ^ 2 * x ^ 4 = x ^ 6 ∧
    x ^ 3 * x ^ 3 = x ^ 6

theorem c29_true : c29 := fun x _ =>
  ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- `diophantus-arithmetica-pref-recip` (I praef.): "Every number multiplied by the part named after
it makes unity." -/
def c30 : Prop := ∀ x : ℚ, 0 < x → x * x⁻¹ = 1

theorem c30_true : c30 := fun _ hx => mul_inv_cancel₀ hx.ne'

/-- `diophantus-arithmetica-pref-unit` (I praef.): "Since unity is invariable and always constant,
a species multiplied into it remains the same species." Stated: `1 · x^n = x^n` for every species
`x^n`, `-6 ≤ n ≤ 6`. -/
def c31 : Prop := ∀ x : ℚ, 0 < x → ∀ n : ℤ, -6 ≤ n → n ≤ 6 → 1 * x ^ n = x ^ n

theorem c31_true : c31 := fun _ _ _ _ _ => one_mul _

/-- `diophantus-arithmetica-pref-recipprod` (I praef.): "Reciprocal parts multiplied together make
reciprocal parts named after the product of the denominators: 1/x by 1/x makes 1/x², ... according
to what happens with the corresponding numbers." Stated for the named species: `m + n ≤ 6`. -/
def c32 : Prop :=
  ∀ x : ℚ, 0 < x → ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → m + n ≤ 6 → (x ^ m)⁻¹ * (x ^ n)⁻¹ = (x ^ (m + n))⁻¹

theorem c32_true : c32 := fun x _ m n _ _ _ => by rw [pow_add, mul_inv]

/-- `diophantus-arithmetica-pref-mixed` (I praef.): the table "1/x by a square makes x, by a cube a
square, ...; 1/x² by x makes 1/x, by a cube x, ...; ... 1/x⁶ by a square-cube makes 1/x." Stated:
for `1 ≤ m, n ≤ 6`, `m ≠ n`, `x^{-m} · x^n = x^{n-m}`. -/
def c33 : Prop :=
  ∀ x : ℚ, 0 < x → ∀ m n : ℕ, 1 ≤ m → m ≤ 6 → 1 ≤ n → n ≤ 6 → m ≠ n →
    (x ^ m)⁻¹ * x ^ n = x ^ ((n : ℤ) - m)

theorem c33_true : c33 := fun x hx m n _ _ _ _ _ => by
  rw [zpow_sub₀ hx.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]

/-- `diophantus-arithmetica-pref-signs` (I praef.): "A subtraction multiplied by a subtraction makes
an addition, and a subtraction by an addition makes a subtraction." -/
def c34 : Prop := ∀ a b : ℚ, 0 < a → 0 < b → (-a) * (-b) = a * b ∧ (-a) * b = -(a * b)

theorem c34_true : c34 := fun _ _ _ _ => ⟨by ring, by ring⟩

/-- `diophantus-arithmetica-pref-eq` (I praef.): "If from some problem an equation arises between certain species and
the same species with different coefficients, it will be necessary to take like from like on both sides ...; and if
some species are deficient on either side, it will be necessary to add the deficient species on both sides ...".
Stated: the mathematics of the rule, that subtracting or adding the same number on both sides keeps (and only keeps)
an equation (R9). -/
def c35 : Prop := ∀ a b c : ℚ, (a = b ↔ a - c = b - c) ∧ (a = b ↔ a + c = b + c)

theorem c35_true : c35 := fun _ _ c => ⟨sub_left_inj.symm, (add_left_inj c).symm⟩

/-- `diophantus-arithmetica-i-5-dior` (I.5: divide a given number into two so that given different
parts of the two together make a given number): "The given number must be so given that it falls
between the two numbers that arise if the given different parts are taken of the number proposed at
the start." -/
def c36 : Prop :=
  ∀ N p q P : ℚ, 0 < N → 0 < p → 0 < q → p ≠ q →
    (∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a + b = N ∧ p * a + q * b = P) →
    min (p * N) (q * N) < P ∧ P < max (p * N) (q * N)

theorem c36_true : c36 := by
  rintro N p q P hN hp hq hpq ⟨a, b, ha, hb, hs, he⟩
  subst hs
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
    constructor <;> nlinarith [mul_pos (sub_pos.2 h) hb, mul_pos (sub_pos.2 h) ha]
  · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    constructor <;> nlinarith [mul_pos (sub_pos.2 h) hb, mul_pos (sub_pos.2 h) ha]

/-- `diophantus-arithmetica-i-6-dior` (I.6: divide a given number into two so that a given part of
the first exceeds a given part of the second by a given number): "The given number must be less than
the number that arises if the given part that exceeds is taken of the number proposed at the
start." -/
def c37 : Prop :=
  ∀ N p q D : ℚ, 0 < N → 0 < p → 0 < q → 0 < D →
    (∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a + b = N ∧ p * a - q * b = D) → D < p * N

theorem c37_true : c37 := by
  rintro N p q D _ hp hq _ ⟨a, b, _, hb, hs, he⟩
  subst hs; nlinarith [mul_pos hp hb, mul_pos hq hb]

/-- `diophantus-arithmetica-i-8-dior` (I.8: add the same number to two given numbers so that the
sums have a given ratio): "The given ratio must be less than the ratio of the greater given number to
the smaller." -/
def c38 : Prop :=
  ∀ A B r : ℚ, 0 < B → B < A → 0 < r → (∃ x : ℚ, 0 < x ∧ A + x = r * (B + x)) → r < A / B

theorem c38_true : c38 := by
  rintro A B r hB hBA _ ⟨x, hx, he⟩
  have h1 : 1 < r := by by_contra h; have h := not_lt.1 h; nlinarith
  rw [lt_div_iff₀ hB]; nlinarith

/-- `diophantus-arithmetica-i-9-dior` (I.9: subtract the same number from two given numbers so that
the remainders have a given ratio): "The given ratio must be greater than the ratio of the greater
given number to the smaller." -/
def c39 : Prop :=
  ∀ A B r : ℚ, 0 < B → B < A → 0 < r →
    (∃ x : ℚ, 0 < x ∧ x < B ∧ A - x = r * (B - x)) → A / B < r

theorem c39_true : c39 := by
  rintro A B r hB hBA _ ⟨x, hx, hxB, he⟩
  have h1 : 1 < r := by by_contra h; have h := not_lt.1 h; nlinarith
  rw [div_lt_iff₀ hB]; nlinarith

/-- `diophantus-arithmetica-i-14-dior` (I.14: find two numbers whose product has a given ratio to
their sum): "The number of units assumed for one of the numbers must be greater than the number
named by the given ratio." -/
def c40 : Prop :=
  ∀ k x y : ℚ, 0 < k → 0 < x → 0 < y → x * y = k * (x + y) → k < x

theorem c40_true : c40 := by
  intro k x y hk hx hy he
  by_contra h; have h := not_lt.1 h
  nlinarith [mul_le_mul_of_nonneg_left h hy.le, mul_pos hk hx]

/-- `diophantus-arithmetica-i-16-dior` (I.16: find three numbers which, added two at a time, make
given numbers): "Half the sum of the three proposed numbers must be greater than each of them." -/
def c41 : Prop :=
  ∀ a b c : ℚ, 0 < a → 0 < b → 0 < c →
    (∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y = a ∧ y + z = b ∧ z + x = c) →
    a < (a + b + c) / 2 ∧ b < (a + b + c) / 2 ∧ c < (a + b + c) / 2

theorem c41_true : c41 := by
  rintro a b c _ _ _ ⟨x, y, z, hx, hy, hz, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- `diophantus-arithmetica-i-17-dior` (I.17: find four numbers which, added three at a time, make
given numbers): "A third of the sum of the four proposed numbers must be greater than each of
them." -/
def c42 : Prop :=
  ∀ a b c d : ℚ, 0 < a → 0 < b → 0 < c → 0 < d →
    (∃ x y z w : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      x + y + z = a ∧ y + z + w = b ∧ z + w + x = c ∧ w + x + y = d) →
    a < (a + b + c + d) / 3 ∧ b < (a + b + c + d) / 3 ∧ c < (a + b + c + d) / 3 ∧
      d < (a + b + c + d) / 3

theorem c42_true : c42 := by
  rintro a b c d _ _ _ _ ⟨x, y, z, w, hx, hy, hz, hw, h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `diophantus-arithmetica-i-19-dior` (I.19: find four numbers such that any three added together
exceed the remaining one by given numbers): "Half the sum of the four excesses must be greater than
each of them." -/
def c43 : Prop :=
  ∀ a b c d : ℚ, 0 < a → 0 < b → 0 < c → 0 < d →
    (∃ x y z w : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      x + y + z - w = a ∧ y + z + w - x = b ∧ z + w + x - y = c ∧ w + x + y - z = d) →
    a < (a + b + c + d) / 2 ∧ b < (a + b + c + d) / 2 ∧ c < (a + b + c + d) / 2 ∧
      d < (a + b + c + d) / 2

theorem c43_true : c43 := by
  rintro a b c d _ _ _ _ ⟨x, y, z, w, hx, hy, hz, hw, h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- `diophantus-arithmetica-i-27-dior` (I.27: find two numbers whose sum and product make given
numbers): "The square of half the sum of the numbers sought must exceed their product by a square.
This is formative." Stated: the necessary condition; "formative" is not stated. -/
def c44 : Prop :=
  ∀ s p : ℚ, 0 < s → 0 < p →
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ x + y = s ∧ x * y = p) →
    ∃ q : ℚ, 0 < q ∧ (s / 2) ^ 2 - p = q ^ 2

theorem c44_true : c44 := by
  rintro s p _ _ ⟨x, y, _, _, hxy, hs, hp⟩
  refine ⟨|x - y| / 2, by have := abs_pos.2 (sub_ne_zero.2 hxy); positivity, ?_⟩
  simp only [div_pow, sq_abs]; rw [← hs, ← hp]; ring

/-- `diophantus-arithmetica-i-28-dior` (I.28: find two numbers whose sum and sum of squares make
given numbers): "Twice the sum of the squares must exceed the square of their sum by a square. This
too is formative." -/
def c45 : Prop :=
  ∀ s t : ℚ, 0 < s → 0 < t →
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ x + y = s ∧ x ^ 2 + y ^ 2 = t) →
    ∃ q : ℚ, 0 < q ∧ 2 * t - s ^ 2 = q ^ 2

theorem c45_true : c45 := by
  rintro s t _ _ ⟨x, y, _, _, hxy, hs, ht⟩
  refine ⟨|x - y|, abs_pos.2 (sub_ne_zero.2 hxy), ?_⟩
  rw [sq_abs, ← hs, ← ht]; ring

/-- `diophantus-arithmetica-i-30-dior` (I.30: find two numbers whose difference and product make
given numbers): "Four times the product together with the square of the difference must make a
square. This too is formative." -/
def c46 : Prop :=
  ∀ d p : ℚ, 0 < d → 0 < p →
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x - y = d ∧ x * y = p) →
    ∃ q : ℚ, 0 < q ∧ 4 * p + d ^ 2 = q ^ 2

theorem c46_true : c46 := by
  rintro d p _ _ ⟨x, y, hx, hy, hd, hp⟩
  exact ⟨x + y, by positivity, by rw [← hd, ← hp]; ring⟩

/-- `diophantus-arithmetica-i-34-cor` (I.34, corollary): "Similarly by the same method will be found
two numbers having a given ratio to one another such that their product has a given ratio to their
sum; and again two numbers having a given ratio such that their product has a given ratio to their
difference." Stated with the ratio `r > 1` of the greater to the less. -/
def c47 : Prop :=
  ∀ r k : ℚ, 1 < r → 0 < k →
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x * y = k * (x + y)) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x * y = k * (x - y))

theorem c47_true : c47 := by
  intro r k hr hk
  have hr0 : r ≠ 0 := by positivity
  have h1 : 0 < r - 1 := by linarith
  refine ⟨⟨k * (r + 1), k * (r + 1) / r, by positivity, by positivity, ?_, ?_⟩,
    ⟨k * (r - 1), k * (r - 1) / r, by positivity, by positivity, ?_, ?_⟩⟩ <;>
    field_simp

/-- `diophantus-arithmetica-i-38-cor` (I.38, corollary): "Similarly will be found two numbers in a
given ratio such that the square of the greater has a given ratio to the less; two numbers in a given
ratio such that the square of the greater has a given ratio to the greater itself; likewise to the
sum of both; and further to the difference of both." Stated with the ratio `r > 1` of the greater to
the less. -/
def c48 : Prop :=
  ∀ r k : ℚ, 1 < r → 0 < k →
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * y) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * x) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * (x + y)) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * (x - y))

theorem c48_true : c48 := by
  intro r k hr hk
  have hr0 : r ≠ 0 := by positivity
  have h1 : 0 < r - 1 := by linarith
  refine ⟨⟨k / r, k / r ^ 2, by positivity, by positivity, ?_, ?_⟩,
    ⟨k, k / r, by positivity, by positivity, ?_, ?_⟩,
    ⟨k * (r + 1) / r, k * (r + 1) / r ^ 2, by positivity, by positivity, ?_, ?_⟩,
    ⟨k * (r - 1) / r, k * (r - 1) / r ^ 2, by positivity, by positivity, ?_, ?_⟩⟩ <;>
    field_simp

/-- `diophantus-arithmetica-i-39-claim` (I.39, given numbers 3 and 5): "That 3x + 15 will never be
the greatest is manifest, for 5x + 15 is greater than it; so 3x + 15 will be either the middle or the
least, and 5x + 15 either the greatest or the middle; but 8x can be the greatest, the middle and the
least, since the value of x is undetermined." Stated: for every positive `x`, `3x + 15 < 5x + 15`
(which gives the clauses on `3x + 15` and `5x + 15`), and there are positive `x` making `8x` the
greatest, the middle, and the least of the three. -/
def c49 : Prop :=
  (∀ x : ℚ, 0 < x → 3 * x + 15 < 5 * x + 15) ∧
  (∃ x : ℚ, 0 < x ∧ 5 * x + 15 < 8 * x ∧ 3 * x + 15 < 8 * x) ∧
  (∃ x : ℚ, 0 < x ∧ 3 * x + 15 < 8 * x ∧ 8 * x < 5 * x + 15) ∧
  (∃ x : ℚ, 0 < x ∧ 8 * x < 3 * x + 15 ∧ 8 * x < 5 * x + 15)

theorem c49_true : c49 :=
  ⟨fun x hx => by linarith, ⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-- `diophantus-arithmetica-i-39-ap` (I.39): "If three numbers are in equal difference, the sum of
the greatest and the least is double the middle"; "if three numbers are in equal difference, the
excess of the greatest over the middle equals the excess of the middle over the least." -/
def c50 : Prop :=
  ∀ a b c : ℚ, 0 < c → c < b → b < a → a - b = b - c → a + c = 2 * b ∧ a - b = b - c

theorem c50_true : c50 := fun _ _ _ _ _ _ h => ⟨by linarith, h⟩

end OldestOpen.Listed.r4u08
