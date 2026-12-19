import Mathlib

/-!
Unit r3u39, half b: Nicomachus, Introduction to Arithmetic I.9-I.20.

Conventions.
* Numbers are natural numbers; the claims concern positive ones (R2). Fractions (I.20) are in `ℚ`.
* Even-times-odd (I.9.1): an even number whose half is odd (`Hb.ETO`). Even-times-even numbers
  are the doubles `2 ^ k` (k ≥ 1).
* Odd-times-even (I.10.1): halved more than once (`4 ∣ n`), but the halving never reaches the
  unit (`n` is no power of two) (`Hb.OTE`).
* "The odd numbers from 3 set out in a row": the `i`-th (from 0) is `2 * i + 3`. In the sieve
  (I.13) a number of the row "measures" a later one when it divides it.
* A part of `n` "named after" `d` (the `d`-th part) exists when `d ∣ n`, `d ≥ 2`; its value is
  `n / d`. Its "eponymous" part is the `n`-th, the unit; the others are "heteronymous".
* I.13.10 (the test by alternate subtraction): `Hb.Step` takes the lesser from the greater once;
  the process ends when the two numbers are equal ("one and the same number").
* Perfect is `Nat.Perfect` (sum of proper divisors equals the number).
* Ratios of the greater `a` to the less `b` (I.17): multiple `a = m b` (m ≥ 2); superparticular,
  the whole and one part (`b < a < 2b`, `(a - b) ∣ b`); superpartient, the whole and more than one
  part (`b < a < 2b`, `(a - b) ∤ b`); multiple superparticular / superpartient likewise with
  `m b < a < (m + 1) b`, `m ≥ 2`, and remainder `a - m b`.
* The table of I.19 is `Hb.T i j = i * j`, the `i`-th row being the multiples by `i`.
-/

namespace OldestOpen.Listed.r3u39

namespace Hb

/-- Even-times-odd: even, with odd half. -/
def ETO (n : ℕ) : Prop := Even n ∧ Odd (n / 2)

/-- Odd-times-even: divisible by four, but not a power of two. -/
def OTE (n : ℕ) : Prop := 4 ∣ n ∧ ∀ k : ℕ, n ≠ 2 ^ k

/-- The table of I.10.9: odd `2o+3` times the even-times-even `2^(j+2)`. -/
def Tab (o j : ℕ) : ℕ := (2 * o + 3) * 2 ^ (j + 2)

/-- One subtraction of the lesser from the greater. -/
def Step (p q : ℕ × ℕ) : Prop :=
  (p.2 < p.1 ∧ q = (p.1 - p.2, p.2)) ∨ (p.1 < p.2 ∧ q = (p.1, p.2 - p.1))

def Mult (a b : ℕ) : Prop := ∃ m, 2 ≤ m ∧ a = m * b
def SPart (a b : ℕ) : Prop := b < a ∧ a < 2 * b ∧ (a - b) ∣ b
def SPartient (a b : ℕ) : Prop := b < a ∧ a < 2 * b ∧ ¬ (a - b) ∣ b
def MSPart (a b : ℕ) : Prop := ∃ m, 2 ≤ m ∧ m * b < a ∧ a < (m + 1) * b ∧ (a - m * b) ∣ b
def MSPartient (a b : ℕ) : Prop := ∃ m, 2 ≤ m ∧ m * b < a ∧ a < (m + 1) * b ∧ ¬ (a - m * b) ∣ b

/-- The table of I.19. -/
def T (i j : ℕ) : ℕ := i * j

lemma ne_pow {n : ℕ} (hn : n < 64) (h : ∀ k < 6, n ≠ 2 ^ k) : ∀ k, n ≠ 2 ^ k := by
  intro k hk
  by_cases hk6 : k < 6
  · exact h k hk6 hk
  · have : 64 ≤ 2 ^ k := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma step_gcd {p q : ℕ × ℕ} (h : Step p q) : Nat.gcd q.1 q.2 = Nat.gcd p.1 p.2 := by
  rcases p with ⟨a, b⟩
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + b := ⟨a - b, by simp only at h1; omega⟩
    simp
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + a := ⟨b - a, by simp only at h1; omega⟩
    simp

lemma rt_gcd {p q : ℕ × ℕ} (h : Relation.ReflTransGen Step p q) :
    Nat.gcd q.1 q.2 = Nat.gcd p.1 p.2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [step_gcd hs, ih]

lemma exists_end : ∀ s a b : ℕ, a + b ≤ s → 0 < a → 0 < b →
    ∃ g, Relation.ReflTransGen Step (a, b) (g, g) := by
  intro s
  induction s with
  | zero => intros; omega
  | succ s ih =>
    intro a b hs ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · obtain ⟨g, hg⟩ := ih a (b - a) (by omega) ha (by omega)
      exact ⟨g, Relation.ReflTransGen.head (Or.inr ⟨h, rfl⟩) hg⟩
    · exact ⟨a, .refl⟩
    · obtain ⟨g, hg⟩ := ih (a - b) b (by omega) (by omega) hb
      exact ⟨g, Relation.ReflTransGen.head (Or.inl ⟨h, rfl⟩) hg⟩

lemma band {a b m m' : ℕ} (h1 : m * b < a) (h2 : a < (m + 1) * b) (h1' : m' * b < a)
    (h2' : a < (m' + 1) * b) : m = m' := by
  have := Nat.lt_of_mul_lt_mul_right (lt_trans h1 h2')
  have := Nat.lt_of_mul_lt_mul_right (lt_trans h1' h2)
  omega

lemma notmult {a b m m' : ℕ} (ha : a = m * b) (h1 : m' * b < a) (h2 : a < (m' + 1) * b) :
    False := by
  subst ha
  have := Nat.lt_of_mul_lt_mul_right h1
  have := Nat.lt_of_mul_lt_mul_right h2
  omega

/-- Divisor sum by pairs `d, n / d` with `d * d ≤ n`, `d < k`. -/
def dsum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => dsum n k + (if k ∣ n ∧ k * k ≤ n then k else 0) +
      (if k ∣ n ∧ k * k < n then n / k else 0)

lemma dsum_eq (n k : ℕ) : dsum n k =
    ∑ d ∈ Finset.range k, (if d ∣ n ∧ d * d ≤ n then d else 0) +
      ∑ d ∈ Finset.range k, (if d ∣ n ∧ d * d < n then n / d else 0) := by
  induction k with
  | zero => simp [dsum]
  | succ k ih => rw [dsum, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring

lemma restrict (n : ℕ) (hn : 0 < n) (hb : n < 91 * 91) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → ℕ) (hP : ∀ d, P d → d * d ≤ n) :
    ∑ d ∈ n.divisors, (if P d then g d else 0) =
      ∑ d ∈ Finset.range 91, (if d ∣ n ∧ P d then g d else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
  constructor
  · rintro ⟨⟨hd, -⟩, hp⟩
    refine ⟨?_, hd, hp⟩
    have := hP d hp
    by_contra h
    push Not at h
    have : 91 * 91 ≤ d * d := Nat.mul_le_mul h h
    omega
  · rintro ⟨-, hd, hp⟩
    exact ⟨⟨hd, by omega⟩, hp⟩

lemma sigma_eq (n : ℕ) (hn : 0 < n) (hb : n < 91 * 91) : ∑ d ∈ n.divisors, d = dsum n 91 := by
  have split : ∑ d ∈ n.divisors, d = ∑ d ∈ n.divisors, (if d * d ≤ n then d else 0) +
      ∑ d ∈ n.divisors, (if n < d * d then d else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rcases le_or_gt (d * d) n with h | h
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mpr h]
  have swap : ∑ d ∈ n.divisors, (if n < d * d then d else 0) =
      ∑ d ∈ n.divisors, (if d * d < n then n / d else 0) := by
    rw [← Nat.sum_div_divisors n (fun d => if n < d * d then d else 0)]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at he; omega)
    have hnd : n / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
    simp only [hnd]
    have hiff : n < e * e ↔ d * d < n := by
      rw [he]
      constructor
      · intro h
        have hde : d < e := by
          by_contra hc; push Not at hc
          have := Nat.mul_le_mul_right e hc
          omega
        nlinarith
      · intro h
        have hde : d < e := by
          by_contra hc; push Not at hc
          have := Nat.mul_le_mul_left d hc
          omega
        nlinarith
    by_cases h : d * d < n <;> simp [h, hiff]
  rw [split, swap, dsum_eq]
  exact congrArg₂ (· + ·) (restrict n hn hb (fun d => d * d ≤ n) (fun d => d) (fun d h => h))
    (restrict n hn hb (fun d => d * d < n) (fun d => n / d) (fun d h => le_of_lt h))

/-! Euclid–Euler (copied from Mathlib's `Archive/Wiedijk100Theorems/PerfectNumbers.lean`). -/

open ArithmeticFunction in
theorem sigma_two_pow_eq_mersenne_succ (k : ℕ) : sigma 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [sigma_one_apply, mersenne, ← one_add_one_eq_two, ← geom_sum_mul_add 1 (k + 1)]
  norm_num

open ArithmeticFunction in
theorem perfect_two_pow_mul_mersenne_of_prime (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ', ← sigma_one_apply,
    mul_comm,
    isMultiplicative_sigma.map_mul_of_coprime ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow_eq_mersenne_succ]
  · simp [pr, sigma_one_apply]
  · positivity

theorem eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) : ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

open ArithmeticFunction in
theorem eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ} (ev : Even n)
    (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

end Hb

/-- nicomachus-introduction-to-arithmetic-i-9-2 (I.9.2-3). "Every part found in it [the
even-times-odd number] has a name of opposite parity to its value, and its value is of opposite
parity to its name, never in any way of the same kind: as in 18, the half, evenly named, is 9,
odd in value; the third, oddly named, is 6, even in value; conversely the sixth is 3 and the
ninth 2." -/
def c26 : Prop :=
  (∀ n : ℕ, Hb.ETO n → ∀ d : ℕ, 2 ≤ d → d ∣ n → (Even d ↔ Odd (n / d))) ∧
    Hb.ETO 18 ∧ 18 / 2 = 9 ∧ 18 / 3 = 6 ∧ 18 / 6 = 3 ∧ 18 / 9 = 2

theorem c26_true : c26 := by
  refine ⟨?_, by unfold Hb.ETO; decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rintro n ⟨hev, hodd⟩ d hd ⟨e, rfl⟩
  rw [Nat.mul_div_cancel_left e (by omega)]
  constructor
  · intro hd2
    by_contra hne
    have he2 : Even e := Nat.not_odd_iff_even.mp hne
    have h4 : 4 ∣ d * e := by
      have := Nat.mul_dvd_mul (even_iff_two_dvd.1 hd2) (even_iff_two_dvd.1 he2)
      simpa using this
    rw [Nat.odd_iff] at hodd
    omega
  · intro hoe
    by_contra hnd
    have hd1 : Odd d := Nat.not_even_iff_odd.mp hnd
    exact (Nat.not_even_iff_odd.mpr (hd1.mul hoe)) hev

/-- nicomachus-introduction-to-arithmetic-i-9-4 (I.9.4-5). "It is generated from the numbers
differing by two from the unit, that is the odd numbers, set out in order, each multiplied by 2:
6, 10, 14, 18, 22, 26, 30; the greater differ from the next lesser by 4, because their odd
generators exceed one another by 2 and were doubled; in the natural series the even-times-odd
numbers are fifth from one another, exceeding by 4 and skipping three." Stated: the even-times-odd
numbers are the doubles of the odd numbers; the first seven; and the next after `2o` is `2o + 4`,
with no even-times-odd number and exactly three numbers between them. -/
def c27 : Prop :=
  (∀ n : ℕ, Hb.ETO n ↔ ∃ o, Odd o ∧ n = 2 * o) ∧
    (List.range 7).map (fun k => 2 * (2 * k + 3)) = [6, 10, 14, 18, 22, 26, 30] ∧
    ∀ o : ℕ, Odd o → Hb.ETO (2 * (o + 2)) ∧ 2 * (o + 2) = 2 * o + 4 ∧
      (∀ m, 2 * o < m → m < 2 * (o + 2) → ¬ Hb.ETO m) ∧ (Finset.Ioo (2 * o) (2 * (o + 2))).card = 3

theorem c27_true : c27 := by
  unfold c27 Hb.ETO
  refine ⟨fun n => ?_, by decide, fun o ho => ?_⟩
  · simp only [Nat.even_iff, Nat.odd_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨n / 2, h2, by omega⟩
    · rintro ⟨o, ho, rfl⟩; omega
  · simp only [Nat.even_iff, Nat.odd_iff] at *
    refine ⟨by omega, by omega, fun m h1 h2 => by omega, ?_⟩
    rw [Nat.card_Ioo]; omega

/-- nicomachus-introduction-to-arithmetic-i-9-6 (I.9.6). "They are said to be opposite to the
even-times-even, because ... in those the interchange of the parts from the extremes to the mean
or means made the product equal to the square or to the product; in these, by the same exchange,
the mean is half of the two extremes added together, or if there are two means, these together
equal the two extremes." Stated for any run of consecutive even-times-odd numbers `4k+2` and
of even-times-even numbers `2^(k+1)`. -/
def c28 : Prop :=
  ∀ s L i : ℕ, i ≤ L →
    (4 * (s + i) + 2) + (4 * (s + L - i) + 2) = (4 * s + 2) + (4 * (s + L) + 2) ∧
    2 ^ (s + i + 1) * 2 ^ (s + L - i + 1) = 2 ^ (s + 1) * 2 ^ (s + L + 1)

theorem c28_true : c28 := by
  intro s L i hi
  refine ⟨by omega, ?_⟩
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- nicomachus-introduction-to-arithmetic-i-10-1 (I.10.1-3). "The odd-times-even ... is
divided into two equal parts, and its parts likewise, and sometimes the parts of the parts, but
cannot carry the division of its parts to the unit; such are 24, 28, 40: each has a half and a
half of the half, and in some further halving is possible, but none has parts divisible into
halves down to the unit." -/
def c29 : Prop :=
  (∀ n ∈ [24, 28, 40], Hb.OTE n) ∧ ∃ n ∈ [24, 28, 40], 8 ∣ n

theorem c29_true : c29 := by
  refine ⟨?_, ⟨24, by simp, by norm_num⟩⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl <;>
    exact ⟨by norm_num, Hb.ne_pow (by norm_num) (by decide)⟩

/-- nicomachus-introduction-to-arithmetic-i-10-5 (I.10.5-8). "Set out the odd numbers from 3 in
one row, 3, 5, 7, 9, ..., and the even-times-even from 4 in another, 4, 8, 16, 32, 64, 128, 256;
multiply all of the one row by the first of the other, then by the second, then by the third,
and no others will be produced but odd-times-even: thrice 4, 8, 16, 32 give 12, 24, 48, 96;
five times, 20, 40, 80, 160; seven times, 28, 56, 112, 224." -/
def c30 : Prop :=
  (∀ o j : ℕ, Odd o → 3 ≤ o → 2 ≤ j → Hb.OTE (o * 2 ^ j)) ∧
    [3, 5, 7].map (fun o => [4, 8, 16, 32].map (fun p => o * p)) =
      [[12, 24, 48, 96], [20, 40, 80, 160], [28, 56, 112, 224]]

theorem c30_true : c30 := by
  refine ⟨fun o j ho h3 hj => ⟨?_, ?_⟩, by decide⟩
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
    exact ⟨o * 2 ^ t, by ring⟩
  · intro k hk
    have hd : o ∣ 2 ^ k := ⟨2 ^ j, hk.symm⟩
    have hc : Nat.Coprime o (2 ^ k) := (Nat.coprime_two_right.2 ho).pow_right k
    have := Nat.gcd_eq_left hd
    rw [hc.gcd_eq_one] at this
    omega

/-- nicomachus-introduction-to-arithmetic-i-10-10 (I.10.10). "When you arrange the products of
each in its own row, the rows parallel, there will appear in breadth the property of the
even-times-odd, that the mean is always half the extremes if there is one, and if two means,
they equal the extremes added; in length that of the even-times-even, the product of the
extremes equals the square of the mean if one, or the product of the means if two." The table
entry in column `o` (odd `2o+3`) and row `j` (`2^(j+2)`) is `Hb.Tab o j`. -/
def c31 : Prop :=
  (∀ j s L i : ℕ, i ≤ L →
      Hb.Tab (s + i) j + Hb.Tab (s + L - i) j = Hb.Tab s j + Hb.Tab (s + L) j) ∧
    ∀ o s L i : ℕ, i ≤ L →
      Hb.Tab o (s + i) * Hb.Tab o (s + L - i) = Hb.Tab o s * Hb.Tab o (s + L)

theorem c31_true : c31 := by
  refine ⟨fun j s L i hi => ?_, fun o s L i hi => ?_⟩
  · unfold Hb.Tab
    rw [← add_mul, ← add_mul]
    congr 1
    omega
  · unfold Hb.Tab
    have e : 2 ^ (s + i + 2) * 2 ^ (s + L - i + 2) = 2 ^ (s + 2) * 2 ^ (s + L + 2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (2 * o + 3) * 2 ^ (s + i + 2) * ((2 * o + 3) * 2 ^ (s + L - i + 2))
        = (2 * o + 3) * (2 * o + 3) * (2 ^ (s + i + 2) * 2 ^ (s + L - i + 2)) := by ring
      _ = _ := by rw [e]; ring

/-- nicomachus-introduction-to-arithmetic-i-11-2 (I.11.2-3). "The prime and incomposite is an
odd number that admits no part other than the one named after itself, which is the unit: 3, 5, 7,
11, 13, 17, 19, 23, 29, 31; none of these has a part of another name, only the one named after
itself, the unit; ... it can be measured by the unit alone and by no other number." -/
def c32 : Prop :=
  ∀ n ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31], Odd n ∧ ∀ d : ℕ, d ∣ n → d < n → d = 1

theorem c32_true : c32 := by
  have h : ∀ n ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31], Odd n ∧ ∀ d < n, d ∣ n → d = 1 := by
    decide
  intro n hn
  exact ⟨(h n hn).1, fun d hd hlt => (h n hn).2 d hlt hd⟩

/-- nicomachus-introduction-to-arithmetic-i-12-1 (I.12.1-2). "The secondary and composite is
odd, ... and has besides the part named after itself one or more of another name, never the
unit: 9, 15, 21, 25, 27, 33, 35, 39; 9 has besides the ninth a third, 15 a third and a fifth
besides the fifteenth, 21 a seventh and a third besides the twenty-first, 25 besides the
twenty-fifth a fifth." -/
def c33 : Prop :=
  (∀ n ∈ [9, 15, 21, 25, 27, 33, 35, 39], Odd n ∧ ∃ d < n, 1 < d ∧ d ∣ n) ∧
    3 ∣ 9 ∧ 3 ∣ 15 ∧ 5 ∣ 15 ∧ 7 ∣ 21 ∧ 3 ∣ 21 ∧ 5 ∣ 25

theorem c33_true : c33 := by unfold c33; decide

/-- nicomachus-introduction-to-arithmetic-i-13-1 (I.13.1). "Such as 9 to 25: each in itself is
secondary and composite, but to each other they use the unit alone as common measure, and no
part has the same name in both: the third in the one is not in the other, nor the fifth in the
other found in this." -/
def c34 : Prop :=
  (∃ d < 9, 1 < d ∧ d ∣ 9) ∧ (∃ d < 25, 1 < d ∧ d ∣ 25) ∧ Nat.Coprime 9 25 ∧
    3 ∣ 9 ∧ ¬ 3 ∣ 25 ∧ 5 ∣ 25 ∧ ¬ 5 ∣ 9

theorem c34_true : c34 := by unfold c34; decide

/-- nicomachus-introduction-to-arithmetic-i-13-2 (I.13.2-4, to I.13.9). The sieve of
Eratosthenes: "set out all the odd numbers from 3 in one row; the first, 3, measures every number
skipping two, the first by its own quantity (3 times), the next by 5 times, the next 7, 9 times,
and so on; the second, 5, measures those skipping four, by 3, 5, 7 times; the third, 7, those
skipping six ... The measurers never all measure the same number at once, sometimes not even two;
some numbers escape every measure, some are measured by one only, some by two or more. Those
never measured are prime and incomposite; those measured by one only, by its own quantity, have
one part of another name besides the eponymous; those measured by one with another's quantity,
or by two together, have more; these are secondary and composite. The third kind ... are those
produced by a prime measuring by its own quantity, compared with another so produced, as 9 (from
3, thrice) and 25 (from 5, five times): their common measure is only the unit." -/
def c35 : Prop :=
  (∀ i j : ℕ, i < j → ((2 * i + 3) ∣ (2 * j + 3) ↔ (2 * i + 3) ∣ (j - i))) ∧
  (∀ i k : ℕ, 2 * (i + (2 * i + 3) * (k + 1)) + 3 = (2 * i + 3) * (2 * k + 3)) ∧
  (∀ j : ℕ, 0 < j → ¬ ∀ i < j, (2 * i + 3) ∣ (2 * j + 3)) ∧
  (∃ j : ℕ, ∀ i < j, ¬ (2 * i + 3) ∣ (2 * j + 3)) ∧
  (∃ j : ℕ, ∃ i < j, (2 * i + 3) ∣ (2 * j + 3) ∧ ∀ i' < j, (2 * i' + 3) ∣ (2 * j + 3) → i' = i) ∧
  (∃ j i i' : ℕ, i < j ∧ i' < j ∧ i ≠ i' ∧ (2 * i + 3) ∣ (2 * j + 3) ∧ (2 * i' + 3) ∣ (2 * j + 3)) ∧
  (∀ j : ℕ, (∀ i < j, ¬ (2 * i + 3) ∣ (2 * j + 3)) ↔ Nat.Prime (2 * j + 3)) ∧
  (∀ i j : ℕ, i < j → 2 * j + 3 = (2 * i + 3) * (2 * i + 3) →
    (∀ i' < j, (2 * i' + 3) ∣ (2 * j + 3) → i' = i) →
    ∀ d, 1 < d → d < 2 * j + 3 → d ∣ 2 * j + 3 → d = 2 * i + 3) ∧
  (∀ j : ℕ, ((∃ i < j, ∃ c, 1 < c ∧ c ≠ 2 * i + 3 ∧ 2 * j + 3 = (2 * i + 3) * c) ∨
      (∃ i i', i < j ∧ i' < j ∧ i ≠ i' ∧ (2 * i + 3) ∣ (2 * j + 3) ∧ (2 * i' + 3) ∣ (2 * j + 3))) →
    ∃ d d', d ≠ d' ∧ 1 < d ∧ d < 2 * j + 3 ∧ d ∣ 2 * j + 3 ∧
      1 < d' ∧ d' < 2 * j + 3 ∧ d' ∣ 2 * j + 3) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q → Nat.Coprime (p * p) (q * q)) ∧
  Nat.Coprime 9 25

theorem c35_true : c35 := by
  have odd3 : ∀ i : ℕ, Odd (2 * i + 3) := fun i => ⟨i + 1, by ring⟩
  refine ⟨?_, ?_, ?_, ⟨1, by decide⟩, ⟨3, 0, by decide, by decide, by decide⟩,
    ⟨6, 0, 1, by decide⟩, ?_, ?_, ?_, ?_, by decide⟩
  · intro i j hij
    have e : 2 * j + 3 = (2 * i + 3) + 2 * (j - i) := by omega
    rw [e, Nat.dvd_add_right (dvd_refl _)]
    exact (Nat.coprime_two_right.2 (odd3 i)).dvd_mul_left
  · intro i k; ring
  · intro j hj h
    have h1 := h (j - 1) (by omega)
    have e : 2 * j + 3 = (2 * (j - 1) + 3) + 2 := by omega
    rw [e, Nat.dvd_add_right (dvd_refl _)] at h1
    have := Nat.le_of_dvd (by norm_num) h1
    omega
  · intro j
    constructor
    · intro h
      rw [Nat.prime_def_lt]
      refine ⟨by omega, fun m hm hdvd => ?_⟩
      have hmo : Odd m := (odd3 j).of_dvd_nat hdvd
      rw [Nat.odd_iff] at hmo
      by_contra hm1
      have := h ((m - 3) / 2) (by omega)
      have e : 2 * ((m - 3) / 2) + 3 = m := by omega
      rw [e] at this
      exact this hdvd
    · intro hp i hi hdvd
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
  · intro i j hij hsq huniq d hd1 hd2 hdvd
    have hmo : Odd d := (odd3 j).of_dvd_nat hdvd
    rw [Nat.odd_iff] at hmo
    have e : 2 * ((d - 3) / 2) + 3 = d := by omega
    have := huniq ((d - 3) / 2) (by omega) (by rw [e]; exact hdvd)
    omega
  · intro j h
    rcases h with ⟨i, hi, c, hc1, hcne, hc⟩ | ⟨i, i', hi, hi', hne, hd, hd'⟩
    · refine ⟨2 * i + 3, c, fun h => hcne h.symm, by omega, by omega, ⟨c, hc⟩, hc1, ?_,
        ⟨2 * i + 3, by rw [hc]; ring⟩⟩
      rw [hc]; nlinarith
    · exact ⟨2 * i + 3, 2 * i' + 3, by omega, by omega, by omega, hd, by omega, by omega, hd'⟩
  · intro p q hp hq _ _ hpq
    have h := (Nat.coprime_primes hp hq).2 hpq
    simpa [pow_two] using Nat.Coprime.pow 2 2 h

/-- nicomachus-introduction-to-arithmetic-i-13-4 (I.13.4). "In the same proportion this will go
on unhindered throughout, so that the measurers succeed in the order in which they lie in the
row; how many they skip follows the ordered progression of the even numbers from 2 to infinity,
that is the doubling of the place in which the measurer stands; and how many times, the ordered
progression of the odd numbers from 3." The measurer at place `i + 1` is `2i+3`. -/
def c36 : Prop :=
  ∀ i : ℕ, (2 * i + 3) - 1 = 2 * (i + 1) ∧
    (∀ k : ℕ, (2 * i + 3) ∣ 2 * (i + (2 * (i + 1) + 1) * (k + 1)) + 3 ∧
      2 * (i + (2 * (i + 1) + 1) * (k + 1)) + 3 = (2 * i + 3) * (2 * k + 3)) ∧
    ∀ j : ℕ, i < j → j < i + (2 * (i + 1) + 1) → ¬ (2 * i + 3) ∣ (2 * j + 3)

theorem c36_true : c36 := by
  intro i
  refine ⟨by omega, fun k => ⟨⟨2 * k + 3, by ring⟩, by ring⟩, ?_⟩
  rintro j h1 h2 ⟨c, hc⟩
  have hc1 : 1 < c := by
    by_contra hcc; push Not at hcc
    have : (2 * i + 3) * c ≤ (2 * i + 3) * 1 := Nat.mul_le_mul_left _ hcc
    omega
  have hc2 : c < 3 := by
    by_contra hcc; push Not at hcc
    have : (2 * i + 3) * 3 ≤ (2 * i + 3) * c := Nat.mul_le_mul_left _ hcc
    omega
  interval_cases c
  omega

/-- nicomachus-introduction-to-arithmetic-i-13-10 (I.13.10-11). "If two odd numbers are given
and one is asked whether they are prime and incomposite to one another or secondary and
composite, and if so what number is their common measure, compare them and take the lesser from
the greater as often as possible, then take the remainder in turn from the other as often as
possible; this alternate subtraction must end either in the unit or in some one and the same
number, necessarily odd. When the subtractions end in the unit, they are prime to one another;
when in some other number, odd in quantity and doubled, say they are secondary and composite to
one another, and that this very number is their common measure." -/
def c37 : Prop :=
  ∀ a b : ℕ, Odd a → Odd b →
    (∃ g, Relation.ReflTransGen Hb.Step (a, b) (g, g)) ∧
    ∀ g, Relation.ReflTransGen Hb.Step (a, b) (g, g) →
      Odd g ∧ g ∣ a ∧ g ∣ b ∧ (g = 1 ↔ Nat.Coprime a b)

theorem c37_true : c37 := by
  intro a b ha hb
  refine ⟨Hb.exists_end (a + b) a b le_rfl ha.pos hb.pos, fun g hg => ?_⟩
  have h := Hb.rt_gcd hg
  simp only [Nat.gcd_self] at h
  subst h
  exact ⟨ha.of_dvd_nat (Nat.gcd_dvd_left a b), Nat.gcd_dvd_left a b, Nat.gcd_dvd_right a b,
    Iff.rfl⟩

/-- nicomachus-introduction-to-arithmetic-i-16-3 (I.16.3). "Perfect numbers are few and easily
counted and arranged in suitable order: only one is found among the units, 6; another only
among the tens, 28; a third only in the rank of the hundreds, 496; a fourth within the bounds of
the thousands, that is, below ten thousand, 8128." Read as: below 8128 the perfect numbers are
exactly 6, 28, 496, and 8128 is perfect; with their ranks. -/
def c38 : Prop :=
  (∀ n < 8128, Nat.Perfect n ↔ n = 6 ∨ n = 28 ∨ n = 496) ∧ Nat.Perfect 8128 ∧
    6 < 10 ∧ 10 ≤ 28 ∧ 28 < 100 ∧ 100 ≤ 496 ∧ 496 < 1000 ∧ 1000 ≤ 8128 ∧ 8128 < 10000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c38_true : c38 := by
  have hchk : ∀ n < 8128, 0 < n → (Hb.dsum n 91 = 2 * n ↔ n = 6 ∨ n = 28 ∨ n = 496) := by
    decide +kernel
  have h8 : Hb.dsum 8128 91 = 2 * 8128 := by decide +kernel
  refine ⟨fun n hn => ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [Nat.Perfect]
    · rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, Hb.sigma_eq n hpos (by omega)]
      exact hchk n hn hpos
  · rw [Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num),
      Hb.sigma_eq 8128 (by norm_num) (by norm_num)]
    exact h8

/-- nicomachus-introduction-to-arithmetic-i-16-3a (I.16.3). "And it follows them that they end
alternately in 6 or 8, and are always even." Stated of all perfect numbers: every perfect number
is even, and of two consecutive perfect numbers one ends in 6 and the other in 8. -/
def c39 : Prop :=
  (∀ n : ℕ, Nat.Perfect n → Even n) ∧
    ∀ a b : ℕ, Nat.Perfect a → Nat.Perfect b → a < b → (∀ m, a < m → m < b → ¬ Nat.Perfect m) →
      ((a % 10 = 6 ∧ b % 10 = 8) ∨ (a % 10 = 8 ∧ b % 10 = 6))

theorem c39_false : ¬ c39 := by
  rintro ⟨hev, halt⟩
  have p13 : (mersenne (12 + 1)).Prime := by norm_num [mersenne]
  have p17 : (mersenne (16 + 1)).Prime := by norm_num [mersenne]
  have ha := Hb.perfect_two_pow_mul_mersenne_of_prime 12 p13
  have hb := Hb.perfect_two_pow_mul_mersenne_of_prime 16 p17
  have mono : ∀ i j : ℕ, i ≤ j → 2 ^ i * mersenne (i + 1) ≤ 2 ^ j * mersenne (j + 1) := by
    intro i j hij
    unfold mersenne
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hij)
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1)
  have key := halt _ _ ha hb (by norm_num [mersenne]) ?_
  · norm_num [mersenne] at key
  · intro m h1 h2 hm
    obtain ⟨k, hk, rfl⟩ := Hb.eq_two_pow_mul_prime_mersenne_of_even_perfect (hev m hm) hm
    rcases Nat.lt_or_ge k 13 with hk1 | hk1
    · have := mono k 12 (by omega); omega
    rcases Nat.lt_or_ge k 16 with hk2 | hk2
    · interval_cases k <;> norm_num [mersenne] at hk
    · have := mono 16 k hk2; omega

/-- nicomachus-introduction-to-arithmetic-i-16-4 (I.16.4-5). "Their generation is neat and sure,
neither passing over any of the perfect numbers nor including any that are not such: set out the
even-times-even numbers from the unit in one row, 1, 2, 4, 8, 16, ...; then add them one at a
time, and at each addition look at the result; if you find it prime and incomposite, multiply it
by the quantity of the last number added and the product will always be perfect; if secondary
and composite, do not multiply, but add the next and look again ...; in this way you will
produce all the perfect numbers in order, none passed over." -/
def c40 : Prop :=
  ∀ n : ℕ, Nat.Perfect n ↔
    ∃ k : ℕ, Nat.Prime (∑ i ∈ Finset.range (k + 1), 2 ^ i) ∧
      n = (∑ i ∈ Finset.range (k + 1), 2 ^ i) * 2 ^ k

/-- nicomachus-introduction-to-arithmetic-i-17-2 (I.17.2). "Of relative quantity the two highest
divisions are equality and inequality; for everything viewed in comparison with another is
either equal or unequal, and there is no third besides these." -/
def c41 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → (a = b ∨ a ≠ b) ∧ ¬ (a = b ∧ a ≠ b)

theorem c41_true : c41 := fun _ _ _ _ => ⟨em _, fun h => h.2 h.1⟩

/-- nicomachus-introduction-to-arithmetic-i-17-7 (I.17.7-8). "The greater, by a second
subdivision, is divided into five kinds: the multiple, the superparticular, the superpartient,
the multiple superparticular, the multiple superpartient." (The less, into the five opposite
kinds named with "sub-".) Stated: for numbers `a > b`, exactly one of the five holds. -/
def c42 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a →
    (Hb.Mult a b ∨ Hb.SPart a b ∨ Hb.SPartient a b ∨ Hb.MSPart a b ∨ Hb.MSPartient a b) ∧
    ¬ (Hb.Mult a b ∧ Hb.SPart a b) ∧ ¬ (Hb.Mult a b ∧ Hb.SPartient a b) ∧
    ¬ (Hb.Mult a b ∧ Hb.MSPart a b) ∧ ¬ (Hb.Mult a b ∧ Hb.MSPartient a b) ∧
    ¬ (Hb.SPart a b ∧ Hb.SPartient a b) ∧ ¬ (Hb.SPart a b ∧ Hb.MSPart a b) ∧
    ¬ (Hb.SPart a b ∧ Hb.MSPartient a b) ∧ ¬ (Hb.SPartient a b ∧ Hb.MSPart a b) ∧
    ¬ (Hb.SPartient a b ∧ Hb.MSPartient a b) ∧ ¬ (Hb.MSPart a b ∧ Hb.MSPartient a b)

theorem c42_true : c42 := by
  intro a b hb hab
  unfold Hb.Mult Hb.SPart Hb.SPartient Hb.MSPart Hb.MSPartient
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < b ∧ a = q * b + r :=
      ⟨a / b, a % b, Nat.mod_lt _ hb, by rw [mul_comm]; exact (Nat.div_add_mod a b).symm⟩
    rcases q with _ | _ | q
    · simp at hab; omega
    · simp only [zero_add, one_mul] at hab ⊢
      by_cases hr0 : r = 0
      · omega
      · by_cases hd : (b + r - b) ∣ b
        · exact Or.inr (Or.inl ⟨by omega, by omega, hd⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hd⟩))
    · have e : (q + 1 + 1 + 1) * b = (q + 1 + 1) * b + b := by ring
      by_cases hr0 : r = 0
      · exact Or.inl ⟨q + 1 + 1, by omega, by omega⟩
      · have e2 : (q + 1 + 1) * b + r - (q + 1 + 1) * b = r := by omega
        by_cases hd : r ∣ b
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q + 1 + 1, by omega, by omega, by omega,
            by rw [e2]; exact hd⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q + 1 + 1, by omega, by omega, by omega,
            by rw [e2]; exact hd⟩)))
  · rintro ⟨⟨m, -, hm⟩, h1, h2, -⟩
    exact Hb.notmult (m' := 1) hm (by omega) (by omega)
  · rintro ⟨⟨m, -, hm⟩, h1, h2, -⟩
    exact Hb.notmult (m' := 1) hm (by omega) (by omega)
  · rintro ⟨⟨m, -, hm⟩, m', -, h1, h2, -⟩
    exact Hb.notmult hm h1 h2
  · rintro ⟨⟨m, -, hm⟩, m', -, h1, h2, -⟩
    exact Hb.notmult hm h1 h2
  · rintro ⟨⟨-, -, h⟩, -, -, h'⟩; exact h' h
  · rintro ⟨⟨h1, h2, -⟩, m, hm, h3, h4, -⟩
    have := Hb.band (m := 1) (by omega) (by omega) h3 h4; omega
  · rintro ⟨⟨h1, h2, -⟩, m, hm, h3, h4, -⟩
    have := Hb.band (m := 1) (by omega) (by omega) h3 h4; omega
  · rintro ⟨⟨h1, h2, -⟩, m, hm, h3, h4, -⟩
    have := Hb.band (m := 1) (by omega) (by omega) h3 h4; omega
  · rintro ⟨⟨h1, h2, -⟩, m, hm, h3, h4, -⟩
    have := Hb.band (m := 1) (by omega) (by omega) h3 h4; omega
  · rintro ⟨⟨m, -, h1, h2, hd⟩, m', -, h3, h4, hd'⟩
    have := Hb.band h1 h2 h3 h4
    subst this
    exact hd' hd

/-- nicomachus-introduction-to-arithmetic-i-18-2 (I.18.2-5). "The double, beginning from 2,
goes through all the even numbers, taking them one by one from the natural series ...; triples
are all those taken third in order skipping two from the beginning, 3, 6, 9, 12, 15, 18, 21, 24,
which happen to be alternately even and odd ...; quadruples are those fourth in order, skipping
three, 4, 8, 12, 16, 20, 24, 28, 32, and these are all even ...; quintuples skip four and stand
fifth from one another, ... one by one odd and even in the same order as the triples." -/
def c43 : Prop :=
  (∀ n : ℕ, 0 < n → (Even n ↔ ∃ k, 0 < k ∧ n = 2 * k)) ∧
  (∀ k m : ℕ, 3 * k < m → m < 3 * (k + 1) → ¬ 3 ∣ m) ∧
  (List.range 8).map (fun k => 3 * (k + 1)) = [3, 6, 9, 12, 15, 18, 21, 24] ∧
  (∀ k : ℕ, Odd (3 * k) ↔ ¬ Odd (3 * (k + 1))) ∧
  (∀ k m : ℕ, 4 * k < m → m < 4 * (k + 1) → ¬ 4 ∣ m) ∧
  (List.range 8).map (fun k => 4 * (k + 1)) = [4, 8, 12, 16, 20, 24, 28, 32] ∧
  (∀ k : ℕ, Even (4 * k)) ∧
  (∀ k m : ℕ, 5 * k < m → m < 5 * (k + 1) → ¬ 5 ∣ m) ∧
  (∀ k : ℕ, Odd (5 * k) ↔ ¬ Odd (5 * (k + 1)))

theorem c43_true : c43 := by
  refine ⟨fun n hn => ?_, fun k m h1 h2 => ?_, by decide, fun k => ?_, fun k m h1 h2 => ?_,
    by decide, fun k => ?_, fun k m h1 h2 => ?_, fun k => ?_⟩
  · rw [Nat.even_iff]
    constructor
    · intro h; exact ⟨n / 2, by omega, by omega⟩
    · rintro ⟨k, -, rfl⟩; omega
  all_goals simp only [Nat.odd_iff, Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
  all_goals omega

/-- nicomachus-introduction-to-arithmetic-i-18-4 (I.18.4). "So that the simply even numbers
must all be doubles, every other one quadruple, one in three sextuple, one in four octuple, and
so on to infinity in proportion." The `j`-th even number `2j` is `2m` times a number exactly
when `m` divides `j`. -/
def c44 : Prop :=
  ∀ m j : ℕ, 0 < m → 0 < j → ((∃ x, 0 < x ∧ 2 * j = (2 * m) * x) ↔ m ∣ j)

theorem c44_true : c44 := by
  intro m j hm hj
  constructor
  · rintro ⟨x, -, h⟩
    refine ⟨x, ?_⟩
    have : 2 * j = 2 * (m * x) := by rw [h]; ring
    omega
  · rintro ⟨x, rfl⟩
    exact ⟨x, Nat.pos_of_ne_zero (by rintro rfl; simp at hj), by ring⟩

/-- nicomachus-introduction-to-arithmetic-i-19-2 (I.19.2-4). "The first, the sesquialter, has
as its consequents the even numbers in order from 2, and no other, and as antecedents the triples
in order from 3, and no other; pair them in order, first with first ...: 3 with 2, 6 with 4, 9
with 6, 12 with 8. ... Of the sesquitertian, examples in order will be the quadruples from 4
paired with the triples from 3, of the same rank: 4 to 3, 8 to 6, 12 to 9." -/
def c45 : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b → (2 * a = 3 * b ↔ ∃ k, 0 < k ∧ a = 3 * k ∧ b = 2 * k)) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → (3 * a = 4 * b ↔ ∃ k, 0 < k ∧ a = 4 * k ∧ b = 3 * k))

theorem c45_true : c45 := by
  refine ⟨fun a b ha hb => ⟨fun h => ⟨b / 2, by omega, by omega, by omega⟩, ?_⟩,
    fun a b ha hb => ⟨fun h => ⟨b / 3, by omega, by omega, by omega⟩, ?_⟩⟩
  · rintro ⟨k, -, rfl, rfl⟩; ring
  · rintro ⟨k, -, rfl, rfl⟩; ring

/-- nicomachus-introduction-to-arithmetic-i-19-5 (I.19.5-6). "Observe the elegance that attends
all these: the first terms, called roots, are next to each other in the natural series; the
second from the root skip one number only, the third two, the fourth three, the fifth four, and
so always; and the part after which each superparticular is named is seen in the lesser of the
roots, and in the greater not at all." The superparticular named after the `n`-th part has
`k`-th terms `(n+1)k` and `nk`. -/
def c46 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (∀ k : ℕ, 1 ≤ k → (Finset.Ioo (n * k) ((n + 1) * k)).card = k - 1) ∧ n ∣ n ∧ ¬ n ∣ (n + 1)

theorem c46_true : c46 := by
  intro n hn
  refine ⟨fun k hk => ?_, dvd_refl n, ?_⟩
  · rw [Nat.card_Ioo]
    have : (n + 1) * k = n * k + k := by ring
    omega
  · rw [Nat.dvd_add_right (dvd_refl n)]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega

/-- nicomachus-introduction-to-arithmetic-i-19-10 (I.19.10-15). "The second rows, gamma-shaped
from 4, are multiples of the first, doubles, the first differing from the first by one, the
second from the second by two, the third by three ...; the third rows, from 9, are triples of
the first row, the differences advancing by the evens, 2, 4, 6; the fourth row, from 16, shows
the quadruple, with differences 3, 6, 9, 12 ...; and likewise for the following kinds of
multiple. Compared with the second row, the rows below show the sesquialter, rank to rank: 3 to
2, 6 to 4, 9 to 6, 12 to 8, 15 to 10, their differences the numbers in order from 1; the
sesquitertian goes in equal progression, 4 to 3, 8 to 6, 12 to 9, 16 to 12, the differences
increasing equally; and in the other relations the results agree to infinity." -/
def c47 : Prop :=
  ∀ m j : ℕ, 1 ≤ m → 1 ≤ j →
    Hb.T m j = m * Hb.T 1 j ∧ Hb.T m j - Hb.T 1 j = (m - 1) * j ∧
    m * Hb.T (m + 1) j = (m + 1) * Hb.T m j ∧ Hb.T (m + 1) j - Hb.T m j = j

theorem c47_true : c47 := by
  intro m j _ _
  unfold Hb.T
  refine ⟨by ring, by rw [Nat.sub_mul, one_mul], by ring, ?_⟩
  rw [add_mul, one_mul, Nat.add_sub_cancel_left]

/-- nicomachus-introduction-to-arithmetic-i-19-16 (I.19.16). "In the diagram the corner numbers
are units: the one at the beginning simple, the one at the end a hundred; the two remaining,
tens, so that the product equals the square. And on either side there is equal progression from
the unit to the tens, and again from each ten to the hundred." -/
def c48 : Prop :=
  Hb.T 1 1 = 1 ∧ Hb.T 10 10 = 100 ∧ Hb.T 1 10 = 10 ∧ Hb.T 10 1 = 10 ∧
    Hb.T 1 1 * Hb.T 10 10 = Hb.T 1 10 * Hb.T 10 1 ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ 10 → Hb.T 1 j = Hb.T j 1) ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 10 → Hb.T 10 j = Hb.T j 10

theorem c48_true : c48 := by
  unfold c48 Hb.T
  exact ⟨rfl, rfl, rfl, rfl, rfl, fun j _ _ => mul_comm _ _, fun j _ _ => mul_comm _ _⟩

/-- nicomachus-introduction-to-arithmetic-i-19-17 (I.19.17-18). "The diagonal numbers from the
unit to the hundred are squares, equal times equal; those flanking them on either side are
heteromecic, unequal, with sides greater by one; so that two successive squares and twice the
heteromecic between make a square, and again two adjacent heteromecic numbers and twice the
square between make a square." -/
def c49 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Hb.T k k = k * k ∧ Hb.T k (k + 1) = k * (k + 1) ∧ Hb.T (k + 1) k = k * (k + 1) ∧
    IsSquare (Hb.T k k + Hb.T (k + 1) (k + 1) + 2 * Hb.T k (k + 1)) ∧
    IsSquare (Hb.T k (k + 1) + Hb.T (k + 1) (k + 2) + 2 * Hb.T (k + 1) (k + 1))

theorem c49_true : c49 := by
  intro k _
  unfold Hb.T
  exact ⟨rfl, rfl, mul_comm _ _, ⟨2 * k + 1, by ring⟩, ⟨2 * k + 2, by ring⟩⟩

/-- nicomachus-introduction-to-arithmetic-i-20-2 (I.20.2-3). "Here it is impossible to begin
from the half; for if we suppose a number to have two halves of the other besides the whole, we
shall unawares put a multiple instead of a superpartient, since any whole and two halves of it
added make the double of the original; so it is most necessary to begin from two thirds, then
two fifths, then two sevenths, then two ninths, by the progression of the odd numbers; for two
quarters, say, is again a half, and two sixths a third, and so superparticulars will arise
instead of superpartients." -/
def c50 : Prop :=
  (∀ x : ℚ, 0 < x → x + 2 * (x / 2) = 2 * x) ∧ (2 : ℚ) / 4 = 1 / 2 ∧ (2 : ℚ) / 6 = 1 / 3 ∧
    ∀ n : ℕ, 2 ≤ n → ((∃ m : ℕ, 0 < m ∧ (2 : ℚ) / n = 1 / m) ↔ Even n)

theorem c50_true : c50 := by
  refine ⟨fun x _ => by ring, by norm_num, by norm_num, fun n hn => ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm, h⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [div_eq_div_iff hn0 hm0] at h
    have h' : 2 * m = n := by exact_mod_cast (by linarith : (2 : ℚ) * m = n)
    exact ⟨m, by omega⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t, by omega, ?_⟩
    have ht : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
    ring

end OldestOpen.Listed.r3u39
