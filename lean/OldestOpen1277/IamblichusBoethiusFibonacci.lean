import OldestOpen1277.BaghdadiTakmila

/-!
# Iamblichus (*In Nicomachum*, c. 300 CE), Boethius (*De institutione arithmetica*, c. 500 CE),
# and Fibonacci (*Liber abaci* 1202/1228 & *Liber quadratorum* 1225)

Formal statements and proofs for the entries in:
- `survey-100-1277/problems/greek-byzantine/iamblichus-in-nicomachum/`
- `survey-100-1277/problems/europe-latin/boethius-de-institutione-arithmetica/`
- `survey-100-1277/problems/europe-latin/fibonacci-liber-abaci/`
- `survey-100-1277/problems/europe-latin/fibonacci-liber-quadratorum/`

All settled proofs have zero `sorry` and zero `native_decide`, depending only on standard axioms.
-/

namespace OldestOpen1277.IamblichusBoethiusFibonacci

open OldestOpen1277.ThabitAmicable
open OldestOpen1277.BaghdadiTakmila

/-! ## Iamblichus & Boethius: perfect numbers and amicable `(284, 220)` -/

/-- **iamblichus-euclid-perfect-rule** (Pistelli pp. 33.27–34.12; Euclid Elements IX.36).
If `k ≥ 1` and `2^(k+1) - 1` is prime, then `2^k · (2^(k+1) - 1)` is perfect. -/
def EuclidPerfectRule : Prop :=
  ∀ k : ℕ, 1 ≤ k → (2 ^ (k + 1) - 1).Prime → (2 ^ k * (2 ^ (k + 1) - 1)).Perfect

theorem EuclidPerfectRule_true : EuclidPerfectRule := by
  intro k hk hprime
  have h4 : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hne2 : 2 ^ (k + 1) - 1 ≠ 2 := by omega
  have h5 := Prop05Classification_true k (2 ^ (k + 1) - 1) hk hprime hne2
  have hsum : properDivisorsSum (2 ^ k * (2 ^ (k + 1) - 1)) = 2 ^ k * (2 ^ (k + 1) - 1) := by
    omega
  have hpos : 0 < 2 ^ k * (2 ^ (k + 1) - 1) := Nat.mul_pos (by positivity) (by omega)
  exact ⟨hsum, hpos⟩

/-- **iamblichus-one-perfect-per-rank** (Pistelli p. 33.15–23 — FALSE). Under Iamblichus's
even-only definition of perfect numbers, there is an even perfect number in every decimal rank
`[10^k, 10^(k+1))`. -/
def IamblichusOnePerRank : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, 10 ^ k ≤ n ∧ n < 10 ^ (k + 1) ∧ Even n ∧ n.Perfect

theorem IamblichusOnePerRank_false : ¬ IamblichusOnePerRank := by
  intro h
  rcases h 4 with ⟨n, hlo, hhi, heven, hperf⟩
  norm_num at hlo hhi
  exact NoEvenPerfectInFifthDecade_true n hlo hhi heven hperf

/-- **iamblichus-alternating-6-8** & **boethius-alternating-6-8** (FALSE). Consecutive even
perfect numbers end in distinct decimal digits (alternating `6` and `8`). -/
def Alternating6And8 : Prop :=
  ∀ a b : ℕ, Even a → a.Perfect → Even b → b.Perfect → a < b →
    (∀ c : ℕ, Even c → c.Perfect → a < c → b ≤ c) →
    a % 10 ≠ b % 10

lemma not_prime_of_dvd_lt {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) : ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega

theorem Alternating6And8_false : ¬ Alternating6And8 := by
  intro h
  have hp5 : (2 ^ 13 - 1).Prime := by norm_num
  have hp6 : (2 ^ 17 - 1).Prime := by norm_num
  have hperf5 : (2 ^ 12 * (2 ^ 13 - 1)).Perfect := EuclidPerfectRule_true 12 (by norm_num) hp5
  have hperf6 : (2 ^ 16 * (2 ^ 17 - 1)).Perfect := EuclidPerfectRule_true 16 (by norm_num) hp6
  have heven5 : Even (2 ^ 12 * (2 ^ 13 - 1)) := by
    refine ⟨2 ^ 11 * (2 ^ 13 - 1), ?_⟩; ring
  have heven6 : Even (2 ^ 16 * (2 ^ 17 - 1)) := by
    refine ⟨2 ^ 15 * (2 ^ 17 - 1), ?_⟩; ring
  have hlt : 2 ^ 12 * (2 ^ 13 - 1) < 2 ^ 16 * (2 ^ 17 - 1) := by norm_num
  have hconsec : ∀ c : ℕ, Even c → c.Perfect → 2 ^ 12 * (2 ^ 13 - 1) < c →
      2 ^ 16 * (2 ^ 17 - 1) ≤ c := by
    intro c hc_even hc_perf hc_gt
    rcases even_perfect_eq_euclid hc_even hc_perf with ⟨k, _, hkp, rfl⟩
    by_cases hk12 : k ≤ 12
    · have h1 : 2 ^ k ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hk12
      have h2 : 2 ^ (k + 1) - 1 ≤ 2 ^ 13 - 1 := by
        have : 2 ^ (k + 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have := Nat.mul_le_mul h1 h2
      omega
    · by_cases hk13 : k = 13
      · subst hk13
        exact absurd hkp (not_prime_of_dvd_lt (d := 3) (by norm_num) (by norm_num) (by norm_num))
      · by_cases hk14 : k = 14
        · subst hk14
          exact absurd hkp (not_prime_of_dvd_lt (d := 7) (by norm_num) (by norm_num) (by norm_num))
        · by_cases hk15 : k = 15
          · subst hk15
            exact absurd hkp (not_prime_of_dvd_lt (d := 3) (by norm_num) (by norm_num) (by norm_num))
          · have hk16 : 16 ≤ k := by omega
            have h1 : 2 ^ 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk16
            have h2 : 2 ^ 17 - 1 ≤ 2 ^ (k + 1) - 1 := by
              have : 2 ^ 17 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            exact Nat.mul_le_mul h1 h2
  have hneq := h _ _ heven5 hperf5 heven6 hperf6 hlt hconsec
  norm_num at hneq

/-- **iamblichus-perfect-numbers-hexagonal** (Pistelli p. 69.9–19). Every even perfect number is
hexagonal (`m(2m - 1)`) and triangular (`k(k + 1)/2`). -/
def EvenPerfectHexagonal : Prop :=
  ∀ n : ℕ, Even n → n.Perfect →
    (∃ m : ℕ, 0 < m ∧ n = m * (2 * m - 1)) ∧ (∃ t : ℕ, 0 < t ∧ 2 * n = t * (t + 1))

theorem EvenPerfectHexagonal_true : EvenPerfectHexagonal := by
  intro n heven hperf
  rcases even_perfect_eq_euclid heven hperf with ⟨k, hk1, _, rfl⟩
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hmpos : 0 < 2 ^ k := by positivity
  have htpos : 0 < 2 ^ (k + 1) - 1 := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  constructor
  · exact ⟨2 ^ k, hmpos, by rw [hpow]⟩
  · refine ⟨2 ^ (k + 1) - 1, htpos, ?_⟩
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    zify [h1]
    rw [show ((2 : ℤ) ^ (k + 1)) = 2 * ((2 : ℤ) ^ k) by ring]
    ring

/-- **iamblichus-amicable-284-220** (Pistelli pp. 34.24–35.10). `284` and `220` are amicable. -/
def IamblichusAmicable284_220 : Prop :=
  AreAmicable 284 220

theorem IamblichusAmicable284_220_true : IamblichusAmicable284_220 := by
  rcases Amicable220_284_true with ⟨hne, h1, h2, h3, h4⟩
  exact ⟨hne.symm, h2, h1, h4, h3⟩

/-- **boethius-first-four-perfect** (Book I, Ch. 20, Friedlein p. 42.3–6). `6`, `28`, `496`, and
`8128` are perfect, and they are the only even perfect numbers below `10,000`. -/
def FirstFourPerfect : Prop :=
  (6 : ℕ).Perfect ∧ (28 : ℕ).Perfect ∧ (496 : ℕ).Perfect ∧ (8128 : ℕ).Perfect ∧
    ∀ n : ℕ, n < 10000 → Even n → n.Perfect → n ∈ ({6, 28, 496, 8128} : Finset ℕ)

theorem FirstFourPerfect_true : FirstFourPerfect := by
  have h6 : (6 : ℕ).Perfect := by
    have := EuclidPerfectRule_true 1 (by norm_num) (by norm_num)
    norm_num at this; exact this
  have h28 : (28 : ℕ).Perfect := by
    have := EuclidPerfectRule_true 2 (by norm_num) (by norm_num)
    norm_num at this; exact this
  have h496 : (496 : ℕ).Perfect := by
    have := EuclidPerfectRule_true 4 (by norm_num) (by norm_num)
    norm_num at this; exact this
  have h8128 : (8128 : ℕ).Perfect := by
    have := EuclidPerfectRule_true 6 (by norm_num) (by norm_num)
    norm_num at this; exact this
  refine ⟨h6, h28, h496, h8128, ?_⟩
  intro n hlt heven hperf
  rcases even_perfect_eq_euclid heven hperf with ⟨k, hk1, hkp, rfl⟩
  have hk_le6 : k ≤ 6 := by
    by_contra hk7
    have h1 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ 8 - 1 ≤ 2 ^ (k + 1) - 1 := by
      have : 2 ^ 8 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have := Nat.mul_le_mul h1 h2
    norm_num at this
    omega
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num at hkp
  · norm_num
  · norm_num at hkp
  · norm_num

/-- **boethius-all-perfect-even-euclid** (Book I, Ch. 20, Friedlein p. 42.11–18 — OPEN).
Every perfect number is produced by Euclid's rule. Logically equivalent to Nicomachus I.16.3. -/
def BoethiusAllPerfectEuclid : Prop :=
  ∀ n : ℕ, n.Perfect → ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (k + 1) - 1).Prime ∧ n = 2 ^ k * (2 ^ (k + 1) - 1)

/-- **boethius-abundant-deficient-infinite** (Book I, Ch. 20, Friedlein pp. 41.24–42.3).
There are infinitely many abundant numbers and infinitely many deficient numbers. -/
def AbundantAndDeficientInfinite : Prop :=
  {n : ℕ | 0 < n ∧ n < properDivisorsSum n}.Infinite ∧
  {n : ℕ | 0 < n ∧ properDivisorsSum n < n}.Infinite

theorem AbundantAndDeficientInfinite_true : AbundantAndDeficientInfinite := by
  constructor
  · -- Every multiple 6 * (k + 2) is abundant: proper divisors include 1, k+2, 2(k+2), 3(k+2)
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 6 * (k + 2)) ?_ ?_
    · intro a b hab; dsimp at hab; omega
    · intro k
      refine ⟨by omega, ?_⟩
      let m := k + 2
      change 6 * m < properDivisorsSum (6 * m)
      have hsub : ({1, m, 2 * m, 3 * m} : Finset ℕ) ⊆ (6 * m).properDivisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Nat.mem_properDivisors]
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨one_dvd _, by omega⟩
        · exact ⟨⟨6, by ring⟩, by omega⟩
        · exact ⟨⟨3, by ring⟩, by omega⟩
        · exact ⟨⟨2, by ring⟩, by omega⟩
      have hle : ∑ x ∈ ({1, m, 2 * m, 3 * m} : Finset ℕ), x ≤ properDivisorsSum (6 * m) :=
        Finset.sum_le_sum_of_subset hsub
      have hsum : ∑ x ∈ ({1, m, 2 * m, 3 * m} : Finset ℕ), x = 1 + m + 2 * m + 3 * m := by
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.sum_pair (by omega)]
        ring
      omega
  · -- Every power of two 2^(k + 1) is deficient: σ₀(2^(k+1)) = 2^(k+1) - 1
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ (k + 1)) ?_ ?_
    · intro a b hab
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hab
      omega
    · intro k
      refine ⟨by positivity, ?_⟩
      have hne : 2 ^ (k + 1) ≠ 0 := by positivity
      have hsum := divisorsSum_eq_properDivisorsSum_add_self hne
      rw [divisorsSum_two_pow] at hsum
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega

/-! ## Fibonacci, *Liber abaci* (1202 / 1228) -/

/-- **fibonacci-la-infinitely-many-perfect** (Ch. 12, Boncompagni p. 283 — OPEN).
Euclid's rule generates infinitely many even perfect numbers (equivalently, infinitely many
Mersenne primes). Same open conjecture as Nicomachus I.16.4. -/
def FibonacciInfinitelyManyEvenPerfect : Prop :=
  {n : ℕ | Even n ∧ n.Perfect}.Infinite

/-- **fibonacci-la-perfect-6-28-496** (Ch. 12, Boncompagni p. 283). `6`, `28`, and `496` are
perfect numbers, while `15` is composite. -/
def FibonacciPerfect6_28_496 : Prop :=
  (6 : ℕ).Perfect ∧ (28 : ℕ).Perfect ∧ (496 : ℕ).Perfect ∧ ¬ (15 : ℕ).Prime

theorem FibonacciPerfect6_28_496_true : FibonacciPerfect6_28_496 := by
  refine ⟨FirstFourPerfect_true.1, FirstFourPerfect_true.2.1, FirstFourPerfect_true.2.2.1, ?_⟩
  norm_num

/-- **fibonacci-la-rabbit-recurrence** (Ch. 12, Boncompagni pp. 283–284). The rabbit population
obeys the Fibonacci recurrence and reaches `377` pairs at month 12 (`Nat.fib 14 = 377`). -/
def FibonacciRabbit377 : Prop :=
  Nat.fib 14 = 377 ∧ ∀ n : ℕ, Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n

theorem FibonacciRabbit377_true : FibonacciRabbit377 := by
  refine ⟨by decide, fun n => ?_⟩
  rw [Nat.fib_add_two, add_comm]

/-- **fibonacci-la-ch7-differentia-3** (Ch. 7, Boncompagni p. 80). If `a ∣ b + 1`, then
`a / b = 1 / q + 1 / (b · q)` where `q = (b + 1) / a`. -/
def FibonacciDifferentia3 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a ∣ b + 1 →
    (a : ℚ) / (b : ℚ) =
      1 / (((b + 1) / a : ℕ) : ℚ) + 1 / ((b * ((b + 1) / a) : ℕ) : ℚ)

theorem FibonacciDifferentia3_true : FibonacciDifferentia3 := by
  intro a b ha hb hdvd
  have hq : a * ((b + 1) / a) = b + 1 := Nat.mul_div_cancel' hdvd
  have hqpos : 0 < (b + 1) / a := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hqQ : (((b + 1) / a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  have hmulQ : (a : ℚ) * (((b + 1) / a : ℕ) : ℚ) = (b : ℚ) + 1 := by
    exact_mod_cast hq
  push_cast
  field_simp [hbQ, hqQ]
  linarith

/-- **fibonacci-la-ch7-greedy-4-49** (Ch. 7, Boncompagni p. 83). `4 / 49 = 1 / 14 + 1 / 98`,
whereas subtracting the greedy fraction `1 / 13` leaves `3 / 637`. -/
def FibonacciUnitFraction4_49 : Prop :=
  (4 : ℚ) / 49 = 1 / 14 + 1 / 98 ∧ (4 : ℚ) / 49 - 1 / 13 = 3 / 637

theorem FibonacciUnitFraction4_49_true : FibonacciUnitFraction4_49 := by
  unfold FibonacciUnitFraction4_49
  norm_num

/-- **fibonacci-la-ch7-greedy-termination** (Ch. 7, Boncompagni pp. 81–82). One step of
Fibonacci's greedy Egyptian-fraction algorithm strictly decreases the numerator. -/
def FibonacciGreedyStep : Prop :=
  ∀ a b : ℕ, 0 < a → a < b →
    let q := (b + a - 1) / a
    0 < q ∧
      (a : ℚ) / (b : ℚ) - 1 / (q : ℚ) = ((a * q - b : ℕ) : ℚ) / ((b * q : ℕ) : ℚ) ∧
      a * q - b < a

theorem FibonacciGreedyStep_true : FibonacciGreedyStep := by
  intro a b ha hab q
  have hba : 1 ≤ b + a := by omega
  have hq_lo : b ≤ a * q := by
    dsimp only [q]
    have hdiv := Nat.div_add_mod (b + a - 1) a
    have hmod : (b + a - 1) % a < a := Nat.mod_lt _ ha
    omega
  have hq_hi : a * q < b + a := by
    dsimp only [q]
    have hdiv := Nat.div_add_mod (b + a - 1) a
    omega
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq_lo; omega
  refine ⟨hqpos, ?_, by omega⟩
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqpos.ne'
  rw [Nat.cast_sub hq_lo]
  push_cast
  field_simp [hbQ, hqQ]

/-! ## Fibonacci, *Liber quadratorum* (1225) — All 20 propositions -/

/-- **fibonacci-lq-prop-01-pythagorean-sum-odds** (Prop. 1, pp. 253–254). Every odd square
`(2k + 1)^2` yields a Pythagorean triple `(2k + 1)^2 + (2k^2 + 2k)^2 = (2k^2 + 2k + 1)^2`. -/
def LQProp01Pythagorean : Prop :=
  ∀ k : ℕ, (2 * k + 1) ^ 2 + (2 * k ^ 2 + 2 * k) ^ 2 = (2 * k ^ 2 + 2 * k + 1) ^ 2

theorem LQProp01Pythagorean_true : LQProp01Pythagorean := by
  intro k; ring

/-- **fibonacci-lq-prop-02-consecutive-square-diff** (Prop. 2, pp. 254–255). Every square
exceeds the preceding square by the sum of their roots. -/
def LQProp02ConsecutiveSquareDiff : Prop :=
  ∀ n : ℕ, (n + 1) ^ 2 = n ^ 2 + n + (n + 1)

theorem LQProp02ConsecutiveSquareDiff_true : LQProp02ConsecutiveSquareDiff := by
  intro n; ring

/-- **fibonacci-lq-prop-03-sum-of-odd-numbers** (Prop. 3, pp. 255–256). The sum of the first
`n` odd positive integers equals `n^2`. -/
def LQProp03SumOdds : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2

theorem LQProp03SumOdds_true : LQProp03SumOdds := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **fibonacci-lq-prop-04-brahmagupta-fibonacci** (Prop. 4, pp. 257–260). Brahmagupta–Fibonacci
two-squares composition identity. -/
def LQProp04BrahmaguptaFibonacci : Prop :=
  ∀ a b c d : ℤ,
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 ∧
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2

theorem LQProp04BrahmaguptaFibonacci_true : LQProp04BrahmaguptaFibonacci := by
  intro a b c d; constructor <;> ring

/-- **fibonacci-lq-prop-05-parametric-pythagorean** (Prop. 5, pp. 260–261). Euclid/Fibonacci
parametrization of Pythagorean triples. -/
def LQProp05ParametricPythagorean : Prop :=
  ∀ a b : ℤ, (b ^ 2 - a ^ 2) ^ 2 + (2 * a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2

theorem LQProp05ParametricPythagorean_true : LQProp05ParametricPythagorean := by
  intro a b; ring

/-- **fibonacci-lq-prop-06-two-squares-rational** (Prop. 6, pp. 261–262). Splitting a sum of two
squares `g^2 + d^2` into two other rational squares using a Pythagorean triple `a^2 + b^2 = f^2`. -/
def LQProp06TwoSquaresRational : Prop :=
  ∀ g d a b f : ℚ, f ≠ 0 → a ^ 2 + b ^ 2 = f ^ 2 →
    ((a * g + b * d) / f) ^ 2 + ((a * d - b * g) / f) ^ 2 = g ^ 2 + d ^ 2

theorem LQProp06TwoSquaresRational_true : LQProp06TwoSquaresRational := by
  intro g d a b f hf hpyth
  field_simp [hf]
  linear_combination (g ^ 2 + d ^ 2) * hpyth

/-- **fibonacci-lq-prop-07-sum-of-squares** (Prop. 7, pp. 262–263).
`6 · ∑_{k=0}^n k^2 = n · (n + 1) · (2n + 1)`. -/
def LQProp07SumSquares : Prop :=
  ∀ n : ℕ, 6 * (∑ k ∈ Finset.range (n + 1), k ^ 2) = n * (n + 1) * (2 * n + 1)

theorem LQProp07SumSquares_true : LQProp07SumSquares := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **fibonacci-lq-prop-08-sum-of-odd-squares** (Prop. 8, pp. 263–264). For `n ≥ 1`,
`12 · ∑_{k < n} (2k + 1)^2 = (2n - 1) · (2n + 1) · (4n)`. -/
def LQProp08SumOddSquares : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    12 * (∑ k ∈ Finset.range n, (2 * k + 1) ^ 2) = (2 * n - 1) * (2 * n + 1) * (4 * n)

theorem LQProp08SumOddSquares_true : LQProp08SumOddSquares := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 2 * (m + 1) := by omega
    have h2 : 1 ≤ 2 * (m + 1 + 1) := by omega
    zify [h1, h2]
    ring

/-- **fibonacci-lq-prop-09-congruum-div-24** (Prop. 9, pp. 264–265). If `a < b` and `a + b` is
even, then `24 ∣ a · b · (a + b) · (b - a)`. -/
def LQProp09CongruumDiv24 : Prop :=
  ∀ a b : ℤ, Even (a + b) → (24 : ℤ) ∣ a * b * (a + b) * (b - a)

theorem LQProp09CongruumDiv24_true : LQProp09CongruumDiv24 := by
  intro a b heven
  have h8 : (8 : ℤ) ∣ a * b * (a + b) * (b - a) := by
    rcases Int.even_or_odd a with ⟨ka, rfl⟩ | ⟨ka, rfl⟩
    · have hb : Even b := by
        rcases heven with ⟨t, ht⟩
        exact ⟨t - ka, by omega⟩
      rcases hb with ⟨kb, rfl⟩
      refine ⟨ka * kb * (ka + kb) * (kb - ka) * 2, ?_⟩
      ring
    · have hb : Odd b := by
        rcases heven with ⟨t, ht⟩
        exact ⟨t - ka - 1, by omega⟩
      rcases hb with ⟨kb, rfl⟩
      rcases Int.even_or_odd (kb - ka) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hkb : kb = ka + 2 * m := by omega
        rw [hkb]
        refine ⟨(2 * ka + 1) * (2 * (ka + 2 * m) + 1) * (2 * ka + 2 * m + 1) * m, ?_⟩
        ring
      · have hkb : kb = ka + 2 * m + 1 := by omega
        rw [hkb]
        refine ⟨(2 * ka + 1) * (2 * (ka + 2 * m + 1) + 1) * (ka + m + 1) * (2 * m + 1), ?_⟩
        ring
  have h3 : (3 : ℤ) ∣ a * b * (a + b) * (b - a) := by
    have hmod_a : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hmod_b : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hmod_a with ha | ha | ha <;> rcases hmod_b with hb | hb | hb
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ha) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ha) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ha) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hb) _) _) _
    · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hb) _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _) _
    · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
  rcases h8 with ⟨q8, hq8⟩
  rcases h3 with ⟨q3, hq3⟩
  refine ⟨3 * q8 - q3, ?_⟩
  linarith

/-- **fibonacci-lq-prop-10-symmetric-average** (Prop. 10, p. 265). Summing `k` symmetric pairs
`M - d_i` and `M + d_i` around `M` yields `2k · M`. -/
def LQProp10SymmetricAverage : Prop :=
  ∀ (k : ℕ) (M : ℤ) (d : Fin k → ℤ),
    (∑ i : Fin k, ((M - d i) + (M + d i))) = 2 * (k : ℤ) * M

theorem LQProp10SymmetricAverage_true : LQProp10SymmetricAverage := by
  intro k M d
  have h : ∀ i : Fin k, (M - d i) + (M + d i) = 2 * M := fun i => by ring
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **fibonacci-lq-prop-11-congruum-construction** (Prop. 11, pp. 265–270). For any integers
`a, b`, `c = 4·a·b·(a + b)·(b - a)` is the common difference of the three squares
`(b^2 - a^2 - 2ab)^2`, `(a^2 + b^2)^2`, and `(b^2 - a^2 + 2ab)^2`. -/
def LQProp11CongruumConstruction : Prop :=
  ∀ a b : ℤ,
    let c := 4 * a * b * (a + b) * (b - a)
    (a ^ 2 + b ^ 2) ^ 2 - c = (b ^ 2 - a ^ 2 - 2 * a * b) ^ 2 ∧
    (a ^ 2 + b ^ 2) ^ 2 + c = (b ^ 2 - a ^ 2 + 2 * a * b) ^ 2

theorem LQProp11CongruumConstruction_true : LQProp11CongruumConstruction := by
  intro a b; constructor <;> ring

/-- **fibonacci-lq-prop-12-congruum-scaling** (Prop. 12, p. 270). Multiplying a congruum and its
three squares by a square `e^2` yields another congruum and three squares. -/
def LQProp12CongruumScaling : Prop :=
  ∀ x y z c e : ℤ, y ^ 2 - c = x ^ 2 → y ^ 2 + c = z ^ 2 →
    (e * y) ^ 2 - e ^ 2 * c = (e * x) ^ 2 ∧ (e * y) ^ 2 + e ^ 2 * c = (e * z) ^ 2

theorem LQProp12CongruumScaling_true : LQProp12CongruumScaling := by
  intro x y z c e h1 h2
  constructor <;> nlinarith

/-- **fibonacci-lq-prop-13-congruum-div-5** (Prop. 13, p. 271). `720 = 5 · 12^2` is a congruum
with squares `31^2`, `41^2`, `49^2`. -/
def LQProp13Congruum720 : Prop :=
  (720 : ℤ) = 5 * 12 ^ 2 ∧ 41 ^ 2 - 720 = (31 : ℤ) ^ 2 ∧ 41 ^ 2 + 720 = (49 : ℤ) ^ 2

theorem LQProp13Congruum720_true : LQProp13Congruum720 := by
  unfold LQProp13Congruum720
  norm_num

/-- **fibonacci-lq-prop-14-john-of-palermo-5** (Prologue & Prop. 14, p. 271). John of Palermo's
problem: `x = 41 / 12` satisfies `x^2 - 5 = (31 / 12)^2` and `x^2 + 5 = (49 / 12)^2`. -/
def LQProp14JohnOfPalermo : Prop :=
  ∃ x y z : ℚ, 0 < x ∧ x ^ 2 - 5 = y ^ 2 ∧ x ^ 2 + 5 = z ^ 2

theorem LQProp14JohnOfPalermo_true : LQProp14JohnOfPalermo :=
  ⟨41 / 12, 31 / 12, 49 / 12, by norm_num, by norm_num, by norm_num⟩

lemma sq_ne_two_mul_sq : ∀ v : ℕ, 0 < v → ∀ u : ℕ, u ^ 2 ≠ 2 * v ^ 2 := by
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro hv u hu
    have hu_even : 2 ∣ u := by
      by_contra hodd
      have h1 : u % 2 = 1 := by omega
      have h2 : u ^ 2 % 2 = 1 := by
        rw [sq, Nat.mul_mod, h1]
      omega
    rcases hu_even with ⟨u', rfl⟩
    have hv_eq : v ^ 2 = 2 * u' ^ 2 := by nlinarith
    have hu'_pos : 0 < u' := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hv_eq; nlinarith
    have hu'_lt_v : u' < v := by nlinarith
    exact ih u' hu'_lt_v hu'_pos v hv_eq

/-- **fibonacci-lq-prop-15-no-square-congruum** (Prop. 15, pp. 271–272). For any positive
integers `a < b`, `(a + b) / (b - a) ≠ b / a`, i.e., `a · (a + b) ≠ b · (b - a)`. -/
def LQProp15RatioNeq : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → a * (a + b) ≠ b * (b - a)

theorem LQProp15RatioNeq_true : LQProp15RatioNeq := by
  intro a b ha hab heq
  have hsq : (b - a) ^ 2 = 2 * a ^ 2 := by
    zify [hab.le] at heq ⊢
    nlinarith
  exact sq_ne_two_mul_sq a ha (b - a) hsq

/-- **fibonacci-lq-prop-16-square-plus-minus-root** (Prop. 16, pp. 272–273). `x = 25 / 24`
satisfies `x^2 - x = (5 / 24)^2` and `x^2 + x = (35 / 24)^2`. -/
def LQProp16SquarePlusMinusRoot : Prop :=
  ∃ x y z : ℚ, 0 < x ∧ x ^ 2 - x = y ^ 2 ∧ x ^ 2 + x = z ^ 2

theorem LQProp16SquarePlusMinusRoot_true : LQProp16SquarePlusMinusRoot :=
  ⟨25 / 24, 5 / 24, 35 / 24, by norm_num, by norm_num, by norm_num⟩

/-- **fibonacci-lq-prop-17-second-diff-odd-squares** (Prop. 17, pp. 273–275). The second
difference of any three consecutive odd squares equals `8`. -/
def LQProp17SecondDiffOddSquares : Prop :=
  ∀ n : ℤ, ((2 * n + 3) ^ 2 - (2 * n + 1) ^ 2) - ((2 * n + 1) ^ 2 - (2 * n - 1) ^ 2) = 8

theorem LQProp17SecondDiffOddSquares_true : LQProp17SecondDiffOddSquares := by
  intro n; ring

/-- **fibonacci-lq-prop-18-ratio-two-square-diffs** (Prop. 18, pp. 275–279). For any positive
integers `a, b`, there exist three integer squares `x^2 < y^2 < z^2` whose consecutive differences
are in ratio `a : b` (along with Fibonacci's explicit `11 : 43` solution `(5, 27, 59)`). -/
def LQProp18RatioSquareDiffs : Prop :=
  (∀ a b : ℕ, 0 < a → 0 < b →
    ∃ x y z : ℕ, x < y ∧ y < z ∧ b * (y ^ 2 - x ^ 2) = a * (z ^ 2 - y ^ 2)) ∧
  43 * (27 ^ 2 - 5 ^ 2) = 11 * (59 ^ 2 - 27 ^ 2)

theorem LQProp18RatioSquareDiffs_true : LQProp18RatioSquareDiffs := by
  refine ⟨?_, by norm_num⟩
  intro a b ha hb
  refine ⟨b, 4 * a + b, 4 * a + 3 * b, by omega, by omega, ?_⟩
  have h1 : b ^ 2 ≤ (4 * a + b) ^ 2 := by nlinarith
  have h2 : (4 * a + b) ^ 2 ≤ (4 * a + 3 * b) ^ 2 := by nlinarith
  zify [h1, h2]
  ring

/-- **fibonacci-lq-prop-19-partial-sums-squares** (Prop. 19, p. 279). For every `n ≥ 1`, there
exist `n` positive integers whose squares have all partial sums equal to squares. -/
def LQProp19PartialSumsSquares : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ s : ℕ → ℕ, (∀ i < n, 0 < s i) ∧
      ∀ k : ℕ, k < n → ∃ r : ℕ, ∑ i ∈ Finset.range (k + 1), (s i) ^ 2 = r ^ 2

/-- Inductive sequence of odd roots `r_0 = 3`, `r_{k+1} = (r_k^2 + 1) / 2` and steps
`s_0 = 3`, `s_{k+1} = (r_k^2 - 1) / 2` for Proposition 19 (`3, 4, 12, 84, 3612, ...`). -/
def fibProp19Root : ℕ → ℕ
  | 0 => 3
  | k + 1 => (fibProp19Root k ^ 2 + 1) / 2

def fibProp19Step : ℕ → ℕ
  | 0 => 3
  | k + 1 => (fibProp19Root k ^ 2 - 1) / 2

lemma fibProp19Root_odd_ge3 (k : ℕ) : Odd (fibProp19Root k) ∧ 3 ≤ fibProp19Root k := by
  induction k with
  | zero => exact ⟨⟨1, by simp [fibProp19Root]⟩, by simp [fibProp19Root]⟩
  | succ k ih =>
    rcases ih with ⟨⟨t, ht⟩, hge⟩
    have ht1 : 1 ≤ t := by omega
    have hval : fibProp19Root (k + 1) = 2 * t ^ 2 + 2 * t + 1 := by
      simp only [fibProp19Root, ht]
      have hsq : (2 * t + 1) ^ 2 + 1 = 2 * (2 * t ^ 2 + 2 * t + 1) := by ring
      rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hval]
    exact ⟨⟨t ^ 2 + t, by ring⟩, by nlinarith⟩

lemma fibProp19_sum (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (fibProp19Step i) ^ 2 = (fibProp19Root k) ^ 2 := by
  induction k with
  | zero => simp [fibProp19Step, fibProp19Root]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases fibProp19Root_odd_ge3 k with ⟨⟨t, ht⟩, _⟩
    have hstep : fibProp19Step (k + 1) = 2 * t ^ 2 + 2 * t := by
      simp only [fibProp19Step, ht]
      have hsq : (2 * t + 1) ^ 2 - 1 = 2 * (2 * t ^ 2 + 2 * t) := by
        have h1 : 1 ≤ (2 * t + 1) ^ 2 := by nlinarith
        zify [h1]; ring
      rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
    have hroot : fibProp19Root (k + 1) = 2 * t ^ 2 + 2 * t + 1 := by
      simp only [fibProp19Root, ht]
      have hsq : (2 * t + 1) ^ 2 + 1 = 2 * (2 * t ^ 2 + 2 * t + 1) := by ring
      rw [hsq, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hstep, hroot, ht]
    ring

theorem LQProp19PartialSumsSquares_true : LQProp19PartialSumsSquares := by
  intro n _
  refine ⟨fibProp19Step, ?_, fun k _ => ⟨fibProp19Root k, fibProp19_sum k⟩⟩
  intro i _
  cases i with
  | zero => simp [fibProp19Step]
  | succ k =>
    rcases fibProp19Root_odd_ge3 k with ⟨_, hge⟩
    simp only [fibProp19Step]
    have hsq : 9 ≤ fibProp19Root k ^ 2 := by nlinarith
    omega

/-- **fibonacci-lq-prop-20-master-theodore** (Prop. 20, pp. 279–283). Master Theodore's problem:
find three positive numbers `x₁, x₂, x₃` (with `S = x₁ + x₂ + x₃`) such that `S + x₁^2`,
`S + x₁^2 + x₂^2`, and `S + x₁^2 + x₂^2 + x₃^2` are all squares. -/
def LQProp20MasterTheodore : Prop :=
  (∃ x₁ x₂ x₃ r₁ r₂ r₃ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
    (x₁ + x₂ + x₃) + x₁ ^ 2 = r₁ ^ 2 ∧
    (x₁ + x₂ + x₃) + x₁ ^ 2 + x₂ ^ 2 = r₂ ^ 2 ∧
    (x₁ + x₂ + x₃) + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = r₃ ^ 2) ∧
  (∃ x₁ x₂ x₃ r₁ r₂ r₃ : ℚ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
    (x₁ + x₂ + x₃) + x₁ ^ 2 = r₁ ^ 2 ∧
    (x₁ + x₂ + x₃) + x₁ ^ 2 + x₂ ^ 2 = r₂ ^ 2 ∧
    (x₁ + x₂ + x₃) + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = r₃ ^ 2)

theorem LQProp20MasterTheodore_true : LQProp20MasterTheodore := by
  constructor
  · exact ⟨35, 144, 360, 42, 150, 390, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16 / 5, 48 / 5, 144 / 5, 36 / 5, 12, 156 / 5, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩

end OldestOpen1277.IamblichusBoethiusFibonacci
