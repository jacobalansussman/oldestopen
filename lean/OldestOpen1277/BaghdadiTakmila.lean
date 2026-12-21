import OldestOpen1277.ThabitAmicable

/-!
# Abū Manṣūr al-Baghdādī, *al-Takmila fī al-ḥisāb* (c. 1000–1037 CE)

Formal statements and proofs for the Part 5 number-theory entries in
`survey-100-1277/problems/islamic-classical/al-baghdadi-takmila/`.

Includes:
- A self-contained proof of Euler's characterization of even perfect numbers
  (`even_perfect_eq_euclid`), reused in `IamblichusBoethiusFibonacci.lean`.
- Open statements equivalent to Nicomachus I.16.3 (`PerfectEndsIn6Or8`,
  `PerfectGt6EvenTimesEvenTimesOdd`).
- Full proofs (zero `sorry`, zero `native_decide`) of:
  - `NoEvenPerfectInFifthDecade_true` (refuting one perfect number per decade),
  - `SmallestOddAbundant945_true` and `AllOddLt945Deficient_true`,
  - `Untouchable2And5_true` and `UniqueAliquotPreimages_true` (preimages of 3, 7, 9, 10),
  - `HemiperfectUnique24_false` (counterexample `91963648 = 2^8 · 7 · 19 · 37 · 73`),
  - `DefectiveAmicableRule_false` (counterexample `n = 3`, `(2024, 2296)`),
  - `Triperfect120_true` (`σ₀(120) = 240`),
  - `RationalTwoSquaresIffInt_true` (Aubry–Davenport–Cassels descent).
-/

namespace OldestOpen1277.BaghdadiTakmila

open OldestOpen1277.ThabitAmicable

/-! ## Shared helper lemmas (Euler's even-perfect theorem & prime-power bounds) -/

/-- A number `k` is untouchable if it never occurs as the sum of proper divisors of any `n`. -/
def IsUntouchable (k : ℕ) : Prop :=
  ∀ n : ℕ, properDivisorsSum n ≠ k

lemma exists_eq_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ k m : ℕ, n = 2 ^ k * m ∧ Odd m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | hodd
    · have htpos : 0 < t := by omega
      have htlt : t < n := by omega
      rcases ih t htlt htpos with ⟨k, m, rfl, hm⟩
      exact ⟨k + 1, m, by rw [ht]; ring, hm⟩
    · exact ⟨0, n, by ring, hodd⟩

lemma prime_of_divisorsSum_eq_add_one {m : ℕ} (hm : 2 ≤ m) (hsum : divisorsSum m = m + 1) :
    m.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hm, fun d hlt hd => ?_⟩
  by_contra hd1
  have h1m : 1 ≠ m := by omega
  have hdm : d ≠ m := by omega
  have h1d : 1 ≠ d := Ne.symm hd1
  have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Nat.mem_divisors]
    rcases hx with rfl | rfl | rfl
    · exact ⟨one_dvd _, by omega⟩
    · exact ⟨hd, by omega⟩
    · exact ⟨dvd_refl _, by omega⟩
  have hle : ∑ x ∈ ({1, d, m} : Finset ℕ), x ≤ divisorsSum m :=
    Finset.sum_le_sum_of_subset hsub
  have h3 : ∑ x ∈ ({1, d, m} : Finset ℕ), x = 1 + d + m := by
    rw [Finset.sum_insert (by simp [h1d, h1m]), Finset.sum_pair hdm]
    ring
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

/-- **Euler's theorem on even perfect numbers** (self-contained, no `Archive` import):
every even perfect number has the form `2^k * (2^(k+1) - 1)` with `k ≥ 1` and `2^(k+1) - 1` prime. -/
theorem even_perfect_eq_euclid {n : ℕ} (heven : Even n) (hperf : n.Perfect) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (k + 1) - 1).Prime ∧ n = 2 ^ k * (2 ^ (k + 1) - 1) := by
  have hpos : 0 < n := hperf.2
  have hsig : divisorsSum n = 2 * n := (perfect_iff_divisorsSum.mp hperf).2
  rcases exists_eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm_odd⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    simp only [pow_zero, one_mul] at heven
    exact (Nat.not_even_iff_odd.mpr hm_odd) heven
  have hmpos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; simp at hpos
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.coprime_two_left.mpr hm_odd).pow_left k
  rw [divisorsSum_mul_of_coprime hcop, divisorsSum_two_pow] at hsig
  have h2pow : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m := by ring
  rw [h2pow] at hsig
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hcop_mers : Nat.Coprime (2 ^ (k + 1) - 1) (2 ^ (k + 1)) := by
    have : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdvd : (2 ^ (k + 1) - 1) ∣ m :=
    hcop_mers.dvd_of_dvd_mul_left ⟨divisorsSum m, hsig.symm⟩
  rcases hdvd with ⟨q, hq⟩
  have hmers_pos : 0 < 2 ^ (k + 1) - 1 := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hqpos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hsig_m : divisorsSum m = 2 ^ (k + 1) * q := by
    apply mul_left_cancel₀ hmers_pos.ne'
    calc (2 ^ (k + 1) - 1) * divisorsSum m = 2 ^ (k + 1) * m := hsig
      _ = 2 ^ (k + 1) * ((2 ^ (k + 1) - 1) * q) := by rw [hq]
      _ = (2 ^ (k + 1) - 1) * (2 ^ (k + 1) * q) := by ring
  have hsig_mq : divisorsSum m = m + q := by
    rw [hsig_m, hq]
    zify [h1]
    ring
  have hq1 : q = 1 := by
    by_contra hqne1
    have hq_lt_m : q < m := by
      have hmers_gt1 : 1 < 2 ^ (k + 1) - 1 := by
        have : 4 ≤ 2 ^ (k + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      nlinarith
    have h1q : 1 ≠ q := Ne.symm hqne1
    have h1m : 1 ≠ m := by omega
    have hqm : q ≠ m := by omega
    have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd m, hmpos.ne'⟩
      · exact ⟨⟨2 ^ (k + 1) - 1, by rw [hq, mul_comm]⟩, hmpos.ne'⟩
      · exact ⟨dvd_refl _, hmpos.ne'⟩
    have hle : ∑ x ∈ ({1, q, m} : Finset ℕ), x ≤ divisorsSum m :=
      Finset.sum_le_sum_of_subset hsub
    have h3 : ∑ x ∈ ({1, q, m} : Finset ℕ), x = 1 + q + m := by
      rw [Finset.sum_insert (by simp [h1q, h1m]), Finset.sum_pair hqm]
      ring
    omega
  subst hq1
  rw [mul_one] at hq
  have hm_ge2 : 2 ≤ m := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hm_prime : m.Prime := prime_of_divisorsSum_eq_add_one hm_ge2 hsig_mq
  exact ⟨k, hk1, hq ▸ hm_prime, by rw [hq]⟩

lemma extract_prime_pow (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ∃ k m : ℕ, n = p ^ k * m ∧ Nat.Coprime (p ^ k) m ∧ ¬ p ∣ m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hdiv : p ∣ n
    · rcases hdiv with ⟨n', rfl⟩
      have hn'0 : n' ≠ 0 := by intro h; rw [h, mul_zero] at hn; exact hn rfl
      have hlt : n' < p * n' := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hn'0) hp.one_lt
      rcases ih n' hlt hn'0 with ⟨k, m, rfl, _, hndvd⟩
      refine ⟨k + 1, m, by ring, ?_, hndvd⟩
      exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (k + 1)
    · exact ⟨0, n, by ring, by simp, hdiv⟩

lemma divisorsSum_prime_pow_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * divisorsSum (p ^ k) < p * p ^ k := by
  rw [divisorsSum_prime_pow hp k]
  induction k with
  | zero =>
    simp
    have := hp.two_le
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : 1 ≤ p := hp.pos
    have hpow : p * p ^ (k + 1) = p * p ^ k + (p - 1) * p ^ (k + 1) := by
      zify [h1]; ring
    omega

lemma divisorsSum_prime_pow_le_ratio {p q : ℕ} (hp : p.Prime) (hq : q ≤ p) (hq2 : 2 ≤ q) (k : ℕ) :
    (q - 1) * divisorsSum (p ^ k) ≤ q * p ^ k := by
  have hlt := divisorsSum_prime_pow_bound hp k
  have h1 : (q - 1) * p ≤ q * (p - 1) := by
    have : 1 ≤ q := by omega
    have : 1 ≤ p := hp.pos
    zify [‹1 ≤ q›, ‹1 ≤ p›]
    nlinarith
  have hmul : (q - 1) * (p - 1) * divisorsSum (p ^ k) ≤ (q - 1) * (p * p ^ k) := by
    have := Nat.mul_le_mul_left (q - 1) hlt.le
    linarith
  have hmul2 : (q - 1) * (p * p ^ k) ≤ q * (p - 1) * p ^ k := by
    calc (q - 1) * (p * p ^ k) = ((q - 1) * p) * p ^ k := by ring
      _ ≤ (q * (p - 1)) * p ^ k := Nat.mul_le_mul_right _ h1
      _ = q * (p - 1) * p ^ k := by ring
  have hle : (p - 1) * ((q - 1) * divisorsSum (p ^ k)) ≤ (p - 1) * (q * p ^ k) := by
    linarith
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.le_of_mul_le_mul_left hle hp1

/-! ## Open claims (equivalent to Nicomachus I.16.3) -/

/-- **baghdadi-perfect-ends-in-6-or-8** (Part 5, Ch. 2, p. 227). Every perfect number ends in
decimal digit `6` or `8`. Open, logically equivalent to Nicomachus I.16.3. -/
def PerfectEndsIn6Or8 : Prop :=
  ∀ n : ℕ, n.Perfect → n % 10 = 6 ∨ n % 10 = 8

/-- **baghdadi-perfect-gt-6-form** (Part 5, Ch. 5, p. 235). Every perfect number greater than `6`
is of the form `2^k · m` with `k ≥ 2` and `m > 1` odd. Open, equivalent to Nicomachus I.16.3. -/
def PerfectGt6EvenTimesEvenTimesOdd : Prop :=
  ∀ n : ℕ, n.Perfect → 6 < n → ∃ k m : ℕ, 2 ≤ k ∧ 1 < m ∧ Odd m ∧ n = 2 ^ k * m

/-! ## Settled true and false claims -/

/-- **baghdadi-refutes-one-perfect-per-decade** (Part 5, Ch. 2, p. 227). There is no even perfect
number strictly between `10,000` and `100,000`. -/
def NoEvenPerfectInFifthDecade : Prop :=
  ∀ n : ℕ, 10000 ≤ n → n < 100000 → Even n → ¬ n.Perfect

theorem NoEvenPerfectInFifthDecade_true : NoEvenPerfectInFifthDecade := by
  intro n hlo hhi heven hperf
  rcases even_perfect_eq_euclid heven hperf with ⟨k, hk1, hprime, rfl⟩
  by_cases hk6 : k ≤ 6
  · have hle1 : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hk6
    have hle2 : 2 ^ (k + 1) - 1 ≤ 2 ^ 7 - 1 := by
      have : 2 ^ (k + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hprod : 2 ^ k * (2 ^ (k + 1) - 1) ≤ 2 ^ 6 * (2 ^ 7 - 1) :=
      Nat.mul_le_mul hle1 hle2
    norm_num at hprod
    omega
  · by_cases hk7 : k = 7
    · subst hk7
      norm_num at hprime
    · by_cases hk8 : k = 8
      · subst hk8
        have hcomp : ¬ Nat.Prime (2 ^ 9 - 1) := by
          intro hp
          have hd : 7 ∣ 2 ^ 9 - 1 := by norm_num
          rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> norm_num at h1
        exact hcomp hprime
      · have hk9 : 9 ≤ k := by omega
        have hge1 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk9
        have hge2 : 2 ^ 10 - 1 ≤ 2 ^ (k + 1) - 1 := by
          have : 2 ^ 10 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hprod : 2 ^ 9 * (2 ^ 10 - 1) ≤ 2 ^ k * (2 ^ (k + 1) - 1) :=
          Nat.mul_le_mul hge1 hge2
        norm_num at hprod
        omega

lemma divisorsSum_bound_one_prime {r : ℕ} (hr : 0 < r)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ r → 11 ≤ p) (hlt : r < 143) :
    10 * divisorsSum r ≤ 11 * r := by
  by_cases hr1 : r = 1
  · subst hr1; simp [divisorsSum]
  · have hp : r.minFac.Prime := Nat.minFac_prime hr1
    have hpdvd : r.minFac ∣ r := Nat.minFac_dvd r
    have hp11 : 11 ≤ r.minFac := hmin _ hp hpdvd
    rcases extract_prime_pow r.minFac r hp hr.ne' with ⟨k, m, heq, _, hndvd⟩
    have hm1 : m = 1 := by
      by_contra hm1
      have hq : m.minFac.Prime := Nat.minFac_prime hm1
      have hqdvd : m.minFac ∣ r := heq ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) _
      have hq11 : 11 ≤ m.minFac := hmin _ hq hqdvd
      have hqp : m.minFac ≠ r.minFac := fun h => hndvd (h ▸ Nat.minFac_dvd m)
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk : k = 0 := by omega
        rw [hk, pow_zero, one_mul] at heq
        exact hndvd (heq ▸ hpdvd)
      have hge13 : 13 ≤ r.minFac ∨ 13 ≤ m.minFac := by
        by_contra h
        push_neg at h
        have h1 : r.minFac = 11 ∨ r.minFac = 12 := by omega
        have h2 : m.minFac = 11 ∨ m.minFac = 12 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hqp (by omega)
        · exact (by norm_num : ¬ Nat.Prime 12) (h2 ▸ hq)
        · exact (by norm_num : ¬ Nat.Prime 12) (h1 ▸ hp)
        · exact (by norm_num : ¬ Nat.Prime 12) (h1 ▸ hp)
      have hpm_le : r.minFac * m.minFac ≤ r := by
        have h1 : r.minFac ≤ r.minFac ^ k := Nat.le_self_pow (by omega) _
        have hmpos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at heq; omega
        have h2 : m.minFac ≤ m := Nat.le_of_dvd hmpos (Nat.minFac_dvd m)
        calc r.minFac * m.minFac ≤ r.minFac ^ k * m := Nat.mul_le_mul h1 h2
          _ = r := heq.symm
      rcases hge13 with h | h <;> nlinarith
    rw [hm1, mul_one] at heq
    rw [heq]
    exact divisorsSum_prime_pow_le_ratio hp hp11 (by norm_num) k

lemma divisorsSum_bound_two_primes {r : ℕ} (hr : 0 < r)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ r → 11 ≤ p) (hlt : r < 945) :
    120 * divisorsSum r ≤ 143 * r := by
  by_cases hr1 : r = 1
  · subst hr1; simp [divisorsSum]
  · have hp : r.minFac.Prime := Nat.minFac_prime hr1
    have hpdvd : r.minFac ∣ r := Nat.minFac_dvd r
    have hp11 : 11 ≤ r.minFac := hmin _ hp hpdvd
    rcases extract_prime_pow r.minFac r hp hr.ne' with ⟨k, m, heq, hcop, hndvd⟩
    have hmpos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at heq; omega
    by_cases hm1 : m = 1
    · rw [hm1, mul_one] at heq
      rw [heq]
      have h10 := divisorsSum_prime_pow_le_ratio hp hp11 (by norm_num) k
      nlinarith
    · have hq : m.minFac.Prime := Nat.minFac_prime hm1
      have hqdvd : m.minFac ∣ r := heq ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) _
      have hq11 : 11 ≤ m.minFac := hmin _ hq hqdvd
      have hp_le_q : r.minFac ≤ m.minFac := Nat.minFac_le_of_dvd hq.two_le hqdvd
      have hqp : m.minFac ≠ r.minFac := fun h => hndvd (h ▸ Nat.minFac_dvd m)
      have hq13 : 13 ≤ m.minFac := by
        by_contra h
        have : m.minFac = 12 := by omega
        exact (by norm_num : ¬ Nat.Prime 12) (this ▸ hq)
      rcases extract_prime_pow m.minFac m hq hmpos.ne' with ⟨j, s, heq2, hcop2, hndvd2⟩
      have hs1 : s = 1 := by
        by_contra hs1
        have hs_prime : s.minFac.Prime := Nat.minFac_prime hs1
        have hsdvd_m : s.minFac ∣ m := heq2 ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd s) _
        have hsdvd_r : s.minFac ∣ r := heq ▸ dvd_mul_of_dvd_right hsdvd_m _
        have hq_le_s : m.minFac ≤ s.minFac := Nat.minFac_le_of_dvd hs_prime.two_le hsdvd_m
        have hsq : s.minFac ≠ m.minFac := fun h => hndvd2 (h ▸ Nat.minFac_dvd s)
        have hs17 : 17 ≤ s.minFac := by
          by_contra h
          have : s.minFac = 14 ∨ s.minFac = 15 ∨ s.minFac = 16 := by omega
          rcases this with h14 | h15 | h16
          · exact (by norm_num : ¬ Nat.Prime 14) (h14 ▸ hs_prime)
          · exact (by norm_num : ¬ Nat.Prime 15) (h15 ▸ hs_prime)
          · exact (by norm_num : ¬ Nat.Prime 16) (h16 ▸ hs_prime)
        have hk1 : 1 ≤ k := by
          by_contra hk0; have hk : k = 0 := by omega
          rw [hk, pow_zero, one_mul] at heq; exact hndvd (heq ▸ hpdvd)
        have hj1 : 1 ≤ j := by
          by_contra hj0; have hj : j = 0 := by omega
          rw [hj, pow_zero, one_mul] at heq2; exact hndvd2 (heq2 ▸ Nat.minFac_dvd m)
        have hspos : 0 < s := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at heq2; omega
        have hprod : r.minFac * m.minFac * s.minFac ≤ r := by
          have h1 : r.minFac ≤ r.minFac ^ k := Nat.le_self_pow (by omega) _
          have h2 : m.minFac ≤ m.minFac ^ j := Nat.le_self_pow (by omega) _
          have h3 : s.minFac ≤ s := Nat.le_of_dvd hspos (Nat.minFac_dvd s)
          calc r.minFac * m.minFac * s.minFac
              ≤ r.minFac ^ k * m.minFac ^ j * s := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            _ = r.minFac ^ k * (m.minFac ^ j * s) := by ring
            _ = r := by rw [← heq2, ← heq]
        have h12 : 11 * 13 ≤ r.minFac * m.minFac := Nat.mul_le_mul hp11 hq13
        have h123 : 11 * 13 * 17 ≤ r.minFac * m.minFac * s.minFac := Nat.mul_le_mul h12 hs17
        omega
      rw [hs1, mul_one] at heq2
      rw [heq, heq2, divisorsSum_mul_of_coprime (heq2 ▸ hcop)]
      have h10 := divisorsSum_prime_pow_le_ratio hp hp11 (by norm_num) k
      have h12 := divisorsSum_prime_pow_le_ratio hq hq13 (by norm_num) j
      have hmul := Nat.mul_le_mul h10 h12
      linarith

lemma divisorsSum_945 : divisorsSum 945 = 1920 := by
  have h945 : (945 : ℕ) = 3 ^ 3 * (5 * 7) := by norm_num
  rw [h945, divisorsSum_mul_of_coprime (by norm_num),
    divisorsSum_mul_of_coprime (by norm_num),
    divisorsSum_prime_pow (by norm_num) 3,
    divisorsSum_prime (by norm_num),
    divisorsSum_prime (by norm_num)]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero]

/-- **baghdadi-odd-lt-945-deficient** (Part 5, Ch. 2, p. 228). Every odd positive integer
strictly less than `945` is deficient (`σ₀(n) < n`). -/
def AllOddLt945Deficient : Prop :=
  ∀ n : ℕ, n < 945 → Odd n → properDivisorsSum n < n

theorem AllOddLt945Deficient_true : AllOddLt945Deficient := by
  intro n hlt hodd
  have hpos : 0 < n := by rcases hodd with ⟨t, rfl⟩; omega
  suffices hsig : divisorsSum n < 2 * n by
    have h := divisorsSum_eq_properDivisorsSum_add_self hpos.ne'
    omega
  rcases extract_prime_pow 3 n (by norm_num) hpos.ne' with ⟨a, m₁, hn1, hcop3, hndvd3⟩
  have hm₁pos : 0 < m₁ := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn1; omega
  rcases extract_prime_pow 5 m₁ (by norm_num) hm₁pos.ne' with ⟨b, m₂, hn2, hcop5, hndvd5⟩
  have hm₂pos : 0 < m₂ := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn2; omega
  rcases extract_prime_pow 7 m₂ (by norm_num) hm₂pos.ne' with ⟨c, r, hn3, hcop7, hndvd7⟩
  have hrpos : 0 < r := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn3; omega
  have hnr : n = 3 ^ a * (5 ^ b * (7 ^ c * r)) := by rw [hn1, hn2, hn3]
  have hmin : ∀ p : ℕ, p.Prime → p ∣ r → 11 ≤ p := by
    intro p hp hpr
    have hpn : p ∣ n := by rw [hnr]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpr _) _) _
    have hp2 : p ≠ 2 := by
      intro h; subst h; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpn)
    have hp3 : p ≠ 3 := by
      intro h; subst h
      exact hndvd3 (by rw [hn2, hn3]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpr _) _)
    have hp5 : p ≠ 5 := by
      intro h; subst h; exact hndvd5 (by rw [hn3]; exact dvd_mul_of_dvd_right hpr _)
    have hp7 : p ≠ 7 := fun h => hndvd7 (h ▸ hpr)
    by_contra hlt11
    have hp2le := hp.two_le
    have : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases this with h | h | h | h | h
    · exact (by norm_num : ¬ Nat.Prime 4) (h ▸ hp)
    · exact (by norm_num : ¬ Nat.Prime 6) (h ▸ hp)
    · exact (by norm_num : ¬ Nat.Prime 8) (h ▸ hp)
    · exact (by norm_num : ¬ Nat.Prime 9) (h ▸ hp)
    · exact (by norm_num : ¬ Nat.Prime 10) (h ▸ hp)
  have hsig_split : divisorsSum n =
      divisorsSum (3 ^ a) * (divisorsSum (5 ^ b) * (divisorsSum (7 ^ c) * divisorsSum r)) := by
    rw [hn1, divisorsSum_mul_of_coprime hcop3, hn2, divisorsSum_mul_of_coprime hcop5,
      hn3, divisorsSum_mul_of_coprime hcop7]
  have h3_bound : 2 * divisorsSum (3 ^ a) ≤ 3 * 3 ^ a :=
    divisorsSum_prime_pow_le_ratio (by norm_num) (le_refl 3) (by norm_num) a
  have h5_bound : 4 * divisorsSum (5 ^ b) ≤ 5 * 5 ^ b :=
    divisorsSum_prime_pow_le_ratio (by norm_num) (le_refl 5) (by norm_num) b
  have h7_bound : 6 * divisorsSum (7 ^ c) ≤ 7 * 7 ^ c :=
    divisorsSum_prime_pow_le_ratio (by norm_num) (le_refl 7) (by norm_num) c
  have hr_le : r ≤ n := by
    rw [hnr, ← mul_assoc, ← mul_assoc]
    exact Nat.le_mul_of_pos_left r (by positivity)
  have hr_two : 120 * divisorsSum r ≤ 143 * r :=
    divisorsSum_bound_two_primes hrpos hmin (by omega)
  by_cases ha : a = 0
  · subst ha
    rw [pow_zero, one_mul] at hnr
    rw [hsig_split, pow_zero, show divisorsSum 1 = 1 by simp [divisorsSum], one_mul]
    have hmul : (4 * 6 * 120) * (divisorsSum (5 ^ b) * (divisorsSum (7 ^ c) * divisorsSum r)) ≤
        (5 * 7 * 143) * (5 ^ b * (7 ^ c * r)) := by
      have h1 := Nat.mul_le_mul h5_bound (Nat.mul_le_mul h7_bound hr_two)
      linarith
    rw [← hnr] at hmul
    omega
  · by_cases hb : b = 0
    · subst hb
      rw [pow_zero, one_mul] at hnr
      rw [hsig_split, pow_zero, show divisorsSum 1 = 1 by simp [divisorsSum], one_mul]
      by_cases hc : c = 0
      · subst hc
        rw [pow_zero, one_mul] at hnr
        rw [pow_zero, show divisorsSum 1 = 1 by simp [divisorsSum], one_mul]
        have hmul := Nat.mul_le_mul h3_bound hr_two
        have : 240 * (divisorsSum (3 ^ a) * divisorsSum r) ≤ 429 * (3 ^ a * r) := by linarith
        rw [← hnr] at this
        omega
      · have h21_dvd : 21 * r ≤ n := by
          rw [hnr]
          have h3a : 3 ≤ 3 ^ a := Nat.le_self_pow ha 3
          have h7c : 7 ≤ 7 ^ c := Nat.le_self_pow hc 7
          have : 21 ≤ 3 ^ a * 7 ^ c := by nlinarith
          calc 21 * r ≤ (3 ^ a * 7 ^ c) * r := Nat.mul_le_mul_right r this
            _ = 3 ^ a * (7 ^ c * r) := by ring
        have hr_one : 10 * divisorsSum r ≤ 11 * r :=
          divisorsSum_bound_one_prime hrpos hmin (by omega)
        have hmul : (2 * 6 * 10) * (divisorsSum (3 ^ a) * (divisorsSum (7 ^ c) * divisorsSum r)) ≤
            (3 * 7 * 11) * (3 ^ a * (7 ^ c * r)) := by
          have h1 := Nat.mul_le_mul h3_bound (Nat.mul_le_mul h7_bound hr_one)
          linarith
        rw [← hnr] at hmul
        omega
    · -- Both 3 ∣ n and 5 ∣ n, so 15 ∣ n
      have h3a : 3 ≤ 3 ^ a := Nat.le_self_pow ha 3
      have h5b : 5 ≤ 5 ^ b := Nat.le_self_pow hb 5
      by_cases hc : c = 0
      · subst hc
        rw [pow_zero, one_mul] at hnr
        rw [hsig_split, pow_zero, show divisorsSum 1 = 1 by simp [divisorsSum], one_mul]
        by_cases hr1 : r = 1
        · subst hr1
          rw [mul_one] at hnr
          rw [show divisorsSum 1 = 1 by simp [divisorsSum], mul_one]
          have hmul := Nat.mul_le_mul h3_bound h5_bound
          have : 8 * (divisorsSum (3 ^ a) * divisorsSum (5 ^ b)) ≤ 15 * (3 ^ a * 5 ^ b) := by
            linarith
          rw [← hnr] at this
          omega
        · have hrlt : r < 63 := by
            have : 15 * r ≤ n := by
              rw [hnr]
              have : 15 ≤ 3 ^ a * 5 ^ b := by nlinarith
              calc 15 * r ≤ (3 ^ a * 5 ^ b) * r := Nat.mul_le_mul_right r this
                _ = 3 ^ a * (5 ^ b * r) := by ring
            omega
          have hp : r.minFac.Prime := Nat.minFac_prime hr1
          have hpdvd : r.minFac ∣ r := Nat.minFac_dvd r
          have hp11 : 11 ≤ r.minFac := hmin _ hp hpdvd
          have hr_eq_p : r = r.minFac := by
            rcases hpdvd with ⟨t, ht⟩
            have ht1 : t = 1 := by
              by_contra ht1
              have htpos : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ht; omega
              have hq : t.minFac.Prime := Nat.minFac_prime ht1
              have hq11 : 11 ≤ t.minFac := hmin _ hq (ht ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd t) _)
              have hqt : t.minFac ≤ t := Nat.le_of_dvd htpos (Nat.minFac_dvd t)
              nlinarith
            rw [ht1, mul_one] at ht
            exact ht
          by_cases hp17 : 17 ≤ r.minFac
          · have hr_17 : 16 * divisorsSum r ≤ 17 * r := by
              rw [hr_eq_p, ← pow_one r.minFac]
              exact divisorsSum_prime_pow_le_ratio hp hp17 (by norm_num) 1
            have hmul : (2 * 4 * 16) * (divisorsSum (3 ^ a) * (divisorsSum (5 ^ b) * divisorsSum r)) ≤
                (3 * 5 * 17) * (3 ^ a * (5 ^ b * r)) := by
              have h1 := Nat.mul_le_mul h3_bound (Nat.mul_le_mul h5_bound hr_17)
              linarith
            rw [← hnr] at hmul
            omega
          · have hp_cases : r.minFac = 11 ∨ r.minFac = 13 := by
              by_contra h
              have : r.minFac = 12 ∨ r.minFac = 14 ∨ r.minFac = 15 ∨ r.minFac = 16 := by omega
              rcases this with h12 | h14 | h15 | h16
              · exact (by norm_num : ¬ Nat.Prime 12) (h12 ▸ hp)
              · exact (by norm_num : ¬ Nat.Prime 14) (h14 ▸ hp)
              · exact (by norm_num : ¬ Nat.Prime 15) (h15 ▸ hp)
              · exact (by norm_num : ¬ Nat.Prime 16) (h16 ▸ hp)
            have ha_le2 : a ≤ 2 := by
              by_contra ha3
              have : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
              norm_num at this
              have : 27 * (5 * 11) ≤ n := by
                rw [hnr, hr_eq_p]
                exact Nat.mul_le_mul this (Nat.mul_le_mul h5b hp11)
              omega
            have hb_le2 : b ≤ 2 := by
              by_contra hb3
              have : 5 ^ 3 ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
              norm_num at this
              have : 3 * (125 * 11) ≤ n := by
                rw [hnr, hr_eq_p]
                exact Nat.mul_le_mul h3a (Nat.mul_le_mul this hp11)
              omega
            have ha_cases : a = 1 ∨ a = 2 := by omega
            have hb_cases : b = 1 ∨ b = 2 := by omega
            rcases hp_cases with hpv | hpv <;> rcases ha_cases with rfl | rfl <;>
              rcases hb_cases with rfl | rfl
            · rw [hr_eq_p, hpv] at hnr ⊢
              rw [divisorsSum_prime_pow (by norm_num) 1, divisorsSum_prime_pow (by norm_num) 1,
                divisorsSum_prime (by norm_num)]
              norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
            · rw [hr_eq_p, hpv] at hnr ⊢
              rw [divisorsSum_prime_pow (by norm_num) 1, divisorsSum_prime_pow (by norm_num) 2,
                divisorsSum_prime (by norm_num)]
              norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
            · rw [hr_eq_p, hpv] at hnr ⊢
              rw [divisorsSum_prime_pow (by norm_num) 2, divisorsSum_prime_pow (by norm_num) 1,
                divisorsSum_prime (by norm_num)]
              norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
            · rw [hr_eq_p, hpv] at hnr; norm_num at hnr; omega
            · rw [hr_eq_p, hpv] at hnr ⊢
              rw [divisorsSum_prime_pow (by norm_num) 1, divisorsSum_prime_pow (by norm_num) 1,
                divisorsSum_prime (by norm_num)]
              norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
            · rw [hr_eq_p, hpv] at hnr; norm_num at hnr; omega
            · rw [hr_eq_p, hpv] at hnr ⊢
              rw [divisorsSum_prime_pow (by norm_num) 2, divisorsSum_prime_pow (by norm_num) 1,
                divisorsSum_prime (by norm_num)]
              norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
            · rw [hr_eq_p, hpv] at hnr; norm_num at hnr; omega
      · -- 3, 5, 7 all divide n, so 105 ∣ n and n < 945 = 9 * 105
        have h7c : 7 ≤ 7 ^ c := Nat.le_self_pow hc 7
        have hr1 : r = 1 := by
          by_contra hrne1
          have hp : r.minFac.Prime := Nat.minFac_prime hrne1
          have hp11 : 11 ≤ r.minFac := hmin _ hp (Nat.minFac_dvd r)
          have hr11 : 11 ≤ r := le_trans hp11 (Nat.le_of_dvd hrpos (Nat.minFac_dvd r))
          have : 3 * (5 * (7 * 11)) ≤ n := by
            rw [hnr]
            exact Nat.mul_le_mul h3a (Nat.mul_le_mul h5b (Nat.mul_le_mul h7c hr11))
          omega
        subst hr1
        rw [mul_one] at hnr
        rw [hsig_split, show divisorsSum 1 = 1 by simp [divisorsSum], mul_one]
        have ha_le2 : a ≤ 2 := by
          by_contra ha3
          have : 3 ^ 3 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this
          have : 27 * (5 * 7) ≤ n := by
            rw [hnr]; exact Nat.mul_le_mul this (Nat.mul_le_mul h5b h7c)
          omega
        have hb_le2 : b ≤ 2 := by
          by_contra hb3
          have : 5 ^ 3 ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this
          have : 3 * (125 * 7) ≤ n := by
            rw [hnr]; exact Nat.mul_le_mul h3a (Nat.mul_le_mul this h7c)
          omega
        have hc_le2 : c ≤ 2 := by
          by_contra hc3
          have : 7 ^ 3 ≤ 7 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this
          have : 3 * (5 * 343) ≤ n := by
            rw [hnr]; exact Nat.mul_le_mul h3a (Nat.mul_le_mul h5b this)
          omega
        have ha_cases : a = 1 ∨ a = 2 := by omega
        have hb_cases : b = 1 ∨ b = 2 := by omega
        have hc_cases : c = 1 ∨ c = 2 := by omega
        rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl <;>
          rcases hc_cases with rfl | rfl
        · rw [divisorsSum_prime_pow (by norm_num) 1, divisorsSum_prime_pow (by norm_num) 1,
            divisorsSum_prime_pow (by norm_num) 1]
          norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
        · rw [divisorsSum_prime_pow (by norm_num) 1, divisorsSum_prime_pow (by norm_num) 1,
            divisorsSum_prime_pow (by norm_num) 2]
          norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
        · rw [divisorsSum_prime_pow (by norm_num) 1, divisorsSum_prime_pow (by norm_num) 2,
            divisorsSum_prime_pow (by norm_num) 1]
          norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
        · norm_num at hnr; omega
        · rw [divisorsSum_prime_pow (by norm_num) 2, divisorsSum_prime_pow (by norm_num) 1,
            divisorsSum_prime_pow (by norm_num) 1]
          norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hnr ⊢; omega
        · norm_num at hnr; omega
        · norm_num at hnr; omega
        · norm_num at hnr; omega

/-- **baghdadi-945-smallest-odd-abundant** (Part 5, Ch. 2, p. 228). `945` is odd and abundant
(`σ₀(945) = 975 > 945`), and no smaller odd positive integer is abundant. -/
def SmallestOddAbundant945 : Prop :=
  Odd 945 ∧ 945 < properDivisorsSum 945 ∧ ∀ n < 945, Odd n → properDivisorsSum n ≤ n

theorem SmallestOddAbundant945_true : SmallestOddAbundant945 := by
  refine ⟨⟨472, by norm_num⟩, ?_, fun n hlt hodd => (AllOddLt945Deficient_true n hlt hodd).le⟩
  have h := divisorsSum_eq_properDivisorsSum_add_self (by norm_num : (945 : ℕ) ≠ 0)
  rw [divisorsSum_945] at h
  omega

/-- Key lower bound on `properDivisorsSum n` for composite `n`: if `n` is composite,
then `n ≤ (properDivisorsSum n - 1)^2`. -/
lemma le_sq_sub_one_of_not_prime {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬ n.Prime) :
    n ≤ (properDivisorsSum n - 1) ^ 2 := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hpp : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  let d := n / n.minFac
  have hdmul : n.minFac * d = n := Nat.mul_div_cancel' hpdvd
  have hp_le_d : n.minFac ≤ d := by
    nlinarith [sq n.minFac]
  have hd_gt1 : 1 < d := by have := hp.two_le; omega
  have hd_lt_n : d < n := by
    have := hp.one_lt
    nlinarith
  have hd_dvd : d ∣ n := ⟨n.minFac, by rw [mul_comm, hdmul]⟩
  have hsub : ({1, d} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨one_dvd n, by omega⟩
    · exact ⟨hd_dvd, hd_lt_n⟩
  have hle : ∑ x ∈ ({1, d} : Finset ℕ), x ≤ properDivisorsSum n :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ d)] at hle
  have hd_le : d ≤ properDivisorsSum n - 1 := by omega
  calc n = n.minFac * d := hdmul.symm
    _ ≤ d * d := Nat.mul_le_mul_right d hp_le_d
    _ = d ^ 2 := (sq d).symm
    _ ≤ (properDivisorsSum n - 1) ^ 2 := Nat.pow_le_pow_left hd_le 2

lemma properDivisorsSum_eq_gt_one_le_sq {n k : ℕ} (hk : 1 < k) (h : properDivisorsSum n = k) :
    n ≤ (k - 1) ^ 2 := by
  by_cases hn2 : n < 2
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [properDivisorsSum] at h <;> omega
  · by_cases hnp : n.Prime
    · have hsum := divisorsSum_eq_properDivisorsSum_add_self hnp.ne_zero
      rw [divisorsSum_prime hnp] at hsum
      omega
    · have hbound := le_sq_sub_one_of_not_prime (by omega) hnp
      rw [h] at hbound
      exact hbound

/-- **baghdadi-untouchable-2-and-5** (Part 5, Ch. 3, p. 231 & Ch. 8, p. 240). Neither `2` nor `5`
is the sum of proper divisors of any natural number. -/
def Untouchable2And5 : Prop :=
  IsUntouchable 2 ∧ IsUntouchable 5

theorem Untouchable2And5_true : Untouchable2And5 := by
  constructor
  · intro n hn
    have hle : n ≤ 1 := by
      have := properDivisorsSum_eq_gt_one_le_sq (by norm_num) hn
      norm_num at this; exact this
    have hcheck : ∀ m ≤ 1, properDivisorsSum m ≠ 2 := by decide
    exact hcheck n hle hn
  · intro n hn
    have hle : n ≤ 16 := by
      have := properDivisorsSum_eq_gt_one_le_sq (by norm_num) hn
      norm_num at this; exact this
    have hcheck : ∀ m ≤ 16, properDivisorsSum m ≠ 5 := by decide
    exact hcheck n hle hn

/-- **baghdadi-hemiperfect-unique-24** (Part 5, Ch. 8, p. 240 — FALSE). al-Baghdādī's claim that
`24` is the unique integer whose proper divisor sum equals `3/2` of itself (`2·σ₀(n) = 3·n`). -/
def HemiperfectUnique24 : Prop :=
  ∀ n : ℕ, 0 < n → 2 * properDivisorsSum n = 3 * n → n = 24

theorem HemiperfectUnique24_false : ¬ HemiperfectUnique24 := by
  intro h
  have hfac : (91963648 : ℕ) = 2 ^ 8 * (7 * (19 * (37 * 73))) := by norm_num
  have hsig : divisorsSum 91963648 = 229909120 := by
    rw [hfac,
      divisorsSum_mul_of_coprime (by norm_num),
      divisorsSum_mul_of_coprime (by norm_num),
      divisorsSum_mul_of_coprime (by norm_num),
      divisorsSum_mul_of_coprime (by norm_num),
      divisorsSum_two_pow 8,
      divisorsSum_prime (by norm_num),
      divisorsSum_prime (by norm_num),
      divisorsSum_prime (by norm_num),
      divisorsSum_prime (by norm_num)]
    norm_num
  have hsum := divisorsSum_eq_properDivisorsSum_add_self (by norm_num : (91963648 : ℕ) ≠ 0)
  rw [hsig] at hsum
  have hhemi : 2 * properDivisorsSum 91963648 = 3 * 91963648 := by omega
  have h24 := h 91963648 (by norm_num) hhemi
  norm_num at h24

/-- **baghdadi-amicable-rule-defective** (Part 5, Ch. 3, pp. 230–231 — FALSE). al-Baghdādī's
defective amicable rule omits the primality check on `9·2^(2n-1) - 1`. -/
def DefectiveAmicableRule : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let p₁ := 3 * 2 ^ n - 1
    let p₂ := 3 * 2 ^ (n - 1) - 1
    p₁.Prime → p₂.Prime →
      AreAmicable (2 ^ n * p₁ * p₂) (2 ^ n * p₁ * p₂ + 2 ^ n * (p₁ + p₂))

theorem DefectiveAmicableRule_false : ¬ DefectiveAmicableRule := by
  intro h
  have ham := h 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at ham
  have hsig : divisorsSum 2296 = 5040 := by
    have hfac : (2296 : ℕ) = 2 ^ 3 * (7 * 41) := by norm_num
    rw [hfac,
      divisorsSum_mul_of_coprime (by norm_num),
      divisorsSum_mul_of_coprime (by norm_num),
      divisorsSum_two_pow 3,
      divisorsSum_prime (by norm_num),
      divisorsSum_prime (by norm_num)]
    norm_num
  have hsum := divisorsSum_eq_properDivisorsSum_add_self (by norm_num : (2296 : ℕ) ≠ 0)
  rw [hsig] at hsum
  have h2024 : properDivisorsSum 2296 = 2024 := ham.2.2.2.2
  omega

/-- **baghdadi-unique-aliquot-preimages** (Part 5, Ch. 8, p. 240). Unique preimages of `3`, `7`,
`9`, and `10` under `σ₀`. -/
def UniqueAliquotPreimages : Prop :=
  (∀ n : ℕ, properDivisorsSum n = 3 ↔ n = 4) ∧
  (∀ n : ℕ, properDivisorsSum n = 7 ↔ n = 8) ∧
  (∀ n : ℕ, properDivisorsSum n = 9 ↔ n = 15) ∧
  (∀ n : ℕ, properDivisorsSum n = 10 ↔ n = 14)

theorem UniqueAliquotPreimages_true : UniqueAliquotPreimages := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    constructor
    · intro h
      have hle : n ≤ 4 := by
        have := properDivisorsSum_eq_gt_one_le_sq (by norm_num) h
        norm_num at this; exact this
      have hc : ∀ m ≤ 4, properDivisorsSum m = 3 → m = 4 := by decide
      exact hc n hle h
    · rintro rfl; decide
  · intro n
    constructor
    · intro h
      have hle : n ≤ 36 := by
        have := properDivisorsSum_eq_gt_one_le_sq (by norm_num) h
        norm_num at this; exact this
      have hc : ∀ m ≤ 36, properDivisorsSum m = 7 → m = 8 := by decide
      exact hc n hle h
    · rintro rfl; decide
  · intro n
    constructor
    · intro h
      have hle : n ≤ 64 := by
        have := properDivisorsSum_eq_gt_one_le_sq (by norm_num) h
        norm_num at this; exact this
      have hc : ∀ m ≤ 64, properDivisorsSum m = 9 → m = 15 := by decide
      exact hc n hle h
    · rintro rfl; decide
  · intro n
    constructor
    · intro h
      have hle : n ≤ 81 := by
        have := properDivisorsSum_eq_gt_one_le_sq (by norm_num) h
        norm_num at this; exact this
      have hc : ∀ m ≤ 81, properDivisorsSum m = 10 → m = 14 := by decide
      exact hc n hle h
    · rintro rfl; decide

/-- **baghdadi-240-double-120** (Part 5, Ch. 8, p. 240). The sum of proper divisors of `120`
equals `240 = 2 · 120`. -/
def Triperfect120 : Prop :=
  properDivisorsSum 120 = 240

theorem Triperfect120_true : Triperfect120 := by
  unfold Triperfect120
  decide

/-! ## Rational vs. integral sums of two squares (Part 5, Ch. 10, p. 245) -/

/-- Aubry–Davenport–Cassels descent: if `d > 0` and `a^2 + b^2 = d^2 * n` in `ℤ`,
then `n` is a sum of two natural-number squares. -/
lemma sum_two_sq_of_mul_sq (n : ℕ) :
    ∀ d : ℕ, 0 < d → ∀ a b : ℤ, a ^ 2 + b ^ 2 = (d : ℤ) ^ 2 * (n : ℤ) →
      ∃ u v : ℕ, n = u ^ 2 + v ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a b hab
    have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
    -- Choose nearest integers x, y to a/d, b/d so |2r| ≤ d and |2s| ≤ d
    let x : ℤ := if 2 * (a % (d : ℤ)) ≤ (d : ℤ) then a / (d : ℤ) else a / (d : ℤ) + 1
    let y : ℤ := if 2 * (b % (d : ℤ)) ≤ (d : ℤ) then b / (d : ℤ) else b / (d : ℤ) + 1
    let r : ℤ := a - (d : ℤ) * x
    let s : ℤ := b - (d : ℤ) * y
    have hr_bound : (2 * r) ^ 2 ≤ (d : ℤ) ^ 2 := by
      have hmod0 : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a hdZ.ne'
      have hmod1 : a % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos a hdZ
      have hdiv : (d : ℤ) * (a / (d : ℤ)) + a % (d : ℤ) = a := Int.mul_ediv_add_emod a (d : ℤ)
      dsimp only [r, x]
      split_ifs with hle
      · have hr : a - (d : ℤ) * (a / (d : ℤ)) = a % (d : ℤ) := by linarith
        rw [hr]; nlinarith
      · have hr : a - (d : ℤ) * (a / (d : ℤ) + 1) = a % (d : ℤ) - (d : ℤ) := by linarith
        rw [hr]; nlinarith
    have hs_bound : (2 * s) ^ 2 ≤ (d : ℤ) ^ 2 := by
      have hmod0 : 0 ≤ b % (d : ℤ) := Int.emod_nonneg b hdZ.ne'
      have hmod1 : b % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos b hdZ
      have hdiv : (d : ℤ) * (b / (d : ℤ)) + b % (d : ℤ) = b := Int.mul_ediv_add_emod b (d : ℤ)
      dsimp only [s, y]
      split_ifs with hle
      · have hs : b - (d : ℤ) * (b / (d : ℤ)) = b % (d : ℤ) := by linarith
        rw [hs]; nlinarith
      · have hs : b - (d : ℤ) * (b / (d : ℤ) + 1) = b % (d : ℤ) - (d : ℤ) := by linarith
        rw [hs]; nlinarith
    have ha_eq : a = (d : ℤ) * x + r := by dsimp only [r]; ring
    have hb_eq : b = (d : ℤ) * y + s := by dsimp only [s]; ring
    let k : ℤ := x ^ 2 + y ^ 2 - (n : ℤ)
    have hrs_eq : r ^ 2 + s ^ 2 = (d : ℤ) * (-((d : ℤ) * k) - 2 * (x * r + y * s)) := by
      have h1 : ((d : ℤ) * x + r) ^ 2 + ((d : ℤ) * y + s) ^ 2 = (d : ℤ) ^ 2 * (n : ℤ) := by
        rw [← ha_eq, ← hb_eq]; exact hab
      dsimp only [k]
      linarith
    let wZ : ℤ := -((d : ℤ) * k) - 2 * (x * r + y * s)
    have hwZ_eq : r ^ 2 + s ^ 2 = (d : ℤ) * wZ := hrs_eq
    have hwZ_nonneg : 0 ≤ wZ := by nlinarith
    have h2wZ_le : 2 * wZ ≤ (d : ℤ) := by nlinarith
    by_cases hw0 : wZ = 0
    · rw [hw0, mul_zero] at hwZ_eq
      have hr0 : r = 0 := by nlinarith
      have hs0 : s = 0 := by nlinarith
      rw [hr0, add_zero] at ha_eq
      rw [hs0, add_zero] at hb_eq
      rw [ha_eq, hb_eq] at hab
      have hxy : x ^ 2 + y ^ 2 = (n : ℤ) := by
        have hmul : (d : ℤ) ^ 2 * (x ^ 2 + y ^ 2) = (d : ℤ) ^ 2 * (n : ℤ) := by linarith
        exact mul_left_cancel₀ (pow_ne_zero 2 hdZ.ne') hmul
      refine ⟨x.natAbs, y.natAbs, ?_⟩
      zify
      rw [sq_abs, sq_abs]
      exact hxy.symm
    · have hw_pos : 0 < wZ := lt_of_le_of_ne hwZ_nonneg (Ne.symm hw0)
      let w : ℕ := wZ.toNat
      have hw_cast : (w : ℤ) = wZ := Int.toNat_of_nonneg hwZ_nonneg
      have hw_lt_d : w < d := by omega
      have hw_nat_pos : 0 < w := by omega
      let a' : ℤ := x * wZ + r * k
      let b' : ℤ := y * wZ + s * k
      have hab' : a' ^ 2 + b' ^ 2 = (w : ℤ) ^ 2 * (n : ℤ) := by
        rw [hw_cast]
        have h2xrys : 2 * (x * r + y * s) = -wZ - (d : ℤ) * k := by
          dsimp only [wZ]; ring
        have hxy_n : x ^ 2 + y ^ 2 = (n : ℤ) + k := by
          dsimp only [k]; ring
        dsimp only [a', b']
        calc (x * wZ + r * k) ^ 2 + (y * wZ + s * k) ^ 2
            = (x ^ 2 + y ^ 2) * wZ ^ 2 + (2 * (x * r + y * s)) * wZ * k + (r ^ 2 + s ^ 2) * k ^ 2 := by ring
          _ = ((n : ℤ) + k) * wZ ^ 2 + (-wZ - (d : ℤ) * k) * wZ * k + ((d : ℤ) * wZ) * k ^ 2 := by
              rw [hxy_n, h2xrys, hwZ_eq]
          _ = wZ ^ 2 * (n : ℤ) := by ring
      exact ih w hw_lt_d hw_nat_pos a' b' hab'

/-- **baghdadi-rational-two-squares** (Part 5, Ch. 10, p. 245). A positive integer `n` is a sum of
two rational squares if and only if it is a sum of two integer squares (equivalently, a square or
a sum of two nonzero integer squares). -/
def RationalTwoSquaresIffInt : Prop :=
  ∀ n : ℕ, (∃ x y : ℚ, (n : ℚ) = x ^ 2 + y ^ 2) ↔ (∃ u v : ℕ, n = u ^ 2 + v ^ 2)

theorem RationalTwoSquaresIffInt_true : RationalTwoSquaresIffInt := by
  intro n
  constructor
  · rintro ⟨x, y, hxy⟩
    let d : ℕ := x.den * y.den
    have hd : 0 < d := Nat.mul_pos x.pos y.pos
    let a : ℤ := x.num * (y.den : ℤ)
    let b : ℤ := y.num * (x.den : ℤ)
    have habQ : ((a ^ 2 + b ^ 2 : ℤ) : ℚ) = (((d : ℤ) ^ 2 * (n : ℤ) : ℤ) : ℚ) := by
      have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
      have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
      have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
      dsimp only [a, b, d]
      push_cast
      rw [hx, hy] at hxy
      field_simp at hxy
      linarith
    have hab : a ^ 2 + b ^ 2 = (d : ℤ) ^ 2 * (n : ℤ) := by exact_mod_cast habQ
    exact sum_two_sq_of_mul_sq n d hd a b hab
  · rintro ⟨u, v, rfl⟩
    exact ⟨(u : ℚ), (v : ℚ), by push_cast; rfl⟩

end OldestOpen1277.BaghdadiTakmila
