import Mathlib
import OldestOpen1277.ThabitAmicable

/-!
# Ibn Sina (c. 1020-1027 CE) & al-Baghdadi (c. 1000-1037 CE) — Mersenne Amicable-Number Conjecture

Primary sources:
- Ibn Sina, *Kitab al-Shifa': al-Riyadiyyat, Fann 2 — al-Hisab (al-Arithmatiqi)*, ed. Mazhar (Cairo, 1975), p. 28.
- Abu Mansur al-Baghdadi, *al-Takmila fi al-hisab*, ed. Saidan (Kuwait, 1985), Part 5, Ch. 3, pp. 230-231.
- Analysis: M. Annaby, "On the Extraction of Amicable Pairs Between Ibn Sina, al-Baghdadi and al-Kashi,"
  arXiv:2302.12891 (2023).

Both authors replace Thabit ibn Qurra's primality hypothesis on `c_n = 9 * 2^(2n-1) - 1` with the
primality of the Mersenne number `M_{n+1} = 2^(n+1) - 1`.

Main formalizations in this module:
1. `IbnSinaAmicableConjecture` — exact OPEN statement: for all `n >= 2`, if `2^(n+1) - 1`,
   `3 * 2^(n-1) - 1`, and `3 * 2^n - 1` are all prime, then `r_n = 2^n * a_n * b_n` and
   `s_n = r_n + 2^n * (a_n + b_n)` are amicable.
2. `ibnSina_pair_iff_c_prime` — Annaby's Lemma 1: given `a_n, b_n` prime (`n >= 2`),
   `(r_n, s_n)` are amicable if and only if `c_n = 9 * 2^(2n-1) - 1` is prime.
3. `ibnSina_conjecture_iff` — exact equivalence between `IbnSinaAmicableConjecture` and
   `∀ n ≥ 2, Prime (2^(n+1) - 1) → Prime (3*2^(n-1) - 1) → Prime (3*2^n - 1) → Prime (9*2^(2n-1) - 1)`.
4. Concrete cases: `n = 2` (`(220, 284)` holds), `n = 4` (`(17296, 18416)` holds), and `n = 3` is
   excluded because `2^4 - 1 = 15` is composite.
5. `ibnSina_mod4_necessary` — for `n > 2`, `Prime (2^(n+1) - 1)` and `Prime (3*2^(n-1) - 1)` imply `4 ∣ n`.
-/

namespace OldestOpen1277.IbnSinaBaghdadiAmicable

open OldestOpen1277.ThabitAmicable

/-- `a_n = 3 * 2^(n-1) - 1` (Ibn Sina's "decreased total"). -/
def aTerm (n : ℕ) : ℕ := 3 * 2 ^ (n - 1) - 1

/-- `b_n = 3 * 2^n - 1` (Ibn Sina's "increased total"). -/
def bTerm (n : ℕ) : ℕ := 3 * 2 ^ n - 1

/-- `c_n = 9 * 2^(2n-1) - 1` (Thabit's third factor). -/
def cTerm (n : ℕ) : ℕ := 9 * 2 ^ (2 * n - 1) - 1

/-- `M_{n+1} = 2^(n+1) - 1` (the Mersenne number tested by Ibn Sina and al-Baghdadi). -/
def mTerm (n : ℕ) : ℕ := 2 ^ (n + 1) - 1

/-- `r_n = 2^n * a_n * b_n`. -/
def rTerm (n : ℕ) : ℕ := 2 ^ n * aTerm n * bTerm n

/-- `s_n = r_n + 2^n * (a_n + b_n)` (Ibn Sina's exact construction of the partner). -/
def sTerm (n : ℕ) : ℕ := rTerm n + 2 ^ n * (aTerm n + bTerm n)

/-- Algebraic identity: Ibn Sina's `s_n = r_n + 2^n * (a_n + b_n)` equals `2^n * c_n`. -/
lemma sTerm_eq_pow_mul_cTerm (n : ℕ) (hn : 2 ≤ n) :
    sTerm n = 2 ^ n * cTerm n := by
  unfold sTerm rTerm aTerm bTerm cTerm
  have h1 : 1 ≤ 3 * 2 ^ (n - 1) := by
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  have h2 : 1 ≤ 3 * 2 ^ n := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have h3 : 1 ≤ 9 * 2 ^ (2 * n - 1) := by
    have : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_two_pow
    omega
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  have hpow2 : 2 ^ (2 * n - 1) = 2 ^ (n - 1) * 2 ^ n := by
    rw [← pow_add]
    congr 1
    omega
  zify [h1, h2, h3]
  have hp2 : (2 : ℤ) ^ (2 * n - 1) = (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ n := by
    exact_mod_cast hpow2
  rw [hp2]
  ring

/-- **OPEN PROBLEM (c. 1020-1027 CE, Ibn Sina, *al-Shifa': al-Arithmatiqi* p. 28;
    also al-Baghdadi, *al-Takmila* pp. 230-231):**
    For all `n ≥ 2`, if `2^(n+1) - 1`, `3 * 2^(n-1) - 1`, and `3 * 2^n - 1` are all prime,
    then `r_n = 2^n * a_n * b_n` and `s_n = r_n + 2^n * (a_n + b_n)` are amicable. -/
def IbnSinaAmicableConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Nat.Prime (mTerm n) →
    Nat.Prime (aTerm n) →
    Nat.Prime (bTerm n) →
    AreAmicable (rTerm n) (sTerm n)

/-- Equivalent purely prime-theoretic form of `IbnSinaAmicableConjecture`. -/
def IbnSinaPrimeImplication : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Nat.Prime (mTerm n) →
    Nat.Prime (aTerm n) →
    Nat.Prime (bTerm n) →
    Nat.Prime (cTerm n)

/-- Helper: `cTerm n > 1` for all `n ≥ 2`. -/
lemma one_lt_cTerm (n : ℕ) (hn : 2 ≤ n) : 1 < cTerm n := by
  unfold cTerm
  have : 4 ≤ 2 ^ (2 * n - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Helper: `cTerm n` is odd for all `n ≥ 2`. -/
lemma cTerm_odd (n : ℕ) (hn : 2 ≤ n) : ¬ 2 ∣ cTerm n := by
  unfold cTerm
  have h2 : 2 ∣ 2 ^ (2 * n - 1) := dvd_pow_self 2 (by omega)
  have h9 : 2 ∣ 9 * 2 ^ (2 * n - 1) := dvd_mul_of_dvd_right h2 9
  have hpos : 1 ≤ 9 * 2 ^ (2 * n - 1) := by
    have : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_two_pow
    omega
  omega

/-- Helper: `σ_0(2^n * c) = (2^(n+1) - 1) * σ_0(c) + (2^n - 1) * c` when `c` is odd and `c > 0`,
    and in particular when `c` is composite (> 1, odd), `σ_0(2^n * c) > (2^(n+1) - 1) + (2^n - 1) * c`. -/
lemma sumProperDivisors_pow_two_mul_composite (n c : ℕ) (hc1 : 1 < c) (hodd : ¬ 2 ∣ c)
    (hcomp : ¬ Nat.Prime c) :
    (2 ^ (n + 1) - 1) + (2 ^ n - 1) * c < properDivisorsSum (2 ^ n * c) := by
  have hcop : Nat.Coprime (2 ^ n) c :=
    Nat.Coprime.pow_left n (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hodd)
  have hpos2 : 0 < 2 ^ n := Nat.two_pow_pos n
  have hposc : 0 < c := by omega
  have hpos : 0 < 2 ^ n * c := Nat.mul_pos hpos2 hposc
  -- Use σ(a * b) = σ(a) * σ(b) for coprime a, b
  have hsum_all : divisorsSum (2 ^ n * c) = divisorsSum (2 ^ n) * divisorsSum c :=
    divisorsSum_mul_of_coprime hcop
  have hdiv2 : divisorsSum (2 ^ n) = 2 ^ (n + 1) - 1 := by
    unfold divisorsSum
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsum2 : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), 2 ^ i = 2 ^ (m + 1) - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
    exact hsum2 n
  -- Since c > 1 and not prime, d = c.minFac is a proper divisor with 1 < d < c
  set d := c.minFac
  have hd_dvd : d ∣ c := Nat.minFac_dvd c
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_gt1 : 1 < d := hd_prime.one_lt
  have hd_nec : d ≠ c := by
    intro heq
    rw [heq] at hd_prime
    exact hcomp hd_prime
  have hdivc_gt : 1 + c < divisorsSum c := by
    unfold divisorsSum
    have hsub : ({1, d, c} : Finset ℕ) ⊆ c.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hsum_le := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have h1d : (1 : ℕ) ≠ d := by omega
    have h1c : (1 : ℕ) ≠ c := by omega
    have hdc : d ≠ c := hd_nec
    have htriple : ∑ x ∈ ({1, d, c} : Finset ℕ), x = 1 + d + c := by
      rw [Finset.sum_insert (by simp [h1d, h1c]), Finset.sum_insert (by simp [hdc]),
        Finset.sum_singleton]
      ring
    omega
  -- Now relate properDivisorsSum to divisorsSum
  have hspd : divisorsSum (2 ^ n * c) = properDivisorsSum (2 ^ n * c) + 2 ^ n * c :=
    divisorsSum_eq_properDivisorsSum_add_self hpos.ne'
  have h2pow_ge : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2pow1_ge : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  rw [hsum_all, hdiv2] at hspd
  have hmul_lt : (2 ^ (n + 1) - 1) * (1 + c) < (2 ^ (n + 1) - 1) * divisorsSum c :=
    Nat.mul_lt_mul_of_pos_left hdivc_gt (by
      have : 2 ≤ 2 ^ (n + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  have hsplit : (2 ^ (n + 1) - 1) * (1 + c) =
      ((2 ^ (n + 1) - 1) + (2 ^ n - 1) * c) + 2 ^ n * c := by
    zify [h2pow_ge, h2pow1_ge]
    ring
  omega

/-- Algebraic identity: `(2^(n+1) - 1) + (2^n - 1) * cTerm n = rTerm n` for `n ≥ 2`. -/
lemma rhs_eq_rTerm (n : ℕ) (hn : 2 ≤ n) :
    (2 ^ (n + 1) - 1) + (2 ^ n - 1) * cTerm n = rTerm n := by
  unfold rTerm aTerm bTerm cTerm
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have h3 : 1 ≤ 3 * 2 ^ (n - 1) := by
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega
  have h4 : 1 ≤ 3 * 2 ^ n := by omega
  have h5 : 1 ≤ 9 * 2 ^ (2 * n - 1) := by
    have : 1 ≤ 2 ^ (2 * n - 1) := Nat.one_le_two_pow
    omega
  have hpow2 : 2 ^ (2 * n - 1) = 2 ^ (n - 1) * 2 ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_succ : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [pow_succ, mul_comm]
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [pow_succ, mul_comm]
  zify [h1, h2, h3, h4, h5]
  have hp2 : (2 : ℤ) ^ (2 * n - 1) = (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ n := by exact_mod_cast hpow2
  have hps : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by exact_mod_cast hpow_succ
  have hpn : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by exact_mod_cast hpow_n
  rw [hp2, hps, hpn]
  ring

/-- **Annaby (2023) Lemma 1:** For `n ≥ 2` with `a_n` and `b_n` prime, `(r_n, s_n)` are amicable
    if and only if `c_n = 9 * 2^(2n-1) - 1` is prime. -/
theorem ibnSina_pair_iff_c_prime (n : ℕ) (hn : 2 ≤ n)
    (ha : Nat.Prime (aTerm n)) (hb : Nat.Prime (bTerm n)) :
    AreAmicable (rTerm n) (sTerm n) ↔ Nat.Prime (cTerm n) := by
  constructor
  · intro ham
    by_contra hcomp
    have hlt := sumProperDivisors_pow_two_mul_composite n (cTerm n)
      (one_lt_cTerm n hn) (cTerm_odd n hn) hcomp
    rw [← sTerm_eq_pow_mul_cTerm n hn, rhs_eq_rTerm n hn] at hlt
    have heq := ham.2.2.2.2
    omega
  · intro hc
    rw [sTerm_eq_pow_mul_cTerm n hn]
    -- Apply Thabit's Prop 10 conditional theorem from ThabitAmicable!
    have hthabit := Prop10Conditional_true n hn ha hb hc
    simpa [rTerm, aTerm, bTerm, cTerm, mul_assoc] using hthabit

/-- Exact equivalence between Ibn Sina's amicable-pair claim and the prime implication. -/
theorem ibnSina_conjecture_iff :
    IbnSinaAmicableConjecture ↔ IbnSinaPrimeImplication := by
  constructor
  · intro h n hn hm ha hb
    exact (ibnSina_pair_iff_c_prime n hn ha hb).mp (h n hn hm ha hb)
  · intro h n hn hm ha hb
    exact (ibnSina_pair_iff_c_prime n hn ha hb).mpr (h n hn hm ha hb)

/-- Verification of case `n = 2`: `(220, 284)` satisfies Ibn Sina's hypothesis and conclusion. -/
theorem ibnSina_case_n2 :
    Nat.Prime (mTerm 2) ∧ Nat.Prime (aTerm 2) ∧ Nat.Prime (bTerm 2) ∧
    AreAmicable (rTerm 2) (sTerm 2) := by
  have hm : Nat.Prime (mTerm 2) := by norm_num [mTerm]
  have ha : Nat.Prime (aTerm 2) := by norm_num [aTerm]
  have hb : Nat.Prime (bTerm 2) := by norm_num [bTerm]
  have hc : Nat.Prime (cTerm 2) := by norm_num [cTerm]
  exact ⟨hm, ha, hb, (ibnSina_pair_iff_c_prime 2 (by norm_num) ha hb).mpr hc⟩

/-- Verification of case `n = 4`: `(17296, 18416)` satisfies Ibn Sina's hypothesis and conclusion. -/
theorem ibnSina_case_n4 :
    Nat.Prime (mTerm 4) ∧ Nat.Prime (aTerm 4) ∧ Nat.Prime (bTerm 4) ∧
    AreAmicable (rTerm 4) (sTerm 4) := by
  have hm : Nat.Prime (mTerm 4) := by norm_num [mTerm]
  have ha : Nat.Prime (aTerm 4) := by norm_num [aTerm]
  have hb : Nat.Prime (bTerm 4) := by norm_num [bTerm]
  have hc : Nat.Prime (cTerm 4) := by norm_num [cTerm]
  exact ⟨hm, ha, hb, (ibnSina_pair_iff_c_prime 4 (by norm_num) ha hb).mpr hc⟩

/-- Case `n = 3` is excluded by Ibn Sina's Mersenne hypothesis (`2^4 - 1 = 15` is composite),
    whereas al-Kashi's 2-prime rule omits it and erroneously produces `(2024, 2296)`. -/
theorem ibnSina_n3_excluded :
    ¬ Nat.Prime (mTerm 3) ∧ Nat.Prime (aTerm 3) ∧ Nat.Prime (bTerm 3) ∧ ¬ Nat.Prime (cTerm 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [mTerm]
  · norm_num [aTerm]
  · norm_num [bTerm]
  · norm_num [cTerm]

/-- Necessary congruence obstruction: for `n > 2`, if `2^(n+1) - 1` and `3 * 2^(n-1) - 1` are
    both prime, then `4 ∣ n` (so `n + 1 ≡ 1 (mod 4)`). -/
theorem ibnSina_mod4_necessary (n : ℕ) (hn : 2 < n)
    (hm : Nat.Prime (mTerm n)) (ha : Nat.Prime (aTerm n)) :
    4 ∣ n := by
  -- First, n + 1 must be prime (since 2^(n+1) - 1 is prime), hence odd (since n + 1 > 3), so 2 ∣ n.
  have hnp1_prime : Nat.Prime (n + 1) :=
    (Nat.prime_of_pow_sub_one_prime (by omega : n + 1 ≠ 1) (by simpa [mTerm] using hm)).2
  have hnp1_odd : (n + 1) % 2 = 1 := by
    have h2 : n + 1 ≠ 2 := by omega
    rcases hnp1_prime.eq_two_or_odd with h | h
    · exact absurd h h2
    · exact h
  have hn_even : n % 2 = 0 := by omega
  -- If n % 4 = 2, then (n - 1) % 4 = 1, so 3 * 2^(n-1) - 1 ≡ 3 * 2 - 1 = 5 ≡ 0 (mod 5).
  by_contra h4
  have hn_mod4 : n % 4 = 2 := by omega
  have hnm1_mod4 : (n - 1) % 4 = 1 := by omega
  -- Write n - 1 = 4 * k + 1
  have hk : n - 1 = 4 * ((n - 1) / 4) + 1 := by omega
  have h5_dvd : 5 ∣ aTerm n := by
    unfold aTerm
    rw [hk]
    have hpow : (2 ^ (4 * ((n - 1) / 4) + 1)) % 5 = 2 := by
      rw [pow_add, pow_mul]
      norm_num [Nat.mul_mod, Nat.pow_mod]
    have hge : 1 ≤ 3 * 2 ^ (4 * ((n - 1) / 4) + 1) := by
      have : 1 ≤ 2 ^ (4 * ((n - 1) / 4) + 1) := Nat.one_le_two_pow
      omega
    omega
  have ha_eq5 : aTerm n = 5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) ha).mp h5_dvd |>.symm
  -- But for n > 2, n ≥ 4 (since n even), so aTerm n = 3 * 2^(n-1) - 1 ≥ 3 * 8 - 1 = 23 > 5.
  have hge23 : 23 ≤ aTerm n := by
    unfold aTerm
    have : 8 ≤ 2 ^ (n - 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

end OldestOpen1277.IbnSinaBaghdadiAmicable
