import Mathlib

/-!
# Thābit ibn Qurra, *Maqāla fī istikhrāj al-aʿdād al-mutaḥābba* (c. 860–900 CE)

Formal statements and proofs for the entries in
`survey-100-1277/problems/islamic-classical/thabit-amicable-numbers/`.

Includes:
- Shared self-contained divisor-sum lemmas (`divisorsSum`, `properDivisorsSum`,
  multiplicativity on coprime inputs, prime and prime-power formulas) so that all proofs
  avoid `native_decide` and depend only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The flagship **open (`contested`)** statements from Proposition 10:
  `InfinitelyManyAmicable` and `InfinitelyManyThabitAmicable`.
- Full proofs of all ten propositions (Props. 1–10), the concrete pair `(220, 284)`,
  and the closing corollary on abundant/deficient duality.
-/

namespace OldestOpen1277.ThabitAmicable

/-! ## Shared divisor-sum definitions and helper lemmas -/

/-- Sum of proper divisors of `n` (aliquot sum `σ₀(n)`). -/
def properDivisorsSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Sum of all positive divisors of `n` (`σ(n)`). -/
def divisorsSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/-- Two positive integers `a` and `b` are amicable if they are distinct and each equals
the sum of the proper divisors of the other. -/
def AreAmicable (a b : ℕ) : Prop :=
  a ≠ b ∧ 0 < a ∧ 0 < b ∧ properDivisorsSum a = b ∧ properDivisorsSum b = a

lemma divisors_eq_insert_properDivisors {n : ℕ} (hn : n ≠ 0) :
    n.divisors = insert n n.properDivisors := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors, hn, ne_eq,
    not_false_eq_true, and_true]
  constructor
  · intro hd
    rcases lt_or_eq_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) with hlt | rfl
    · exact Or.inr ⟨hd, hlt⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hd, _⟩)
    · exact dvd_refl _
    · exact hd

lemma divisorsSum_eq_properDivisorsSum_add_self {n : ℕ} (hn : n ≠ 0) :
    divisorsSum n = properDivisorsSum n + n := by
  unfold divisorsSum properDivisorsSum
  rw [divisors_eq_insert_properDivisors hn, Finset.sum_insert]
  · ring
  · simp [Nat.mem_properDivisors]

lemma perfect_iff_divisorsSum {n : ℕ} :
    n.Perfect ↔ 0 < n ∧ divisorsSum n = 2 * n := by
  rw [Nat.Perfect]
  constructor
  · rintro ⟨hsum, hpos⟩
    refine ⟨hpos, ?_⟩
    rw [divisorsSum_eq_properDivisorsSum_add_self hpos.ne']
    unfold properDivisorsSum
    omega
  · rintro ⟨hpos, hsum⟩
    refine ⟨?_, hpos⟩
    have h := divisorsSum_eq_properDivisorsSum_add_self hpos.ne'
    unfold properDivisorsSum at h
    omega

lemma exists_dvd_mul_eq_of_dvd_mul {m n d : ℕ} (hd : d ∣ m * n) :
    ∃ a b : ℕ, a ∣ m ∧ b ∣ n ∧ d = a * b := by
  rcases eq_or_ne d 0 with rfl | hd0
  · rcases mul_eq_zero.mp (zero_dvd_iff.mp hd) with rfl | rfl
    · exact ⟨0, 1, dvd_refl 0, one_dvd n, by ring⟩
    · exact ⟨1, 0, one_dvd m, dvd_refl 0, by ring⟩
  · have ha : Nat.gcd d m ∣ d := Nat.gcd_dvd_left d m
    rcases ha with ⟨q, hq⟩
    have hdn : d ∣ Nat.gcd d m * n := by
      rw [← Nat.gcd_mul_right]
      exact Nat.dvd_gcd (dvd_mul_right d n) hd
    have ha0 : Nat.gcd d m ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact hd0 hq
    have hqn : q ∣ n := (mul_dvd_mul_iff_left ha0).mp (hq ▸ hdn)
    exact ⟨Nat.gcd d m, q, Nat.gcd_dvd_right d m, hqn, hq⟩

lemma divisorsSum_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    divisorsSum (m * n) = divisorsSum m * divisorsSum n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [divisorsSum]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [divisorsSum]
  unfold divisorsSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp
    simp only [Nat.mem_divisors, mul_ne_zero hm hn, ne_eq, not_false_eq_true, and_true]
    exact mul_dvd_mul hp.1.1 hp.2.1
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hcop12 : Nat.Coprime p₁.1 p₂.2 :=
      (hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
    have hcop21 : Nat.Coprime p₂.1 p₁.2 :=
      (hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
    have hd12 : p₁.1 ∣ p₂.1 := hcop12.dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩
    have hd21 : p₂.1 ∣ p₁.1 := hcop21.dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩
    have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd12 hd21
    have hp10 : p₁.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero hm)).ne'
    have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ hp10 (by rw [← h1] at heq; exact heq)
    exact Prod.ext h1 h2
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    rcases exists_dvd_mul_eq_of_dvd_mul hd.1 with ⟨a, b, ham, hbn, hab⟩
    refine ⟨(a, b), ?_, hab.symm⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨ham, hm⟩, ⟨hbn, hn⟩⟩
  · intro _ _
    rfl

lemma divisorsSum_prime {p : ℕ} (hp : p.Prime) :
    divisorsSum p = p + 1 := by
  unfold divisorsSum
  have hdiv : p.divisors = {1, p} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton, hp.ne_zero,
      ne_eq, not_false_eq_true, and_true]
    exact Nat.dvd_prime hp
  rw [hdiv, Finset.sum_pair hp.ne_one.symm]
  ring

lemma divisorsSum_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorsSum (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold divisorsSum
  have hdiv : (p ^ k).divisors = (Finset.range (k + 1)).image (fun i => p ^ i) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range, pow_ne_zero k hp.ne_zero,
      ne_eq, not_false_eq_true, and_true, Nat.dvd_prime_pow hp, Nat.lt_succ_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [hdiv, Finset.sum_image]
  intro a _ b _ h
  exact Nat.pow_right_injective hp.two_le h

lemma sum_two_pow_range (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

lemma divisorsSum_two_pow (k : ℕ) :
    divisorsSum (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [divisorsSum_prime_pow Nat.prime_two k, sum_two_pow_range]

/-! ## Flagship open statements (Proposition 10, `contested`) -/

/-- **thabit-amicable-infinitely-many** (Prop. 10, Saidan 1977 pp. 50–51, `contested`).
There are infinitely many amicable pairs `(a, b)` with `a < b`. -/
def InfinitelyManyAmicable : Prop :=
  {p : ℕ × ℕ | p.1 < p.2 ∧ AreAmicable p.1 p.2}.Infinite

/-- Stronger open reading of Thābit Proposition 10: there are infinitely many integers `n ≥ 2`
for which Thābit's three auxiliary numbers `3·2^(n-1) - 1`, `3·2^n - 1`, and `9·2^(2n-1) - 1`
are all prime (currently known only for `n = 2, 4, 7`). -/
def InfinitelyManyThabitAmicable : Prop :=
  {n : ℕ | 2 ≤ n ∧ (3 * 2 ^ (n - 1) - 1).Prime ∧ (3 * 2 ^ n - 1).Prime ∧
    (9 * 2 ^ (2 * n - 1) - 1).Prime}.Infinite

/-! ## Propositions 1–9 (preparatory lemmas, all settled true) -/

/-- **thabit-prop-01-divisors-pq** (Prop. 1, p. 33). Every divisor `d` of `p * q` (with `p, q`
prime) satisfying `1 < d < p * q` equals `p` or `q`. -/
def Prop01DivisorsPQ : Prop :=
  ∀ p q d : ℕ, p.Prime → q.Prime → d ∣ p * q → 1 < d → d < p * q → d = p ∨ d = q

theorem Prop01DivisorsPQ_true : Prop01DivisorsPQ := by
  intro p q d hp hq hd h1 hlt
  rcases exists_dvd_mul_eq_of_dvd_mul hd with ⟨a, b, hap, hbq, rfl⟩
  rcases hp.eq_one_or_self_of_dvd a hap with rfl | rfl
  · rcases hq.eq_one_or_self_of_dvd b hbq with rfl | rfl
    · omega
    · exact Or.inr (one_mul _)
  · rcases hq.eq_one_or_self_of_dvd b hbq with rfl | rfl
    · exact Or.inl (mul_one _)
    · omega

/-- **thabit-prop-02-divisors-pm** (Prop. 2, p. 34). Every divisor of `p * m` (`p` prime)
either divides `m` or equals `p * k` for some divisor `k` of `m`. -/
def Prop02DivisorsPM : Prop :=
  ∀ p m d : ℕ, p.Prime → d ∣ p * m → d ∣ m ∨ ∃ k : ℕ, k ∣ m ∧ d = p * k

theorem Prop02DivisorsPM_true : Prop02DivisorsPM := by
  intro p m d hp hd
  rcases exists_dvd_mul_eq_of_dvd_mul hd with ⟨a, b, hap, hbm, rfl⟩
  rcases hp.eq_one_or_self_of_dvd a hap with rfl | rfl
  · left; simpa using hbm
  · right; exact ⟨b, hbm, rfl⟩

/-- **thabit-prop-03-divisors-mn** (Prop. 3, p. 35). Every divisor of `m * n` is a product
`a * b` with `a ∣ m` and `b ∣ n`. -/
def Prop03DivisorsMN : Prop :=
  ∀ m n d : ℕ, d ∣ m * n → ∃ a b : ℕ, a ∣ m ∧ b ∣ n ∧ d = a * b

theorem Prop03DivisorsMN_true : Prop03DivisorsMN :=
  fun _ _ _ hd => exists_dvd_mul_eq_of_dvd_mul hd

/-- **thabit-prop-04-doubling-sum** (Prop. 4, p. 39). In a doubling progression `a, 2a, ..., 2^n·a`,
the largest term equals `a` plus the sum of all preceding terms. -/
def Prop04DoublingSum : Prop :=
  ∀ a n : ℕ, (∑ k ∈ Finset.range n, 2 ^ k * a) + a = 2 ^ n * a

theorem Prop04DoublingSum_true : Prop04DoublingSum := by
  intro a n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (n + 1) * a = 2 ^ n * a + 2 ^ n * a := by ring
    omega

/-- **thabit-prop-05-classification-2n-p** (Prop. 5, pp. 40–42). For `n ≥ 1` and an odd prime `p`,
the sum of proper divisors of `2^n · p` satisfies `σ₀(2^n · p) + p = 2^n · p + (2^(n+1) - 1)`. -/
def Prop05Classification : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 →
    properDivisorsSum (2 ^ n * p) + p = 2 ^ n * p + (2 ^ (n + 1) - 1)

theorem Prop05Classification_true : Prop05Classification := by
  intro n p _ hp hp2
  have hcop : Nat.Coprime (2 ^ n) p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
      hp2 (((Nat.dvd_prime hp).mp h).resolve_left (by norm_num)).symm).pow_left n
  have hne : 2 ^ n * p ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) hp.ne_zero
  have hsum := divisorsSum_eq_properDivisorsSum_add_self hne
  rw [divisorsSum_mul_of_coprime hcop, divisorsSum_two_pow, divisorsSum_prime hp] at hsum
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
  zify [h1] at hsum ⊢
  have h2z : ((2 : ℤ) ^ (n + 1)) = 2 * ((2 : ℤ) ^ n) := by ring
  rw [h2z] at hsum ⊢
  linear_combination -hsum

/-- **thabit-prop-06-classification-2n-pq** (Prop. 6, pp. 42–47). For `n ≥ 1` and distinct odd
primes `p ≠ q`, `2^n · p · q` is never perfect and its proper divisor sum satisfies
`σ₀(2^n · p · q) + p · q = 2^n · p · q + (2^(n+1) - 1) · (p + q + 1)`. -/
def Prop06Classification : Prop :=
  ∀ n p q : ℕ, 1 ≤ n → p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
    properDivisorsSum (2 ^ n * (p * q)) + p * q =
      2 ^ n * (p * q) + (2 ^ (n + 1) - 1) * (p + q + 1) ∧
    ¬ (2 ^ n * (p * q)).Perfect

theorem Prop06Classification_true : Prop06Classification := by
  intro n p q hn hp hq hp2 hq2 hpq
  have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (by
    intro h
    rcases hq.eq_one_or_self_of_dvd p h with h1 | h2
    · exact hp.ne_one h1
    · exact hpq h2)
  have hcop_2p : Nat.Coprime (2 ^ n) p :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
      hp2 (((Nat.dvd_prime hp).mp h).resolve_left (by norm_num)).symm).pow_left n
  have hcop_2q : Nat.Coprime (2 ^ n) q :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr fun h =>
      hq2 (((Nat.dvd_prime hq).mp h).resolve_left (by norm_num)).symm).pow_left n
  have hcop_2pq : Nat.Coprime (2 ^ n) (p * q) := hcop_2p.mul_right hcop_2q
  have hne : 2 ^ n * (p * q) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (mul_ne_zero hp.ne_zero hq.ne_zero)
  have hsum := divisorsSum_eq_properDivisorsSum_add_self hne
  rw [divisorsSum_mul_of_coprime hcop_2pq, divisorsSum_two_pow,
    divisorsSum_mul_of_coprime hcop_pq, divisorsSum_prime hp, divisorsSum_prime hq] at hsum
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
  have heq : properDivisorsSum (2 ^ n * (p * q)) + p * q =
      2 ^ n * (p * q) + (2 ^ (n + 1) - 1) * (p + q + 1) := by
    zify [h1] at hsum ⊢
    have h2z : ((2 : ℤ) ^ (n + 1)) = 2 * ((2 : ℤ) ^ n) := by ring
    rw [h2z] at hsum ⊢
    linear_combination -hsum
  refine ⟨heq, ?_⟩
  intro hperf
  have hps : properDivisorsSum (2 ^ n * (p * q)) = 2 ^ n * (p * q) := hperf.1
  rw [hps] at heq
  have hmul : p * q = (2 ^ (n + 1) - 1) * (p + q + 1) := by omega
  have hS_gt1 : 1 < 2 ^ (n + 1) - 1 := by
    have : 4 ≤ 2 ^ (n + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hS_lt : 2 ^ (n + 1) - 1 < p * q := by
    have h3 : 1 < p + q + 1 := by have := hp.two_le; omega
    nlinarith
  have hdvd : (2 ^ (n + 1) - 1) ∣ p * q := ⟨p + q + 1, hmul⟩
  rcases Prop01DivisorsPQ_true p q (2 ^ (n + 1) - 1) hp hq hdvd hS_gt1 hS_lt with hSp | hSq
  · rw [hSp] at hmul
    have : q = p + q + 1 := mul_left_cancel₀ hp.ne_zero hmul
    omega
  · rw [hSq, mul_comm p q] at hmul
    have : p = p + q + 1 := mul_left_cancel₀ hq.ne_zero hmul
    omega

/-- **thabit-prop-07-four-doubles-solid** (Prop. 7, pp. 47–48). For `(a, 2a, 4a, 8a)`,
`c · (c + d) · (c + b) = c · d · (d + a)`. -/
def Prop07FourDoublesSolid : Prop :=
  ∀ a : ℕ, (4 * a) * (4 * a + 8 * a) * (4 * a + 2 * a) = (4 * a) * (8 * a) * (8 * a + a)

theorem Prop07FourDoublesSolid_true : Prop07FourDoublesSolid := by
  intro a; ring

/-- **thabit-prop-08-four-doubles-plane** (Prop. 8, p. 48). For `(a, 2a, 4a, 8a)`,
`c · (b + d + 2c) = d · (a + d)`. -/
def Prop08FourDoublesPlane : Prop :=
  ∀ a : ℕ, (4 * a) * (2 * a + 8 * a + 2 * (4 * a)) = (8 * a) * (a + 8 * a)

theorem Prop08FourDoublesPlane_true : Prop08FourDoublesPlane := by
  intro a; ring

/-- **thabit-prop-09-four-doubles-difference** (Prop. 9, pp. 49–50). For `(a, 2a, 4a, 8a)` with
`a ≥ 1`, `d(a + d - 1) = c · ((d(a + d) - 1) - (d + c - 1)(b + c - 1))`. -/
def Prop09FourDoublesDiff : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    (8 * a) * (a + 8 * a - 1) =
      (4 * a) * (((8 * a) * (a + 8 * a) - 1) - (8 * a + 4 * a - 1) * (2 * a + 4 * a - 1))

theorem Prop09FourDoublesDiff_true : Prop09FourDoublesDiff := by
  intro a ha
  have h1 : 1 ≤ a + 8 * a := by omega
  have h2 : 1 ≤ 8 * a + 4 * a := by omega
  have h3 : 1 ≤ 2 * a + 4 * a := by omega
  have h4 : 1 ≤ (8 * a) * (a + 8 * a) := by nlinarith
  have h5 : (8 * a + 4 * a - 1) * (2 * a + 4 * a - 1) ≤ (8 * a) * (a + 8 * a) - 1 := by
    zify [h2, h3, h4]
    nlinarith
  zify [h1, h2, h3, h4, h5]
  ring

/-! ## Proposition 10 (conditional theorem), concrete pair `(220, 284)`, and corollary -/

/-- **thabit-prop-10-conditional** (Prop. 10, pp. 50–53). Thābit ibn Qurra's conditional
theorem: if `n ≥ 2` and `p = 3·2^(n-1) - 1`, `q = 3·2^n - 1`, `r = 9·2^(2n-1) - 1` are all prime,
then `2^n · p · q` and `2^n · r` form an amicable pair. -/
def Prop10Conditional : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let p := 3 * 2 ^ (n - 1) - 1
    let q := 3 * 2 ^ n - 1
    let r := 9 * 2 ^ (2 * n - 1) - 1
    p.Prime → q.Prime → r.Prime →
      AreAmicable (2 ^ n * (p * q)) (2 ^ n * r)

theorem Prop10Conditional_true : Prop10Conditional := by
  intro n hn p q r hp hq hr
  have hpow1 : 2 ≤ 2 ^ (n - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow3 : 2 ^ (2 * n - 1) = 2 * (2 ^ (n - 1)) ^ 2 := by
    have h1 : 2 * n - 1 = 1 + (n - 1) + (n - 1) := by omega
    rw [h1, pow_add, pow_add, pow_one]
    ring
  have hpow4 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
    rw [pow_succ', hpow2]; ring
  have hp_ge5 : 5 ≤ p := by dsimp only [p]; omega
  have hq_ge11 : 11 ≤ q := by dsimp only [q]; omega
  have hr_ge71 : 71 ≤ r := by
    dsimp only [r]
    rw [hpow3]
    have : 4 ≤ (2 ^ (n - 1)) ^ 2 := by nlinarith
    omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hr2 : r ≠ 2 := by omega
  have hpq : p ≠ q := by dsimp only [p, q]; omega
  have hL := (Prop06Classification_true n p q (by omega) hp hq hp2 hq2 hpq).1
  have hA := Prop05Classification_true n r (by omega) hr hr2
  have h1p : 1 ≤ 3 * 2 ^ (n - 1) := by omega
  have h1q : 1 ≤ 3 * 2 ^ n := by omega
  have h1r : 1 ≤ 9 * 2 ^ (2 * n - 1) := by rw [hpow3]; nlinarith
  have h1s : 1 ≤ 2 ^ (n + 1) := by omega
  have hpow1z : (2 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by exact_mod_cast hpow1
  have h2n : ((2 : ℤ) ^ n) = 2 * ((2 : ℤ) ^ (n - 1)) := by exact_mod_cast hpow2
  have h2n2 : ((2 : ℤ) ^ (2 * n - 1)) = 2 * ((2 : ℤ) ^ (n - 1)) ^ 2 := by exact_mod_cast hpow3
  have h2n1 : ((2 : ℤ) ^ (n + 1)) = 4 * ((2 : ℤ) ^ (n - 1)) := by exact_mod_cast hpow4
  have hpt : (p : ℤ) = 3 * ((2 : ℤ) ^ (n - 1)) - 1 := by
    dsimp only [p]; zify [h1p]
  have hqt : (q : ℤ) = 6 * ((2 : ℤ) ^ (n - 1)) - 1 := by
    dsimp only [q]; zify [h1q]; rw [h2n]; ring
  have hrt : (r : ℤ) = 18 * ((2 : ℤ) ^ (n - 1)) ^ 2 - 1 := by
    dsimp only [r]; zify [h1r]; rw [h2n2]; ring
  have hpq_lt_r : p * q < r := by
    zify
    rw [hpt, hqt, hrt]
    nlinarith
  have hne : 2 ^ n * (p * q) ≠ 2 ^ n * r := by
    intro heq
    have : p * q = r := mul_left_cancel₀ (pow_ne_zero n (by norm_num)) heq
    omega
  have hpos1 : 0 < 2 ^ n * (p * q) := by positivity
  have hpos2 : 0 < 2 ^ n * r := by positivity
  have hsumL : properDivisorsSum (2 ^ n * (p * q)) = 2 ^ n * r := by
    zify [h1s] at hL ⊢
    rw [hpt, hqt, h2n, h2n1] at hL
    rw [hrt, h2n]
    linear_combination hL
  have hsumA : properDivisorsSum (2 ^ n * r) = 2 ^ n * (p * q) := by
    zify [h1s] at hA ⊢
    rw [hrt, h2n, h2n1] at hA
    rw [hpt, hqt, h2n]
    linear_combination hA
  exact ⟨hne, hpos1, hpos2, hsumL, hsumA⟩

/-- **thabit-amicable-pair-220-284** (Prop. 10, `n = 2` instance). `220` and `284` are amicable. -/
def Amicable220_284 : Prop :=
  AreAmicable 220 284

theorem Amicable220_284_true : Amicable220_284 := by
  have h := Prop10Conditional_true 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- **thabit-amicable-corollary-properties** (Conclusion, p. 53). In every amicable pair `a < b`,
`a` is abundant with excess `b - a`, `b` is deficient with deficiency `b - a`, and
`σ₀(a) + σ₀(b) = a + b`. -/
def AmicableCorollary : Prop :=
  ∀ a b : ℕ, a < b → AreAmicable a b →
    a < properDivisorsSum a ∧
    properDivisorsSum b < b ∧
    properDivisorsSum a - a = b - a ∧
    b - properDivisorsSum b = b - a ∧
    properDivisorsSum a + properDivisorsSum b = a + b

theorem AmicableCorollary_true : AmicableCorollary := by
  rintro a b hab ⟨_, _, _, ha, hb⟩
  omega

end OldestOpen1277.ThabitAmicable
