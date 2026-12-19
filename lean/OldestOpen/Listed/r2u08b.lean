import Mathlib

/-!
Unit r2u08, half b: Euclid, Elements IX.17-36 and X def. 3, X.1-3.

Conventions.
* Numbers are positive natural numbers (R2). Where a claim holds only because Def. VII.2 ("a
  number is a multitude composed of units") excludes the unit, the given numbers are `≥ 2`
  (IX.17, IX.18, IX.19, and the factors in Defs. VII.8-9 used in IX.32-34); with the unit
  allowed these would fail only on that technicality (R8). Numbers sought are only `> 0`.
* For numbers, `a : b = c : d` (Def. VII.20) is `a * d = b * c`.
* "Numbers in continued proportion" `a 0, …, a n` (n ≥ 1): `a i * a (i+2) = a (i+1) * a (i+1)`.
* "Any number of numbers" is a family `Fin n → ℕ`.
* Even-times-even (Def. VII.8): measured by an even number according to an even number.
  Even-times-odd (Def. VII.9): measured by an even number according to an odd number (≥ 3).
  "The numbers doubled from two" are `2 ^ k`; in IX.32 the claim is about the doubled ones
  `2 ^ k`, `k ≥ 2` (B, C, D doubled from the dyad A); in IX.34 the excluded family is `2 ^ k`,
  `k ≥ 1`. "Has its half odd" means the half is an odd number `> 1`. IX.34 tacitly concerns an
  even number (it speaks of its half and bisects it); that is a hypothesis.
* Perfect (Def. VII.22) is `Nat.Perfect`.
* Magnitudes are positive reals. `d` measures `x` (Def. V.1) when `x = m * d` for a natural `m`;
  commensurable (Def. X.1) means having a common measure. "Commensurable in length" with `a` is
  `b = q * a` for a rational `q`; "in square" is `b ^ 2 = q * a ^ 2`.
* X.2: anthyphairesis takes the lesser away from the greater as often as possible:
  `r (k+2) = r k - ⌊r k / r (k+1)⌋ * r (k+1)`, with `r 0, r 1` the greater and the lesser.
* "To find" (X.3) is stated as existence.
-/

namespace OldestOpen.Listed.r2u08

open Finset

/-- Even-times-even (Def. VII.8). -/
def EvenTimesEven (n : ℕ) : Prop :=
  ∃ e f : ℕ, Even e ∧ 0 < e ∧ Even f ∧ 0 < f ∧ n = e * f

/-- Even-times-odd (Def. VII.9). -/
def EvenTimesOdd (n : ℕ) : Prop :=
  ∃ e f : ℕ, Even e ∧ 0 < e ∧ Odd f ∧ 1 < f ∧ n = e * f

/-- `d` measures `x` (magnitudes). -/
def Measures (d x : ℝ) : Prop := ∃ m : ℕ, x = m * d

/-- Def. X.1: commensurable magnitudes. -/
def Commensurable (a b : ℝ) : Prop := ∃ d, 0 < d ∧ Measures d a ∧ Measures d b

/-- `b` is commensurable in length with `a`. -/
def CommLen (a b : ℝ) : Prop := ∃ q : ℚ, b = q * a

/-- `b` is commensurable in square with `a`. -/
def CommSq (a b : ℝ) : Prop := ∃ q : ℚ, b ^ 2 = q * a ^ 2

private lemma shift (n : ℕ) (a : ℕ → ℕ) (hpos : ∀ i ≤ n, 0 < a i)
    (hc : ∀ i, i + 2 ≤ n → a i * a (i + 2) = a (i + 1) * a (i + 1)) :
    ∀ k, k + 1 ≤ n → a 0 * a (k + 1) = a 1 * a k := by
  intro k
  induction k with
  | zero => intro _; ring
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have h := hc k (by omega)
    apply Nat.eq_of_mul_eq_mul_left (hpos k (by omega))
    calc a k * (a 0 * a (k + 1 + 1)) = a 0 * (a k * a (k + 2)) := by ring
      _ = a 0 * (a (k + 1) * a (k + 1)) := by rw [h]
      _ = (a 0 * a (k + 1)) * a (k + 1) := by ring
      _ = a 1 * a k * a (k + 1) := by rw [ih]
      _ = a k * (a 1 * a (k + 1)) := by ring

private lemma powl (n : ℕ) (a : ℕ → ℕ) (hpos : ∀ i ≤ n, 0 < a i)
    (hc : ∀ i, i + 2 ≤ n → a i * a (i + 2) = a (i + 1) * a (i + 1)) :
    ∀ k, k + 1 ≤ n → a 1 ^ (k + 1) = a 0 ^ k * a (k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have h := shift n a hpos hc (k + 1) hk
    calc a 1 ^ (k + 1 + 1) = a 1 ^ (k + 1) * a 1 := by ring
      _ = a 0 ^ k * (a 1 * a (k + 1)) := by rw [ih]; ring
      _ = a 0 ^ k * (a 0 * a (k + 1 + 1)) := by rw [h]
      _ = a 0 ^ (k + 1) * a (k + 1 + 1) := by ring

/-- euclid-elements-ix-17. "If there are as many numbers as we please in continued proportion,
and the extremes of them are prime to one another, there will be no number to which the last
is as the first is to the second." -/
def c26 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 1 ≤ n → (∀ i ≤ n, 2 ≤ a i) →
    (∀ i, i + 2 ≤ n → a i * a (i + 2) = a (i + 1) * a (i + 1)) →
    Nat.Coprime (a 0) (a n) → ¬ ∃ x : ℕ, 0 < x ∧ a 0 * x = a 1 * a n

theorem c26_true : c26 := by
  rintro n a hn h2 hc hcop ⟨x, _, hx⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos : ∀ i ≤ m + 1, 0 < a i := fun i hi => by have := h2 i hi; omega
  have hp := powl (m + 1) a hpos hc m le_rfl
  have h1 : a 0 ^ m * (a 0 * x ^ (m + 1)) = a 0 ^ m * (a (m + 1) ^ (m + 2)) := by
    calc a 0 ^ m * (a 0 * x ^ (m + 1)) = (a 0 * x) ^ (m + 1) := by ring
      _ = (a 1 * a (m + 1)) ^ (m + 1) := by rw [hx]
      _ = a 1 ^ (m + 1) * a (m + 1) ^ (m + 1) := by ring
      _ = a 0 ^ m * a (m + 1) * a (m + 1) ^ (m + 1) := by rw [hp]
      _ = a 0 ^ m * (a (m + 1) ^ (m + 2)) := by ring
  have h0 := hpos 0 (by omega)
  have h3 := Nat.eq_of_mul_eq_mul_left (pow_pos h0 m) h1
  have hd : a 0 ∣ a (m + 1) ^ (m + 2) := ⟨x ^ (m + 1), h3.symm⟩
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right (m + 2) hcop) hd
  have := h2 0 (by omega)
  omega

/-- euclid-elements-ix-18. "Given two numbers, to investigate whether it is possible to find a
third proportional to them." If they are prime to one another it is impossible; if not, and the
first measures the square of the second, a third proportional is found; if it does not measure
it, it is impossible. -/
def c27 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
    (Nat.Coprime a b → ¬ ∃ d : ℕ, 0 < d ∧ a * d = b * b) ∧
    (¬ Nat.Coprime a b → ((∃ d : ℕ, 0 < d ∧ a * d = b * b) ↔ a ∣ b * b))

theorem c27_true : c27 := by
  intro a b ha hb
  refine ⟨fun hc ⟨d, _, hd⟩ => ?_, fun _ => ⟨fun ⟨d, _, hd⟩ => ⟨d, hd.symm⟩, fun ⟨d, hd⟩ => ?_⟩⟩
  · have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right hc hc) ⟨d, hd.symm⟩
    omega
  · refine ⟨d, Nat.pos_of_ne_zero ?_, hd.symm⟩
    rintro rfl
    have : 0 < b * b := Nat.mul_pos (by omega) (by omega)
    simp at hd; omega

/-- Three numbers are in continued proportion. -/
def Cont3 (a b c : ℕ) : Prop := a * c = b * b

/-- A fourth proportional to `a, b, c` can be found. -/
def HasFourth (a b c : ℕ) : Prop := ∃ d : ℕ, 0 < d ∧ a * d = b * c

/-- euclid-elements-ix-19. "Given three numbers, to investigate when it is possible to find a
fourth proportional to them." Either they are not in continued proportion and their extremes
are prime to one another, or they are in continued proportion and the extremes are not prime,
or neither, or both. If in continued proportion with extremes prime: impossible. Not in
continued proportion, extremes again prime: "also so it is impossible". In continued
proportion, extremes not prime: possible when the first measures the product of the second and
third, impossible when it does not. Neither: likewise possible if it measures, else
impossible. -/
def c28 : Prop :=
  ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c →
    (Cont3 a b c ∧ Nat.Coprime a c → ¬ HasFourth a b c) ∧
    (¬ Cont3 a b c ∧ Nat.Coprime a c → ¬ HasFourth a b c) ∧
    (Cont3 a b c ∧ ¬ Nat.Coprime a c → (HasFourth a b c ↔ a ∣ b * c)) ∧
    (¬ Cont3 a b c ∧ ¬ Nat.Coprime a c → (HasFourth a b c ↔ a ∣ b * c))

theorem c28_false : ¬ c28 := by
  intro h
  exact (h 2 4 3 le_rfl (by norm_num) (by norm_num)).2.1
    ⟨by norm_num [Cont3], by norm_num⟩ ⟨6, by norm_num, by norm_num⟩

/-- euclid-elements-ix-20. "Prime numbers are more than any assigned multitude of prime
numbers." -/
def c29 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∃ p, Nat.Prime p ∧ p ∉ S

theorem c29_true : c29 := by
  intro S _
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  refine ⟨p, hpp, fun hS => ?_⟩
  have : id p ≤ S.sup id := Finset.le_sup hS
  simp at this; omega

private lemma sum_mod_const (n : ℕ) (a : Fin n → ℕ) (c : ℕ) (h : ∀ i, a i % 2 = c) :
    (∑ i, a i) % 2 = (n * c) % 2 := by
  rw [Finset.sum_nat_mod]; simp [h]

/-- euclid-elements-ix-21. "If as many even numbers as we please be added together, the whole
is even." -/
def c30 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 0 < a i) → (∀ i, Even (a i)) → Even (∑ i, a i)

theorem c30_true : c30 := by
  intro n a _ h
  rw [Nat.even_iff, sum_mod_const n a 0 (fun i => Nat.even_iff.1 (h i))]; simp

/-- euclid-elements-ix-22. "If as many odd numbers as we please be added together, and their
multitude be even, the whole will be even." -/
def c31 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 0 < a i) → (∀ i, Odd (a i)) → Even n → Even (∑ i, a i)

theorem c31_true : c31 := by
  intro n a _ h hn
  rw [Nat.even_iff, sum_mod_const n a 1 (fun i => Nat.odd_iff.1 (h i))]
  simpa using Nat.even_iff.1 hn

/-- euclid-elements-ix-23. "If as many odd numbers as we please be added together, and their
multitude be odd, the whole will also be odd." -/
def c32 : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℕ), (∀ i, 0 < a i) → (∀ i, Odd (a i)) → Odd n → Odd (∑ i, a i)

theorem c32_true : c32 := by
  intro n a _ h hn
  rw [Nat.odd_iff, sum_mod_const n a 1 (fun i => Nat.odd_iff.1 (h i))]
  simpa using Nat.odd_iff.1 hn

/-- euclid-elements-ix-24. "If from an even number an even number be subtracted, the remainder
will be even." -/
def c33 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → Even a → Even b → Even (a - b)

theorem c33_true : c33 := by
  intro a b _ _ ha hb; rw [Nat.even_iff] at *; omega

/-- euclid-elements-ix-25. "If from an even number an odd number be subtracted, the remainder
will be odd." -/
def c34 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → Even a → Odd b → Odd (a - b)

theorem c34_true : c34 := by
  intro a b _ _ ha hb; rw [Nat.even_iff] at ha; rw [Nat.odd_iff] at *; omega

/-- euclid-elements-ix-26. "If from an odd number an odd number be subtracted, the remainder
will be even." -/
def c35 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → Odd a → Odd b → Even (a - b)

theorem c35_true : c35 := by
  intro a b _ _ ha hb; rw [Nat.even_iff]; rw [Nat.odd_iff] at *; omega

/-- euclid-elements-ix-27. "If from an odd number an even number be subtracted, the remainder
will be odd." -/
def c36 : Prop :=
  ∀ a b : ℕ, 0 < b → b < a → Odd a → Even b → Odd (a - b)

theorem c36_true : c36 := by
  intro a b _ _ ha hb; rw [Nat.even_iff] at hb; rw [Nat.odd_iff] at *; omega

/-- euclid-elements-ix-28. "If an odd number by multiplying an even number make some number,
the product will be even." -/
def c37 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Even b → Even (a * b)

theorem c37_true : c37 := fun a _ _ _ _ hb => hb.mul_left a

/-- euclid-elements-ix-29. "If an odd number by multiplying an odd number make some number, the
product will be odd." -/
def c38 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Odd b → Odd (a * b)

theorem c38_true : c38 := fun _ _ _ _ ha hb => ha.mul hb

private lemma odd_coprime_two {a : ℕ} (h : Odd a) : Nat.Coprime a 2 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  rw [Nat.odd_iff] at h; omega

/-- euclid-elements-ix-30. "If an odd number measure an even number, it will also measure the
half of it." -/
def c39 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Even b → a ∣ b → a ∣ b / 2

theorem c39_true : c39 := by
  rintro a b _ _ ha ⟨c, rfl⟩ hd
  have h2 : c + c = c * 2 := by ring
  have h3 : (c + c) / 2 = c := by omega
  rw [h3]; rw [h2] at hd
  exact (odd_coprime_two ha).dvd_of_dvd_mul_right hd

/-- euclid-elements-ix-31. "If an odd number be prime to any number, it will also be prime to
the double of it." -/
def c40 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → Odd a → Nat.Coprime a b → Nat.Coprime a (2 * b)

theorem c40_true : c40 := fun _ _ _ _ ha h => Nat.Coprime.mul_right (odd_coprime_two ha) h

/-- euclid-elements-ix-32. "Each of the numbers which are continually doubled beginning from a
dyad is even-times-even only." -/
def c41 : Prop :=
  ∀ k : ℕ, 2 ≤ k → EvenTimesEven (2 ^ k) ∧ ¬ EvenTimesOdd (2 ^ k)

theorem c41_true : c41 := by
  intro k hk
  refine ⟨⟨2, 2 ^ (k - 1), even_two, two_pos, Nat.even_pow.2 ⟨even_two, by omega⟩,
    by positivity, ?_⟩, ?_⟩
  · rw [← pow_succ']; congr 1; omega
  · rintro ⟨e, f, _, _, hf, hf1, heq⟩
    have hd : f ∣ 2 ^ k := Dvd.intro_left e heq.symm
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k (odd_coprime_two hf)) hd
    omega

/-- euclid-elements-ix-33. "If a number have its half odd, it is even-times-odd only." -/
def c42 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → EvenTimesOdd (2 * m) ∧ ¬ EvenTimesEven (2 * m)

theorem c42_true : c42 := by
  intro m hm h1
  refine ⟨⟨2, m, even_two, two_pos, hm, h1, rfl⟩, ?_⟩
  rintro ⟨e, f, ⟨e', rfl⟩, _, ⟨f', rfl⟩, _, heq⟩
  obtain ⟨t, rfl⟩ := hm
  have : (e' + e') * (f' + f') = 4 * (e' * f') := by ring
  rw [this] at heq
  generalize e' * f' = z at heq
  omega

/-- euclid-elements-ix-34. "If a number neither be one of those which are continually doubled
from a dyad, nor have its half odd, it is both even-times-even and even-times-odd." -/
def c43 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → (∀ k : ℕ, 1 ≤ k → n ≠ 2 ^ k) → ¬ (Odd (n / 2) ∧ 1 < n / 2) →
    EvenTimesEven n ∧ EvenTimesOdd n

theorem c43_true : c43 := by
  rintro n hn ⟨c, rfl⟩ hpow hhalf
  have hc2 : (c + c) / 2 = c := by omega
  rw [hc2] at hhalf
  have hc1 : c ≠ 1 := by rintro rfl; exact hpow 1 le_rfl rfl
  have hce : Even c := by
    rcases Nat.even_or_odd c with h | h
    · exact h
    · exact absurd ⟨h, by omega⟩ hhalf
  obtain ⟨k, m, hm, hcm⟩ := Nat.exists_eq_two_pow_mul_odd (n := c) (by omega)
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact hpow (k + 1) (by omega) (by rw [hcm, pow_succ]; ring)
  have hm0 : 0 < m := hm.pos
  refine ⟨⟨2, c, even_two, two_pos, hce, by omega, by ring⟩,
    ⟨2 ^ (k + 1), m, Nat.even_pow.2 ⟨even_two, by omega⟩, by positivity, hm, by omega, ?_⟩⟩
  rw [hcm, pow_succ]; ring

/-- euclid-elements-ix-35. "If as many numbers as we please be in continued proportion, and
there be subtracted from the second and the last numbers equal to the first, then, as the excess
of the second is to the first, so will the excess of the last be to all those before it." -/
def c44 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), 1 ≤ n → (∀ i ≤ n, 0 < a i) →
    (∀ i, i + 2 ≤ n → a i * a (i + 2) = a (i + 1) * a (i + 1)) → a 0 < a 1 →
    ((a 1 : ℤ) - a 0) * ∑ i ∈ range n, (a i : ℤ) = (a 0 : ℤ) * ((a n : ℤ) - a 0)

theorem c44_true : c44 := by
  intro n a _ hpos hc _
  have key : ∀ k, k ≤ n →
      ((a 1 : ℤ) - a 0) * ∑ i ∈ range k, (a i : ℤ) = (a 0 : ℤ) * ((a k : ℤ) - a 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have hs : (a 0 : ℤ) * a (k + 1) = a 1 * a k := by
        exact_mod_cast shift n a hpos hc k hk
      rw [sum_range_succ]
      linear_combination ih - hs
  exact key n le_rfl

/-- euclid-elements-ix-36. "If as many numbers as we please beginning from a unit be set out
continuously in double proportion, until the sum of all becomes prime, and if the sum multiplied
into the last make some number, the product will be perfect." -/
def c45 : Prop :=
  ∀ n : ℕ, Nat.Prime (∑ i ∈ range (n + 1), 2 ^ i) →
    Nat.Perfect ((∑ i ∈ range (n + 1), 2 ^ i) * 2 ^ n)

theorem c45_true : c45 := by
  intro n hp
  have hs1 : ∀ k, ∑ i ∈ range (k + 1), 2 ^ i + 1 = 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, pow_succ 2 (k + 1)]; omega
  generalize hsd : ∑ i ∈ range (n + 1), 2 ^ i = s at hp
  have hsn := hs1 n
  rw [hsd] at hsn
  have hodd : Odd s := by
    have : Even (2 ^ (n + 1)) := Nat.even_pow.2 ⟨even_two, by omega⟩
    rw [Nat.even_iff] at this; rw [Nat.odd_iff]; omega
  have hcop : Nat.Coprime s (2 ^ n) := Nat.Coprime.pow_right n (odd_coprime_two hodd)
  have hσs : ArithmeticFunction.sigma 1 s = s + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simp [Finset.sum_range_succ] at this; rw [this]; ring
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul (Nat.mul_pos hp.pos (by positivity)),
    ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, hσs, hsd, hsn]
  ring

private lemma lin_inf (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (S : Set ℝ)
    (h : ∀ n : ℕ, a * c * ((n : ℝ) + 1) ∈ S) : S.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a * c * ((n : ℝ) + 1)) ?_ h
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro n
  have := mul_pos ha hc
  push_cast; nlinarith

/-- euclid-elements-x-def3. "With these hypotheses, it is proved that there exist straight lines
infinite in multitude commensurable and incommensurable with the assigned straight line, some in
length only, others also in square." Read as: infinitely many commensurable in length,
infinitely many incommensurable in length only (commensurable in square), and infinitely many
incommensurable also in square. -/
def c46 : Prop :=
  ∀ a : ℝ, 0 < a →
    {b : ℝ | 0 < b ∧ CommLen a b}.Infinite ∧
    {b : ℝ | 0 < b ∧ ¬ CommLen a b ∧ CommSq a b}.Infinite ∧
    {b : ℝ | 0 < b ∧ ¬ CommSq a b}.Infinite

theorem c46_true : c46 := by
  intro a ha
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hs4 : (0 : ℝ) < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.2 hs2
  refine ⟨lin_inf a 1 ha one_pos _ (fun n => ⟨by positivity, ⟨(n : ℚ) + 1, by push_cast; ring⟩⟩),
    lin_inf a _ ha hs2 _ (fun n => ⟨by positivity, ?_, ?_⟩),
    lin_inf a _ ha hs4 _ (fun n => ⟨by positivity, ?_⟩)⟩
  · rintro ⟨q, hq⟩
    have h0 : (Real.sqrt 2 * ((n : ℝ) + 1) - q) * a = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h0 with h | h
    · apply irrational_sqrt_two
      refine ⟨q / ((n : ℚ) + 1), ?_⟩
      push_cast
      rw [div_eq_iff (by positivity)]; linarith
    · linarith
  · refine ⟨2 * ((n : ℚ) + 1) ^ 2, ?_⟩
    push_cast
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  · rintro ⟨q, hq⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hs2.le] at hq
    have h0 : (Real.sqrt 2 * ((n : ℝ) + 1) ^ 2 - q) * a ^ 2 = 0 := by linear_combination hq
    rcases mul_eq_zero.1 h0 with h | h
    · apply irrational_sqrt_two
      refine ⟨q / ((n : ℚ) + 1) ^ 2, ?_⟩
      push_cast
      rw [div_eq_iff (by positivity)]; linarith
    · have : 0 < a ^ 2 := by positivity
      linarith

/-- euclid-elements-x-1. "Two unequal magnitudes being set out, if from the greater there be
subtracted a magnitude greater than its half, and from that which is left a magnitude greater
than its half, and if this process be repeated continually, there will be left some magnitude
which will be less than the lesser magnitude set out." -/
def c47 : Prop :=
  ∀ a c : ℝ, 0 < c → c < a → ∀ x : ℕ → ℝ, x 0 = a →
    (∀ k, 0 < x (k + 1) ∧ x (k + 1) < x k / 2) → ∃ k, x k < c

private lemma halving (a c : ℝ) (hc : 0 < c) (hca : c < a) (x : ℕ → ℝ) (h0 : x 0 = a)
    (h : ∀ k, x (k + 1) ≤ x k / 2) : ∃ k, x k < c := by
  have key : ∀ k, x k ≤ a * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [pow_succ]; linarith [h k]
  have ha : 0 < a := lt_trans hc hca
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hc ha) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [lt_div_iff₀ ha] at hk
  exact ⟨k, by linarith [key k]⟩

theorem c47_true : c47 := fun a c hc hca x h0 h =>
  halving a c hc hca x h0 (fun k => (h k).2.le)

/-- euclid-elements-x-1-add. "And the theorem can be similarly proved even if the parts
subtracted be halves." -/
def c48 : Prop :=
  ∀ a c : ℝ, 0 < c → c < a → ∀ x : ℕ → ℝ, x 0 = a →
    (∀ k, x (k + 1) = x k / 2) → ∃ k, x k < c

theorem c48_true : c48 := fun a c hc hca x h0 h =>
  halving a c hc hca x h0 (fun k => (h k).le)

/-- euclid-elements-x-2. "If, when the less of two unequal magnitudes is continually subtracted
in turn from the greater, that which is left never measures the one before it, the magnitudes
will be incommensurable." -/
def c49 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → ∀ r : ℕ → ℝ, r 0 = a → r 1 = b →
    (∀ k, r (k + 2) = r k - ⌊r k / r (k + 1)⌋ * r (k + 1)) →
    (∀ k, ¬ Measures (r (k + 1)) (r k)) → ¬ Commensurable a b

theorem c49_true : c49 := by
  intro a b hb hba r h0 h1 hrec hm
  have hfr : ∀ k, 0 < r (k + 1) → r (k + 2) = Int.fract (r k / r (k + 1)) * r (k + 1) := by
    intro k hk
    rw [hrec, Int.fract, sub_mul, div_mul_cancel₀ _ (ne_of_gt hk)]
  have pos : ∀ k, 0 < r k ∧ 0 < r (k + 1) := by
    intro k
    induction k with
    | zero => rw [h0, h1]; exact ⟨by linarith, hb⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hfr k ih.2]
      rcases (Int.fract_nonneg (r k / r (k + 1))).lt_or_eq with h | h
      · exact mul_pos h ih.2
      · exfalso
        apply hm k
        have hq : r k / r (k + 1) = ⌊r k / r (k + 1)⌋ := by
          have := Int.self_sub_floor (r k / r (k + 1)); rw [← h] at this; linarith [this]
        have hfl : 0 ≤ ⌊r k / r (k + 1)⌋ := Int.floor_nonneg.2 (div_nonneg ih.1.le ih.2.le)
        refine ⟨⌊r k / r (k + 1)⌋.toNat, ?_⟩
        have hc : ((⌊r k / r (k + 1)⌋.toNat : ℕ) : ℝ) = (⌊r k / r (k + 1)⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl
        rw [hc, ← hq, div_mul_cancel₀ _ (ne_of_gt ih.2)]
  have dec : ∀ k, r (k + 2) < r (k + 1) := by
    intro k
    rw [hfr k (pos k).2]
    have := Int.fract_lt_one (r k / r (k + 1))
    nlinarith [(pos k).2]
  rintro ⟨d, hd, ⟨m, hma⟩, ⟨n, hnb⟩⟩
  have step : ∀ k, (∃ z : ℤ, r k = z * d) ∧ ∃ z : ℤ, r (k + 1) = z * d := by
    intro k
    induction k with
    | zero => exact ⟨⟨m, by rw [h0, hma]; push_cast; ring⟩, ⟨n, by rw [h1, hnb]; push_cast; ring⟩⟩
    | succ k ih =>
      obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := ih
      have hr := hrec k
      generalize ⌊r k / r (k + 1)⌋ = t at hr
      exact ⟨⟨z2, hz2⟩, ⟨z1 - t * z2, by rw [hr, hz1, hz2]; push_cast; ring⟩⟩
  have hz : ∀ k, ∃ z : ℤ, r k = z * d := fun k => (step k).1
  choose z hz using hz
  have zpos : ∀ k, 0 < z k := by
    intro k
    by_contra h
    push Not at h
    have : (z k : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [hz k, (pos k).1]
  have zdec : ∀ k, z (k + 2) < z (k + 1) := by
    intro k
    have := dec k
    rw [hz (k + 2), hz (k + 1)] at this
    exact_mod_cast lt_of_mul_lt_mul_right this hd.le
  have bound : ∀ j : ℕ, z (j + 1) + j ≤ z 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := zdec j
      rw [show j + 2 = j + 1 + 1 from rfl] at h
      push_cast; omega
  have hb1 := bound (z 1).toNat
  have hp := zpos ((z 1).toNat + 1)
  have ht : ((z 1).toNat : ℤ) = z 1 := Int.toNat_of_nonneg (zpos 1).le
  omega

/-- euclid-elements-x-3. "Given two commensurable magnitudes, to find their greatest common
measure." -/
def c50 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → Commensurable a b →
    ∃ d, 0 < d ∧ Measures d a ∧ Measures d b ∧
      ∀ e, 0 < e → Measures e a → Measures e b → e ≤ d

theorem c50_true : c50 := by
  rintro a b ha hb ⟨e0, he0, ⟨m, hm⟩, ⟨n, hn⟩⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; linarith
    · exact h
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm0
  refine ⟨(Nat.gcd m n : ℝ) * e0, by positivity, ⟨m / Nat.gcd m n, ?_⟩,
    ⟨n / Nat.gcd m n, ?_⟩, ?_⟩
  · have : ((m / Nat.gcd m n : ℕ) : ℝ) * (Nat.gcd m n : ℕ) = m := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
    rw [hm, ← mul_assoc, this]
  · have : ((n / Nat.gcd m n : ℕ) : ℝ) * (Nat.gcd m n : ℕ) = n := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
    rw [hn, ← mul_assoc, this]
  · rintro e he ⟨p, hp⟩ ⟨q, hq⟩
    have h1 : (m : ℝ) * e0 = p * e := hm.symm.trans hp
    have h2 : (n : ℝ) * e0 = q * e := hn.symm.trans hq
    have hbz : ((Nat.gcd m n : ℕ) : ℝ) = (m : ℝ) * (Nat.gcdA m n : ℝ) + (n : ℝ) * (Nat.gcdB m n : ℝ) := by
      exact_mod_cast Nat.gcd_eq_gcd_ab m n
    set z : ℤ := Nat.gcdA m n * p + Nat.gcdB m n * q with hzdef
    have hd : ((Nat.gcd m n : ℕ) : ℝ) * e0 = (z : ℝ) * e := by
      rw [hbz, hzdef]; push_cast
      linear_combination (Nat.gcdA m n : ℝ) * h1 + (Nat.gcdB m n : ℝ) * h2
    have hdpos : (0 : ℝ) < (z : ℝ) * e := by rw [← hd]; positivity
    have hz : (0 : ℝ) < z := by
      by_contra h; push Not at h; nlinarith
    have hz1 : (1 : ℝ) ≤ z := by
      have : (0 : ℤ) < z := by exact_mod_cast hz
      exact_mod_cast this
    rw [hd]; nlinarith

end OldestOpen.Listed.r2u08
