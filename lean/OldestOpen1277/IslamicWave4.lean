import Mathlib

/-!
# Classical & Postclassical Islamic Algebra: al-Karajī, Abū Kāmil, Omar Khayyām (c. 880–1079 CE)

Formal statements and verified resolutions for Wave 4A Islamic algebra sources in
`survey-100-1277/problems/`:

1. **Abū Bakr al-Karajī, *al-Fakhrī fī ṣināʿat al-jabr wa-l-muqābala* (c. 1000–1020 CE)**
   — summation formulas (`∑ k`, `∑ k²`, `∑ k(k+1)`, `∑ k³ = (∑ k)²`, `∑ k(k+1)(k+2)`),
   double-equality identity (*al-musāwāt al-muthannāt*), the three Chapter XIV *istiqrāʾ*
   "unsolvable" quadratics (`10x - x² - 1` impossible mod 3, `2x² + 10x + 10` impossible mod 5,
   and `10x - x² - 5` **false** via `x = 3, 7`), Chapter XV radical rationalization, and
   representative Section I, III, IV, and V Diophantine problems.
2. **Abū Kāmil Shujāʿ ibn Aslam, *Kitāb fī al-jabr wa-l-muqābala* (c. 880–920 CE)**
   — direct formulas for `x²` in all three composite quadratic types, general radical
   addition/subtraction identities `√a ± √b = √(a + b ± 2√(ab))`, division-of-ten and
   irrational-coefficient quadratics (including `x/(10-x) + (10-x)/x = √5` and
   `(x + √3)(x + √2) = 20`), and his equilateral triangle altitude+area problem.
3. **Omar Khayyām, *Risāla fī al-barāhīn ʿalā masāʾil al-jabr wa-l-muqābala* (c. 1070–1079 CE)**
   — classification of the 25 equation types (14 non-reducible cubics) and reducible-cubic
   equivalences, two-parabola construction of `x³ = a`, existence/uniqueness and conic-intersection
   equivalences for canonical trinomial and quadrinomial cubics (Eqs. 13, 14, 15, 16, 17, 19, 21, 24),
   exact discriminant bounds `4b³ ≥ 27a²` (Eq. 14) and `4c³ ≥ 27a` (Eq. 17), Khayyām's refutation of
   Abū al-Jūd's error (`c = 80, a = 41³`), and the right-triangle cubic `x³ + 200x = 20x² + 2000`.

Every resolution is proved without `sorry`, `native_decide`, `push_neg`, or custom axioms.
-/

namespace OldestOpen1277.IslamicWave4

/-! ==========================================================================
## Shared Helpers (Summation & Rational Descent)
========================================================================== -/

private lemma Icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_id_two (n : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    have h1 : 2 * (n + 1 + ∑ k ∈ Finset.Icc 1 n, k) =
        2 * (n + 1) + 2 * ∑ k ∈ Finset.Icc 1 n, k := by ring
    rw [h1, ih]
    ring

private lemma sum_Icc_sq_six (n : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    have h1 : 6 * ((n + 1) ^ 2 + ∑ k ∈ Finset.Icc 1 n, k ^ 2) =
        6 * (n + 1) ^ 2 + 6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 := by ring
    rw [h1, ih]
    ring

private lemma sum_Icc_cube_eq_sq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (∑ k ∈ Finset.Icc 1 n, k) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    have hsum := sum_Icc_id_two n
    have hgnomon : 2 * (n + 1) * (∑ k ∈ Finset.Icc 1 n, k) + (n + 1) ^ 2 = (n + 1) ^ 3 := by
      have h1 : 2 * (n + 1) * (∑ k ∈ Finset.Icc 1 n, k) =
          (n + 1) * (2 * ∑ k ∈ Finset.Icc 1 n, k) := by ring
      rw [h1, hsum]
      ring
    linarith [show (n + 1 + ∑ k ∈ Finset.Icc 1 n, k) ^ 2 =
      (∑ k ∈ Finset.Icc 1 n, k) ^ 2 + (2 * (n + 1) * ∑ k ∈ Finset.Icc 1 n, k + (n + 1) ^ 2) by ring]

private lemma sum_Icc_consec_prod_three (n : ℕ) :
    3 * ∑ k ∈ Finset.Icc 1 n, k * (k + 1) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    have h1 : 3 * ((n + 1) * (n + 2) + ∑ k ∈ Finset.Icc 1 n, k * (k + 1)) =
        3 * (n + 1) * (n + 2) + 3 * ∑ k ∈ Finset.Icc 1 n, k * (k + 1) := by ring
    rw [h1, ih]
    ring

private lemma sum_Icc_triple_prod (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, k * (k + 1) * (k + 2) + ∑ k ∈ Finset.Icc 1 (n + 1), k =
      (∑ k ∈ Finset.Icc 1 (n + 1), k) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_one_succ n, Finset.sum_insert (by simp)]
    rw [Icc_one_succ (n + 1), Finset.sum_insert (by simp)]
    have hsum := sum_Icc_id_two (n + 1)
    have hgnomon : 2 * (n + 2) * (∑ k ∈ Finset.Icc 1 (n + 1), k) + (n + 2) ^ 2 = (n + 2) ^ 3 := by
      have h1 : 2 * (n + 2) * (∑ k ∈ Finset.Icc 1 (n + 1), k) =
          (n + 2) * (2 * ∑ k ∈ Finset.Icc 1 (n + 1), k) := by ring
      rw [h1, hsum]
      ring
    have htrip : (n + 1) * (n + 2) * (n + 3) + (n + 2) = (n + 2) ^ 3 := by ring
    have hexp : (n + 2 + ∑ k ∈ Finset.Icc 1 (n + 1), k) ^ 2 =
        (∑ k ∈ Finset.Icc 1 (n + 1), k) ^ 2 +
          (2 * (n + 2) * ∑ k ∈ Finset.Icc 1 (n + 1), k + (n + 2) ^ 2) := by ring
    linarith

private lemma rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  conv_lhs => arg 1; rw [← Rat.num_div_den q]
  exact div_mul_cancel₀ _ hne

/-! ==========================================================================
## 1. Abū Bakr al-Karajī, *al-Fakhrī* (c. 1000–1020 CE)
========================================================================== -/

/-- **karaji-fakhri-sum-integers** (Ch. X, Woepcke 1853 pp. 59–60; Saidan 1986 p. 134).
Sum of the first `n` integers `2·∑_{k=1}^n k = n(n+1)`, together with al-Karajī's worked examples:
`1+…+10 = 55`, the 20-term arithmetic progression `3 + 7 + … + 79 = 820`, odd sum `1+3+5+7+9 = 25`,
and even sum `2+4+6+8+10 = 30`. -/
def KarajiFakhriSumIntegers : Prop :=
  (∀ n : ℕ, 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1)) ∧
  (∑ k ∈ Finset.Icc 1 10, k = 55) ∧
  (∑ k ∈ Finset.range 20, (3 + 4 * k) = 820) ∧
  (1 + 3 + 5 + 7 + 9 = 25 ∧ 2 + 4 + 6 + 8 + 10 = 30)

theorem KarajiFakhriSumIntegers_true : KarajiFakhriSumIntegers := by
  refine ⟨sum_Icc_id_two, by decide, by decide, by norm_num⟩

/-- **karaji-fakhri-sum-squares** (Ch. X, Woepcke 1853 p. 60; Saidan 1986 pp. 134–135).
Sum of squares `6·∑_{k=1}^n k² = n(n+1)(2n+1)` (equivalently `3·∑ k² = (2n + 1)·∑ k`),
worked example `n = 10 ⇒ 385`, and al-Karajī's auxiliary identity
`5² + 4·6 + 3·7 + 2·8 + 1·9 = 5³ - (1² + 2² + 3² + 4²) = 95`. -/
def KarajiFakhriSumSquares : Prop :=
  (∀ n : ℕ, 6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 = n * (n + 1) * (2 * n + 1)) ∧
  (∀ n : ℕ, 3 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 = (2 * n + 1) * ∑ k ∈ Finset.Icc 1 n, k) ∧
  (∑ k ∈ Finset.Icc 1 10, k ^ 2 = 385) ∧
  (5 ^ 2 + 4 * 6 + 3 * 7 + 2 * 8 + 1 * 9 = 5 ^ 3 - (1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2))

theorem KarajiFakhriSumSquares_true : KarajiFakhriSumSquares := by
  refine ⟨sum_Icc_sq_six, ?_, by decide, by norm_num⟩
  intro n
  have h1 := sum_Icc_sq_six n
  have h2 := sum_Icc_id_two n
  have h3 : 2 * (3 * ∑ k ∈ Finset.Icc 1 n, k ^ 2) = 2 * ((2 * n + 1) * ∑ k ∈ Finset.Icc 1 n, k) := by
    calc 2 * (3 * ∑ k ∈ Finset.Icc 1 n, k ^ 2)
        = 6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 := by ring
      _ = n * (n + 1) * (2 * n + 1) := h1
      _ = (2 * ∑ k ∈ Finset.Icc 1 n, k) * (2 * n + 1) := by rw [← h2]
      _ = 2 * ((2 * n + 1) * ∑ k ∈ Finset.Icc 1 n, k) := by ring
  omega

/-- **karaji-fakhri-sum-consecutive-products** (Ch. X, Woepcke 1853 p. 61).
Sum of consecutive products `3·∑_{k=1}^n k(k+1) = n(n+1)(n+2)`, with al-Karajī's worked example
`1·2 + 2·3 + … + 9·10 = 330`. -/
def KarajiFakhriSumConsecutiveProducts : Prop :=
  (∀ n : ℕ, 3 * ∑ k ∈ Finset.Icc 1 n, k * (k + 1) = n * (n + 1) * (n + 2)) ∧
  (∑ k ∈ Finset.Icc 1 9, k * (k + 1) = 330)

theorem KarajiFakhriSumConsecutiveProducts_true : KarajiFakhriSumConsecutiveProducts :=
  ⟨sum_Icc_consec_prod_three, by decide⟩

/-- **karaji-fakhri-sum-cubes** (Ch. X, Woepcke 1853 pp. 61–62; Saidan 1986 pp. 138–139).
Sum of cubes equals the square of the sum of integers: `∑_{k=1}^n k³ = (∑_{k=1}^n k)²`, together
with al-Karajī's gnomon induction step `2(n+1)(∑_{k=1}^n k) + (n+1)² = (n+1)³` and worked
instances `n = 6` (`441 = 21²`) and `n = 10` (`3025 = 55²`). -/
def KarajiFakhriSumCubes : Prop :=
  (∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (∑ k ∈ Finset.Icc 1 n, k) ^ 2) ∧
  (∀ n : ℕ, 2 * (n + 1) * (∑ k ∈ Finset.Icc 1 n, k) + (n + 1) ^ 2 = (n + 1) ^ 3) ∧
  (∑ k ∈ Finset.Icc 1 6, k ^ 3 = 21 ^ 2 ∧ ∑ k ∈ Finset.Icc 1 10, k ^ 3 = 55 ^ 2)

theorem KarajiFakhriSumCubes_true : KarajiFakhriSumCubes := by
  refine ⟨sum_Icc_cube_eq_sq, ?_, by decide, by decide⟩
  intro n
  have hsum := sum_Icc_id_two n
  have h1 : 2 * (n + 1) * (∑ k ∈ Finset.Icc 1 n, k) =
      (n + 1) * (2 * ∑ k ∈ Finset.Icc 1 n, k) := by ring
  rw [h1, hsum]
  ring

/-- **karaji-fakhri-sum-triple-products** (Ch. X, Woepcke 1853 p. 62; Saidan 1986 pp. 140–141).
Sum of consecutive triple products `∑_{k=1}^n k(k+1)(k+2) = (∑_{k=1}^{n+1} k)² - ∑_{k=1}^{n+1} k`,
derived from `(m - 1)m(m + 1) = m³ - m`, with worked example `1·2·3 + … + 8·9·10 = 45·44 = 1980`. -/
def KarajiFakhriSumTripleProducts : Prop :=
  (∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, k * (k + 1) * (k + 2) + ∑ k ∈ Finset.Icc 1 (n + 1), k =
    (∑ k ∈ Finset.Icc 1 (n + 1), k) ^ 2) ∧
  (∑ k ∈ Finset.Icc 1 8, k * (k + 1) * (k + 2) = 1980)

theorem KarajiFakhriSumTripleProducts_true : KarajiFakhriSumTripleProducts :=
  ⟨sum_Icc_triple_prod, by decide⟩

/-- **karaji-fakhri-double-equality-identity** (Ch. XI, Woepcke 1853 p. 62; Saidan 1986 p. 141).
*al-musāwāt al-muthannāt* (double-equality identity): for any `a ≠ b`,
`((a² - b²)/(a - b) + (a - b))/2 = a` and `((a² - b²)/(a - b) - (a - b))/2 = b`, with worked
example `a = 5, b = 3` (`(25 - 9)/2 = 8`, `(8 + 2)/2 = 5`, `(8 - 2)/2 = 3`). -/
def KarajiFakhriDoubleEquality : Prop :=
  (∀ a b : ℚ, a ≠ b →
    ((a ^ 2 - b ^ 2) / (a - b) + (a - b)) / 2 = a ∧
    ((a ^ 2 - b ^ 2) / (a - b) - (a - b)) / 2 = b) ∧
  (((25 - 9 : ℚ) / 2 + 2) / 2 = 5 ∧ ((25 - 9 : ℚ) / 2 - 2) / 2 = 3)

theorem KarajiFakhriDoubleEquality_true : KarajiFakhriDoubleEquality := by
  refine ⟨fun a b hab => ?_, by norm_num⟩
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  constructor <;> (field_simp [hne]; ring)

private lemma no_int_sq_add_sq_eq_24 (d : ℕ) :
    ∀ a b : ℤ, 0 < d → a ^ 2 + b ^ 2 ≠ 24 * (d : ℤ) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hd heq
    have hmod3 : ∀ x : ℤ, (x ^ 2) % 3 = 0 ∨ (x ^ 2) % 3 = 1 := by
      intro x
      have hr0 : 0 ≤ x % 3 := Int.emod_nonneg x (by norm_num)
      have hr3 : x % 3 < 3 := Int.emod_lt_of_pos x (by norm_num)
      have hsq : x ^ 2 % 3 = ((x % 3) * (x % 3)) % 3 := by rw [sq, Int.mul_emod]
      rw [hsq]
      interval_cases (x % 3) <;> norm_num
    have h3ab : (a ^ 2 + b ^ 2) % 3 = 0 := by
      rw [heq]
      have : 24 * (d : ℤ) ^ 2 = 3 * (8 * (d : ℤ) ^ 2) := by ring
      rw [this]; omega
    have ha_m := hmod3 a
    have hb_m := hmod3 b
    have ha0 : a ^ 2 % 3 = 0 := by omega
    have hb0 : b ^ 2 % 3 = 0 := by omega
    have h3a : (3 : ℤ) ∣ a := by
      have h1 : (3 : ℤ) ∣ a ^ 2 := Int.dvd_of_emod_eq_zero ha0
      have h2 : 3 ∣ a.natAbs ^ 2 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
      rcases (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h2 with ⟨t, ht⟩
      rcases Int.natAbs_eq a with hpos | hneg
      · exact ⟨(t : ℤ), by rw [hpos, ht]; push_cast; ring⟩
      · exact ⟨-(t : ℤ), by rw [hneg, ht]; push_cast; ring⟩
    have h3b : (3 : ℤ) ∣ b := by
      have h1 : (3 : ℤ) ∣ b ^ 2 := Int.dvd_of_emod_eq_zero hb0
      have h2 : 3 ∣ b.natAbs ^ 2 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
      rcases (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h2 with ⟨t, ht⟩
      rcases Int.natAbs_eq b with hpos | hneg
      · exact ⟨(t : ℤ), by rw [hpos, ht]; push_cast; ring⟩
      · exact ⟨-(t : ℤ), by rw [hneg, ht]; push_cast; ring⟩
    rcases h3a with ⟨a', rfl⟩
    rcases h3b with ⟨b', rfl⟩
    have h3d2 : 3 ∣ d ^ 2 := by
      have h9 : 9 * (a' ^ 2 + b' ^ 2) = 24 * (d : ℤ) ^ 2 := by linear_combination heq
      have h3z : (3 : ℤ) ∣ 8 * (d : ℤ) ^ 2 := ⟨a' ^ 2 + b' ^ 2, by linarith⟩
      rcases h3z with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by nlinarith [sq_nonneg (d : ℤ)]
      have h3n : 3 ∣ 8 * d ^ 2 := by
        refine ⟨k.toNat, ?_⟩
        zify; rw [Int.toNat_of_nonneg hk0]; exact hk
      exact (by decide : Nat.Coprime 3 8).dvd_of_dvd_mul_left h3n
    rcases (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3d2 with ⟨d', rfl⟩
    have hd'_pos : 0 < d' := by omega
    have hd'_lt : d' < 3 * d' := by omega
    have heq' : a' ^ 2 + b' ^ 2 = 24 * (d' : ℤ) ^ 2 := by
      push_cast at heq
      have h9 : 9 * (a' ^ 2 + b' ^ 2) = 9 * (24 * (d' : ℤ) ^ 2) := by linear_combination heq
      linarith
    exact ih d' hd'_lt a' b' hd'_pos heq'

/-- **karaji-fakhri-ch14-10x-minus-x2-minus-1** (Ch. XIV *istiqrāʾ*, Woepcke 1853 p. 74).
Al-Karajī's first example of an unsolvable quadratic expression: `10x - (x² + 1)` cannot be made
a rational square (since `(x - 5)² + y² = 24` has no rational solution modulo 3). -/
def KarajiCh14Impossible1 : Prop :=
  ¬ ∃ x y : ℚ, 10 * x - (x ^ 2 + 1) = y ^ 2

theorem KarajiCh14Impossible1_true : KarajiCh14Impossible1 := by
  rintro ⟨x, y, heq⟩
  have hsum : (x - 5) ^ 2 + y ^ 2 = 24 := by linarith
  set u : ℚ := x - 5
  set d : ℕ := u.den * y.den
  have hd_pos : 0 < d := by have := u.pos; have := y.pos; positivity
  set a : ℤ := u.num * (y.den : ℤ)
  set b : ℤ := y.num * (u.den : ℤ)
  have ha_q : (a : ℚ) = u * (d : ℚ) := by
    dsimp only [a, d]; push_cast
    rw [← rat_mul_den_eq_num u]; ring
  have hb_q : (b : ℚ) = y * (d : ℚ) := by
    dsimp only [b, d]; push_cast
    rw [← rat_mul_den_eq_num y]; ring
  have hint : a ^ 2 + b ^ 2 = 24 * (d : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha_q, hb_q]
    linear_combination (d : ℚ) ^ 2 * hsum
  exact no_int_sq_add_sq_eq_24 d a b hd_pos hint

private lemma no_int_sq_sub_two_sq_eq_5 (d : ℕ) :
    ∀ a b : ℤ, 0 < d → a ^ 2 - 2 * b ^ 2 ≠ 5 * (d : ℤ) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a b hd heq
    have hmod5 : ∀ x : ℤ, (x ^ 2) % 5 = 0 ∨ (x ^ 2) % 5 = 1 ∨ (x ^ 2) % 5 = 4 := by
      intro x
      have hr0 : 0 ≤ x % 5 := Int.emod_nonneg x (by norm_num)
      have hr5 : x % 5 < 5 := Int.emod_lt_of_pos x (by norm_num)
      have hsq : x ^ 2 % 5 = ((x % 5) * (x % 5)) % 5 := by rw [sq, Int.mul_emod]
      rw [hsq]
      interval_cases (x % 5) <;> norm_num
    have h5ab : (a ^ 2 - 2 * b ^ 2) % 5 = 0 := by
      rw [heq]; omega
    have ha_m := hmod5 a
    have hb_m := hmod5 b
    have ha0 : a ^ 2 % 5 = 0 := by omega
    have hb0 : b ^ 2 % 5 = 0 := by omega
    have h5a : (5 : ℤ) ∣ a := by
      have h1 : (5 : ℤ) ∣ a ^ 2 := Int.dvd_of_emod_eq_zero ha0
      have h2 : 5 ∣ a.natAbs ^ 2 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
      rcases (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h2 with ⟨t, ht⟩
      rcases Int.natAbs_eq a with hpos | hneg
      · exact ⟨(t : ℤ), by rw [hpos, ht]; push_cast; ring⟩
      · exact ⟨-(t : ℤ), by rw [hneg, ht]; push_cast; ring⟩
    have h5b : (5 : ℤ) ∣ b := by
      have h1 : (5 : ℤ) ∣ b ^ 2 := Int.dvd_of_emod_eq_zero hb0
      have h2 : 5 ∣ b.natAbs ^ 2 := by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h1
      rcases (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h2 with ⟨t, ht⟩
      rcases Int.natAbs_eq b with hpos | hneg
      · exact ⟨(t : ℤ), by rw [hpos, ht]; push_cast; ring⟩
      · exact ⟨-(t : ℤ), by rw [hneg, ht]; push_cast; ring⟩
    rcases h5a with ⟨a', rfl⟩
    rcases h5b with ⟨b', rfl⟩
    have h5d2 : 5 ∣ d ^ 2 := by
      have h25 : 25 * (a' ^ 2 - 2 * b' ^ 2) = 5 * (d : ℤ) ^ 2 := by linear_combination heq
      have h5z : (5 : ℤ) ∣ (d : ℤ) ^ 2 := ⟨a' ^ 2 - 2 * b' ^ 2, by linarith⟩
      rcases h5z with ⟨k, hk⟩
      have hk0 : 0 ≤ k := by nlinarith [sq_nonneg (d : ℤ)]
      refine ⟨k.toNat, ?_⟩
      zify; rw [Int.toNat_of_nonneg hk0]; exact hk
    rcases (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5d2 with ⟨d', rfl⟩
    have hd'_pos : 0 < d' := by omega
    have hd'_lt : d' < 5 * d' := by omega
    have heq' : a' ^ 2 - 2 * b' ^ 2 = 5 * (d' : ℤ) ^ 2 := by
      push_cast at heq
      have h25 : 25 * (a' ^ 2 - 2 * b' ^ 2) = 25 * (5 * (d' : ℤ) ^ 2) := by linear_combination heq
      linarith
    exact ih d' hd'_lt a' b' hd'_pos heq'

/-- **karaji-fakhri-ch14-2x2-plus-10x-plus-10** (Ch. XIV *istiqrāʾ*, Woepcke 1853 p. 74; Saidan 1986 p. 168).
Al-Karajī's second example of an unsolvable quadratic expression: `2x² + 10x + 10` cannot be made
a rational square (since `(2x + 5)² - 2y² = 5` has no rational solution modulo 5). -/
def KarajiCh14Impossible2 : Prop :=
  ¬ ∃ x y : ℚ, 2 * x ^ 2 + 10 * x + 10 = y ^ 2

theorem KarajiCh14Impossible2_true : KarajiCh14Impossible2 := by
  rintro ⟨x, y, heq⟩
  have hrel : (2 * x + 5) ^ 2 - 2 * y ^ 2 = 5 := by linarith
  set u : ℚ := 2 * x + 5
  set d : ℕ := u.den * y.den
  have hd_pos : 0 < d := by have := u.pos; have := y.pos; positivity
  set a : ℤ := u.num * (y.den : ℤ)
  set b : ℤ := y.num * (u.den : ℤ)
  have ha_q : (a : ℚ) = u * (d : ℚ) := by
    dsimp only [a, d]; push_cast
    rw [← rat_mul_den_eq_num u]; ring
  have hb_q : (b : ℚ) = y * (d : ℚ) := by
    dsimp only [b, d]; push_cast
    rw [← rat_mul_den_eq_num y]; ring
  have hint : a ^ 2 - 2 * b ^ 2 = 5 * (d : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha_q, hb_q]
    linear_combination (d : ℚ) ^ 2 * hrel
  exact no_int_sq_sub_two_sq_eq_5 d a b hd_pos hint

/-- **karaji-fakhri-ch14-10x-minus-x2-minus-5** (Ch. XIV *istiqrāʾ*, Woepcke 1853 p. 74; Saidan 1986 p. 168).
Al-Karajī's **false** claim that `10x - x² - 5` cannot be made a rational square: disproved by
`x = 3` (and `x = 7`), where `10·3 - 3² - 5 = 16 = 4²`. -/
def KarajiCh14Claim3 : Prop :=
  ¬ ∃ x y : ℚ, 10 * x - x ^ 2 - 5 = y ^ 2

theorem KarajiCh14Claim3_false : ¬ KarajiCh14Claim3 :=
  fun h => h ⟨3, 4, by norm_num⟩

/-- **karaji-fakhri-ch15-rationalize-3-plus-sqrt5** (Ch. XV, Woepcke 1853 p. 74; Saidan 1986 p. 168).
Rationalizing the coefficient `3 + √5` to unity: `x · (3 + √5) = 1 ↔ x = (3 - √5) / 4`. -/
def KarajiCh15Rationalize : Prop :=
  ∀ x : ℝ, x * (3 + Real.sqrt 5) = 1 ↔ x = (3 - Real.sqrt 5) / 4

theorem KarajiCh15Rationalize_true : KarajiCh15Rationalize := by
  intro x
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have hmul : x * (3 + Real.sqrt 5) * (3 - Real.sqrt 5) = 1 * (3 - Real.sqrt 5) := by rw [h]
    have h4 : 4 * x = 3 - Real.sqrt 5 := by linear_combination hmul + x * hsq
    linarith
  · intro h
    rw [h]
    linear_combination -hsq / 4

/-- **karaji-fakhri-sec1-prob09-10** (Section I, Problems 9–10, Woepcke 1853 p. 76).
Linear fraction problems: `(x - x/3) + (x - x/3)/4 = 10 ↔ x = 12` and
`(x + x/11) - ((x + x/11)/3 + (x + x/11)/4) = 10 ↔ x = 22`. -/
def KarajiSec1Prob09_10 : Prop :=
  (∀ x : ℚ, (x - x / 3) + (x - x / 3) / 4 = 10 ↔ x = 12) ∧
  (∀ x : ℚ, (x + x / 11) - ((x + x / 11) / 3 + (x + x / 11) / 4) = 10 ↔ x = 22)

theorem KarajiSec1Prob09_10_true : KarajiSec1Prob09_10 := by
  constructor <;> (intro x; constructor <;> (intro h; linarith))

/-- **karaji-fakhri-sec3-prob29-30** (Section III, Problems 29–30, Woepcke 1853 p. 98).
Symmetric linear systems (cf. Diophantus I.18, I.20):
(29) `x+y = z+20, y+z = x+30, z+x = y+40 ↔ (x, y, z) = (30, 25, 35)`;
(30) `x+y+z = t+20, y+z+t = x+30, z+t+x = y+40, t+x+y = z+50 ↔ (x, y, z, t) = (20, 15, 10, 25)`. -/
def KarajiSec3Prob29_30 : Prop :=
  (∀ x y z : ℚ,
    (x + y = z + 20 ∧ y + z = x + 30 ∧ z + x = y + 40) ↔ (x = 30 ∧ y = 25 ∧ z = 35)) ∧
  (∀ x y z t : ℚ,
    (x + y + z = t + 20 ∧ y + z + t = x + 30 ∧ z + t + x = y + 40 ∧ t + x + y = z + 50) ↔
      (x = 20 ∧ y = 15 ∧ z = 10 ∧ t = 25))

theorem KarajiSec3Prob29_30_true : KarajiSec3Prob29_30 := by
  constructor
  · intro x y z
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩; norm_num
  · intro x y z t
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num

/-- **karaji-fakhri-sec4-prob31-32-34** (Section IV, Problems 31, 32, 34, Woepcke 1853 p. 113).
Diophantine quadratic systems:
(31) `x + 10 = y², x + 20 = z²` solved by `x = 10 + 1/4, y = 9/2, z = 11/2`;
(32) `10x - 8 - x² = y²` solved by `(x, y) ∈ {(6, 4), (4, 4), (9, 1), (1, 1)}`;
(34) `x² + x = y², x² + 1 = z²` solved by `x = 9/40, y = 21/40, z = 41/40`. -/
def KarajiSec4Prob31_32_34 : Prop :=
  (∃ x y z : ℚ, 0 < x ∧ x + 10 = y ^ 2 ∧ x + 20 = z ^ 2) ∧
  ((10 * (6 : ℚ) - 8 - 6 ^ 2 = 4 ^ 2) ∧ (10 * (4 : ℚ) - 8 - 4 ^ 2 = 4 ^ 2) ∧
   (10 * (9 : ℚ) - 8 - 9 ^ 2 = 1 ^ 2) ∧ (10 * (1 : ℚ) - 8 - 1 ^ 2 = 1 ^ 2)) ∧
  (∃ x y z : ℚ, 0 < x ∧ x ^ 2 + x = y ^ 2 ∧ x ^ 2 + 1 = z ^ 2)

theorem KarajiSec4Prob31_32_34_true : KarajiSec4Prob31_32_34 := by
  refine ⟨⟨41 / 4, 9 / 2, 11 / 2, by norm_num, by norm_num, by norm_num⟩,
    by norm_num,
    ⟨9 / 40, 21 / 40, 41 / 40, by norm_num, by norm_num, by norm_num⟩⟩

/-- **karaji-fakhri-sec5-prob21-22** (Section V, Problems 21–22, Woepcke 1853 p. 130).
Higher-degree Diophantine problems:
(21) `x⁴ + y⁴ = z³` solved by `(27/17, 54/17, 81/17)`;
(22) `x⁴ - y⁴ = z³` solved by `(18/5, 9/5, 27/5)`. -/
def KarajiSec5Prob21_22 : Prop :=
  (∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 + y ^ 4 = z ^ 3) ∧
  (∃ x y z : ℚ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 4 - y ^ 4 = z ^ 3)

theorem KarajiSec5Prob21_22_true : KarajiSec5Prob21_22 :=
  ⟨⟨27 / 17, 54 / 17, 81 / 17, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨18 / 5, 9 / 5, 27 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩


/-! ==========================================================================
## 2. Abū Kāmil Shujāʿ ibn Aslam, *Kitāb fī al-jabr* (c. 880–920 CE)
========================================================================== -/

/-- **abu-kamil-direct-square-type1** (Karpinski 1914 pp. 40–42, Paris MS fol. 71v–73r).
Abū Kāmil's direct formula for the square `x²` in `x² + bx = n`:
`x² = n + b²/2 - √(n·b² + b⁴/4)`, with worked example `x² + 10x = 39 ⇒ x² = 89 - 80 = 9`. -/
def AbuKamilDirectSquareType1 : Prop :=
  (∀ b n x : ℝ, 0 < b → 0 < n → 0 < x → x ^ 2 + b * x = n →
    x ^ 2 = n + b ^ 2 / 2 - Real.sqrt (n * b ^ 2 + b ^ 4 / 4)) ∧
  ((39 : ℝ) + 10 ^ 2 / 2 - Real.sqrt (39 * 10 ^ 2 + 10 ^ 4 / 4) = 9)

theorem AbuKamilDirectSquareType1_true : AbuKamilDirectSquareType1 := by
  refine ⟨?_, ?_⟩
  · intro b n x hb _ hx h
    have hsq : (b * x + b ^ 2 / 2) ^ 2 = n * b ^ 2 + b ^ 4 / 4 := by linear_combination b ^ 2 * h
    have hrt : Real.sqrt (n * b ^ 2 + b ^ 4 / 4) = b * x + b ^ 2 / 2 := by
      rw [← hsq, Real.sqrt_sq (by positivity)]
    linarith
  · have h1 : (39 : ℝ) * 10 ^ 2 + 10 ^ 4 / 4 = 80 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **abu-kamil-direct-square-type2** (Karpinski 1914 pp. 42–43, Paris MS fol. 73r–74r).
Abū Kāmil's direct formula for `x²` in `x² + n = bx`:
`x² = b²/2 - n - √(b⁴/4 - n·b²)` or `x² = b²/2 - n + √(b⁴/4 - n·b²)`, with worked example
`x² + 21 = 10x ⇒ x² ∈ {9, 49}`. -/
def AbuKamilDirectSquareType2 : Prop :=
  (∀ b n x : ℝ, 0 < b → 0 < n → x ^ 2 + n = b * x →
    x ^ 2 = b ^ 2 / 2 - n - Real.sqrt (b ^ 4 / 4 - n * b ^ 2) ∨
    x ^ 2 = b ^ 2 / 2 - n + Real.sqrt (b ^ 4 / 4 - n * b ^ 2)) ∧
  ((10 : ℝ) ^ 2 / 2 - 21 - Real.sqrt (10 ^ 4 / 4 - 21 * 10 ^ 2) = 9 ∧
   (10 : ℝ) ^ 2 / 2 - 21 + Real.sqrt (10 ^ 4 / 4 - 21 * 10 ^ 2) = 49)

theorem AbuKamilDirectSquareType2_true : AbuKamilDirectSquareType2 := by
  refine ⟨?_, ?_⟩
  · intro b n x hb _ h
    have hnn : 0 ≤ b ^ 4 / 4 - n * b ^ 2 := by
      have h1 : (b * x - b ^ 2 / 2) ^ 2 = b ^ 4 / 4 - n * b ^ 2 := by linear_combination b ^ 2 * h
      rw [← h1]
      exact sq_nonneg _
    have hrt : (Real.sqrt (b ^ 4 / 4 - n * b ^ 2)) ^ 2 = b ^ 4 / 4 - n * b ^ 2 := Real.sq_sqrt hnn
    have hfac :
        (b * x - b ^ 2 / 2 - Real.sqrt (b ^ 4 / 4 - n * b ^ 2)) *
          (b * x - b ^ 2 / 2 + Real.sqrt (b ^ 4 / 4 - n * b ^ 2)) = 0 := by
      linear_combination b ^ 2 * h - hrt
    rcases mul_eq_zero.mp hfac with h1 | h2
    · right; linarith
    · left; linarith
  · have h1 : (10 : ℝ) ^ 4 / 4 - 21 * 10 ^ 2 = 20 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **abu-kamil-direct-square-type3** (Karpinski 1914 p. 44, Paris MS fol. 75r).
Abū Kāmil's direct formula for `x²` in `bx + n = x²`:
`x² = b²/2 + n + √(b⁴/4 + n·b²)`, with worked example `3x + 4 = x² ⇒ x² = 16`. -/
def AbuKamilDirectSquareType3 : Prop :=
  (∀ b n x : ℝ, 0 < b → 0 < n → 0 < x → b * x + n = x ^ 2 →
    x ^ 2 = b ^ 2 / 2 + n + Real.sqrt (b ^ 4 / 4 + n * b ^ 2)) ∧
  ((3 : ℝ) ^ 2 / 2 + 4 + Real.sqrt (3 ^ 4 / 4 + 4 * 3 ^ 2) = 16)

theorem AbuKamilDirectSquareType3_true : AbuKamilDirectSquareType3 := by
  refine ⟨?_, ?_⟩
  · intro b n x hb hn hx h
    have hnn : 0 ≤ b ^ 4 / 4 + n * b ^ 2 := by positivity
    have hrt : (Real.sqrt (b ^ 4 / 4 + n * b ^ 2)) ^ 2 = b ^ 4 / 4 + n * b ^ 2 := Real.sq_sqrt hnn
    have hs_nn : 0 ≤ Real.sqrt (b ^ 4 / 4 + n * b ^ 2) := Real.sqrt_nonneg _
    have hnb2 : 0 < n * b ^ 2 := by positivity
    have hb2_nn : 0 ≤ b ^ 2 / 2 := by positivity
    have hs_diff :
        (Real.sqrt (b ^ 4 / 4 + n * b ^ 2) - b ^ 2 / 2) *
          (Real.sqrt (b ^ 4 / 4 + n * b ^ 2) + b ^ 2 / 2) = n * b ^ 2 := by
      linear_combination hrt
    have hs_gt : b ^ 2 / 2 < Real.sqrt (b ^ 4 / 4 + n * b ^ 2) := by nlinarith
    have hfac :
        (b * x - b ^ 2 / 2 - Real.sqrt (b ^ 4 / 4 + n * b ^ 2)) *
          (b * x - b ^ 2 / 2 + Real.sqrt (b ^ 4 / 4 + n * b ^ 2)) = 0 := by
      linear_combination -b ^ 2 * h - hrt
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exfalso; nlinarith
  · have h1 : (3 : ℝ) ^ 4 / 4 + 4 * 3 ^ 2 = (15 / 2) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **abu-kamil-radical-sum-diff** (Karpinski 1914 p. 45).
Abū Kāmil's general addition and subtraction identities for square roots:
`√a + √b = √(a + b + 2√(ab))` and `√a - √b = √(a + b - 2√(ab))` (for `0 ≤ b ≤ a`), with his
worked examples `√18 - √8 = √2`, `√10 + √2 = √(12 + 2√20)`, and `√10 - √2 = √(12 - 2√20)`. -/
def AbuKamilRadicalSumDiff : Prop :=
  (∀ a b : ℝ, 0 ≤ b → b ≤ a →
    Real.sqrt a + Real.sqrt b = Real.sqrt (a + b + 2 * Real.sqrt (a * b)) ∧
    Real.sqrt a - Real.sqrt b = Real.sqrt (a + b - 2 * Real.sqrt (a * b))) ∧
  (Real.sqrt 18 - Real.sqrt 8 = Real.sqrt 2) ∧
  (Real.sqrt 10 + Real.sqrt 2 = Real.sqrt (12 + 2 * Real.sqrt 20) ∧
   Real.sqrt 10 - Real.sqrt 2 = Real.sqrt (12 - 2 * Real.sqrt 20))

theorem AbuKamilRadicalSumDiff_true : AbuKamilRadicalSumDiff := by
  have hgen : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      Real.sqrt a + Real.sqrt b = Real.sqrt (a + b + 2 * Real.sqrt (a * b)) ∧
      Real.sqrt a - Real.sqrt b = Real.sqrt (a + b - 2 * Real.sqrt (a * b)) := by
    intro a b hb hba
    have ha : 0 ≤ a := le_trans hb hba
    have hmul : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := (Real.sqrt_mul ha b).symm
    have hsq_add : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt (a * b) := by
      have ha2 := Real.sq_sqrt ha
      have hb2 := Real.sq_sqrt hb
      linear_combination ha2 + hb2 + 2 * hmul
    have hsq_sub : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
      have ha2 := Real.sq_sqrt ha
      have hb2 := Real.sq_sqrt hb
      linear_combination ha2 + hb2 - 2 * hmul
    have hle : Real.sqrt b ≤ Real.sqrt a := Real.sqrt_le_sqrt hba
    constructor
    · rw [← hsq_add, Real.sqrt_sq (by positivity)]
    · rw [← hsq_sub, Real.sqrt_sq (by linarith)]
  refine ⟨hgen, ?_, ?_⟩
  · have h := (hgen 18 8 (by norm_num) (by norm_num)).2
    have h144 : Real.sqrt ((18 : ℝ) * 8) = 12 := by
      rw [show (18 : ℝ) * 8 = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h, h144]
    norm_num
  · have h := hgen 10 2 (by norm_num) (by norm_num)
    norm_num at h
    exact h

/-- **abu-kamil-div10-square-1-5-product** (Karpinski 1914 p. 45).
First problem of Abū Kāmil's problem collection: divide 10 into two parts so that the square of
one equals `1.5` times the product of the two parts (`x² = (3/2)·x(10 - x) ↔ x = 6`). -/
def AbuKamilDiv10Square15Prod : Prop :=
  ∀ x : ℚ, 0 < x → x < 10 → (x ^ 2 = (3 / 2) * (x * (10 - x)) ↔ x = 6)

theorem AbuKamilDiv10Square15Prod_true : AbuKamilDiv10Square15Prod := by
  intro x hx _
  constructor
  · intro h
    have hfac : x * (x - 6) = 0 := by linear_combination (2 / 5 : ℚ) * h
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  · intro h; rw [h]; norm_num

/-- **abu-kamil-50-among-men** (Karpinski 1914 p. 46, Paris MS fol. 81r).
Distribute 50 dirhams equally among `x` men, then add 3 men and distribute 50 equally again;
each man receives `3 + 1/2 + 1/4 = 15/4` dirhams less (`50/x - 50/(x+3) = 15/4 ↔ x = 5`). -/
def AbuKamil50AmongMen : Prop :=
  ∀ x : ℚ, 0 < x → (50 / x - 50 / (x + 3) = 3 + 1 / 2 + 1 / 4 ↔ x = 5)

theorem AbuKamil50AmongMen_true : AbuKamil50AmongMen := by
  intro x hx
  have hx3 : x + 3 ≠ 0 := by linarith
  constructor
  · intro h
    have hrhs : (3 : ℚ) + 1 / 2 + 1 / 4 = 15 / 4 := by norm_num
    rw [hrhs] at h
    have hclear : 4 * (50 * (x + 3) - 50 * x) = 15 * (x * (x + 3)) := by
      have hmul : (50 / x - 50 / (x + 3)) * (4 * x * (x + 3)) = (15 / 4) * (4 * x * (x + 3)) := by
        rw [h]
      have hl : (50 / x - 50 / (x + 3)) * (4 * x * (x + 3)) = 4 * (50 * (x + 3) - 50 * x) := by
        field_simp [hx.ne', hx3]
      have hr : (15 / 4 : ℚ) * (4 * x * (x + 3)) = 15 * (x * (x + 3)) := by ring
      linarith
    have hfac : (x - 5) * (x + 8) = 0 := by linear_combination -hclear / 15
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  · intro h; rw [h]; norm_num

/-- **abu-kamil-quantity-third-minus-2** (Karpinski 1914 p. 46).
Find a positive quantity `x` such that subtracting one-third of itself and 2, then squaring the
remainder, gives `x + 24` (`(x - x/3 - 2)² = x + 24 ↔ x = 12`). -/
def AbuKamilQuantityThirdMinus2 : Prop :=
  ∀ x : ℚ, 0 < x → ((x - x / 3 - 2) ^ 2 = x + 24 ↔ x = 12)

theorem AbuKamilQuantityThirdMinus2_true : AbuKamilQuantityThirdMinus2 := by
  intro x hx
  constructor
  · intro h
    have hfac : (x - 12) * (4 * x + 15) = 0 := by linear_combination 9 * h
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
  · intro h; rw [h]; norm_num

/-- **abu-kamil-div10-quotients-sqrt5** (Karpinski 1914 p. 47).
Divide 10 into two parts so the sum of their reciprocal quotients equals `√5`:
`x = 5 - √(225 - √50000) = 15 - √125` satisfies `0 < x < 10` and `x/(10-x) + (10-x)/x = √5`,
with the nested-radical denesting `√(225 - √50000) = √125 - 10`. -/
def AbuKamilDiv10QuotientsSqrt5 : Prop :=
  let r := Real.sqrt (225 - Real.sqrt 50000)
  let x := 5 - r
  r = Real.sqrt 125 - 10 ∧
  0 < x ∧ x < 10 ∧
  x / (10 - x) + (10 - x) / x = Real.sqrt 5

theorem AbuKamilDiv10QuotientsSqrt5_true : AbuKamilDiv10QuotientsSqrt5 := by
  unfold AbuKamilDiv10QuotientsSqrt5
  dsimp only
  have hs5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_nn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs125_eq : Real.sqrt 125 = 5 * Real.sqrt 5 := by
    rw [show (125 : ℝ) = (5 * Real.sqrt 5) ^ 2 by linear_combination -25 * hs5,
      Real.sqrt_sq (by positivity)]
  have hs50000_eq : Real.sqrt 50000 = 100 * Real.sqrt 5 := by
    rw [show (50000 : ℝ) = (100 * Real.sqrt 5) ^ 2 by linear_combination -10000 * hs5,
      Real.sqrt_sq (by positivity)]
  have hdenest : Real.sqrt (225 - Real.sqrt 50000) = Real.sqrt 125 - 10 := by
    rw [hs50000_eq, hs125_eq]
    have hsq : 225 - 100 * Real.sqrt 5 = (5 * Real.sqrt 5 - 10) ^ 2 := by
      linear_combination -25 * hs5
    rw [hsq, Real.sqrt_sq (by nlinarith)]
  refine ⟨hdenest, ?_, ?_, ?_⟩
  · rw [hdenest, hs125_eq]; nlinarith
  · rw [hdenest, hs125_eq]; nlinarith
  · rw [hdenest, hs125_eq]
    have hx_ne : 5 - (5 * Real.sqrt 5 - 10) ≠ 0 := by nlinarith
    have h10x_ne : 10 - (5 - (5 * Real.sqrt 5 - 10)) ≠ 0 := by nlinarith
    field_simp [hx_ne, h10x_ne]
    linear_combination (25 * Real.sqrt 5 - 50) * hs5

/-- **abu-kamil-binomial-sqrt3-sqrt2** (Karpinski 1914 p. 47).
Solve `(x + √3)(x + √2) = 20` for `x > 0`: Abū Kāmil's exact radical formula
`x = √(21 + 1/4 + √(1 + 1/2) - √6) - √(3/4) - √(1/2)` satisfies `(x + √3)(x + √2) = 20`
(correcting Fibonacci's arithmetic slip in *Liber Abaci* p. 445). -/
def AbuKamilBinomialSqrt3Sqrt2 : Prop :=
  let x := Real.sqrt (21 + 1 / 4 + Real.sqrt (1 + 1 / 2) - Real.sqrt 6) -
    Real.sqrt (3 / 4) - Real.sqrt (1 / 2)
  0 < x ∧ (x + Real.sqrt 3) * (x + Real.sqrt 2) = 20

theorem AbuKamilBinomialSqrt3Sqrt2_true : AbuKamilBinomialSqrt3Sqrt2 := by
  unfold AbuKamilBinomialSqrt3Sqrt2
  dsimp only
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs6_nn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hs23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [show (3 / 4 : ℝ) = (Real.sqrt 3 / 2) ^ 2 by nlinarith, Real.sqrt_sq (by positivity)]
  have h12 : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by nlinarith, Real.sqrt_sq (by positivity)]
  have h32 : Real.sqrt (1 + 1 / 2 : ℝ) = Real.sqrt 6 / 2 := by
    rw [show (1 + 1 / 2 : ℝ) = (Real.sqrt 6 / 2) ^ 2 by nlinarith, Real.sqrt_sq (by positivity)]
  set R := Real.sqrt (21 + 1 / 4 + Real.sqrt (1 + 1 / 2) - Real.sqrt 6)
  have hR_arg : 21 + 1 / 4 + Real.sqrt (1 + 1 / 2) - Real.sqrt 6 = 85 / 4 - Real.sqrt 6 / 2 := by
    rw [h32]; ring
  have hR_nn : 0 ≤ 85 / 4 - Real.sqrt 6 / 2 := by nlinarith
  have hR_sq : R ^ 2 = 85 / 4 - Real.sqrt 6 / 2 := by
    dsimp only [R]; rw [hR_arg, Real.sq_sqrt hR_nn]
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  rw [h34, h12]
  constructor
  · have hs2_lt : Real.sqrt 2 < 2 := by nlinarith
    have hs3_lt : Real.sqrt 3 < 2 := by nlinarith
    have hs6_lt : Real.sqrt 6 < 3 := by nlinarith
    have hR_gt : 2 < R := by nlinarith
    linarith
  · linear_combination hR_sq - hs3 / 4 - hs2 / 4 + hs23 / 2

/-- **abu-kamil-div10-two-roots-equal** (Karpinski 1914 p. 47, Paris MS fol. 91r).
Divide 10 into two positive parts `u > v` such that `u - 2√u = v + 2√v`: the unique solution is
`u = 9, v = 1` (with Abū Kāmil's quartic `16x⁴ = 256x² ⇒ x = 4` for `x = √u + √v`). -/
def AbuKamilDiv10TwoRootsEqual : Prop :=
  (∀ u v : ℝ, 0 < v → v < u → u + v = 10 →
    (u - 2 * Real.sqrt u = v + 2 * Real.sqrt v ↔ u = 9 ∧ v = 1)) ∧
  (∀ x : ℝ, 0 < x → (16 * x ^ 4 = 256 * x ^ 2 ↔ x = 4))

theorem AbuKamilDiv10TwoRootsEqual_true : AbuKamilDiv10TwoRootsEqual := by
  refine ⟨?_, ?_⟩
  · intro u v hv hvu huv
    have hu : 0 < u := lt_trans hv hvu
    have hsu2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu.le
    have hsv2 : (Real.sqrt v) ^ 2 = v := Real.sq_sqrt hv.le
    have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    constructor
    · intro h
      have hfac : (Real.sqrt u - Real.sqrt v - 2) * (Real.sqrt u + Real.sqrt v) = 0 := by
        linear_combination hsu2 - hsv2 + h
      have hdiff : Real.sqrt u - Real.sqrt v = 2 := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · linarith
        · linarith
      have hprod : Real.sqrt u * Real.sqrt v = 3 := by
        linear_combination (hsu2 + hsv2 + huv - (Real.sqrt u - Real.sqrt v + 2) * hdiff) / 2
      have huv9 : u * v = 9 := by
        have hsq : (Real.sqrt u * Real.sqrt v) ^ 2 = u * v := by rw [mul_pow, hsu2, hsv2]
        nlinarith [hprod]
      have hquad : (u - 9) * (u - 1) = 0 := by linear_combination u * huv - huv9
      rcases mul_eq_zero.mp hquad with hu9 | hu1
      · exact ⟨by linarith, by linarith⟩
      · exfalso; linarith
    · rintro ⟨rfl, rfl⟩
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
      norm_num
  · intro x hx
    constructor
    · intro h
      have hfac : 16 * x ^ 2 * (x - 4) * (x + 4) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · exfalso; nlinarith
        · linarith
      · exfalso; linarith
    · intro h; rw [h]; norm_num

/-- **abu-kamil-equilateral-area-plus-altitude** (Karpinski 1914 p. 48, Pentagon & Decagon Probs. 12–13).
(Prob. 12) An equilateral triangle whose area `h²/√3` plus altitude `h` equals 10 has unique
positive altitude `h = √(10√3 + 3/4) - √3/2`;
(Prob. 13) `x² + 75 = 75x` has two positive roots `(75 ± √5325)/2`. -/
def AbuKamilEquilateralAreaPlusAltitude : Prop :=
  (∀ h : ℝ, 0 < h →
    (h ^ 2 / Real.sqrt 3 + h = 10 ↔ h = Real.sqrt (10 * Real.sqrt 3 + 3 / 4) - Real.sqrt 3 / 2)) ∧
  (∀ x : ℝ, x ^ 2 + 75 = 75 * x ↔
    x = (75 - Real.sqrt 5325) / 2 ∨ x = (75 + Real.sqrt 5325) / 2)

theorem AbuKamilEquilateralAreaPlusAltitude_true : AbuKamilEquilateralAreaPlusAltitude := by
  refine ⟨?_, ?_⟩
  · intro h hh
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hnn : 0 ≤ 10 * Real.sqrt 3 + 3 / 4 := by positivity
    have hR : (Real.sqrt (10 * Real.sqrt 3 + 3 / 4)) ^ 2 = 10 * Real.sqrt 3 + 3 / 4 :=
      Real.sq_sqrt hnn
    constructor
    · intro heq
      have hclear : h ^ 2 + Real.sqrt 3 * h = 10 * Real.sqrt 3 := by
        have hmul : (h ^ 2 / Real.sqrt 3 + h) * Real.sqrt 3 = 10 * Real.sqrt 3 := by rw [heq]
        have hl : (h ^ 2 / Real.sqrt 3 + h) * Real.sqrt 3 = h ^ 2 + Real.sqrt 3 * h := by
          field_simp [hs3_pos.ne']
        linarith
      have hsq : (h + Real.sqrt 3 / 2) ^ 2 = 10 * Real.sqrt 3 + 3 / 4 := by
        linear_combination hclear + hs3 / 4
      have hrt : Real.sqrt (10 * Real.sqrt 3 + 3 / 4) = h + Real.sqrt 3 / 2 := by
        rw [← hsq, Real.sqrt_sq (by positivity)]
      linarith
    · intro heq
      have hclear : h ^ 2 + h * Real.sqrt 3 = 10 * Real.sqrt 3 := by
        rw [heq]; linear_combination hR - hs3 / 4
      calc h ^ 2 / Real.sqrt 3 + h
          = (h ^ 2 + h * Real.sqrt 3) / Real.sqrt 3 := by field_simp [hs3_pos.ne']
        _ = (10 * Real.sqrt 3) / Real.sqrt 3 := by rw [hclear]
        _ = 10 := mul_div_cancel_right₀ 10 hs3_pos.ne'
  · intro x
    have hs : (Real.sqrt 5325) ^ 2 = 5325 := Real.sq_sqrt (by norm_num)
    constructor
    · intro h
      have hfac :
          (x - (75 - Real.sqrt 5325) / 2) * (x - (75 + Real.sqrt 5325) / 2) = 0 := by
        linear_combination h - hs / 4
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> linear_combination hs / 4


/-! ==========================================================================
## 3. Omar Khayyām, *Risāla fī al-barāhīn ʿalā masāʾil al-jabr* (c. 1070–1079 CE)
========================================================================== -/

/-- **khayyam-classification-25-types-14-cubics** (Woepcke 1851, Arabic pp. 7–8, French pp. 9–12).
Omar Khayyām's complete taxonomy of equations up to degree 3: `6` simple + `12` trinomial
(`3` quadratic + `3` reducible cubic + `6` irreducible cubic) + `7` quadrinomial = `25` total,
yielding `1 + 6 + 7 = 14` non-reducible cubic types; together with the exact positive-root
reduction of the 3 reducible trinomial cubics (Eqs. 10–12) to quadratics. -/
def KhayyamClassification25Types : Prop :=
  (6 + 12 + 7 = 25 ∧ 1 + 6 + 7 = 14) ∧
  (∀ b c x : ℝ, 0 < x →
    (x ^ 3 + c * x ^ 2 = b * x ↔ x ^ 2 + c * x = b) ∧
    (x ^ 3 + b * x = c * x ^ 2 ↔ x ^ 2 + b = c * x) ∧
    (c * x ^ 2 + b * x = x ^ 3 ↔ c * x + b = x ^ 2))

theorem KhayyamClassification25Types_true : KhayyamClassification25Types := by
  refine ⟨by norm_num, fun b c x hx => ⟨?_, ?_, ?_⟩⟩
  · constructor
    · intro h
      have hfac : x * (x ^ 2 + c * x - b) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
    · intro h; linear_combination x * h
  · constructor
    · intro h
      have hfac : x * (x ^ 2 + b - c * x) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
    · intro h; linear_combination x * h
  · constructor
    · intro h
      have hfac : x * (c * x + b - x ^ 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
    · intro h; linear_combination x * h

/-- **khayyam-eq03-pure-cube-two-parabolas** (Eq. 3, Woepcke 1851, French pp. 29, 32).
For every `a > 0`, the two parabolas `x² = y` and `y² = a·x` intersect at a unique point `(x, y)`
in the first quadrant, yielding two mean proportionals `1 : x = x : y = y : a` and solving `x³ = a`. -/
def KhayyamEq03PureCube : Prop :=
  ∀ a : ℝ, 0 < a →
    ∃! x : ℝ, 0 < x ∧ x ^ 3 = a ∧
      ∃ y : ℝ, 0 < y ∧ x ^ 2 = y ∧ y ^ 2 = a * x

theorem KhayyamEq03PureCube_true : KhayyamEq03PureCube := by
  intro a ha
  let g : ℝ → ℝ := fun x => x ^ 3
  have hcont : ContinuousOn g (Set.Icc 0 (a + 1)) := (continuous_id.pow 3).continuousOn
  have hmem : a ∈ Set.Icc (g 0) (g (a + 1)) := by
    refine ⟨?_, ?_⟩
    · dsimp only [g]; linarith
    · dsimp only [g]
      have hdiff : (a + 1) ^ 3 - a = a ^ 3 + 3 * a ^ 2 + 2 * a + 1 := by ring
      have hpos : 0 ≤ (a + 1) ^ 3 - a := by rw [hdiff]; positivity
      linarith
  rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ a + 1) hcont hmem with ⟨x, hxIcc, hxEq⟩
  have hxpos : 0 < x := by
    rcases eq_or_lt_of_le hxIcc.1 with h0 | hpos
    · exfalso; rw [← h0] at hxEq; dsimp only [g] at hxEq; linarith
    · exact hpos
  refine ⟨x, ⟨hxpos, hxEq, x ^ 2, by positivity, rfl, ?_⟩, ?_⟩
  · dsimp only [g] at hxEq; linear_combination x * hxEq
  · rintro x' ⟨hx'pos, hx'Eq, _⟩
    have hdiff : (x' - x) * (x' ^ 2 + x' * x + x ^ 2) = 0 := by
      dsimp only [g] at hxEq; linear_combination hx'Eq - hxEq
    have hpos2 : 0 < x' ^ 2 + x' * x + x ^ 2 := by nlinarith
    rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith

/-- **khayyam-eq13-cube-plus-roots-eq-num** (Eq. 13, Woepcke 1851, Arabic p. 21, French pp. 32–34).
For all `a, b > 0`, `x³ + bx = a` has a unique positive root `x > 0` ("no variety of cases and no
impossible problems"), equivalently given by the first-quadrant intersection of the parabola
`x² = √b · y` and circle `y² = x · (a/b - x)`. -/
def KhayyamEq13CubePlusRoots : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → ∃! x : ℝ, 0 < x ∧ x ^ 3 + b * x = a) ∧
  (∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
    x ^ 2 = Real.sqrt b * y → y ^ 2 = x * (a / b - x) → x ^ 3 + b * x = a)

theorem KhayyamEq13CubePlusRoots_true : KhayyamEq13CubePlusRoots := by
  refine ⟨?_, ?_⟩
  · intro a b ha hb
    let g : ℝ → ℝ := fun x => x ^ 3 + b * x
    have hcont : ContinuousOn g (Set.Icc 0 (a + 1)) :=
      ((continuous_id.pow 3).add (continuous_const.mul continuous_id)).continuousOn
    have hmem : a ∈ Set.Icc (g 0) (g (a + 1)) := by
      refine ⟨?_, ?_⟩
      · dsimp only [g]; linarith
      · dsimp only [g]
        have hdiff : (a + 1) ^ 3 + b * (a + 1) - a = a ^ 3 + 3 * a ^ 2 + 2 * a + 1 + b * (a + 1) := by ring
        have hpos : 0 ≤ (a + 1) ^ 3 + b * (a + 1) - a := by rw [hdiff]; positivity
        linarith
    rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ a + 1) hcont hmem with ⟨x, hxIcc, hxEq⟩
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hxIcc.1 with h0 | hpos
      · exfalso; rw [← h0] at hxEq; dsimp only [g] at hxEq; linarith
      · exact hpos
    refine ⟨x, ⟨hxpos, hxEq⟩, ?_⟩
    rintro x' ⟨hx'pos, hx'Eq⟩
    have hdiff : (x' - x) * (x' ^ 2 + x' * x + x ^ 2 + b) = 0 := by
      dsimp only [g] at hxEq; linear_combination hx'Eq - hxEq
    have hpos2 : 0 < x' ^ 2 + x' * x + x ^ 2 + b := by nlinarith
    rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith
  · intro a b x y _ hb hx _ hpar hcirc
    have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
    have hx4 : x ^ 4 = b * y ^ 2 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (Real.sqrt b * y) ^ 2 := by rw [hpar]
        _ = (Real.sqrt b) ^ 2 * y ^ 2 := by ring
        _ = b * y ^ 2 := by rw [hsb]
    have hclear : b * y ^ 2 = x * (a - b * x) := by
      rw [hcirc]; field_simp [hb.ne']
    have hfac : x * (x ^ 3 + b * x - a) = 0 := by linear_combination hx4 + hclear
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith

/-- **khayyam-eq14-cube-plus-num-eq-roots** (Eq. 14, Woepcke 1851, Arabic pp. 22–23, French pp. 34–36).
Complete discriminant classification of `x³ + a = bx` (`a, b > 0`):
- `4b³ < 27a²`: no positive root ("impossible");
- `4b³ = 27a²`: unique positive double root `x = √(b/3)`;
- `4b³ > 27a²`: two distinct positive roots;
together with Khayyām's parabola–hyperbola equivalence (`x² = √b·y`, `y² = x(x - a/b)`). -/
def KhayyamEq14CubePlusNumEqRoots : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → 4 * b ^ 3 < 27 * a ^ 2 → ¬ ∃ x : ℝ, 0 < x ∧ x ^ 3 + a = b * x) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → 4 * b ^ 3 = 27 * a ^ 2 →
    ∀ x : ℝ, 0 < x → (x ^ 3 + a = b * x ↔ x = Real.sqrt (b / 3))) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → 27 * a ^ 2 < 4 * b ^ 3 →
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₁ ^ 3 + a = b * x₁ ∧ x₂ ^ 3 + a = b * x₂) ∧
  (∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
    x ^ 2 = Real.sqrt b * y → y ^ 2 = x * (x - a / b) → x ^ 3 + a = b * x)

theorem KhayyamEq14CubePlusNumEqRoots_true : KhayyamEq14CubePlusNumEqRoots := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hb hlt ⟨x, hx, heq⟩
    set x₀ := Real.sqrt (b / 3)
    have hx0_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
    have hx0_sq : x₀ ^ 2 = b / 3 := Real.sq_sqrt (by positivity)
    have h3x0 : 3 * x₀ ^ 2 = b := by linarith
    have hid : x ^ 3 - b * x + 2 * x₀ ^ 3 = (x - x₀) ^ 2 * (x + 2 * x₀) := by
      rw [← h3x0]; ring
    have hge : 0 ≤ x ^ 3 - b * x + 2 * x₀ ^ 3 := by
      rw [hid]; positivity
    have h2x0_le : 2 * x₀ ^ 3 ≥ a := by linarith
    have h4x0 : (2 * x₀ ^ 3) ^ 2 = 4 * b ^ 3 / 27 := by
      calc (2 * x₀ ^ 3) ^ 2 = 4 * (x₀ ^ 2) ^ 3 := by ring
        _ = 4 * (b / 3) ^ 3 := by rw [hx0_sq]
        _ = 4 * b ^ 3 / 27 := by ring
    have hsq_le : a ^ 2 ≤ (2 * x₀ ^ 3) ^ 2 := by nlinarith
    linarith
  · intro a b ha hb heq x hx
    set x₀ := Real.sqrt (b / 3)
    have hx0_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
    have hx0_sq : x₀ ^ 2 = b / 3 := Real.sq_sqrt (by positivity)
    have h3x0 : 3 * x₀ ^ 2 = b := by linarith
    have h4x0 : (2 * x₀ ^ 3) ^ 2 = a ^ 2 := by
      have : (2 * x₀ ^ 3) ^ 2 = 4 * b ^ 3 / 27 := by
        calc (2 * x₀ ^ 3) ^ 2 = 4 * (x₀ ^ 2) ^ 3 := by ring
          _ = 4 * (b / 3) ^ 3 := by rw [hx0_sq]
          _ = 4 * b ^ 3 / 27 := by ring
      linarith
    have ht_pos : 0 < 2 * x₀ ^ 3 := by positivity
    have ha_eq : 2 * x₀ ^ 3 = a := by nlinarith
    have hid : x ^ 3 + a - b * x = (x - x₀) ^ 2 * (x + 2 * x₀) := by
      rw [← ha_eq, ← h3x0]; ring
    constructor
    · intro h
      have h0 : (x - x₀) ^ 2 * (x + 2 * x₀) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h1 | h2
      · nlinarith
      · linarith
    · rintro rfl; linear_combination hid
  · intro a b ha hb hgt
    set x₀ := Real.sqrt (b / 3)
    have hx0_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity)
    have hx0_sq : x₀ ^ 2 = b / 3 := Real.sq_sqrt (by positivity)
    have h3x0 : 3 * x₀ ^ 2 = b := by linarith
    have h4x0 : (2 * x₀ ^ 3) ^ 2 = 4 * b ^ 3 / 27 := by
      calc (2 * x₀ ^ 3) ^ 2 = 4 * (x₀ ^ 2) ^ 3 := by ring
        _ = 4 * (b / 3) ^ 3 := by rw [hx0_sq]
        _ = 4 * b ^ 3 / 27 := by ring
    have ht_pos : 0 < 2 * x₀ ^ 3 := by positivity
    have ha_lt : a < 2 * x₀ ^ 3 := by nlinarith
    let f : ℝ → ℝ := fun x => x ^ 3 + a - b * x
    have hf0 : 0 < f 0 := by dsimp only [f]; linarith
    have hfx0 : f x₀ < 0 := by
      dsimp only [f]
      have : x₀ ^ 3 - b * x₀ = -2 * x₀ ^ 3 := by rw [← h3x0]; ring
      linarith
    set M := b + x₀ + 1
    have hM_gt : x₀ < M := by dsimp only [M]; linarith
    have hfM : 0 < f M := by
      dsimp only [f, M]
      have hexp :
          (b + x₀ + 1) ^ 3 + a - b * (b + x₀ + 1) =
            b ^ 3 + 3 * b ^ 2 * x₀ + 3 * b * x₀ ^ 2 + x₀ ^ 3 +
              2 * b ^ 2 + 5 * b * x₀ + 3 * x₀ ^ 2 + 2 * b + 3 * x₀ + 1 + a := by ring
      rw [hexp]; positivity
    have hcont1 : ContinuousOn f (Set.Icc 0 x₀) :=
      (((continuous_id.pow 3).add continuous_const).sub (continuous_const.mul continuous_id)).continuousOn
    have hcont2 : ContinuousOn f (Set.Icc x₀ M) :=
      (((continuous_id.pow 3).add continuous_const).sub (continuous_const.mul continuous_id)).continuousOn
    rcases intermediate_value_Icc' hx0_pos.le hcont1 ⟨hfx0.le, hf0.le⟩ with ⟨x₁, hx1Icc, hx1Eq⟩
    rcases intermediate_value_Icc hM_gt.le hcont2 ⟨hfx0.le, hfM.le⟩ with ⟨x₂, hx2Icc, hx2Eq⟩
    have hx1_pos : 0 < x₁ := by
      rcases eq_or_lt_of_le hx1Icc.1 with h0 | hp
      · exfalso; rw [← h0] at hx1Eq; linarith
      · exact hp
    have hx1_lt : x₁ < x₀ := by
      rcases eq_or_lt_of_le hx1Icc.2 with h0 | hp
      · exfalso; rw [h0] at hx1Eq; linarith
      · exact hp
    have hx2_gt : x₀ < x₂ := by
      rcases eq_or_lt_of_le hx2Icc.1 with h0 | hp
      · exfalso; rw [← h0] at hx2Eq; linarith
      · exact hp
    exact ⟨x₁, x₂, hx1_pos, lt_trans hx1_lt hx2_gt,
      by dsimp only [f] at hx1Eq; linarith,
      by dsimp only [f] at hx2Eq; linarith⟩
  · intro a b x y _ hb hx _ hpar hhyp
    have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
    have hx4 : x ^ 4 = b * y ^ 2 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (Real.sqrt b * y) ^ 2 := by rw [hpar]
        _ = (Real.sqrt b) ^ 2 * y ^ 2 := by ring
        _ = b * y ^ 2 := by rw [hsb]
    have hclear : b * y ^ 2 = x * (b * x - a) := by
      rw [hhyp]; field_simp [hb.ne'] <;> ring
    have hfac : x * (x ^ 3 + a - b * x) = 0 := by linear_combination hx4 + hclear
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith

/-- **khayyam-eq15-roots-plus-num-eq-cube** (Eq. 15, Woepcke 1851, Arabic p. 23, French pp. 36–38).
For all `a, b > 0`, `bx + a = x³` always has a unique positive root `x > 0`, equivalently given
by the intersection of parabola `x² = √b · y` and equilateral hyperbola `y² = x(x + a/b)`. -/
def KhayyamEq15RootsPlusNumEqCube : Prop :=
  (∀ a b : ℝ, 0 < a → 0 < b → ∃! x : ℝ, 0 < x ∧ b * x + a = x ^ 3) ∧
  (∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y →
    x ^ 2 = Real.sqrt b * y → y ^ 2 = x * (x + a / b) → b * x + a = x ^ 3)

theorem KhayyamEq15RootsPlusNumEqCube_true : KhayyamEq15RootsPlusNumEqCube := by
  refine ⟨?_, ?_⟩
  · intro a b ha hb
    let g : ℝ → ℝ := fun x => x ^ 3 - b * x
    set M := a + b + 1
    have hcont : ContinuousOn g (Set.Icc 0 M) :=
      ((continuous_id.pow 3).sub (continuous_const.mul continuous_id)).continuousOn
    have hmem : a ∈ Set.Icc (g 0) (g M) := by
      refine ⟨?_, ?_⟩
      · dsimp only [g]; linarith
      · dsimp only [g, M]
        have hexp :
            (a + b + 1) ^ 3 - b * (a + b + 1) - a =
              a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 +
                3 * a ^ 2 + 5 * a * b + 2 * b ^ 2 + 2 * a + 2 * b + 1 := by ring
        have hpos : 0 ≤ (a + b + 1) ^ 3 - b * (a + b + 1) - a := by rw [hexp]; positivity
        linarith
    rcases intermediate_value_Icc (by dsimp only [M]; linarith : (0 : ℝ) ≤ M) hcont hmem with
      ⟨x, hxIcc, hxEq⟩
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hxIcc.1 with h0 | hp
      · exfalso; rw [← h0] at hxEq; dsimp only [g] at hxEq; linarith
      · exact hp
    refine ⟨x, ⟨hxpos, by dsimp only [g] at hxEq; linarith⟩, ?_⟩
    rintro x' ⟨hx'pos, hx'Eq⟩
    -- Since x³ = bx + a, x * (x² - b) = a > 0, hence x² > b and x'² + x'x + x² > b
    have hprod : x * (x ^ 2 - b) = a := by dsimp only [g] at hxEq; linear_combination hxEq
    have hx2_gt : b < x ^ 2 := by
      by_contra hle
      have : x ^ 2 - b ≤ 0 := by linarith
      nlinarith
    have hdiff : (x' - x) * (x' ^ 2 + x' * x + x ^ 2 - b) = 0 := by
      dsimp only [g] at hxEq; linear_combination hx'Eq.symm - hxEq
    have hpos2 : 0 < x' ^ 2 + x' * x + x ^ 2 - b := by nlinarith
    rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith
  · intro a b x y _ hb hx _ hpar hhyp
    have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
    have hx4 : x ^ 4 = b * y ^ 2 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (Real.sqrt b * y) ^ 2 := by rw [hpar]
        _ = (Real.sqrt b) ^ 2 * y ^ 2 := by ring
        _ = b * y ^ 2 := by rw [hsb]
    have hclear : b * y ^ 2 = x * (b * x + a) := by
      rw [hhyp]; field_simp [hb.ne']
    have hfac : x * (b * x + a - x ^ 3) = 0 := by linear_combination -hx4 - hclear
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith

/-- **khayyam-eq16-cube-plus-squares-eq-num** (Eq. 16, Woepcke 1851, Arabic p. 25, French pp. 38–40).
For all `a, c > 0`, `x³ + cx² = a` has a unique positive root `x > 0` ("no variety of cases and
no impossible problems"), equivalently constructed by intersecting the hyperbola `x·y = r²` and
parabola `y² = r·(x + c)` where `r³ = a`. -/
def KhayyamEq16CubePlusSquares : Prop :=
  (∀ a c : ℝ, 0 < a → 0 < c → ∃! x : ℝ, 0 < x ∧ x ^ 3 + c * x ^ 2 = a) ∧
  (∀ a c r x y : ℝ, 0 < a → 0 < c → 0 < r → 0 < x → 0 < y →
    r ^ 3 = a → x * y = r ^ 2 → y ^ 2 = r * (x + c) → x ^ 3 + c * x ^ 2 = a)

theorem KhayyamEq16CubePlusSquares_true : KhayyamEq16CubePlusSquares := by
  refine ⟨?_, ?_⟩
  · intro a c ha hc
    let g : ℝ → ℝ := fun x => x ^ 3 + c * x ^ 2
    have hcont : ContinuousOn g (Set.Icc 0 (a + 1)) :=
      ((continuous_id.pow 3).add (continuous_const.mul (continuous_id.pow 2))).continuousOn
    have hmem : a ∈ Set.Icc (g 0) (g (a + 1)) := by
      refine ⟨?_, ?_⟩
      · dsimp only [g]; linarith
      · dsimp only [g]
        have hdiff :
            (a + 1) ^ 3 + c * (a + 1) ^ 2 - a =
              a ^ 3 + 3 * a ^ 2 + 2 * a + 1 + c * (a + 1) ^ 2 := by ring
        have hpos : 0 ≤ (a + 1) ^ 3 + c * (a + 1) ^ 2 - a := by rw [hdiff]; positivity
        linarith
    rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ a + 1) hcont hmem with ⟨x, hxIcc, hxEq⟩
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hxIcc.1 with h0 | hp
      · exfalso; rw [← h0] at hxEq; dsimp only [g] at hxEq; linarith
      · exact hp
    refine ⟨x, ⟨hxpos, hxEq⟩, ?_⟩
    rintro x' ⟨hx'pos, hx'Eq⟩
    have hdiff : (x' - x) * (x' ^ 2 + x' * x + x ^ 2 + c * (x' + x)) = 0 := by
      dsimp only [g] at hxEq; linear_combination hx'Eq - hxEq
    have hpos2 : 0 < x' ^ 2 + x' * x + x ^ 2 + c * (x' + x) := by nlinarith
    rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith
  · intro a c r x y _ _ hr hx _ hr3 hhyp hpar
    have h1 : r ^ 4 = x ^ 2 * y ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (x * y) ^ 2 := by rw [← hhyp]
        _ = x ^ 2 * y ^ 2 := by ring
    have h2 : r ^ 4 = r * (x ^ 3 + c * x ^ 2) := by rw [h1, hpar]; ring
    have h3 : r * a = r * (x ^ 3 + c * x ^ 2) := by
      calc r * a = r * r ^ 3 := by rw [hr3]
        _ = r ^ 4 := by ring
        _ = r * (x ^ 3 + c * x ^ 2) := h2
    exact (mul_left_cancel₀ hr.ne' h3).symm

/-- **khayyam-eq17-cube-plus-num-eq-squares** (Eq. 17, Woepcke 1851, Arabic pp. 25–26, French pp. 40–44 & Addition B p. 97).
Complete optimal discriminant classification of Archimedes'–al-Māhānī's–Khayyām's cubic `x³ + a = cx²`
(`a, c > 0`):
- `4c³ < 27a`: no positive root ("impossible");
- `4c³ = 27a`: unique positive double root `x = (2/3)c`;
- `4c³ > 27a`: two distinct positive roots in `(0, c)`;
together with Khayyām's hyperbola–parabola equivalence (`x·y = r²`, `y² = r·(c - x)`, `r³ = a`). -/
def KhayyamEq17CubePlusNumEqSquares : Prop :=
  (∀ a c : ℝ, 0 < a → 0 < c → 4 * c ^ 3 < 27 * a → ¬ ∃ x : ℝ, 0 < x ∧ x ^ 3 + a = c * x ^ 2) ∧
  (∀ a c : ℝ, 0 < a → 0 < c → 4 * c ^ 3 = 27 * a →
    ∀ x : ℝ, 0 < x → (x ^ 3 + a = c * x ^ 2 ↔ x = 2 * c / 3)) ∧
  (∀ a c : ℝ, 0 < a → 0 < c → 27 * a < 4 * c ^ 3 →
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < c ∧
      x₁ ^ 3 + a = c * x₁ ^ 2 ∧ x₂ ^ 3 + a = c * x₂ ^ 2) ∧
  (∀ a c r x y : ℝ, 0 < a → 0 < c → 0 < r → 0 < x → 0 < y →
    r ^ 3 = a → x * y = r ^ 2 → y ^ 2 = r * (c - x) → x ^ 3 + a = c * x ^ 2)

theorem KhayyamEq17CubePlusNumEqSquares_true : KhayyamEq17CubePlusNumEqSquares := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a c ha hc hlt ⟨x, hx, heq⟩
    have hid : x ^ 3 - c * x ^ 2 + 4 * c ^ 3 / 27 = (x - 2 * c / 3) ^ 2 * (x + c / 3) := by ring
    have hge : 0 ≤ x ^ 3 - c * x ^ 2 + 4 * c ^ 3 / 27 := by rw [hid]; positivity
    linarith
  · intro a c ha hc heq x hx
    have hid : x ^ 3 + a - c * x ^ 2 = (x - 2 * c / 3) ^ 2 * (x + c / 3) := by
      have ha_eq : a = 4 * c ^ 3 / 27 := by linarith
      rw [ha_eq]; ring
    constructor
    · intro h
      have h0 : (x - 2 * c / 3) ^ 2 * (x + c / 3) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h1 | h2
      · nlinarith
      · linarith
    · rintro rfl; linear_combination hid
  · intro a c ha hc hgt
    let f : ℝ → ℝ := fun x => x ^ 3 + a - c * x ^ 2
    have hf0 : 0 < f 0 := by dsimp only [f]; linarith
    have hf23 : f (2 * c / 3) < 0 := by
      dsimp only [f]
      have : (2 * c / 3) ^ 3 - c * (2 * c / 3) ^ 2 = -(4 * c ^ 3 / 27) := by ring
      linarith
    have hfc : 0 < f c := by
      dsimp only [f]
      have : c ^ 3 + a - c * c ^ 2 = a := by ring
      linarith
    have hcont1 : ContinuousOn f (Set.Icc 0 (2 * c / 3)) :=
      (((continuous_id.pow 3).add continuous_const).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    have hcont2 : ContinuousOn f (Set.Icc (2 * c / 3) c) :=
      (((continuous_id.pow 3).add continuous_const).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    rcases intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ 2 * c / 3) hcont1 ⟨hf23.le, hf0.le⟩ with
      ⟨x₁, hx1Icc, hx1Eq⟩
    rcases intermediate_value_Icc (by linarith : 2 * c / 3 ≤ c) hcont2 ⟨hf23.le, hfc.le⟩ with
      ⟨x₂, hx2Icc, hx2Eq⟩
    have hx1_pos : 0 < x₁ := by
      rcases eq_or_lt_of_le hx1Icc.1 with h0 | hp
      · exfalso; rw [← h0] at hx1Eq; linarith
      · exact hp
    have hx1_lt : x₁ < 2 * c / 3 := by
      rcases eq_or_lt_of_le hx1Icc.2 with h0 | hp
      · exfalso; rw [h0] at hx1Eq; linarith
      · exact hp
    have hx2_gt : 2 * c / 3 < x₂ := by
      rcases eq_or_lt_of_le hx2Icc.1 with h0 | hp
      · exfalso; rw [← h0] at hx2Eq; linarith
      · exact hp
    have hx2_lt : x₂ < c := by
      rcases eq_or_lt_of_le hx2Icc.2 with h0 | hp
      · exfalso; rw [h0] at hx2Eq; linarith
      · exact hp
    exact ⟨x₁, x₂, hx1_pos, lt_trans hx1_lt hx2_gt, hx2_lt,
      by dsimp only [f] at hx1Eq; linarith,
      by dsimp only [f] at hx2Eq; linarith⟩
  · intro a c r x y _ _ hr hx _ hr3 hhyp hpar
    have h1 : r ^ 4 = x ^ 2 * y ^ 2 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (x * y) ^ 2 := by rw [← hhyp]
        _ = x ^ 2 * y ^ 2 := by ring
    have h2 : r ^ 4 = r * (c * x ^ 2 - x ^ 3) := by rw [h1, hpar]; ring
    have h3 : r * a = r * (c * x ^ 2 - x ^ 3) := by
      calc r * a = r * r ^ 3 := by rw [hr3]
        _ = r ^ 4 := by ring
        _ = r * (c * x ^ 2 - x ^ 3) := h2
    have h4 : a = c * x ^ 2 - x ^ 3 := mul_left_cancel₀ hr.ne' h3
    linarith

/-- **khayyam-eq17-refutes-abu-al-jud** (Remarques additionnelles, Woepcke 1851, Arabic p. 26, French pp. 43, 82–87).
Omar Khayyām's explicit numerical refutation of Abū al-Jūd's claim that `x³ + r³ = cx²` has no
solution whenever `r > c/2`: at Khayyām's example `c = 80, r = 41` (`41 > 80/2 = 40`), we have
`27·41³ = 1860867 < 2048000 = 4·80³`, and `x³ + 41³ = 80x²` admits two distinct positive roots. -/
def KhayyamEq17RefutesAbuAlJud : Prop :=
  (80 / 2 : ℝ) < 41 ∧
  ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < 80 ∧
    x₁ ^ 3 + 41 ^ 3 = 80 * x₁ ^ 2 ∧ x₂ ^ 3 + 41 ^ 3 = 80 * x₂ ^ 2

theorem KhayyamEq17RefutesAbuAlJud_true : KhayyamEq17RefutesAbuAlJud := by
  refine ⟨by norm_num, ?_⟩
  exact KhayyamEq17CubePlusNumEqSquares_true.2.2.1 (41 ^ 3) 80 (by norm_num) (by norm_num) (by norm_num)

/-- **khayyam-eq19-cube-squares-roots-eq-num** (Eq. 19, Woepcke 1851, Arabic p. 29, French pp. 46–47).
For all `a, b, c > 0`, `x³ + cx² + bx = a` has a unique positive root `x > 0` ("no variety of
cases and no impossible problems"), equivalently constructed by Khayyām's circle–hyperbola
intersection `y² = (x + c)(a/b - x)` and `x·y = √b · (a/b - x)`. -/
def KhayyamEq19CubeSquaresRoots : Prop :=
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∃! x : ℝ, 0 < x ∧ x ^ 3 + c * x ^ 2 + b * x = a) ∧
  (∀ a b c x y : ℝ, 0 < a → 0 < b → 0 < c → 0 < x → x < a / b →
    y ^ 2 = (x + c) * (a / b - x) → x * y = Real.sqrt b * (a / b - x) →
    x ^ 3 + c * x ^ 2 + b * x = a)

theorem KhayyamEq19CubeSquaresRoots_true : KhayyamEq19CubeSquaresRoots := by
  refine ⟨?_, ?_⟩
  · intro a b c ha hb hc
    let g : ℝ → ℝ := fun x => x ^ 3 + c * x ^ 2 + b * x
    have hcont : ContinuousOn g (Set.Icc 0 (a + 1)) :=
      (((continuous_id.pow 3).add (continuous_const.mul (continuous_id.pow 2))).add
        (continuous_const.mul continuous_id)).continuousOn
    have hmem : a ∈ Set.Icc (g 0) (g (a + 1)) := by
      refine ⟨?_, ?_⟩
      · dsimp only [g]; linarith
      · dsimp only [g]
        have hdiff :
            (a + 1) ^ 3 + c * (a + 1) ^ 2 + b * (a + 1) - a =
              a ^ 3 + 3 * a ^ 2 + 2 * a + 1 + c * (a + 1) ^ 2 + b * (a + 1) := by ring
        have hpos : 0 ≤ (a + 1) ^ 3 + c * (a + 1) ^ 2 + b * (a + 1) - a := by
          rw [hdiff]; positivity
        linarith
    rcases intermediate_value_Icc (by linarith : (0 : ℝ) ≤ a + 1) hcont hmem with ⟨x, hxIcc, hxEq⟩
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hxIcc.1 with h0 | hp
      · exfalso; rw [← h0] at hxEq; dsimp only [g] at hxEq; linarith
      · exact hp
    refine ⟨x, ⟨hxpos, hxEq⟩, ?_⟩
    rintro x' ⟨hx'pos, hx'Eq⟩
    have hdiff : (x' - x) * (x' ^ 2 + x' * x + x ^ 2 + c * (x' + x) + b) = 0 := by
      dsimp only [g] at hxEq; linear_combination hx'Eq - hxEq
    have hpos2 : 0 < x' ^ 2 + x' * x + x ^ 2 + c * (x' + x) + b := by nlinarith
    rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith
  · intro a b c x y _ hb _ hx hxlt hcirc hhyp
    have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
    have hpos : 0 < a / b - x := sub_pos.mpr hxlt
    have h1 : x ^ 2 * ((x + c) * (a / b - x)) = b * (a / b - x) ^ 2 := by
      rw [← hcirc]
      calc x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
        _ = (Real.sqrt b * (a / b - x)) ^ 2 := by rw [hhyp]
        _ = (Real.sqrt b) ^ 2 * (a / b - x) ^ 2 := by ring
        _ = b * (a / b - x) ^ 2 := by rw [hsb]
    have h2 : x ^ 2 * (x + c) = b * (a / b - x) := by
      apply mul_right_cancel₀ hpos.ne'
      linear_combination h1
    have h3 : b * (a / b - x) = a - b * x := by field_simp [hb.ne']
    linear_combination h2 + h3

/-- **khayyam-eq21-cube-roots-num-eq-squares** (Eq. 21, Woepcke 1851, Arabic p. 31, French pp. 49–51).
For `x³ + bx + a = cx²` (`a, b, c > 0`):
- every positive root satisfies `x < c`;
- when `c² ≤ 4b`, no positive root exists (impossible case);
- when `8a + 4bc < c³`, two distinct positive roots exist in `(0, c)`;
- circle `y² = (c - x)(x + a/b)` and hyperbola `x·y = √b·(x + a/b)` give `x³ + bx + a = cx²`. -/
def KhayyamEq21CubeRootsNumEqSquares : Prop :=
  (∀ a b c x : ℝ, 0 < a → 0 < b → 0 < c → 0 < x → x ^ 3 + b * x + a = c * x ^ 2 → x < c) ∧
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c ^ 2 ≤ 4 * b →
    ¬ ∃ x : ℝ, 0 < x ∧ x ^ 3 + b * x + a = c * x ^ 2) ∧
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → 8 * a + 4 * b * c < c ^ 3 →
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < c ∧
      x₁ ^ 3 + b * x₁ + a = c * x₁ ^ 2 ∧ x₂ ^ 3 + b * x₂ + a = c * x₂ ^ 2) ∧
  (∀ a b c x y : ℝ, 0 < a → 0 < b → 0 < c → 0 < x →
    y ^ 2 = (c - x) * (x + a / b) → x * y = Real.sqrt b * (x + a / b) →
    x ^ 3 + b * x + a = c * x ^ 2)

theorem KhayyamEq21CubeRootsNumEqSquares_true : KhayyamEq21CubeRootsNumEqSquares := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c x ha hb _ hx heq
    by_contra hge
    have hle : c ≤ x := le_of_not_gt hge
    have hge0 : 0 ≤ x ^ 2 * (x - c) := mul_nonneg (sq_nonneg x) (by linarith)
    have hbx : 0 < b * x := by positivity
    have hid : x ^ 3 - c * x ^ 2 = x ^ 2 * (x - c) := by ring
    linarith
  · intro a b c ha _ _ hle ⟨x, hx, heq⟩
    have h1 : 0 ≤ x * (x - c / 2) ^ 2 := by positivity
    have h2 : 0 ≤ x * (4 * b - c ^ 2) := mul_nonneg hx.le (by linarith)
    have hid : 4 * (x ^ 3 + b * x + a - c * x ^ 2) =
        4 * (x * (x - c / 2) ^ 2) + x * (4 * b - c ^ 2) + 4 * a := by ring
    linarith
  · intro a b c ha hb hc hcond
    let f : ℝ → ℝ := fun x => x ^ 3 + b * x + a - c * x ^ 2
    have hf0 : 0 < f 0 := by dsimp only [f]; linarith
    have hfhalf : f (c / 2) < 0 := by
      dsimp only [f]
      have : (c / 2) ^ 3 + b * (c / 2) + a - c * (c / 2) ^ 2 =
          (8 * a + 4 * b * c - c ^ 3) / 8 := by ring
      linarith
    have hfc : 0 < f c := by
      dsimp only [f]
      have : c ^ 3 + b * c + a - c * c ^ 2 = b * c + a := by ring
      rw [this]; positivity
    have hcont1 : ContinuousOn f (Set.Icc 0 (c / 2)) :=
      ((((continuous_id.pow 3).add (continuous_const.mul continuous_id)).add continuous_const).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    have hcont2 : ContinuousOn f (Set.Icc (c / 2) c) :=
      ((((continuous_id.pow 3).add (continuous_const.mul continuous_id)).add continuous_const).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    rcases intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ c / 2) hcont1 ⟨hfhalf.le, hf0.le⟩ with
      ⟨x₁, hx1Icc, hx1Eq⟩
    rcases intermediate_value_Icc (by linarith : c / 2 ≤ c) hcont2 ⟨hfhalf.le, hfc.le⟩ with
      ⟨x₂, hx2Icc, hx2Eq⟩
    have hx1_pos : 0 < x₁ := by
      rcases eq_or_lt_of_le hx1Icc.1 with h0 | hp
      · exfalso; rw [← h0] at hx1Eq; linarith
      · exact hp
    have hx1_lt : x₁ < c / 2 := by
      rcases eq_or_lt_of_le hx1Icc.2 with h0 | hp
      · exfalso; rw [h0] at hx1Eq; linarith
      · exact hp
    have hx2_gt : c / 2 < x₂ := by
      rcases eq_or_lt_of_le hx2Icc.1 with h0 | hp
      · exfalso; rw [← h0] at hx2Eq; linarith
      · exact hp
    have hx2_lt : x₂ < c := by
      rcases eq_or_lt_of_le hx2Icc.2 with h0 | hp
      · exfalso; rw [h0] at hx2Eq; linarith
      · exact hp
    exact ⟨x₁, x₂, hx1_pos, lt_trans hx1_lt hx2_gt, hx2_lt,
      by dsimp only [f] at hx1Eq; linarith,
      by dsimp only [f] at hx2Eq; linarith⟩
  · intro a b c x y ha hb _ hx hcirc hhyp
    have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
    have hpos : 0 < x + a / b := by positivity
    have h1 : x ^ 2 * ((c - x) * (x + a / b)) = b * (x + a / b) ^ 2 := by
      rw [← hcirc]
      calc x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
        _ = (Real.sqrt b * (x + a / b)) ^ 2 := by rw [hhyp]
        _ = (Real.sqrt b) ^ 2 * (x + a / b) ^ 2 := by ring
        _ = b * (x + a / b) ^ 2 := by rw [hsb]
    have h2 : x ^ 2 * (c - x) = b * (x + a / b) := by
      apply mul_right_cancel₀ hpos.ne'
      linear_combination h1
    have h3 : b * (x + a / b) = b * x + a := by field_simp [hb.ne']
    linear_combination -h2 - h3

/-- **khayyam-eq24-cube-roots-eq-squares-num** (Eq. 24, Woepcke 1851, Arabic p. 39, French pp. 62–65).
For all `a, b, c > 0`, `x³ + bx = cx² + a` always admits at least one positive root ("gives rise
to no impossible problems"); in Khayyām's boundary case `a = b·c`, `x = c` is the unique real
root; and for `a/b < x < c`, the circle `y² = (c - x)(x - a/b)` and hyperbola
`x·y = √b·(x - a/b)` yield `x³ + bx = cx² + a`. -/
def KhayyamEq24CubeRootsEqSquaresNum : Prop :=
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → ∃ x : ℝ, 0 < x ∧ x ^ 3 + b * x = c * x ^ 2 + a) ∧
  (∀ b c x : ℝ, 0 < b → 0 < c → (x ^ 3 + b * x = c * x ^ 2 + b * c ↔ x = c)) ∧
  (∀ a b c x y : ℝ, 0 < a → 0 < b → 0 < c → a / b < x →
    y ^ 2 = (c - x) * (x - a / b) → x * y = Real.sqrt b * (x - a / b) →
    x ^ 3 + b * x = c * x ^ 2 + a)

theorem KhayyamEq24CubeRootsEqSquaresNum_true : KhayyamEq24CubeRootsEqSquaresNum := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c ha hb hc
    let f : ℝ → ℝ := fun x => x ^ 3 + b * x - c * x ^ 2
    set M := c + a + 1
    have hcont : ContinuousOn f (Set.Icc 0 M) :=
      (((continuous_id.pow 3).add (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    have hmem : a ∈ Set.Icc (f 0) (f M) := by
      refine ⟨?_, ?_⟩
      · dsimp only [f]; linarith
      · dsimp only [f, M]
        have hdiff :
            (c + a + 1) ^ 3 + b * (c + a + 1) - c * (c + a + 1) ^ 2 - a =
              a ^ 3 + 2 * a ^ 2 * c + 3 * a ^ 2 + a * c ^ 2 + 4 * a * c +
                2 * a + c ^ 2 + 2 * c + 1 + b * (c + a + 1) := by ring
        have hpos :
            0 ≤ (c + a + 1) ^ 3 + b * (c + a + 1) - c * (c + a + 1) ^ 2 - a := by
          rw [hdiff]; positivity
        linarith
    rcases intermediate_value_Icc (by dsimp only [M]; linarith : (0 : ℝ) ≤ M) hcont hmem with
      ⟨x, hxIcc, hxEq⟩
    have hxpos : 0 < x := by
      rcases eq_or_lt_of_le hxIcc.1 with h0 | hp
      · exfalso; rw [← h0] at hxEq; dsimp only [f] at hxEq; linarith
      · exact hp
    exact ⟨x, hxpos, by dsimp only [f] at hxEq; linarith⟩
  · intro b c x hb _
    constructor
    · intro h
      have hfac : (x - c) * (x ^ 2 + b) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · exfalso; nlinarith [sq_nonneg x]
    · intro h; rw [h]; ring
  · intro a b c x y ha hb _ hlt hcirc hhyp
    have hsb : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb.le
    have hpos : 0 < x - a / b := sub_pos.mpr hlt
    have h1 : x ^ 2 * ((c - x) * (x - a / b)) = b * (x - a / b) ^ 2 := by
      rw [← hcirc]
      calc x ^ 2 * y ^ 2 = (x * y) ^ 2 := by ring
        _ = (Real.sqrt b * (x - a / b)) ^ 2 := by rw [hhyp]
        _ = (Real.sqrt b) ^ 2 * (x - a / b) ^ 2 := by ring
        _ = b * (x - a / b) ^ 2 := by rw [hsb]
    have h2 : x ^ 2 * (c - x) = b * (x - a / b) := by
      apply mul_right_cancel₀ hpos.ne'
      linear_combination h1
    have h3 : b * (x - a / b) = b * x - a := by field_simp [hb.ne']
    linear_combination -h2 - h3

/-- **khayyam-right-triangle-cubic** (Eq. 24 geometric application, *Risāla fī qismat rubʿ al-dāʾira* / *Algebra* Eq. 24).
In a right triangle with one leg `10`, other leg `x > 0`, hypotenuse `c = √(100 + x²)`, and
altitude to the hypotenuse `h = 10x/c`, the condition `c = 10 + h` is equivalent to Omar
Khayyām's celebrated cubic `x³ + 200x = 20x² + 2000`, which has a unique positive root `x`
satisfying `15 < x < 16` (and constructed via the circle `y² = (20 - x)(x - 10)` and hyperbola
`x·y = √200 · (x - 10)`). -/
def KhayyamRightTriangleCubic : Prop :=
  (∀ x : ℝ, 0 < x →
    (Real.sqrt (100 + x ^ 2) = 10 + 10 * x / Real.sqrt (100 + x ^ 2) ↔
      x ^ 3 + 200 * x = 20 * x ^ 2 + 2000)) ∧
  (∃! x : ℝ, 0 < x ∧ x ^ 3 + 200 * x = 20 * x ^ 2 + 2000) ∧
  (∀ x : ℝ, 0 < x → x ^ 3 + 200 * x = 20 * x ^ 2 + 2000 → 15 < x ∧ x < 16)

theorem KhayyamRightTriangleCubic_true : KhayyamRightTriangleCubic := by
  have hstrict : ∀ x₁ x₂ : ℝ,
      (x₁ ^ 3 + 200 * x₁ - 20 * x₁ ^ 2) - (x₂ ^ 3 + 200 * x₂ - 20 * x₂ ^ 2) =
        (x₁ - x₂) * ((3 / 4 : ℝ) * (x₁ + x₂ - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (x₁ - x₂) ^ 2 + 200 / 3) := by
    intro x₁ x₂; ring
  have huniq_ex : ∃! x : ℝ, 0 < x ∧ x ^ 3 + 200 * x = 20 * x ^ 2 + 2000 := by
    let f : ℝ → ℝ := fun x => x ^ 3 + 200 * x - 20 * x ^ 2
    have hcont : ContinuousOn f (Set.Icc 15 16) :=
      (((continuous_id.pow 3).add (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (continuous_id.pow 2))).continuousOn
    have hmem : (2000 : ℝ) ∈ Set.Icc (f 15) (f 16) := by
      dsimp only [f]; norm_num
    rcases intermediate_value_Icc (by norm_num : (15 : ℝ) ≤ 16) hcont hmem with ⟨x, hxIcc, hxEq⟩
    refine ⟨x, ⟨by linarith [hxIcc.1], by dsimp only [f] at hxEq; linarith⟩, ?_⟩
    rintro x' ⟨_, hx'Eq⟩
    have h0 := hstrict x' x
    have hpos2 : 0 < (3 / 4 : ℝ) * (x' + x - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (x' - x) ^ 2 + 200 / 3 := by
      positivity
    dsimp only [f] at hxEq
    have hmul0 :
        (x' - x) * ((3 / 4 : ℝ) * (x' + x - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (x' - x) ^ 2 + 200 / 3) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul0 with h1 | h2 <;> linarith
  refine ⟨?_, huniq_ex, ?_⟩
  · intro x hx
    have hrad_pos : 0 < Real.sqrt (100 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hrad_sq : (Real.sqrt (100 + x ^ 2)) ^ 2 = 100 + x ^ 2 := Real.sq_sqrt (by positivity)
    constructor
    · intro h
      have hclear : 100 + x ^ 2 = 10 * Real.sqrt (100 + x ^ 2) + 10 * x := by
        have h1 : Real.sqrt (100 + x ^ 2) * Real.sqrt (100 + x ^ 2) =
            (10 + 10 * x / Real.sqrt (100 + x ^ 2)) * Real.sqrt (100 + x ^ 2) :=
          congrArg (· * Real.sqrt (100 + x ^ 2)) h
        have h2 : (10 + 10 * x / Real.sqrt (100 + x ^ 2)) * Real.sqrt (100 + x ^ 2) =
            10 * Real.sqrt (100 + x ^ 2) + 10 * x := by
          field_simp [hrad_pos.ne']
        linear_combination -hrad_sq + h1 + h2
      have hsq : (x ^ 2 - 10 * x + 100) ^ 2 = 100 * (100 + x ^ 2) := by
        linear_combination (x ^ 2 - 10 * x + 100 + 10 * Real.sqrt (100 + x ^ 2)) * hclear + 100 * hrad_sq
      have hfac : x * (x ^ 3 + 200 * x - 20 * x ^ 2 - 2000) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with hx0 | hcub
      · linarith
      · linarith
    · intro hcub
      have hsq : (x ^ 2 - 10 * x + 100) ^ 2 = (10 * Real.sqrt (100 + x ^ 2)) ^ 2 := by
        have h1 : (x ^ 2 - 10 * x + 100) ^ 2 - 100 * (100 + x ^ 2) =
            x * (x ^ 3 + 200 * x - 20 * x ^ 2 - 2000) := by ring
        linear_combination h1 + x * hcub - 100 * hrad_sq
      have hpos_lhs : 0 ≤ x ^ 2 - 10 * x + 100 := by nlinarith [sq_nonneg (x - 5)]
      have hfac : (x ^ 2 - 10 * x + 100 - 10 * Real.sqrt (100 + x ^ 2)) *
          (x ^ 2 - 10 * x + 100 + 10 * Real.sqrt (100 + x ^ 2)) = 0 := by linear_combination hsq
      have hlin : x ^ 2 - 10 * x + 100 = 10 * Real.sqrt (100 + x ^ 2) := by
        rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith
      have hmul : Real.sqrt (100 + x ^ 2) * Real.sqrt (100 + x ^ 2) =
          (10 + 10 * x / Real.sqrt (100 + x ^ 2)) * Real.sqrt (100 + x ^ 2) := by
        have hr : (10 + 10 * x / Real.sqrt (100 + x ^ 2)) * Real.sqrt (100 + x ^ 2) =
            10 * Real.sqrt (100 + x ^ 2) + 10 * x := by
          field_simp [hrad_pos.ne']
        linear_combination hrad_sq + hlin - hr
      exact mul_right_cancel₀ hrad_pos.ne' hmul
  · intro x _ hcub
    constructor
    · by_contra hle
      have hx15 : x ≤ 15 := le_of_not_gt hle
      have h0 := hstrict 15 x
      have hpos2 : 0 < (3 / 4 : ℝ) * (15 + x - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (15 - x) ^ 2 + 200 / 3 := by
        positivity
      have hneg :
          (15 - x) * ((3 / 4 : ℝ) * (15 + x - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (15 - x) ^ 2 + 200 / 3) = -125 := by
        linear_combination -h0 - hcub
      have hnonneg :
          0 ≤ (15 - x) * ((3 / 4 : ℝ) * (15 + x - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (15 - x) ^ 2 + 200 / 3) :=
        mul_nonneg (by linarith) hpos2.le
      linarith
    · by_contra hge
      have hx16 : 16 ≤ x := le_of_not_gt hge
      have h0 := hstrict x 16
      have hpos2 : 0 < (3 / 4 : ℝ) * (x + 16 - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (x - 16) ^ 2 + 200 / 3 := by
        positivity
      have hneg :
          (x - 16) * ((3 / 4 : ℝ) * (x + 16 - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (x - 16) ^ 2 + 200 / 3) = -176 := by
        linear_combination -h0 + hcub
      have hnonneg :
          0 ≤ (x - 16) * ((3 / 4 : ℝ) * (x + 16 - 40 / 3) ^ 2 + (1 / 4 : ℝ) * (x - 16) ^ 2 + 200 / 3) :=
        mul_nonneg (by linarith) hpos2.le
      linarith

end OldestOpen1277.IslamicWave4
