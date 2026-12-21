import Mathlib
import OldestOpen1277.IamblichusBoethiusFibonacci

/-!
# Wave 4B: Śrīdhara (*Pāṭīgaṇita*), Jordanus (*De numeris datis*), Proclus (*In Euclidem*), & Philoponus (*In Nicomachum*)

Formal statements and kernel-verified resolutions for the 46 Wave 4B problems extracted from
four primary texts in `survey-100-1277/problems/`:

1. **Śrīdhara (*Pāṭīgaṇita*, c. 750–850 CE, Shukla 1959)** — 16 entries covering zero rules,
   decimal squaring/cubing, fraction arithmetic, simple interest separation, simultaneous cistern
   drains, combinations of savours, the *śreḍhīkṣetra* trapezium model of arithmetic progressions,
   Śrīdharācārya's quadratic completion and AP term-count formula, binary exponentiation (`3 * 2^36`),
   combined power-series identities (Rules 102–105), Śrīdhara's refutation of the gross area rule
   on `(13, 13, 24)`, exact trapezium area, and refutation of Rule 117's unconditional quadrilateral
   area formula.
2. **Jordanus de Nemore (*De numeris datis*, c. 1220–1235 CE, Treutlein 1879)** — 15 entries
   spanning Books I–IV: Props. I.1–7, I.26, I.29 (golden section), II.1 & II.6 (proportions),
   III.1–2, III.4–5 (three continued proportionals), III.9–10 (four proportionals), and IV.8–9,
   IV.11–13 (canonical and scaled quadratic normal forms including double-root cases).
3. **Proclus Diadochus (*In primum Euclidis*, c. 440–485 CE, Friedlein 1873)** — 7 entries
   covering Proclus's sliding-segment ellipse locus (trammel of Archimedes), Thales's diameter
   bisection and vertical angles, Pythagoras's and Plato's Pythagorean-triple rules (on I.47),
   converse of the Pythagorean theorem (I.48), and refutation of Proclus's Axiom / Parallel
   Postulate V in the Poincaré upper half-plane model `ℍ²`.
4. **John Philoponus (*In Nicomachum*, c. 520–550 CE, Hoche 1864–1867)** — 8 entries covering
   refutation of alternating terminal digits `6`/`8`, Philoponus's general abundance theorem for
   composite Mersenne numbers `2^(n-1) * (2^n - 1)` (exemplified by `8 * 15 = 120`), odd-sum-equals-
   square, pentagonal numbers and `P_{n+1} = (n+1)^2 + T_n`, square pyramidal numbers, squares as
   arithmetic means of flanking oblong numbers, Book II mean proportions, and the "most perfect"
   musical proportion `(6, 8, 9, 12)`.

Every theorem is proved without `sorry`, `native_decide`, or custom axioms, using standard Lean 4
(`v4.37.0-rc2`) + Mathlib tactics only.
-/

namespace OldestOpen1277.EuropeIndiaGreekWave4

/-! ## Auxiliary Helpers -/

/-- Śrīdhara's binary-exponentiation evaluator (`PG` Rule 94): `false` = square, `true` = multiply by `r`. -/
def srBinEval (r : ℚ) : List Bool → ℚ
  | [] => 1
  | false :: rest =>
    let h := srBinEval r rest
    h * h
  | true :: rest => r * srBinEval r rest

/-- Exponent encoded by Śrīdhara's binary-exponentiation mark list (`false` = halve/double,
`true` = decrement/increment). -/
def srBinExp : List Bool → ℕ
  | [] => 0
  | false :: rest => 2 * srBinExp rest
  | true :: rest => srBinExp rest + 1

/-- Squared Euclidean distance in `ℝ × ℝ`. -/
def distSq (P Q : ℝ × ℝ) : ℝ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- Geodesics in the Poincaré upper half-plane model `ℍ² = {(x, y) : ℝ × ℝ | 0 < y}`:
vertical rays `x = c` or upper semicircles `(x - c)^2 + y^2 = r^2` (`r > 0`). -/
inductive H2Line : Type
  | vert (c : ℝ)
  | semi (c r : ℝ) (hr : 0 < r)

/-- Incidence of a point `p ∈ ℝ × ℝ` with a hyperbolic geodesic in `ℍ²`. -/
def H2Mem (p : ℝ × ℝ) : H2Line → Prop
  | .vert c => 0 < p.2 ∧ p.1 = c
  | .semi c r _ => 0 < p.2 ∧ (p.1 - c) ^ 2 + p.2 ^ 2 = r ^ 2

/-- Two hyperbolic geodesics intersect in `ℍ²`. -/
def H2Meets (L₁ L₂ : H2Line) : Prop :=
  ∃ p : ℝ × ℝ, H2Mem p L₁ ∧ H2Mem p L₂

private lemma choose_mul_succ (n k : ℕ) :
    (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
  induction n generalizing k with
  | zero => simp [Nat.choose]
  | succ m ih =>
    cases k with
    | zero => simp [Nat.choose]; omega
    | succ j =>
      by_cases hjm : j + 1 ≤ m
      · have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub, Nat.choose_succ_succ m (j + 1), mul_add, ih (j + 1),
            Nat.choose_succ_succ m j, mul_add, ← ih j, ← add_mul, ← add_mul]
        congr 1
        omega
      · have hlt1 : m < j + 1 := by omega
        have hlt2 : m < j + 2 := by omega
        have hsub : m + 1 - (j + 1) = 0 := by omega
        rw [Nat.choose_succ_succ m (j + 1), Nat.choose_eq_zero_of_lt hlt1,
            Nat.choose_eq_zero_of_lt hlt2, hsub]
        simp

private lemma sum_id_two (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, (k + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_sq_six (n : ℕ) :
    6 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_cube_four (n : ℕ) :
    4 * (∑ k ∈ Finset.range n, (k + 1) ^ 3) = (n ^ 2 + n) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_tet_six (n : ℕ) :
    6 * (∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1), (r + 1)) =
      (n ^ 2 + n) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have htri := sum_id_two (k + 1)
    have h6 : 6 * (∑ r ∈ Finset.range (k + 1), (r + 1)) = 3 * ((k + 1) * (k + 2)) := by
      calc 6 * (∑ r ∈ Finset.range (k + 1), (r + 1))
          = 3 * (2 * (∑ r ∈ Finset.range (k + 1), (r + 1))) := by ring
        _ = 3 * ((k + 1) * (k + 1 + 1)) := by rw [htri]
        _ = 3 * ((k + 1) * (k + 2)) := by ring
    rw [h6]
    ring

private lemma sum_pow_two_succ (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 : ℕ) ^ k) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma odd_not_dvd_pow_two {m : ℕ} (hm1 : 1 < m) (hodd : m % 2 = 1) :
    ∀ i : ℕ, ¬ (m ∣ 2 ^ i) := by
  intro i
  induction i with
  | zero =>
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  | succ k ih =>
    intro h
    have hcop : Nat.Coprime m 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2] at h
    exact ih (hcop.dvd_of_dvd_mul_left h)

/-! ## 1. Śrīdhara, *Pāṭīgaṇita* (c. 750–850 CE, Shukla 1959) -/

/-- **sridhara-pg-021-zero-rules** (PG Rule 21, Shukla p. 8).
Exact arithmetic operations with zero (cipher). -/
def SridharaPG021_ZeroRules : Prop :=
  ∀ a : ℚ,
    0 + a = a ∧ a + 0 = a ∧ a - 0 = a ∧
    0 * a = 0 ∧ a * 0 = 0 ∧ (a ≠ 0 → 0 / a = 0)

theorem SridharaPG021_ZeroRules_true : SridharaPG021_ZeroRules := by
  intro a
  exact ⟨zero_add a, add_zero a, sub_zero a, zero_mul a, mul_zero a, fun _ => zero_div a⟩

/-- **sridhara-pg-023-028-square-cube** (PG Rules 23 & 27–28, Shukla pp. 8, 11).
Place-value decimal squaring and cubing identities. -/
def SridharaPG023_SquareCube : Prop :=
  ∀ p d : ℤ,
    (10 * p + d) ^ 2 = 100 * p ^ 2 + 20 * p * d + d ^ 2 ∧
    (10 * p + d) ^ 3 = 1000 * p ^ 3 + 300 * p ^ 2 * d + 30 * p * d ^ 2 + d ^ 3

theorem SridharaPG023_SquareCube_true : SridharaPG023_SquareCube := by
  intro p d
  exact ⟨by ring, by ring⟩

/-- **sridhara-pg-032-035-fractions** (PG Rules 32–35, Shukla pp. 15–16).
Exact arithmetic operations on rational fractions. -/
def SridharaPG032_Fractions : Prop :=
  ∀ a b c d : ℚ, b ≠ 0 → d ≠ 0 →
    a / b + c / d = (a * d + b * c) / (b * d) ∧
    a / b - c / d = (a * d - b * c) / (b * d) ∧
    (a / b) * (c / d) = (a * c) / (b * d) ∧
    (c ≠ 0 → (a / b) / (c / d) = (a * d) / (b * c)) ∧
    (a / b) ^ 2 = a ^ 2 / b ^ 2 ∧
    (a / b) ^ 3 = a ^ 3 / b ^ 3

theorem SridharaPG032_Fractions_true : SridharaPG032_Fractions := by
  intro a b c d hb hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hb, hd]
  · field_simp [hb, hd]
  · field_simp [hb, hd]
  · intro hc; field_simp [hb, hc, hd]
  · field_simp [hb]
  · field_simp [hb]

/-- **sridhara-pg-047-simple-interest** (PG Rule 47 & Ex. 52, Shukla p. 31).
Separation of capital and interest from total amount `M`, plus Ex. 52 (`60` and `36`). -/
def SridharaPG047_SimpleInterest : Prop :=
  (∀ A t f t' M : ℚ, 0 < A → 0 < t → 0 < f → 0 < t' →
    let denom := A * t + f * t'
    let cap := A * t * M / denom
    let intr := f * t' * M / denom
    cap + intr = M ∧ intr * (A * t) = cap * (f * t')) ∧
  ((100 * 1 * 96 : ℚ) / (100 * 1 + 5 * 12) = 60 ∧
   (5 * 12 * 96 : ℚ) / (100 * 1 + 5 * 12) = 36)

theorem SridharaPG047_SimpleInterest_true : SridharaPG047_SimpleInterest := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro A t f t' M hA ht hf ht'
  dsimp only
  have hden : A * t + f * t' ≠ 0 := ne_of_gt (by positivity)
  exact ⟨by field_simp [hden], by field_simp [hden]⟩

/-- **sridhara-pg-069-cistern-drains** (PG Rule 69, Shukla p. 55).
Combined filling time `T = 1 / ∑ (1 / t_i)` for `n ≥ 1` simultaneous drains. -/
def SridharaPG069_CisternDrains : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ t : ℕ → ℚ, (∀ i ∈ Finset.range n, 0 < t i) →
    let T := 1 / (∑ i ∈ Finset.range n, 1 / t i)
    (∑ i ∈ Finset.range n, T / t i) = 1

theorem SridharaPG069_CisternDrains_true : SridharaPG069_CisternDrains := by
  intro n hn t ht
  dsimp only
  have h0mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have h0pos : 0 < 1 / t 0 := one_div_pos.mpr (ht 0 h0mem)
  have hnn : ∀ i ∈ Finset.range n, (0 : ℚ) ≤ 1 / t i := fun i hi =>
    le_of_lt (one_div_pos.mpr (ht i hi))
  have hSpos : 0 < ∑ i ∈ Finset.range n, 1 / t i :=
    lt_of_lt_of_le h0pos (Finset.single_le_sum hnn h0mem)
  have hS0 : (∑ i ∈ Finset.range n, 1 / t i) ≠ 0 := ne_of_gt hSpos
  have hrew :
      (∑ i ∈ Finset.range n, (1 / (∑ j ∈ Finset.range n, 1 / t j)) / t i) =
      (1 / (∑ j ∈ Finset.range n, 1 / t j)) * (∑ i ∈ Finset.range n, 1 / t i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_one_div]
  rw [hrew, one_div_mul_cancel hS0]

/-- **sridhara-pg-072-savours-combinations** (PG Rule 72 & Ex. 95, Shukla p. 58).
Falling-factorial product formula for combinations `C(n, r)` and the 6 savours (`63`). -/
def SridharaPG072_SavoursCombinations : Prop :=
  (∀ n r : ℕ, r.factorial * Nat.choose n r = ∏ i ∈ Finset.range r, (n - i)) ∧
  (Nat.choose 6 1 = 6 ∧ Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧
   Nat.choose 6 4 = 15 ∧ Nat.choose 6 5 = 6 ∧ Nat.choose 6 6 = 1 ∧
   (∑ r ∈ Finset.range 6, Nat.choose 6 (r + 1)) = 63)

theorem SridharaPG072_SavoursCombinations_true : SridharaPG072_SavoursCombinations := by
  refine ⟨?_, by decide⟩
  intro n r
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ]
    calc (k + 1) * k.factorial * Nat.choose n (k + 1)
        = k.factorial * ((k + 1) * Nat.choose n (k + 1)) := by ring
      _ = k.factorial * ((n - k) * Nat.choose n k) := by rw [choose_mul_succ n k]
      _ = (k.factorial * Nat.choose n k) * (n - k) := by ring
      _ = (∏ i ∈ Finset.range k, (n - i)) * (n - k) := by rw [ih]

/-- **sridhara-pg-079-083-sredhiksetra** (PG Rules 79–83, Shukla pp. 66–67).
Trapezium series-figure (`śreḍhīkṣetra`) area identity and negative-base crossed-triangle altitudes. -/
def SridharaPG079_Sredhiksetra : Prop :=
  (∀ a d : ℚ, ∀ k : ℕ,
    let base := a - d / 2
    ((base + (k : ℚ) * d) + (base + ((k : ℚ) + 1) * d)) / 2 = a + (k : ℚ) * d) ∧
  (∀ a d : ℚ, d ≠ 0 →
    let base := a - d / 2
    let face := a + d / 2
    let h₁ := (2 * a + d) / (2 * d)
    let h₂ := (d - 2 * a) / (2 * d)
    h₁ = face / (face - base) ∧
    h₁ + h₂ = 1 ∧
    (face * h₁ + base * h₂) / 2 = a)

theorem SridharaPG079_Sredhiksetra_true : SridharaPG079_Sredhiksetra := by
  refine ⟨fun a d k => by dsimp only; ring, ?_⟩
  intro a d hd
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hd]; ring
  · field_simp [hd]; ring
  · field_simp [hd]; ring

/-- **sridhara-pg-085-087-ap-quadratic** (PG Rules 85 & 87, Shukla p. 71).
Śrīdharācārya's `4A`-quadratic completion and AP number-of-terms inversion formula. -/
def SridharaPG085_APQuadratic : Prop :=
  (∀ A B x : ℝ, 4 * A * (A * x ^ 2 + B * x) + B ^ 2 = (2 * A * x + B) ^ 2) ∧
  (∀ a d n s : ℝ, 0 < a → 0 < d → 1 ≤ n →
    2 * s = n * (2 * a + (n - 1) * d) →
    (Real.sqrt (8 * d * s + (2 * a - d) ^ 2) - 2 * a + d) / (2 * d) = n)

theorem SridharaPG085_APQuadratic_true : SridharaPG085_APQuadratic := by
  refine ⟨fun A B x => by ring, ?_⟩
  intro a d n s ha hd hn hs
  have hdisc : 8 * d * s + (2 * a - d) ^ 2 = (2 * d * n + 2 * a - d) ^ 2 := by
    have : 8 * d * s = 4 * d * (2 * s) := by ring
    rw [this, hs]
    ring
  have hnn : 0 ≤ 2 * d * n + 2 * a - d := by nlinarith
  have hdn : d ≠ 0 := ne_of_gt hd
  rw [hdisc, Real.sqrt_sq hnn]
  field_simp [hdn]
  ring

/-- **sridhara-pg-094-binary-exp-36** (PG Rule 94 & Ex. 108, Shukla pp. 75–76).
Correctness of Śrīdhara's binary-exponentiation algorithm and his 36-month doubling trace
`[s, s, m, s, s, s, m]` giving `3 * 2^36 = 206158430208`. -/
def SridharaPG094_BinaryExp36 : Prop :=
  (∀ (r : ℚ) (steps : List Bool), srBinEval r steps = r ^ srBinExp steps) ∧
  (∀ n : ℕ, ∃ steps : List Bool, srBinExp steps = n) ∧
  (srBinExp [false, false, true, false, false, false, true] = 36 ∧
   3 * srBinEval 2 [false, false, true, false, false, false, true] = 206158430208)

theorem SridharaPG094_BinaryExp36_true : SridharaPG094_BinaryExp36 := by
  refine ⟨?_, ?_, by decide, by norm_num [srBinEval]⟩
  · intro r steps
    induction steps with
    | nil => simp [srBinEval, srBinExp]
    | cons b rest ih =>
      cases b with
      | false =>
        simp only [srBinEval, srBinExp]
        rw [ih, two_mul, pow_add]
      | true =>
        simp only [srBinEval, srBinExp]
        rw [ih, pow_succ']
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact ⟨[], rfl⟩
      | succ m =>
        by_cases heven : (m + 1) % 2 = 0
        · rcases ih ((m + 1) / 2) (by omega) with ⟨steps, hsteps⟩
          refine ⟨false :: steps, ?_⟩
          simp only [srBinExp, hsteps]
          omega
        · rcases ih m (by omega) with ⟨steps, hsteps⟩
          exact ⟨true :: steps, by simp only [srBinExp, hsteps]⟩

/-- **sridhara-pg-102-combined-sq-sum** (PG Rule 102 & Ex. 116, Shukla pp. 82–83).
Combined identity `2 * ((∑ r) + n^2 + n^3) = n*(n+1)*(2n+1)` and sum of squares (`n = 5 -> 165, 55`). -/
def SridharaPG102_CombinedSqSum : Prop :=
  (∀ n : ℕ,
    2 * ((∑ r ∈ Finset.range n, (r + 1)) + n ^ 2 + n ^ 3) = n * (n + 1) * (2 * n + 1) ∧
    6 * (∑ r ∈ Finset.range n, (r + 1) ^ 2) = n * (n + 1) * (2 * n + 1)) ∧
  ((∑ r ∈ Finset.range 5, (r + 1)) + 5 ^ 2 + 5 ^ 3 = 165 ∧
   (∑ r ∈ Finset.range 5, (r + 1) ^ 2) = 55)

theorem SridharaPG102_CombinedSqSum_true : SridharaPG102_CombinedSqSum := by
  refine ⟨?_, by decide⟩
  intro n
  refine ⟨?_, sum_sq_six n⟩
  have htri := sum_id_two n
  calc 2 * ((∑ r ∈ Finset.range n, (r + 1)) + n ^ 2 + n ^ 3)
      = 2 * (∑ r ∈ Finset.range n, (r + 1)) + 2 * n ^ 2 + 2 * n ^ 3 := by ring
    _ = n * (n + 1) + 2 * n ^ 2 + 2 * n ^ 3 := by rw [htri]
    _ = n * (n + 1) * (2 * n + 1) := by ring

/-- **sridhara-pg-103-cubes-tetrahedral** (PG Rule 103 & Ex. 117, Shukla p. 83).
Sum of cubes and tetrahedral sum of triangular numbers (`n = 10 -> 3025, 220`). -/
def SridharaPG103_CubesTetrahedral : Prop :=
  (∀ n : ℕ,
    4 * (∑ r ∈ Finset.range n, (r + 1) ^ 3) = (n ^ 2 + n) ^ 2 ∧
    6 * (∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1), (r + 1)) = (n ^ 2 + n) * (n + 2)) ∧
  ((∑ r ∈ Finset.range 10, (r + 1) ^ 3) = 3025 ∧
   (∑ m ∈ Finset.range 10, ∑ r ∈ Finset.range (m + 1), (r + 1)) = 220)

theorem SridharaPG103_CubesTetrahedral_true : SridharaPG103_CubesTetrahedral := by
  exact ⟨fun n => ⟨sum_cube_four n, sum_tet_six n⟩, by decide⟩

/-- **sridhara-pg-104-triple-series-sum** (PG Rule 104 & Ex. 118, Shukla pp. 83–84).
Combined sum of tetrahedral, square, and cube series (`n = 6 -> 588`). -/
def SridharaPG104_TripleSeriesSum : Prop :=
  (∀ n : ℕ,
    4 * ((∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1), (r + 1)) +
         (∑ r ∈ Finset.range n, (r + 1) ^ 2) +
         (∑ r ∈ Finset.range n, (r + 1) ^ 3)) =
      n * (n + 1) ^ 2 * (n + 2)) ∧
  ((∑ m ∈ Finset.range 6, ∑ r ∈ Finset.range (m + 1), (r + 1)) +
   (∑ r ∈ Finset.range 6, (r + 1) ^ 2) +
   (∑ r ∈ Finset.range 6, (r + 1) ^ 3) = 588)

theorem SridharaPG104_TripleSeriesSum_true : SridharaPG104_TripleSeriesSum := by
  refine ⟨?_, by decide⟩
  intro n
  have htet := sum_tet_six n
  have hsq := sum_sq_six n
  have hcu := sum_cube_four n
  have h12 :
      3 * (4 * ((∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1), (r + 1)) +
                (∑ r ∈ Finset.range n, (r + 1) ^ 2) +
                (∑ r ∈ Finset.range n, (r + 1) ^ 3))) =
      3 * (n * (n + 1) ^ 2 * (n + 2)) := by
    calc 3 * (4 * ((∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1), (r + 1)) +
                   (∑ r ∈ Finset.range n, (r + 1) ^ 2) +
                   (∑ r ∈ Finset.range n, (r + 1) ^ 3)))
        = 2 * (6 * (∑ m ∈ Finset.range n, ∑ r ∈ Finset.range (m + 1), (r + 1))) +
          2 * (6 * (∑ r ∈ Finset.range n, (r + 1) ^ 2)) +
          3 * (4 * (∑ r ∈ Finset.range n, (r + 1) ^ 3)) := by ring
      _ = 2 * ((n ^ 2 + n) * (n + 2)) + 2 * (n * (n + 1) * (2 * n + 1)) +
          3 * ((n ^ 2 + n) ^ 2) := by rw [htet, hsq, hcu]
      _ = 3 * (n * (n + 1) ^ 2 * (n + 2)) := by ring
  omega

/-- **sridhara-pg-105-ap-squares-sum** (PG Rule 105 & Ex. 119, Shukla p. 84).
Sum of squares of an arithmetic progression (`a = 2, d = 3, n = 6 -> 699`). -/
def SridharaPG105_APSquaresSum : Prop :=
  (∀ a d : ℚ, ∀ n : ℕ,
    (∑ k ∈ Finset.range n, (a + (k : ℚ) * d) ^ 2) =
      a * (∑ k ∈ Finset.range n, (a + 2 * (k : ℚ) * d)) +
      d ^ 2 * (∑ k ∈ Finset.range n, ((k : ℚ) ^ 2))) ∧
  ((∑ k ∈ Finset.range 6, (2 + (k : ℚ) * 3) ^ 2) = 699)

theorem SridharaPG105_APSquaresSum_true : SridharaPG105_APSquaresSum := by
  refine ⟨?_, by norm_num [Finset.sum_range_succ, Finset.sum_range_zero]⟩
  intro a d n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- **sridhara-pg-112-114-gross-area-refutation** (PG Rules 112–114, Shukla pp. 87–88).
Śrīdhara's refutation of the gross area rule on the `(13, 13, 24)` isosceles triangle
(`gross = 156 ≠ 60 = true area`). -/
def SridharaPG112_GrossAreaRefutation : Prop :=
  ((24 + 0) / 2 : ℚ) * ((13 + 13) / 2) = 156 ∧
  (5 : ℚ) ^ 2 + 12 ^ 2 = 13 ^ 2 ∧
  ((24 / 2 : ℚ) * 5 = 60) ∧
  (156 : ℚ) ≠ 60

theorem SridharaPG112_GrossAreaRefutation_true : SridharaPG112_GrossAreaRefutation := by
  unfold SridharaPG112_GrossAreaRefutation
  norm_num

/-- **sridhara-pg-115-trapezium-area** (PG Rule 115 & Ex. 128, Shukla pp. 88–89).
Exact trapezium area `((b + f) / 2) * h` and Ex. 128 (`b = 39, f = 25, h = 24 -> 768`). -/
def SridharaPG115_TrapeziumArea : Prop :=
  (∀ x₁ f x₂ h : ℚ,
    f * h + (x₁ * h) / 2 + (x₂ * h) / 2 = (((x₁ + f + x₂) + f) / 2) * h) ∧
  ((7 : ℚ) ^ 2 + 24 ^ 2 = 25 ^ 2 ∧ ((39 + 25) / 2 : ℚ) * 24 = 768)

theorem SridharaPG115_TrapeziumArea_true : SridharaPG115_TrapeziumArea := by
  exact ⟨fun x₁ f x₂ h => by ring, by norm_num⟩

/-- **sridhara-pg-117-quad-area-general-false** (PG Rule 117, Shukla p. 90 — FALSE).
Claim that Brahmagupta's formula applies unconditionally to all quadrilaterals (refuted on a rhombus). -/
def SridharaPG117_QuadAreaGeneral : Prop :=
  ∀ a d : ℝ, 0 < a → 0 < d → d < 2 * a →
    d * Real.sqrt (a ^ 2 - (d / 2) ^ 2) = Real.sqrt ((2 * a - a) ^ 4)

theorem SridharaPG117_QuadAreaGeneral_false : ¬ SridharaPG117_QuadAreaGeneral := by
  intro h
  have h1 := h 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hsq : (Real.sqrt (1 ^ 2 - (1 / 2 : ℝ) ^ 2)) ^ 2 = (Real.sqrt ((2 * 1 - 1 : ℝ) ^ 4)) ^ 2 := by
    have : Real.sqrt (1 ^ 2 - (1 / 2 : ℝ) ^ 2) = Real.sqrt ((2 * 1 - 1 : ℝ) ^ 4) := by linarith
    rw [this]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ## 2. Jordanus de Nemore, *De numeris datis* (c. 1220–1235 CE, Treutlein 1879) -/

/-- **jordanus-dnd-01-sum-diff** (Book I, Prop. 1; Treutlein §1, p. 135). -/
def JordanusDND01_SumDiff : Prop :=
  (∀ x y s d : ℚ, x + y = s → x - y = d → y = (s - d) / 2 ∧ x = (s + d) / 2) ∧
  ((10 - 2 : ℚ) / 2 = 4 ∧ (10 + 2 : ℚ) / 2 = 6)

theorem JordanusDND01_SumDiff_true : JordanusDND01_SumDiff := by
  exact ⟨fun x y s d hs hd => ⟨by linarith, by linarith⟩, by norm_num⟩

/-- **jordanus-dnd-02-chain-diffs** (Book I, Prop. 2; Treutlein §2, p. 135). -/
def JordanusDND02_ChainDiffs : Prop :=
  (∀ a b c d e f g h : ℚ,
    b + c + d + e = a → f = b - e → g = c - e → h = d - e →
    4 * e = a - (f + g + h)) ∧
  ((15 : ℚ) + 11 + 8 + 6 = 40 ∧ 15 - 11 = 4 ∧ 11 - 8 = 3 ∧ 8 - 6 = 2)

theorem JordanusDND02_ChainDiffs_true : JordanusDND02_ChainDiffs := by
  exact ⟨fun a b c d e f g h hs hf hg hh => by linarith, by norm_num⟩

/-- **jordanus-dnd-03-sum-prod** (Book I, Prop. 3; Treutlein §3, pp. 135–136). -/
def JordanusDND03_SumProd : Prop :=
  (∀ x y s p : ℚ, x + y = s → x * y = p → (x - y) ^ 2 = s ^ 2 - 4 * p) ∧
  ((7 : ℚ) + 3 = 10 ∧ 7 * 3 = 21 ∧ (10 : ℚ) ^ 2 - 4 * 21 = 4 ^ 2)

theorem JordanusDND03_SumProd_true : JordanusDND03_SumProd := by
  refine ⟨?_, by norm_num⟩
  intro x y s p hs hp
  rw [← hs, ← hp]
  ring

/-- **jordanus-dnd-04-sum-sumsq** (Book I, Prop. 4; Treutlein §4, p. 136). -/
def JordanusDND04_SumSumSq : Prop :=
  (∀ x y s q : ℚ, x + y = s → x ^ 2 + y ^ 2 = q → (x - y) ^ 2 = 2 * q - s ^ 2) ∧
  ((7 : ℚ) + 3 = 10 ∧ 7 ^ 2 + 3 ^ 2 = 58 ∧ 2 * (58 : ℚ) - 10 ^ 2 = 4 ^ 2)

theorem JordanusDND04_SumSumSq_true : JordanusDND04_SumSumSq := by
  refine ⟨?_, by norm_num⟩
  intro x y s q hs hq
  rw [← hs, ← hq]
  ring

/-- **jordanus-dnd-05-diff-prod** (Book I, Prop. 5; Treutlein §5, p. 136). -/
def JordanusDND05_DiffProd : Prop :=
  (∀ x y d p : ℚ, x - y = d → x * y = p → (x + y) ^ 2 = d ^ 2 + 4 * p) ∧
  ((8 : ℚ) - 2 = 6 ∧ 8 * 2 = 16 ∧ (6 : ℚ) ^ 2 + 4 * 16 = 10 ^ 2)

theorem JordanusDND05_DiffProd_true : JordanusDND05_DiffProd := by
  refine ⟨?_, by norm_num⟩
  intro x y d p hd hp
  rw [← hd, ← hp]
  ring

/-- **jordanus-dnd-06-diff-sumsq** (Book I, Prop. 6; Treutlein §6, p. 136). -/
def JordanusDND06_DiffSumSq : Prop :=
  (∀ x y d q : ℚ, x - y = d → x ^ 2 + y ^ 2 = q → (x + y) ^ 2 = 2 * q - d ^ 2) ∧
  ((8 : ℚ) - 2 = 6 ∧ 8 ^ 2 + 2 ^ 2 = 68 ∧ 2 * (68 : ℚ) - 6 ^ 2 = 10 ^ 2)

theorem JordanusDND06_DiffSumSq_true : JordanusDND06_DiffSumSq := by
  refine ⟨?_, by norm_num⟩
  intro x y d q hd hq
  rw [← hd, ← hq]
  ring

/-- **jordanus-dnd-07-part-and-prod** (Book I, Prop. 7; Treutlein §7, p. 136). -/
def JordanusDND07_PartAndProd : Prop :=
  (∀ a b d : ℚ, a * (a + b) = d → (2 * a + b) ^ 2 = 4 * d + b ^ 2) ∧
  ((4 : ℚ) * (4 + 6) = 40 ∧ 4 * (40 : ℚ) + 6 ^ 2 = 14 ^ 2)

theorem JordanusDND07_PartAndProd_true : JordanusDND07_PartAndProd := by
  refine ⟨?_, by norm_num⟩
  intro a b d hd
  rw [← hd]
  ring

/-- **jordanus-dnd-26-linear-quotients** (Book I, Prop. 26; Treutlein §26, p. 142). -/
def JordanusDND26_LinearQuotients : Prop :=
  (∀ a b c d s k : ℚ, c ≠ 0 → d ≠ 0 → c - d ≠ 0 →
    a + b = s → a / c + b / d = k →
    a = c * (s - d * k) / (c - d) ∧ b = d * (c * k - s) / (c - d)) ∧
  ((6 : ℚ) + 4 = 10 ∧ (6 : ℚ) / 3 + 4 / 2 = 4)

theorem JordanusDND26_LinearQuotients_true : JordanusDND26_LinearQuotients := by
  refine ⟨?_, by norm_num⟩
  intro a b c d s k hc hd hcd hs hk
  have hk' : a * d + b * c = k * (c * d) := by
    have : (a / c + b / d) * (c * d) = k * (c * d) := congrArg (· * (c * d)) hk
    have hlhs : (a / c + b / d) * (c * d) = a * d + b * c := by
      field_simp [hc, hd]
    linarith
  constructor
  · field_simp [hcd]
    linear_combination c * hs - hk'
  · field_simp [hcd]
    linear_combination -d * hs + hk'

/-- **jordanus-dnd-29-extreme-mean** (Book I, Prop. 29; Treutlein §29, p. 143).
Golden-section division `(a + b) * b = a^2` implies `(2a + (a+b))^2 = 5*(a+b)^2` and
`a = (a + b) * (√5 - 1) / 2`. -/
def JordanusDND29_ExtremeMean : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → (a + b) * b = a ^ 2 →
    (2 * a + (a + b)) ^ 2 = 5 * (a + b) ^ 2 ∧
    a = (a + b) * (Real.sqrt 5 - 1) / 2

theorem JordanusDND29_ExtremeMean_true : JordanusDND29_ExtremeMean := by
  intro a b ha hb h
  have hsq : (2 * a + (a + b)) ^ 2 = 5 * (a + b) ^ 2 := by
    linear_combination -4 * h
  refine ⟨hsq, ?_⟩
  have hpos1 : 0 < 2 * a + (a + b) := by linarith
  have hpos2 : 0 < Real.sqrt 5 * (a + b) := by
    have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hsq2 : (2 * a + (a + b)) ^ 2 = (Real.sqrt 5 * (a + b)) ^ 2 := by
    have h5sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (2 * a + (a + b)) ^ 2 = 5 * (a + b) ^ 2 := hsq
      _ = (Real.sqrt 5) ^ 2 * (a + b) ^ 2 := by rw [h5sq]
      _ = (Real.sqrt 5 * (a + b)) ^ 2 := by ring
  have heq : 2 * a + (a + b) = Real.sqrt 5 * (a + b) := by nlinarith
  linear_combination (1 / 2 : ℝ) * heq

/-- **jordanus-dnd-30-35-proportions** (Book II, Props. 1 & 6; Treutlein §§30, 35, pp. 143–144). -/
def JordanusDND30_Proportions : Prop :=
  (∀ a b c d : ℚ, a ≠ 0 → b ≠ 0 → d ≠ 0 → a / b = c / d → d = b * c / a) ∧
  (∀ x y s r : ℚ, r + 1 ≠ 0 → x + y = s → x = r * y →
    y = s / (r + 1) ∧ x = r * s / (r + 1)) ∧
  ((20 : ℚ) / 16 = 5 / 4 ∧ (8 : ℚ) + 2 = 10 ∧ (8 : ℚ) = 4 * 2)

theorem JordanusDND30_Proportions_true : JordanusDND30_Proportions := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro a b c d ha hb hd h
    have hcross : a * d = b * c := by
      have := (div_eq_div_iff hb hd).mp h
      linear_combination this
    field_simp [ha]
    linear_combination hcross
  · intro x y s r hr hs hx
    have hy : y = s / (r + 1) := by
      field_simp [hr]
      linear_combination hs - hx
    refine ⟨hy, ?_⟩
    rw [hx, hy]
    field_simp [hr]

/-- **jordanus-dnd-63-64-cont-prop** (Book III, Props. 1–2; Treutlein §§63–64, p. 156). -/
def JordanusDND63_ContProp : Prop :=
  (∀ a b c r : ℚ, b ≠ 0 → a * c = b ^ 2 → (a + c) / b = r →
    (a / b - c / b) ^ 2 = r ^ 2 - 4) ∧
  (∀ a b c s : ℚ, a * c = b ^ 2 → b + c = s →
    (2 * b + a) ^ 2 = 4 * a * s + a ^ 2) ∧
  ((9 : ℚ) * 16 = 12 ^ 2 ∧ (12 : ℚ) + 16 = 28 ∧ (2 * 12 + 9 : ℚ) ^ 2 = 4 * 9 * 28 + 9 ^ 2)

theorem JordanusDND63_ContProp_true : JordanusDND63_ContProp := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro a b c r hb hprop hr
    rw [← hr]
    field_simp [hb]
    linear_combination -4 * hprop
  · intro a b c s hprop hs
    rw [← hs]
    linear_combination -4 * hprop

/-- **jordanus-dnd-66-67-cont-prop-sums** (Book III, Props. 4–5; Treutlein §§66–67, pp. 156–157). -/
def JordanusDND66_ContPropSums : Prop :=
  (∀ a b c s : ℚ, a * c = b ^ 2 → a + 2 * b = s →
    (b + c) ^ 2 = c * (s + c)) ∧
  (∀ a b c s q : ℚ, 1 + q + q ^ 2 ≠ 0 → a + b + c = s → b = q * c → a = q ^ 2 * c →
    c = s / (1 + q + q ^ 2)) ∧
  ((8 : ℚ) * 2 = 4 ^ 2 ∧ (8 : ℚ) + 2 * 4 = 16 ∧ (4 + 2 : ℚ) ^ 2 = 2 * (16 + 2)) ∧
  ((4 : ℚ) + 6 + 9 = 19 ∧ (4 : ℚ) * 9 = 6 ^ 2 ∧ (9 : ℚ) / 4 = (3 / 2 : ℚ) ^ 2)

theorem JordanusDND66_ContPropSums_true : JordanusDND66_ContPropSums := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro a b c s hprop hs
    rw [← hs]
    linear_combination -hprop
  · intro a b c s q hq hs hb ha
    field_simp [hq]
    rw [← hs, ha, hb]
    ring

/-- **jordanus-dnd-71-72-four-prop** (Book III, Props. 9–10; Treutlein §§71–72, pp. 158–159). -/
def JordanusDND71_FourProp : Prop :=
  (∀ a b c d s : ℚ, a * d = b * c → b + c = s → (b - c) ^ 2 = s ^ 2 - 4 * a * d) ∧
  (∀ a b c d δ : ℚ, a * d = b * c → b - c = δ → (b + c) ^ 2 = δ ^ 2 + 4 * a * d) ∧
  ((15 : ℚ) * 6 = 10 * 9 ∧ (10 : ℚ) + 9 = 19 ∧
   (12 : ℚ) * 3 = 9 * 4 ∧ (9 : ℚ) - 4 = 5)

theorem JordanusDND71_FourProp_true : JordanusDND71_FourProp := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro a b c d s hprop hs
    rw [← hs]
    linear_combination 4 * hprop
  · intro a b c d δ hprop hδ
    rw [← hδ]
    linear_combination -4 * hprop

/-- **jordanus-dnd-88-89-quadratics** (Book IV, Props. 8–9; Treutlein §§88–89, p. 164).
Canonical monic quadratic equations and double roots of `x^2 + c = k*x`. -/
def JordanusDND88_Quadratics : Prop :=
  (∀ x k c : ℝ, x ^ 2 + k * x = c ↔ (x + k / 2) ^ 2 = c + (k / 2) ^ 2) ∧
  (∀ k c : ℝ, c < (k / 2) ^ 2 →
    let d := Real.sqrt ((k / 2) ^ 2 - c)
    let x₁ := k / 2 - d
    let x₂ := k / 2 + d
    x₁ ^ 2 + c = k * x₁ ∧ x₂ ^ 2 + c = k * x₂ ∧ x₁ ≠ x₂) ∧
  ((4 : ℚ) ^ 2 + 5 * 4 = 36 ∧ (2 : ℚ) ^ 2 + 8 = 6 * 2 ∧ (4 : ℚ) ^ 2 + 8 = 6 * 4)

theorem JordanusDND88_Quadratics_true : JordanusDND88_Quadratics := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x k c
    constructor <;> intro h <;> linear_combination h
  · intro k c hlt
    dsimp only
    have hpos : 0 < (k / 2) ^ 2 - c := by linarith
    have hdpos : 0 < Real.sqrt ((k / 2) ^ 2 - c) := Real.sqrt_pos.mpr hpos
    have hdsq : (Real.sqrt ((k / 2) ^ 2 - c)) ^ 2 = (k / 2) ^ 2 - c :=
      Real.sq_sqrt (le_of_lt hpos)
    refine ⟨?_, ?_, by linarith⟩
    · linear_combination hdsq
    · linear_combination hdsq

/-- **jordanus-dnd-91-93-scaled-quadratics** (Book IV, Props. 11–13; Treutlein §§91–93, p. 165).
Reduction of scaled quadratics and Jordanus's three worked examples (`6`; `10` & `50`; `4`). -/
def JordanusDND91_ScaledQuadratics : Prop :=
  (∀ p q c x : ℚ, p ≠ 0 →
    (p * x ^ 2 + q * x = c ↔ x ^ 2 + (q / p) * x = c / p) ∧
    (p * x ^ 2 + c = q * x ↔ x ^ 2 + c / p = (q / p) * x) ∧
    (p * x ^ 2 = q * x + c ↔ x ^ 2 = (q / p) * x + c / p)) ∧
  ((1 / 4 : ℚ) * 6 ^ 2 + (1 / 3) * 6 = 11 ∧
   (1 / 20 : ℚ) * 10 ^ 2 + 25 = 3 * 10 ∧
   (1 / 20 : ℚ) * 50 ^ 2 + 25 = 3 * 50 ∧
   (3 / 2 : ℚ) * 4 ^ 2 = 3 * 4 + 12)

theorem JordanusDND91_ScaledQuadratics_true : JordanusDND91_ScaledQuadratics := by
  refine ⟨?_, by norm_num⟩
  intro p q c x hp
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; field_simp [hp]; linear_combination h
    · intro h; have := congrArg (p * ·) h; field_simp [hp] at this; linear_combination this
  · constructor
    · intro h; field_simp [hp]; linear_combination h
    · intro h; have := congrArg (p * ·) h; field_simp [hp] at this; linear_combination this
  · constructor
    · intro h; field_simp [hp]; linear_combination h
    · intro h; have := congrArg (p * ·) h; field_simp [hp] at this; linear_combination this

/-! ## 3. Proclus Diadochus, *In primum Euclidis* (c. 440–485 CE, Friedlein 1873) -/

/-- **proclus-euclid-def04-ellipse-trammel** (Def. IV, Friedlein p. 106.9–19).
Sliding-segment locus (trammel of Archimedes): midpoint traces a circle, other points trace ellipses. -/
def ProclusDef04_EllipseTrammel : Prop :=
  (∀ a b X Y : ℝ, 0 < a → 0 < b → X ^ 2 + Y ^ 2 = (a + b) ^ 2 →
    let P : ℝ × ℝ := (b / (a + b) * X, a / (a + b) * Y)
    (P.1 / b) ^ 2 + (P.2 / a) ^ 2 = 1) ∧
  (∀ a X Y : ℝ, 0 < a → X ^ 2 + Y ^ 2 = (2 * a) ^ 2 →
    (X / 2) ^ 2 + (Y / 2) ^ 2 = a ^ 2)

theorem ProclusDef04_EllipseTrammel_true : ProclusDef04_EllipseTrammel := by
  constructor
  · intro a b X Y ha hb hXY
    dsimp only
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hab0 : a + b ≠ 0 := ne_of_gt (by linarith)
    have h1 : b / (a + b) * X / b = X / (a + b) := by field_simp [hb0, hab0]
    have h2 : a / (a + b) * Y / a = Y / (a + b) := by field_simp [ha0, hab0]
    rw [h1, h2]
    field_simp [hab0]
    linear_combination hXY
  · intro a X Y _ hXY
    linear_combination (1 / 4 : ℝ) * hXY

/-- **proclus-euclid-def17-thales-diameter** (Def. XVII, Friedlein p. 157.10–23).
Thales's diameter bisection via isometric reflection across the diameter. -/
def ProclusDef17_ThalesDiameter : Prop :=
  let R : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
  (∀ p : ℝ × ℝ, R (R p) = p) ∧
  (∀ p q : ℝ × ℝ, distSq (R p) (R q) = distSq p q) ∧
  (∀ p : ℝ × ℝ, ∀ r : ℝ,
    (p.1 ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2) ↔
    ((R p).1 ^ 2 + (R p).2 ^ 2 = r ^ 2 ∧ (R p).2 ≤ 0))

theorem ProclusDef17_ThalesDiameter_true : ProclusDef17_ThalesDiameter := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩; simp
  · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; unfold distSq; ring
  · rintro ⟨x, y⟩ r
    simp only [neg_sq, neg_nonpos]

/-- **proclus-euclid-post5-proclus-axiom-false** (Postulate V & Prop. XXIX, Friedlein pp. 191, 371 — FALSE).
Refutation of Proclus's Axiom ("a line meeting one of two parallel lines must meet the other") in
the Poincaré upper half-plane hyperbolic model `ℍ²`. -/
def ProclusPost5_ProclusAxiom : Prop :=
  ∀ L M₁ M₂ : H2Line, ¬ H2Meets L M₁ → H2Meets M₂ M₁ → H2Meets M₂ L

theorem ProclusPost5_ProclusAxiom_false : ¬ ProclusPost5_ProclusAxiom := by
  intro h
  let L : H2Line := H2Line.vert 3
  let M₁ : H2Line := H2Line.vert 0
  let M₂ : H2Line := H2Line.semi 0 1 (by norm_num)
  have hpar : ¬ H2Meets L M₁ := by
    rintro ⟨⟨x, y⟩, ⟨_, hx3⟩, ⟨_, hx0⟩⟩
    linarith
  have hmeet : H2Meets M₂ M₁ := by
    refine ⟨(0, 1), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, rfl⟩⟩
  rcases h L M₁ M₂ hpar hmeet with ⟨⟨x, y⟩, ⟨hy, hcirc⟩, ⟨_, hx3⟩⟩
  rw [hx3] at hcirc
  nlinarith

/-- **proclus-euclid-prop15-thales-vertical** (Prop. XV, Friedlein p. 299).
Thales's vertical angles theorem. -/
def ProclusProp15_ThalesVertical : Prop :=
  ∀ α β γ : ℝ, α + β = Real.pi → β + γ = Real.pi → α = γ

theorem ProclusProp15_ThalesVertical_true : ProclusProp15_ThalesVertical := by
  intro α β γ h1 h2
  linarith

/-- **proclus-euclid-prop47-pythagoras-triples** (Prop. XLVII, Friedlein p. 428.7–21).
Pythagoras's odd-number Pythagorean-triple formula `(2k+1, 2k^2+2k, 2k^2+2k+1)`. -/
def ProclusProp47_PythagorasTriples : Prop :=
  (∀ k : ℤ,
    let a := 2 * k + 1
    let b := 2 * k ^ 2 + 2 * k
    let c := b + 1
    2 * b = a ^ 2 - 1 ∧ a ^ 2 + b ^ 2 = c ^ 2) ∧
  ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2)

theorem ProclusProp47_PythagorasTriples_true : ProclusProp47_PythagorasTriples := by
  exact ⟨fun k => ⟨by ring, by ring⟩, by norm_num⟩

/-- **proclus-euclid-prop47-plato-triples** (Prop. XLVII, Friedlein pp. 428.21–429.8).
Plato's even-number Pythagorean-triple formula `(2m, m^2 - 1, m^2 + 1)`. -/
def ProclusProp47_PlatoTriples : Prop :=
  (∀ m : ℤ, (2 * m) ^ 2 + (m ^ 2 - 1) ^ 2 = (m ^ 2 + 1) ^ 2) ∧
  ((4 : ℤ) ^ 2 + 3 ^ 2 = 5 ^ 2)

theorem ProclusProp47_PlatoTriples_true : ProclusProp47_PlatoTriples := by
  exact ⟨fun m => by ring, by norm_num⟩

/-- **proclus-euclid-prop48-pythagoras-converse** (Prop. XLVIII, Friedlein p. 429.18–20).
Converse of the Pythagorean theorem: `AB^2 + AC^2 = BC^2 ↔ (B - A) · (C - A) = 0`. -/
def ProclusProp48_PythagorasConverse : Prop :=
  ∀ A B C : ℝ × ℝ,
    distSq B A + distSq C A = distSq B C ↔
      (B.1 - A.1) * (C.1 - A.1) + (B.2 - A.2) * (C.2 - A.2) = 0

theorem ProclusProp48_PythagorasConverse_true : ProclusProp48_PythagorasConverse := by
  rintro ⟨Ax, Ay⟩ ⟨Bx, By⟩ ⟨Cx, Cy⟩
  unfold distSq
  have hid :
      ((Bx - Ax) ^ 2 + (By - Ay) ^ 2) + ((Cx - Ax) ^ 2 + (Cy - Ay) ^ 2) -
        ((Bx - Cx) ^ 2 + (By - Cy) ^ 2) =
      2 * ((Bx - Ax) * (Cx - Ax) + (By - Ay) * (Cy - Ay)) := by ring
  constructor <;> intro h <;> linarith

/-! ## 4. John Philoponus, *In Nicomachi Arithmeticam introductionem* (c. 520–550 CE, Hoche 1864–1867) -/

/-- **philoponus-nic-1-16-alternating-6-8-false** (Book I, §ριε, Hoche I p. 32.25–26 — FALSE).
Claim that consecutive even perfect numbers alternate terminal decimal digits `6` and `8`. -/
def Philoponus1_16_Alternating6And8 : Prop :=
  OldestOpen1277.IamblichusBoethiusFibonacci.Alternating6And8

theorem Philoponus1_16_Alternating6And8_false : ¬ Philoponus1_16_Alternating6And8 :=
  OldestOpen1277.IamblichusBoethiusFibonacci.Alternating6And8_false

/-- **philoponus-nic-1-16-composite-mersenne-abundant** (Book I, §ριε, Hoche I pp. 32.25–33.4).
If `n ≥ 2` and `2^n - 1` has a nontrivial divisor `1 < d < 2^n - 1`, then `2^(n-1) * (2^n - 1)` is
strictly abundant; in Philoponus's example, `8 * 15 = 120` has proper-divisor sum `240 > 120`. -/
def Philoponus1_16_CompositeMersenneAbundant : Prop :=
  (∀ n d : ℕ, 2 ≤ n → 1 < d → d < 2 ^ n - 1 → d ∣ (2 ^ n - 1) →
    2 ^ (n - 1) * (2 ^ n - 1) < ∑ k ∈ (2 ^ (n - 1) * (2 ^ n - 1)).properDivisors, k) ∧
  ((∑ k ∈ (120 : ℕ).properDivisors, k) = 240 ∧ 120 < (240 : ℕ))

theorem Philoponus1_16_CompositeMersenneAbundant_true : Philoponus1_16_CompositeMersenneAbundant := by
  refine ⟨?_, by decide, by norm_num⟩
  intro n d hn hd1 hdm hdvd
  set m := 2 ^ n - 1 with hm_def
  set N := 2 ^ (n - 1) * m with hN_def
  have h2n_ge : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hm_ge : 3 ≤ m := by omega
  have hm_odd : m % 2 = 1 := by
    have heven : 2 ^ n % 2 = 0 := by
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have h1 : n - 1 + 1 = n := by omega
        calc 2 ^ n = 2 ^ (n - 1 + 1) := by rw [h1]
          _ = 2 * 2 ^ (n - 1) := by ring
      omega
    omega
  have hd_odd : d % 2 = 1 := by
    rcases hdvd with ⟨q, hq⟩
    have : (d * q) % 2 = 1 := by omega
    rw [Nat.mul_mod] at this
    rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
    · rw [h0] at this; omega
    · exact h1
  let A : Finset ℕ := (Finset.range n).image (fun k => 2 ^ k)
  let B : Finset ℕ := (Finset.range (n - 1)).image (fun k => 2 ^ k * m)
  have hA_sub : A ⊆ N.properDivisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hkn : k ≤ n - 1 := by
      have := Finset.mem_range.mp hk
      omega
    rw [Nat.mem_properDivisors]
    constructor
    · exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hkn) m
    · have hle : 2 ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) hkn
      have hpos : 0 < 2 ^ (n - 1) := by positivity
      calc 2 ^ k ≤ 2 ^ (n - 1) := hle
        _ < 2 ^ (n - 1) * m := lt_mul_of_one_lt_right hpos (by omega)
  have hB_sub : B ⊆ N.properDivisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have hkn : k < n - 1 := Finset.mem_range.mp hk
    rw [Nat.mem_properDivisors]
    constructor
    · exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (le_of_lt hkn)) m
    · have hlt : 2 ^ k < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by norm_num) hkn
      exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hd_mem : d ∈ N.properDivisors := by
    rw [Nat.mem_properDivisors]
    constructor
    · exact dvd_mul_of_dvd_right hdvd (2 ^ (n - 1))
    · have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
      calc d < m := hdm
        _ = 1 * m := (one_mul m).symm
        _ ≤ 2 ^ (n - 1) * m := Nat.mul_le_mul_right m hpos
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨j, _, hEq⟩
    have hm_dvd : m ∣ 2 ^ i := ⟨2 ^ j, by rw [mul_comm]; exact hEq.symm⟩
    exact odd_not_dvd_pow_two (by omega) hm_odd i hm_dvd
  have hd_notA : d ∉ A := by
    intro hdA
    rcases Finset.mem_image.mp hdA with ⟨i, _, hi⟩
    have : d ∣ 2 ^ i := ⟨1, by omega⟩
    exact odd_not_dvd_pow_two hd1 hd_odd i this
  have hd_notB : d ∉ B := by
    intro hdB
    rcases Finset.mem_image.mp hdB with ⟨j, _, hj⟩
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have : m ≤ 2 ^ j * m := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ 2 ^ j * m := Nat.mul_le_mul_right m hpos
    omega
  have hd_notAB : d ∉ A ∪ B := by
    simp [Finset.mem_union, hd_notA, hd_notB]
  have hsub : insert d (A ∪ B) ⊆ N.properDivisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxAB
    · exact hd_mem
    · rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact hA_sub hxA
      · exact hB_sub hxB
  have hsumA : ∑ x ∈ A, x = m := by
    have hinj : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, (2 : ℕ) ^ i = 2 ^ j → i = j :=
      fun i _ j _ h => Nat.pow_right_injective (by norm_num) h
    rw [Finset.sum_image hinj]
    have := sum_pow_two_succ n
    omega
  have hsumB : ∑ x ∈ B, x = (2 ^ (n - 1) - 1) * m := by
    have hinj : ∀ i ∈ Finset.range (n - 1), ∀ j ∈ Finset.range (n - 1),
        (2 : ℕ) ^ i * m = 2 ^ j * m → i = j := by
      intro i _ j _ h
      have hpow : (2 : ℕ) ^ i = 2 ^ j := Nat.eq_of_mul_eq_mul_right (by omega) h
      exact Nat.pow_right_injective (by norm_num) hpow
    rw [Finset.sum_image hinj, ← Finset.sum_mul]
    have := sum_pow_two_succ (n - 1)
    have hsub1 : (∑ k ∈ Finset.range (n - 1), (2 : ℕ) ^ k) = 2 ^ (n - 1) - 1 := by omega
    rw [hsub1]
  have hsum_le : ∑ x ∈ insert d (A ∪ B), x ≤ ∑ k ∈ N.properDivisors, k :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert hd_notAB, Finset.sum_union hdisjAB, hsumA, hsumB] at hsum_le
  have hpos2 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hAB : m + (2 ^ (n - 1) - 1) * m = N := by
    have : 1 + (2 ^ (n - 1) - 1) = 2 ^ (n - 1) := by omega
    calc m + (2 ^ (n - 1) - 1) * m
        = (1 + (2 ^ (n - 1) - 1)) * m := by ring
      _ = 2 ^ (n - 1) * m := by rw [this]
  rw [hAB] at hsum_le
  omega

/-- **philoponus-nic-2-09-odd-sum-square** (Book II, §λδ, Hoche II p. 9).
Sum of consecutive odd numbers equals a square (`1 + 3 = 4, 4 + 5 = 9`). -/
def Philoponus2_09_OddSumSquare : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range n, (2 * k + 1)) = n ^ 2

theorem Philoponus2_09_OddSumSquare_true : Philoponus2_09_OddSumSquare := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **philoponus-nic-2-10-pentagonal-numbers** (Book II, §§λϛ–μδ, Hoche II pp. 11–13).
Pentagonal numbers `P_n = ∑_{k=0}^{n-1} (3k + 1)` satisfy `2 * P_n = n*(3n - 1)` and
`P_{n+1} = (n + 1)^2 + T_n` (`1, 5, 12, 22, 35, 51`). -/
def Philoponus2_10_PentagonalNumbers : Prop :=
  (∀ n : ℕ, 2 * (∑ k ∈ Finset.range n, (3 * k + 1)) = n * (3 * n - 1)) ∧
  (∀ n : ℕ,
    (∑ k ∈ Finset.range (n + 1), (3 * k + 1)) =
      (n + 1) ^ 2 + (∑ k ∈ Finset.range n, (k + 1))) ∧
  ((∑ k ∈ Finset.range 1, (3 * k + 1)) = 1 ∧
   (∑ k ∈ Finset.range 2, (3 * k + 1)) = 5 ∧
   (∑ k ∈ Finset.range 3, (3 * k + 1)) = 12 ∧
   (∑ k ∈ Finset.range 4, (3 * k + 1)) = 22 ∧
   (∑ k ∈ Finset.range 5, (3 * k + 1)) = 35 ∧
   (∑ k ∈ Finset.range 6, (3 * k + 1)) = 51)

theorem Philoponus2_10_PentagonalNumbers_true : Philoponus2_10_PentagonalNumbers := by
  have h1 : ∀ n : ℕ, 2 * (∑ k ∈ Finset.range n, (3 * k + 1)) = n * (3 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases m with
      | zero => simp
      | succ j =>
        have hs1 : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
        have hs2 : 3 * (j + 1 + 1) - 1 = 3 * j + 5 := by omega
        rw [hs1, hs2]
        ring
  refine ⟨h1, ?_, by decide⟩
  intro n
  have hp := h1 (n + 1)
  have ht := sum_id_two n
  have hs : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
  rw [hs] at hp
  have h2 :
      2 * (∑ k ∈ Finset.range (n + 1), (3 * k + 1)) =
      2 * ((n + 1) ^ 2 + (∑ k ∈ Finset.range n, (k + 1))) := by
    calc 2 * (∑ k ∈ Finset.range (n + 1), (3 * k + 1))
        = (n + 1) * (3 * n + 2) := hp
      _ = 2 * (n + 1) ^ 2 + n * (n + 1) := by ring
      _ = 2 * (n + 1) ^ 2 + 2 * (∑ k ∈ Finset.range n, (k + 1)) := by rw [← ht]
      _ = 2 * ((n + 1) ^ 2 + (∑ k ∈ Finset.range n, (k + 1))) := by ring
  omega

/-- **philoponus-nic-2-14-square-pyramidal** (Book II, §μη, Hoche II p. 14).
Square pyramidal numbers `Pyr_4(n) = ∑_{k=1}^n k^2` (`1, 5, 14, 30`). -/
def Philoponus2_14_SquarePyramidal : Prop :=
  (∀ n : ℕ, 6 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) = n * (n + 1) * (2 * n + 1)) ∧
  ((∑ k ∈ Finset.range 1, (k + 1) ^ 2) = 1 ∧
   (∑ k ∈ Finset.range 2, (k + 1) ^ 2) = 5 ∧
   (∑ k ∈ Finset.range 3, (k + 1) ^ 2) = 14 ∧
   (∑ k ∈ Finset.range 4, (k + 1) ^ 2) = 30)

theorem Philoponus2_14_SquarePyramidal_true : Philoponus2_14_SquarePyramidal := by
  exact ⟨sum_sq_six, by decide⟩

/-- **philoponus-nic-2-20-oblong-square-mean** (Book II, Hoche II p. 20).
Every square `(n + 1)^2` is the arithmetic mean of flanking oblong numbers `n*(n+1)` and `(n+1)*(n+2)`. -/
def Philoponus2_20_OblongSquareMean : Prop :=
  (∀ n : ℕ, 2 * (n + 1) ^ 2 = n * (n + 1) + (n + 1) * (n + 2)) ∧
  ((2 : ℕ) * 4 = 2 + 6 ∧ (2 : ℕ) * 9 = 6 + 12)

theorem Philoponus2_20_OblongSquareMean_true : Philoponus2_20_OblongSquareMean := by
  exact ⟨fun n => by ring, by norm_num⟩

/-- **philoponus-nic-2-27-three-means-examples** (Book II, Hoche II pp. 28–34).
Arithmetic `(2, 3, 4)`, geometric `(8, 12, 18, 27)` & `(10, 20, 40)`, and harmonic `(3, 4, 6)` means. -/
def Philoponus2_27_ThreeMeansExamples : Prop :=
  ((4 : ℚ) - 3 = 3 - 2) ∧
  ((27 : ℚ) / 18 = 3 / 2 ∧ (18 : ℚ) / 12 = 3 / 2 ∧ (12 : ℚ) / 8 = 3 / 2) ∧
  ((40 : ℚ) / 20 = 20 / 10) ∧
  ((6 : ℚ) * (4 - 3) = 3 * (6 - 4) ∧ (6 - 4 : ℚ) / 6 = 1 / 3 ∧ (4 - 3 : ℚ) / 3 = 1 / 3)

theorem Philoponus2_27_ThreeMeansExamples_true : Philoponus2_27_ThreeMeansExamples := by
  unfold Philoponus2_27_ThreeMeansExamples
  norm_num

/-- **philoponus-nic-2-29-musical-proportion** (Book II, Hoche II p. 37).
The "most perfect" musical proportion `(a, HM, AM, b)` and Philoponus's `(6, 8, 9, 12)`. -/
def Philoponus2_29_MusicalProportion : Prop :=
  (∀ a b : ℚ, 0 < a → 0 < b →
    let HM := 2 * a * b / (a + b)
    let AM := (a + b) / 2
    (a + b) * HM = 2 * a * b ∧
    2 * AM = a + b ∧
    b / HM = AM / a ∧
    AM * HM = a * b) ∧
  (((6 + 12 : ℚ) * 8 = 144 ∧ 2 * (6 * 12 : ℚ) = 144) ∧
   ((2 : ℚ) * 9 = 6 + 12) ∧
   ((12 : ℚ) / 8 = 9 / 6 ∧ (9 : ℚ) / 6 = 3 / 2 ∧ (8 : ℚ) * 9 = 6 * 12))

theorem Philoponus2_29_MusicalProportion_true : Philoponus2_29_MusicalProportion := by
  refine ⟨?_, by norm_num⟩
  intro a b ha hb
  dsimp only
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hab0 : a + b ≠ 0 := ne_of_gt (by linarith)
  refine ⟨?_, by ring, ?_, ?_⟩
  · field_simp [hab0]
  · field_simp [ha0, hb0, hab0]
  · field_simp [hab0]

end OldestOpen1277.EuropeIndiaGreekWave4
