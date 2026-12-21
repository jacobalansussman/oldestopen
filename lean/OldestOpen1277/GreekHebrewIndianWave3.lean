import Mathlib
import OldestOpen1277.IamblichusBoethiusFibonacci

/-!
# Wave 3B: Greek, Hebrew & Indian Tier 1 Mathematical Classics (c. 340–1160 CE)

Formal statements and kernel-verified resolutions for the 47 Wave 3B problems extracted from
five Tier 1 primary texts in `survey-100-1277/problems/`:

1. **Jayadeva (*Verses on Vargaprakṛti*, preserved in Udayadivākara's *Sundarī*, c. 1000–1073 CE)**
   — 9 entries covering *samāsa-bhāvanā*, *viśeṣa-bhāvanā*, square-root interpolator scaling,
   the worked `7x^2 + 1 = y^2` chain `(3, 8), (48, 127), (765, 2024)`, the *cakravāla* step
   identity and exact integer divisibility theorem, the worked *cakravāla* trace for `N = 7`,
   Jayadeva's original method for `N*x^2 + C = y^2`, and the worked `60x^2 + 160 = y^2` /
   triple-square system solutions `(260, 64)` and `(61980164, 15495040)`.
2. **Mahāvīra (*Gaṇitasārasaṅgraha*, c. 850 CE)** — 16 entries covering zero & signed arithmetic
   (including refutation of `a / 0 = a`), nonexistence of real square roots of negative numbers,
   arithmetic and geometric series sums, binary exponentiation, unit-fraction decompositions,
   binomial coefficients `C(n, r)` (6 tastes, 5 jewels, 4 flowers), sums of squares and cubes,
   *janya* Pythagorean triples, *paiśācika* equal-area-and-perimeter scaling, and refutations of
   Mahāvīra's three famous mensuration errors (unconditional quadrilateral area, `π = √10`, and
   ellipse area `(b/4)*√(4a^2 + 6b^2)`).
3. **Abraham ibn Ezra (*Sefer ha-Eḥad*, c. 1140–1155 CE & *Sefer ha-Mispar*, c. 1140–1150 CE)**
   — 12 entries covering odd-sum-equals-square, uniqueness of `2 + 2 = 2 * 2`, consecutive-triple
   square excess `(n-1)^2 + n^2 - (n+1)^2 = n(n-4)`, perfect numbers `6, 28, 496`, 7-planet
   conjunction counts summing to `120`, casting out nines and `n^2 = (n+d)(n-d) + d^2`, triangular
   and square/doubling sums, prime-composite split of `{2..9}`, Ibn Ezra's general `n`-variable
   sum-of-squares identity `n * ∑ a_i^2 - ∑_{i<j} (a_i - a_j)^2 = (∑ a_i)^2`, and refutation of
   his exact circle claim `π = 20√2 / 9`.
4. **Pappus of Alexandria (*Synagoge*, c. 340 CE)** — 10 entries covering the Book III classical
   means inequality `HM ≤ GM ≤ AM` and harmonic ratio characterization, Book IV Prop. 1 (Pappus's
   Area Theorem generalizing Pythagoras), Book V Honeycomb regular-tiling area inequality, and
   Book VII Props. 122 (median theorem), 129 (cross-ratio invariance), 138 & 139 (Pappus's Hexagon
   Theorem, parallel and intersecting cases), 148 (segment-square identity), and 149 (three
   mean-proportional identities).

Every theorem is proved without `sorry`, `native_decide`, or custom axioms, using standard Lean 4
(`v4.37.0-rc2`) + Mathlib tactics only.
-/

namespace OldestOpen1277.GreekHebrewIndianWave3

/-! ## Auxiliary Helpers -/

/-- Mahāvīra's binary-exponentiation step evaluator (`GSS` II.94): `false` (0) squares the
accumulated value and `true` (1) multiplies by `r`. -/
def evalBinSteps (r : ℚ) : List Bool → ℚ
  | [] => 1
  | false :: rest =>
    let h := evalBinSteps r rest
    h * h
  | true :: rest => r * evalBinSteps r rest

/-- Exponent encoded by a list of Mahāvīra binary-exponentiation marks (`false` = halve/double,
`true` = decrement/increment). -/
def evalExp : List Bool → ℕ
  | [] => 0
  | false :: rest => 2 * evalExp rest
  | true :: rest => evalExp rest + 1

/-- Signed 2×2 determinant (twice the signed area of a triangle / signed area of a parallelogram)
in `ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Signed 2×2 determinant in `ℚ × ℚ`. -/
def det2Q (u v : ℚ × ℚ) : ℚ := u.1 * v.2 - u.2 * v.1

/-- Squared Euclidean distance in `ℝ × ℝ`. -/
def distSq (P Q : ℝ × ℝ) : ℝ := (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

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

private lemma sum_range_id_two (n : ℕ) :
    2 * (∑ k ∈ Finset.range n, (k + 1)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-! ## 1. Jayadeva, *Verses on Vargaprakṛti* (c. 1000–1073 CE) -/

/-- **jayadeva-vargaprakrti-05-samasa-bhavana** (Stanzas 4–5, Shukla 2019 pp. 137–139).
Additive composition (`samāsa-bhāvanā`) and equal composition (`tulya-bhāvanā`). -/
def Jayadeva05_SamasaBhavana : Prop :=
  (∀ N a b k a₁ b₁ k₁ : ℤ,
    N * a ^ 2 + k = b ^ 2 → N * a₁ ^ 2 + k₁ = b₁ ^ 2 →
    N * (a * b₁ + a₁ * b) ^ 2 + k * k₁ = (N * a * a₁ + b * b₁) ^ 2) ∧
  (∀ N a b k : ℤ,
    N * a ^ 2 + k = b ^ 2 →
    N * (2 * a * b) ^ 2 + k ^ 2 = (N * a ^ 2 + b ^ 2) ^ 2)

theorem Jayadeva05_SamasaBhavana_true : Jayadeva05_SamasaBhavana := by
  constructor
  · intro N a b k a₁ b₁ k₁ h1 h2
    have hk1 : b ^ 2 - N * a ^ 2 = k := by linarith
    have hk2 : b₁ ^ 2 - N * a₁ ^ 2 = k₁ := by linarith
    have hid : (b ^ 2 - N * a ^ 2) * (b₁ ^ 2 - N * a₁ ^ 2) =
        (N * a * a₁ + b * b₁) ^ 2 - N * (a * b₁ + a₁ * b) ^ 2 := by ring
    rw [hk1, hk2] at hid
    linarith
  · intro N a b k h
    have hk : b ^ 2 - N * a ^ 2 = k := by linarith
    have hid : (b ^ 2 - N * a ^ 2) ^ 2 =
        (N * a ^ 2 + b ^ 2) ^ 2 - N * (2 * a * b) ^ 2 := by ring
    rw [hk] at hid
    linarith

/-- **jayadeva-vargaprakrti-06-visesa-bhavana** (Stanza 6, Shukla 2019 p. 139).
Subtractive composition (`viśeṣa-bhāvanā`). -/
def Jayadeva06_VisesaBhavana : Prop :=
  ∀ N a b k a₁ b₁ k₁ : ℤ,
    N * a ^ 2 + k = b ^ 2 → N * a₁ ^ 2 + k₁ = b₁ ^ 2 →
    N * (a * b₁ - a₁ * b) ^ 2 + k * k₁ = (N * a * a₁ - b * b₁) ^ 2

theorem Jayadeva06_VisesaBhavana_true : Jayadeva06_VisesaBhavana := by
  intro N a b k a₁ b₁ k₁ h1 h2
  have hk1 : b ^ 2 - N * a ^ 2 = k := by linarith
  have hk2 : b₁ ^ 2 - N * a₁ ^ 2 = k₁ := by linarith
  have hid : (b ^ 2 - N * a ^ 2) * (b₁ ^ 2 - N * a₁ ^ 2) =
      (N * a * a₁ - b * b₁) ^ 2 - N * (a * b₁ - a₁ * b) ^ 2 := by ring
  rw [hk1, hk2] at hid
  linarith

/-- **jayadeva-vargaprakrti-07-rational-scaling** (Stanza 7, Shukla 2019 p. 140).
Rational reduction to unit interpolator when `k * k₁ = K ^ 2`, and the `tulya` specialization. -/
def Jayadeva07_RationalScaling : Prop :=
  (∀ N a b k a₁ b₁ k₁ K : ℚ, K ≠ 0 →
    N * a ^ 2 + k = b ^ 2 → N * a₁ ^ 2 + k₁ = b₁ ^ 2 → k * k₁ = K ^ 2 →
    N * ((a * b₁ + a₁ * b) / K) ^ 2 + 1 = ((N * a * a₁ + b * b₁) / K) ^ 2) ∧
  (∀ N a b k : ℚ, k ≠ 0 → N * a ^ 2 + k = b ^ 2 →
    N * (2 * a * b / k) ^ 2 + 1 = ((N * a ^ 2 + b ^ 2) / k) ^ 2)

theorem Jayadeva07_RationalScaling_true : Jayadeva07_RationalScaling := by
  constructor
  · intro N a b k a₁ b₁ k₁ K hK h1 h2 hKK
    have hk1 : b ^ 2 - N * a ^ 2 = k := by linarith
    have hk2 : b₁ ^ 2 - N * a₁ ^ 2 = k₁ := by linarith
    have hnum : N * (a * b₁ + a₁ * b) ^ 2 + K ^ 2 = (N * a * a₁ + b * b₁) ^ 2 := by
      have hid : (b ^ 2 - N * a ^ 2) * (b₁ ^ 2 - N * a₁ ^ 2) =
          (N * a * a₁ + b * b₁) ^ 2 - N * (a * b₁ + a₁ * b) ^ 2 := by ring
      rw [hk1, hk2, hKK] at hid
      linarith
    field_simp [hK]
    linear_combination hnum
  · intro N a b k hk h
    have hk' : b ^ 2 - N * a ^ 2 = k := by linarith
    have hnum : N * (2 * a * b) ^ 2 + k ^ 2 = (N * a ^ 2 + b ^ 2) ^ 2 := by
      have hid : (b ^ 2 - N * a ^ 2) ^ 2 =
          (N * a ^ 2 + b ^ 2) ^ 2 - N * (2 * a * b) ^ 2 := by ring
      rw [hk'] at hid
      linarith
    field_simp [hk]
    linear_combination hnum

/-- **jayadeva-vargaprakrti-07-pell-7-chain** (Stanza 7 Illustration, Shukla 2019 p. 141).
Worked chain for `7x^2 + 1 = y^2`: auxiliary `(1, 3, 2)` yields `(3, 8)`, `(48, 127)`, `(765, 2024)`. -/
def Jayadeva07_Pell7Chain : Prop :=
  (7 : ℤ) * 1 ^ 2 + 2 = 3 ^ 2 ∧
  (7 : ℤ) * 3 ^ 2 + 1 = 8 ^ 2 ∧
  (7 : ℤ) * 48 ^ 2 + 1 = 127 ^ 2 ∧
  (7 : ℤ) * 765 ^ 2 + 1 = 2024 ^ 2

theorem Jayadeva07_Pell7Chain_true : Jayadeva07_Pell7Chain := by
  unfold Jayadeva07_Pell7Chain
  norm_num

/-- **jayadeva-vargaprakrti-08-15-cakravala-identity** (Stanzas 8–15, Shukla 2019 pp. 142–144).
Jayadeva's cyclic-method step identity and equivalence between `t * a₁ - a * k₁` and `(N*a + b*t)/k`. -/
def Jayadeva08_CakravalaIdentity : Prop :=
  ∀ N a b k t : ℚ, k ≠ 0 → N * a ^ 2 + k = b ^ 2 →
    let a₁ := (a * t + b) / k
    let k₁ := (t ^ 2 - N) / k
    let b₁ := t * a₁ - a * k₁
    b₁ = (N * a + b * t) / k ∧ N * a₁ ^ 2 + k₁ = b₁ ^ 2

theorem Jayadeva08_CakravalaIdentity_true : Jayadeva08_CakravalaIdentity := by
  intro N a b k t hk h
  dsimp only
  have hk_eq : k = b ^ 2 - N * a ^ 2 := by linarith
  have hb₁ : t * ((a * t + b) / k) - a * ((t ^ 2 - N) / k) = (N * a + b * t) / k := by
    field_simp [hk]
    ring
  refine ⟨hb₁, ?_⟩
  rw [hb₁]
  field_simp [hk]
  rw [hk_eq]
  ring

/-- **jayadeva-vargaprakrti-08-15-cakravala-integrality** (Stanzas 8–15, Shukla 2019 p. 144 fn. 9).
Exact integer divisibility and preservation of the Pell-type equation in `ℤ` under the cyclic step. -/
def Jayadeva08_CakravalaIntegrality : Prop :=
  ∀ N a b k t : ℤ, k ≠ 0 → N * a ^ 2 + k = b ^ 2 →
    (∃ u v : ℤ, u * a + v * k = 1) →
    k ∣ (a * t + b) →
    ∃ a₁ b₁ k₁ : ℤ,
      k * a₁ = a * t + b ∧
      k * k₁ = t ^ 2 - N ∧
      k * b₁ = N * a + b * t ∧
      b₁ = t * a₁ - a * k₁ ∧
      N * a₁ ^ 2 + k₁ = b₁ ^ 2

theorem Jayadeva08_CakravalaIntegrality_true : Jayadeva08_CakravalaIntegrality := by
  rintro N a b k t hk h ⟨u, v, huv⟩ ⟨a₁, ha₁⟩
  have hdiff : b ^ 2 - N * a ^ 2 = k := by linarith
  have hk₁_dvd : ∃ k₁ : ℤ, k * k₁ = t ^ 2 - N := by
    refine ⟨u ^ 2 * (a₁ * (a * t - b) + 1) + (2 * u * v * a + v ^ 2 * k) * (t ^ 2 - N), ?_⟩
    have huv2 : u ^ 2 * a ^ 2 + k * (2 * u * v * a + v ^ 2 * k) = 1 := by
      calc u ^ 2 * a ^ 2 + k * (2 * u * v * a + v ^ 2 * k)
          = (u * a + v * k) ^ 2 := by ring
        _ = 1 := by rw [huv]; norm_num
    have hcalc : t ^ 2 - N =
        k * (u ^ 2 * (a₁ * (a * t - b) + 1) + (2 * u * v * a + v ^ 2 * k) * (t ^ 2 - N)) := by
      calc t ^ 2 - N
          = (u ^ 2 * a ^ 2 + k * (2 * u * v * a + v ^ 2 * k)) * (t ^ 2 - N) := by
            rw [huv2, one_mul]
        _ = u ^ 2 * ((a * t + b) * (a * t - b) + (b ^ 2 - N * a ^ 2)) +
            k * (2 * u * v * a + v ^ 2 * k) * (t ^ 2 - N) := by ring
        _ = u ^ 2 * ((k * a₁) * (a * t - b) + k) +
            k * (2 * u * v * a + v ^ 2 * k) * (t ^ 2 - N) := by rw [ha₁, hdiff]
        _ = k * (u ^ 2 * (a₁ * (a * t - b) + 1) + (2 * u * v * a + v ^ 2 * k) * (t ^ 2 - N)) := by
            ring
    exact hcalc.symm
  rcases hk₁_dvd with ⟨k₁, hk₁⟩
  refine ⟨a₁, t * a₁ - a * k₁, k₁, ha₁.symm, hk₁, ?_, rfl, ?_⟩
  · calc k * (t * a₁ - a * k₁)
        = t * (k * a₁) - a * (k * k₁) := by ring
      _ = t * (a * t + b) - a * (t ^ 2 - N) := by rw [← ha₁, hk₁]
      _ = N * a + b * t := by ring
  · have hmul : k ^ 2 * (N * a₁ ^ 2 + k₁) = k ^ 2 * (t * a₁ - a * k₁) ^ 2 := by
      have hkb : k * (t * a₁ - a * k₁) = N * a + b * t := by
        calc k * (t * a₁ - a * k₁)
            = t * (k * a₁) - a * (k * k₁) := by ring
          _ = t * (a * t + b) - a * (t ^ 2 - N) := by rw [← ha₁, hk₁]
          _ = N * a + b * t := by ring
      calc k ^ 2 * (N * a₁ ^ 2 + k₁)
          = N * (k * a₁) ^ 2 + (k * k₁) * k := by ring
        _ = N * (a * t + b) ^ 2 + (t ^ 2 - N) * (b ^ 2 - N * a ^ 2) := by
            rw [← ha₁, hk₁, ← hdiff]
        _ = (N * a + b * t) ^ 2 := by ring
        _ = (k * (t * a₁ - a * k₁)) ^ 2 := by rw [← hkb]
        _ = k ^ 2 * (t * a₁ - a * k₁) ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hk) hmul

/-- **jayadeva-vargaprakrti-08-15-cakravala-pell-7** (Stanzas 8–15 Illustration, Shukla 2019 pp. 145–146).
Worked *cakravāla* trace for `7x^2 + 1 = y^2` starting from `7*1^2 - 3 = 2^2`. -/
def Jayadeva08_CakravalaPell7 : Prop :=
  (7 : ℤ) * 1 ^ 2 + (-3) = 2 ^ 2 ∧
  ((-3 : ℤ) * (-1) = 1 * 1 + 2) ∧
  ((-3 : ℤ) * 2 = 1 ^ 2 - 7) ∧
  ((-3 : ℤ) = 1 * (-1) - 1 * 2) ∧
  (7 : ℤ) * (-1) ^ 2 + 2 = (-3) ^ 2 ∧
  (7 : ℤ) * 3 ^ 2 + 1 = 8 ^ 2

theorem Jayadeva08_CakravalaPell7_true : Jayadeva08_CakravalaPell7 := by
  unfold Jayadeva08_CakravalaPell7
  norm_num

/-- **jayadeva-vargaprakrti-16-20-general-ksepa** (Stanzas 16–20, Shukla 2019 pp. 146–148).
Jayadeva's original two-root formula for `N*x^2 + C = y^2`. -/
def Jayadeva16_GeneralKsepa : Prop :=
  ∀ N C a b P Q : ℚ, a ≠ 0 → N + a = P ^ 2 → N * b ^ 2 + C * a = Q ^ 2 →
    let x₁ := (Q - P * b) / a
    let y₁ := P * x₁ + b
    let x₂ := (Q + P * b) / a
    let y₂ := P * x₂ - b
    N * x₁ ^ 2 + C = y₁ ^ 2 ∧ N * x₂ ^ 2 + C = y₂ ^ 2

theorem Jayadeva16_GeneralKsepa_true : Jayadeva16_GeneralKsepa := by
  intro N C a b P Q ha hP hQ
  dsimp only
  have hN : N = P ^ 2 - a := by linarith
  rw [hN] at hQ ⊢
  constructor
  · field_simp [ha]
    linear_combination a * hQ
  · field_simp [ha]
    linear_combination a * hQ

/-- **jayadeva-vargaprakrti-16-20-worked-60-and-triple** (Stanzas 16–20 Illustration & §5, Shukla 2019 pp. 149–151).
Solutions of `60x^2 + 160 = y^2` and Udayadivākara's triple-square system `x+y = □, x-y = □, xy+1 = □`. -/
def Jayadeva16_Worked60AndTriple : Prop :=
  ((60 : ℤ) * 2 ^ 2 + 160 = 20 ^ 2 ∧
   (60 : ℤ) * 18 ^ 2 + 160 = 140 ^ 2 ∧
   (60 : ℚ) * (63 / 2 : ℚ) ^ 2 + 1 = 244 ^ 2 ∧
   (60 : ℤ) * 8802 ^ 2 + 160 = 68180 ^ 2) ∧
  ((260 : ℕ) + 64 = 18 ^ 2 ∧ (260 : ℕ) - 64 = 14 ^ 2 ∧ (260 : ℕ) * 64 + 1 = 129 ^ 2) ∧
  ((61980164 : ℕ) + 15495040 = 8802 ^ 2 ∧
   (61980164 : ℕ) - 15495040 = 6818 ^ 2 ∧
   (61980164 : ℕ) * 15495040 + 1 = 30990081 ^ 2)

theorem Jayadeva16_Worked60AndTriple_true : Jayadeva16_Worked60AndTriple := by
  unfold Jayadeva16_Worked60AndTriple
  norm_num

/-! ## 2. Mahāvīra, *Gaṇitasārasaṅgraha* (c. 850 CE) -/

/-- **mahavira-gss-01-49-div-by-zero** (GSS I.49 — FALSE).
Claim that dividing any number `a` by `0` leaves `a` unchanged (`a = 0 * a`). -/
def Mahavira01_49_DivByZero : Prop :=
  ∀ a : ℚ, a = 0 * a

theorem Mahavira01_49_DivByZero_false : ¬ Mahavira01_49_DivByZero := by
  intro h
  have h1 := h 1
  norm_num at h1

/-- **mahavira-gss-01-50-51-signed-arithmetic** (GSS I.50–51).
Signed multiplication and subtraction rules over `ℤ`. -/
def Mahavira01_50_SignedArith : Prop :=
  (∀ a b : ℤ, 0 < a → 0 < b →
    0 < a * b ∧ 0 < (-a) * (-b) ∧ a * (-b) < 0 ∧ (-a) * b < 0) ∧
  (∀ x y : ℤ, x - (-y) = x + y ∧ x - y = x + (-y))

theorem Mahavira01_50_SignedArith_true : Mahavira01_50_SignedArith := by
  refine ⟨?_, fun x y => ⟨by ring, by ring⟩⟩
  intro a b ha hb
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- **mahavira-gss-01-52-no-real-sqrt-negative** (GSS I.52).
Every nonzero real has strictly positive square, and no negative real has a real square root. -/
def Mahavira01_52_NoRealSqrtNeg : Prop :=
  (∀ x : ℝ, x ≠ 0 → 0 < x ^ 2) ∧
  (∀ y : ℝ, y < 0 → ¬ ∃ x : ℝ, x ^ 2 = y)

theorem Mahavira01_52_NoRealSqrtNeg_true : Mahavira01_52_NoRealSqrtNeg := by
  refine ⟨?_, ?_⟩
  · intro x hx
    exact sq_pos_of_ne_zero hx
  · rintro y hy ⟨x, hx⟩
    have hnn : 0 ≤ x ^ 2 := sq_nonneg x
    linarith

/-- **mahavira-gss-02-61-63-ap-sum** (GSS II.61–63).
Two equivalent closed forms for the sum of an arithmetic progression. -/
def Mahavira02_61_APSum : Prop :=
  ∀ a d : ℚ, ∀ n : ℕ,
    (∑ k ∈ Finset.range n, (a + (k : ℚ) * d)) = (n : ℚ) * (a + ((n : ℚ) - 1) / 2 * d) ∧
    (n : ℚ) * (a + ((n : ℚ) - 1) / 2 * d) = (n : ℚ) * (2 * a + ((n : ℚ) - 1) * d) / 2

theorem Mahavira02_61_APSum_true : Mahavira02_61_APSum := by
  intro a d n
  refine ⟨?_, by ring⟩
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **mahavira-gss-02-93-gp-sum** (GSS II.93).
Geometric progression sum `(r - 1) * ∑_{k=0}^{n-1} a * r^k = a * (r^n - 1)`. -/
def Mahavira02_93_GPSum : Prop :=
  ∀ a r : ℚ, ∀ n : ℕ,
    (r - 1) * (∑ k ∈ Finset.range n, a * r ^ k) = a * (r ^ n - 1)

theorem Mahavira02_93_GPSum_true : Mahavira02_93_GPSum := by
  intro a r n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **mahavira-gss-02-94-binary-exp** (GSS II.94).
Correctness of Mahāvīra's two-stage repeated-squaring algorithm (`evalBinSteps r steps = r ^ evalExp steps`),
existence of an encoding for every `n : ℕ`, and Raṅgācārya's `n = 12` trace `[0, 0, 1, 0, 1]`. -/
def Mahavira02_94_BinaryExp : Prop :=
  (∀ (r : ℚ) (steps : List Bool), evalBinSteps r steps = r ^ evalExp steps) ∧
  (∀ n : ℕ, ∃ steps : List Bool, evalExp steps = n) ∧
  (evalExp [false, false, true, false, true] = 12 ∧
   evalBinSteps 2 [false, false, true, false, true] = 4096)

theorem Mahavira02_94_BinaryExp_true : Mahavira02_94_BinaryExp := by
  refine ⟨?_, ?_, by decide, by norm_num [evalBinSteps]⟩
  · intro r steps
    induction steps with
    | nil => simp [evalBinSteps, evalExp]
    | cons b rest ih =>
      cases b with
      | false =>
        simp only [evalBinSteps, evalExp]
        rw [ih, two_mul, pow_add]
      | true =>
        simp only [evalBinSteps, evalExp]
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
          simp only [evalExp, hsteps]
          omega
        · rcases ih m (by omega) with ⟨steps, hsteps⟩
          exact ⟨true :: steps, by simp only [evalExp, hsteps]⟩

/-- **mahavira-gss-03-75-unit-frac-geom** (GSS III.75–76).
Constructive decomposition of `1` into `m + 2` unit fractions via powers of `3`. -/
def Mahavira03_75_UnitFracGeom : Prop :=
  (∀ m : ℕ,
    (1 / 2 : ℚ) + (∑ k ∈ Finset.range m, (1 : ℚ) / (3 : ℚ) ^ (k + 1)) +
      1 / (2 * (3 : ℚ) ^ m) = 1) ∧
  ((1 / 2 : ℚ) + 1 / 3 + 1 / 9 + 1 / 27 + 1 / 54 = 1)

theorem Mahavira03_75_UnitFracGeom_true : Mahavira03_75_UnitFracGeom := by
  refine ⟨?_, by norm_num⟩
  intro m
  induction m with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hstep :
        (1 : ℚ) / (3 : ℚ) ^ (j + 1) + 1 / (2 * (3 : ℚ) ^ (j + 1)) =
        1 / (2 * (3 : ℚ) ^ j) := by
      have h3 : (3 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      rw [pow_succ]
      field_simp [h3]
      ring
    linarith

/-- **mahavira-gss-03-80-85-unit-frac-split** (GSS III.80, III.85).
Mahāvīra's unit-fraction splitting identities for `a / b` and `1 / n`. -/
def Mahavira03_80_UnitFracSplit : Prop :=
  (∀ a b p : ℚ, a ≠ 0 → b ≠ 0 → b + p ≠ 0 →
    let q := (b + p) / a
    a / b = 1 / q + p / (b * q)) ∧
  (∀ n d q : ℚ, d ≠ 0 → q ≠ 0 → d + q ≠ 0 → n = d * q →
    1 / n = 1 / (d * (d + q)) + 1 / (q * (d + q))) ∧
  (∀ n p : ℚ, n ≠ 0 → p ≠ 0 →
    1 / n = 1 / (p * n) + (p - 1) / (p * n))

theorem Mahavira03_80_UnitFracSplit_true : Mahavira03_80_UnitFracSplit := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b p ha hb hbp
    dsimp only
    field_simp [ha, hb, hbp]
  · intro n d q hd hq hdq hndq
    rw [hndq]
    field_simp [hd, hq, hdq]
    ring
  · intro n p hn hp
    field_simp [hn, hp]
    ring

/-- **mahavira-gss-06-218-219-combinations** (GSS VI.218–221).
General binomial-coefficient formula `r! * C(n, r) = ∏_{i=0}^{r-1} (n - i)` and Mahāvīra's
worked counts for 6 tastes (`63`), 5 jewels (`31`), and 4 flowers (`15`). -/
def Mahavira06_218_Combinations : Prop :=
  (∀ n r : ℕ, r.factorial * Nat.choose n r = ∏ i ∈ Finset.range r, (n - i)) ∧
  (Nat.choose 6 1 = 6 ∧ Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧
   Nat.choose 6 4 = 15 ∧ Nat.choose 6 5 = 6 ∧ Nat.choose 6 6 = 1) ∧
  ((∑ r ∈ Finset.range 6, Nat.choose 6 (r + 1)) = 63) ∧
  ((∑ r ∈ Finset.range 5, Nat.choose 5 (r + 1)) = 31) ∧
  ((∑ r ∈ Finset.range 4, Nat.choose 4 (r + 1)) = 15)

theorem Mahavira06_218_Combinations_true : Mahavira06_218_Combinations := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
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

/-- **mahavira-gss-06-296-sum-squares** (GSS VI.296–297).
Sum of squares of the first `n` positive integers. -/
def Mahavira06_296_SumSquares : Prop :=
  ∀ n : ℕ, 6 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) = n * (n + 1) * (2 * n + 1)

theorem Mahavira06_296_SumSquares_true : Mahavira06_296_SumSquares := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **mahavira-gss-06-301-sum-cubes** (GSS VI.301–302).
Sum of cubes of the first `n` positive integers. -/
def Mahavira06_301_SumCubes : Prop :=
  ∀ n : ℕ, 4 * (∑ k ∈ Finset.range n, (k + 1) ^ 3) = n ^ 2 * (n + 1) ^ 2

theorem Mahavira06_301_SumCubes_true : Mahavira06_301_SumCubes := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **mahavira-gss-07-50-quad-area-general** (GSS VII.50 — FALSE).
Claim that Brahmagupta's formula `√((s-a)(s-b)(s-c)(s-d))` gives the exact area of every
quadrilateral without cyclicity — refuted on a rhombus of side `a` and diagonal `d ∈ (0, 2a)`,
whose exact area is `d * √(a^2 - (d/2)^2)` while Brahmagupta's formula gives `a^2`. -/
def Mahavira07_50_QuadAreaGeneral : Prop :=
  ∀ a d : ℝ, 0 < a → 0 < d → d < 2 * a →
    d * Real.sqrt (a ^ 2 - (d / 2) ^ 2) = Real.sqrt (((2 * a - a) ^ 4))

theorem Mahavira07_50_QuadAreaGeneral_false : ¬ Mahavira07_50_QuadAreaGeneral := by
  intro h
  have h1 := h 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hsq : (Real.sqrt (1 ^ 2 - (1 / 2 : ℝ) ^ 2)) ^ 2 = (Real.sqrt ((2 * 1 - 1 : ℝ) ^ 4)) ^ 2 := by
    have : Real.sqrt (1 ^ 2 - (1 / 2 : ℝ) ^ 2) = Real.sqrt ((2 * 1 - 1 : ℝ) ^ 4) := by linarith
    rw [this]
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **mahavira-gss-07-60-sqrt10-pi** (GSS VII.60 — FALSE).
Claim that the minutely accurate circumference of a circle of diameter `d` equals `√10 * d`. -/
def Mahavira07_60_Sqrt10Pi : Prop :=
  ∀ d : ℝ, 0 < d → Real.pi * d = Real.sqrt 10 * d

theorem Mahavira07_60_Sqrt10Pi_false : ¬ Mahavira07_60_Sqrt10Pi := by
  intro h
  have h1 := h 1 (by norm_num)
  simp only [mul_one] at h1
  have hsq : Real.pi ^ 2 = 10 := by
    rw [h1]
    exact Real.sq_sqrt (by norm_num)
  have hhi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **mahavira-gss-07-63-ellipse-area** (GSS VII.63 — FALSE).
Claim that the exact area of an ellipse with axes `a, b > 0` equals `(b/4) * √(4a^2 + 6b^2)`
(matching the true ellipse area `(π/4) * a * b`). -/
def Mahavira07_63_EllipseArea : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    (b / 4) * Real.sqrt (4 * a ^ 2 + 6 * b ^ 2) = (Real.pi / 4) * a * b

theorem Mahavira07_63_EllipseArea_false : ¬ Mahavira07_63_EllipseArea := by
  intro h
  have h1 := h 2 2 (by norm_num) (by norm_num)
  have hrt : Real.sqrt 40 = 2 * Real.pi := by
    have h40 : (4 : ℝ) * 2 ^ 2 + 6 * 2 ^ 2 = 40 := by norm_num
    rw [h40] at h1
    linarith
  have hsq : (2 * Real.pi) ^ 2 = 40 := by
    rw [← hrt]
    exact Real.sq_sqrt (by norm_num)
  have hhi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **mahavira-gss-07-90-94-janya-pythagorean** (GSS VII.90½–94½).
*Janya* (`bīja`-seed) generation of Pythagorean triples `(m^2 - n^2, 2mn, m^2 + n^2)` and
worked examples `(2, 1) ↦ (3, 4, 5)`, `(3, 2) ↦ (5, 12, 13)`, `(5, 3) ↦ (16, 30, 34)`. -/
def Mahavira07_90_JanyaPythagorean : Prop :=
  (∀ m n : ℤ,
    m ^ 2 - n ^ 2 = (m + n) * (m - n) ∧
    (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2) ∧
  ((3 : ℤ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧
   (5 : ℤ) ^ 2 + 12 ^ 2 = 13 ^ 2 ∧
   (16 : ℤ) ^ 2 + 30 ^ 2 = 34 ^ 2)

theorem Mahavira07_90_JanyaPythagorean_true : Mahavira07_90_JanyaPythagorean := by
  exact ⟨fun m n => ⟨by ring, by ring⟩, by norm_num⟩

/-- **mahavira-gss-07-112-115-paisacika-rect** (GSS VII.112½–115½).
*Paiśācika* similarity scaling producing rectangles with area equal to perimeter, and the
unique square of side `4`. -/
def Mahavira07_112_PaisacikaRect : Prop :=
  (∀ a b : ℚ, 0 < a → 0 < b →
    let lam := 2 * (a + b) / (a * b)
    (lam * a) * (lam * b) = 2 * (lam * a + lam * b)) ∧
  (∀ s : ℚ, 0 < s → (s ^ 2 = 4 * s ↔ s = 4))

theorem Mahavira07_112_PaisacikaRect_true : Mahavira07_112_PaisacikaRect := by
  constructor
  · intro a b ha hb
    dsimp only
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    field_simp [ha0, hb0]
  · intro s hs
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num

/-! ## 3. Abraham ibn Ezra, *Sefer ha-Eḥad* & *Sefer ha-Mispar* (c. 1140–1155 CE) -/

/-- **ibn-ezra-ehad-01-odd-sum-square** (*Sefer ha-Eḥad*, Digit 1, §§13–14).
Sum of the first `n` odd positive integers equals `n^2`. -/
def IbnEzraEhad01_OddSumSquare : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range n, (2 * k + 1)) = n ^ 2

theorem IbnEzraEhad01_OddSumSquare_true : IbnEzraEhad01_OddSumSquare := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **ibn-ezra-ehad-02-two-sum-eq-prod** (*Sefer ha-Eḥad*, Digit 2, §24).
`2` is the unique positive rational number whose sum with itself equals its product with itself. -/
def IbnEzraEhad02_TwoSumEqProd : Prop :=
  ∀ x : ℚ, 0 < x → (x + x = x * x ↔ x = 2)

theorem IbnEzraEhad02_TwoSumEqProd_true : IbnEzraEhad02_TwoSumEqProd := by
  intro x hx
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-- **ibn-ezra-ehad-04-consec-triple-squares** (*Sefer ha-Eḥad*, Digit 4, §69).
For three consecutive integers `(n-1, n, n+1)`, `(n-1)^2 + n^2 - (n+1)^2 = n * (n - 4)`,
illustrated on `(3, 4, 5)` and `(10, 11, 12)`. -/
def IbnEzraEhad04_ConsecTripleSquares : Prop :=
  (∀ n : ℤ, (n - 1) ^ 2 + n ^ 2 - (n + 1) ^ 2 = n * (n - 4)) ∧
  ((3 : ℤ) ^ 2 + 4 ^ 2 - 5 ^ 2 = 0) ∧
  ((10 : ℤ) ^ 2 + 11 ^ 2 - 12 ^ 2 = 77)

theorem IbnEzraEhad04_ConsecTripleSquares_true : IbnEzraEhad04_ConsecTripleSquares := by
  exact ⟨fun n => by ring, by norm_num, by norm_num⟩

/-- **ibn-ezra-ehad-06-perfect-numbers** (*Sefer ha-Eḥad*, Digits 3 & 6).
`6`, `28`, and `496` are perfect numbers. -/
def IbnEzraEhad06_PerfectNumbers : Prop :=
  Nat.Perfect 6 ∧ Nat.Perfect 28 ∧ Nat.Perfect 496

theorem IbnEzraEhad06_PerfectNumbers_true : IbnEzraEhad06_PerfectNumbers := by
  have h6 : (2 ^ 1 * (2 ^ (1 + 1) - 1)).Perfect :=
    OldestOpen1277.IamblichusBoethiusFibonacci.EuclidPerfectRule_true 1 (by norm_num) (by norm_num)
  have h28 : (2 ^ 2 * (2 ^ (2 + 1) - 1)).Perfect :=
    OldestOpen1277.IamblichusBoethiusFibonacci.EuclidPerfectRule_true 2 (by norm_num) (by norm_num)
  have h496 : (2 ^ 4 * (2 ^ (4 + 1) - 1)).Perfect :=
    OldestOpen1277.IamblichusBoethiusFibonacci.EuclidPerfectRule_true 4 (by norm_num) (by norm_num)
  have h6eq : 2 ^ 1 * (2 ^ (1 + 1) - 1) = 6 := by norm_num
  have h28eq : 2 ^ 2 * (2 ^ (2 + 1) - 1) = 28 := by norm_num
  have h496eq : 2 ^ 4 * (2 ^ (4 + 1) - 1) = 496 := by norm_num
  rw [h6eq] at h6
  rw [h28eq] at h28
  rw [h496eq] at h496
  exact ⟨h6, h28, h496⟩

/-- **ibn-ezra-ehad-07-planetary-conjunctions** (*Sefer ha-Eḥad*, Digit 7).
Conjunction counts among the `7` planets: `C(7, 2) = 21, ..., C(7, 7) = 1`, summing to `120`. -/
def IbnEzraEhad07_PlanetaryConjunctions : Prop :=
  Nat.choose 7 2 = 21 ∧
  Nat.choose 7 3 = 35 ∧
  Nat.choose 7 4 = 35 ∧
  Nat.choose 7 5 = 21 ∧
  Nat.choose 7 6 = 7 ∧
  Nat.choose 7 7 = 1 ∧
  (∑ k ∈ Finset.range 6, Nat.choose 7 (k + 2)) = 120 ∧
  (2 ^ 7 - 1 - 7 : ℕ) = 120

theorem IbnEzraEhad07_PlanetaryConjunctions_true : IbnEzraEhad07_PlanetaryConjunctions := by
  unfold IbnEzraEhad07_PlanetaryConjunctions
  decide

/-- **ibn-ezra-ehad-09-casting-nines-and-sq** (*Sefer ha-Eḥad*, Digit 9, §§20–24).
Casting-out-nines invariants (`10^k % 9 = 1`, digit-sum of `9k`) and `n^2 = (n+d)(n-d) + d^2`. -/
def IbnEzraEhad09_CastingNinesAndSq : Prop :=
  (∀ k : ℕ, 10 ^ k % 9 = 1) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 9 → 9 * k = 10 * (k - 1) + (10 - k) ∧ (k - 1) + (10 - k) = 9) ∧
  (∀ n d : ℤ, n ^ 2 = (n + d) * (n - d) + d ^ 2) ∧
  ((19 : ℤ) ^ 2 = 20 * 18 + 1 ∧ (20 : ℤ) * 18 + 1 = 361)

theorem IbnEzraEhad09_CastingNinesAndSq_true : IbnEzraEhad09_CastingNinesAndSq := by
  refine ⟨?_, ?_, fun n d => by ring, by norm_num⟩
  · intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  · intro k hk1 hk9
    omega

/-- **ibn-ezra-mispar-gate3-triangular-sum** (*Sefer ha-Mispar*, Gate III, Silberberg pp. 24–25).
Three closed forms for `∑_{k=1}^n k` including Ibn Ezra's `(n^2 + n) / 2`, plus worked examples. -/
def IbnEzraMispar_Gate3_TriangularSum : Prop :=
  (∀ n : ℕ,
    (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℚ)) = (n : ℚ) * ((n : ℚ) / 2 + 1 / 2) ∧
    (n : ℚ) * ((n : ℚ) / 2 + 1 / 2) = ((n : ℚ) + 1) * ((n : ℚ) / 2) ∧
    ((n : ℚ) + 1) * ((n : ℚ) / 2) = ((n : ℚ) ^ 2 + (n : ℚ)) / 2) ∧
  (((11 : ℚ) ^ 2 + 11) / 2 = 66 ∧
   ((18 : ℚ) ^ 2 + 18) / 2 = 171 ∧
   ((30 : ℚ) ^ 2 + 30) / 2 = 465)

theorem IbnEzraMispar_Gate3_TriangularSum_true : IbnEzraMispar_Gate3_TriangularSum := by
  refine ⟨?_, by norm_num⟩
  intro n
  refine ⟨?_, by ring, by ring⟩
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **ibn-ezra-mispar-gate3-sum-squares** (*Sefer ha-Mispar*, Gate III, Silberberg p. 25).
`3 * ∑_{k=1}^n k^2 = (2n + 1) * ∑_{k=1}^n k`. -/
def IbnEzraMispar_Gate3_SumSquares : Prop :=
  ∀ n : ℕ,
    3 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) =
      (2 * n + 1) * (∑ k ∈ Finset.range n, (k + 1))

theorem IbnEzraMispar_Gate3_SumSquares_true : IbnEzraMispar_Gate3_SumSquares := by
  intro n
  have h1 := sum_range_id_two n
  have h2 := Mahavira06_296_SumSquares_true n
  have h3 : 2 * (3 * (∑ k ∈ Finset.range n, (k + 1) ^ 2)) =
      2 * ((2 * n + 1) * (∑ k ∈ Finset.range n, (k + 1))) := by
    calc 2 * (3 * (∑ k ∈ Finset.range n, (k + 1) ^ 2))
        = 6 * (∑ k ∈ Finset.range n, (k + 1) ^ 2) := by ring
      _ = n * (n + 1) * (2 * n + 1) := h2
      _ = (2 * n + 1) * (n * (n + 1)) := by ring
      _ = (2 * n + 1) * (2 * (∑ k ∈ Finset.range n, (k + 1))) := by rw [← h1]
      _ = 2 * ((2 * n + 1) * (∑ k ∈ Finset.range n, (k + 1))) := by ring
  omega

/-- **ibn-ezra-mispar-gate3-doubling-series** (*Sefer ha-Mispar*, Gate III, Silberberg p. 26).
Doubling geometric series `∑_{k=0}^m a * 2^k = 2 * (a * 2^m) - a`. -/
def IbnEzraMispar_Gate3_DoublingSeries : Prop :=
  ∀ a : ℚ, ∀ m : ℕ,
    (∑ k ∈ Finset.range (m + 1), a * (2 : ℚ) ^ k) = 2 * (a * (2 : ℚ) ^ m) - a

theorem IbnEzraMispar_Gate3_DoublingSeries_true : IbnEzraMispar_Gate3_DoublingSeries := by
  intro a m
  induction m with
  | zero => simp; ring
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **ibn-ezra-mispar-gate5-primes-to-9** (*Sefer ha-Mispar*, Gate V, Silberberg p. 32).
Exact split of `{2..9}` into primes `{2, 3, 5, 7}` and composites `{4, 6, 8, 9}`, plus `11, 13`. -/
def IbnEzraMispar_Gate5_PrimesTo9 : Prop :=
  Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧
  ¬ Nat.Prime 4 ∧ ¬ Nat.Prime 6 ∧ ¬ Nat.Prime 8 ∧ ¬ Nat.Prime 9 ∧
  Nat.Prime 11 ∧ Nat.Prime 13

theorem IbnEzraMispar_Gate5_PrimesTo9_true : IbnEzraMispar_Gate5_PrimesTo9 := by
  unfold IbnEzraMispar_Gate5_PrimesTo9
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- **ibn-ezra-mispar-gate7-lagrange-sum-sq** (*Sefer ha-Mispar*, Gate VII, Silberberg pp. 73–74).
Ibn Ezra's general `n`-variable identity `n * ∑ a_i^2 - ∑_{j<i} (a_i - a_j)^2 = (∑ a_i)^2` and
exact pairwise-difference count `∑_{i=0}^{n-1} i = n(n-1)/2`. -/
def IbnEzraMispar_Gate7_LagrangeSumSq : Prop :=
  (∀ n : ℕ, ∀ a : ℕ → ℚ,
    (n : ℚ) * (∑ i ∈ Finset.range n, (a i) ^ 2) -
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, (a i - a j) ^ 2) =
      (∑ i ∈ Finset.range n, a i) ^ 2) ∧
  (∀ n : ℕ,
    (∑ i ∈ Finset.range n, ∑ _j ∈ Finset.range i, (1 : ℕ)) = ∑ i ∈ Finset.range n, i ∧
    2 * (∑ i ∈ Finset.range n, i) = n * (n - 1)) ∧
  ((2 : ℚ) * (9 ^ 2 + 27 ^ 2) - (27 - 9) ^ 2 = (9 + 27) ^ 2 ∧
   (3 : ℚ) * (6 ^ 2 + 8 ^ 2 + 20 ^ 2) - ((8 - 6) ^ 2 + (20 - 6) ^ 2 + (20 - 8) ^ 2) =
     (6 + 8 + 20) ^ 2 ∧
   (∑ i ∈ Finset.range 6, i) = 15)

theorem IbnEzraMispar_Gate7_LagrangeSumSq_true : IbnEzraMispar_Gate7_LagrangeSumSq := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by decide⟩
  · intro n a
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hdiff :
          (∑ j ∈ Finset.range m, (a m - a j) ^ 2) =
          (m : ℚ) * (a m) ^ 2 - 2 * a m * (∑ j ∈ Finset.range m, a j) +
            (∑ j ∈ Finset.range m, (a j) ^ 2) := by
        have hstep :
            ∀ j : ℕ, (a m - a j) ^ 2 = (a m) ^ 2 - 2 * a m * a j + (a j) ^ 2 := by
          intro j; ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hdiff]
      push_cast
      linear_combination ih
  · intro n
    constructor
    · simp
    · induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        cases m with
        | zero => simp
        | succ k =>
          have hsub1 : k + 1 - 1 = k := by omega
          have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
          rw [hsub1] at ih
          rw [hsub2, ih]
          ring

/-- **ibn-ezra-mispar-gate7-exact-pi-false** (*Sefer ha-Mispar*, Gate VII, Silberberg pp. 87–88 — FALSE).
Claim that exact `π = 20 * √2 / 9` (circumference `√(987 + 53/81)` for diameter `10`). -/
def IbnEzraMispar_Gate7_ExactPi : Prop :=
  Real.pi = 20 * Real.sqrt 2 / 9

theorem IbnEzraMispar_Gate7_ExactPi_false : ¬ IbnEzraMispar_Gate7_ExactPi := by
  intro h
  have hsq : Real.pi ^ 2 = 800 / 81 := by
    rw [h]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (20 * Real.sqrt 2 / 9) ^ 2
        = 400 * (Real.sqrt 2) ^ 2 / 81 := by ring
      _ = 400 * 2 / 81 := by rw [h2]
      _ = 800 / 81 := by norm_num
  have hhi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-! ## 4. Pappus of Alexandria, *Synagoge* (c. 340 CE) -/

/-- **pappus-synagoge-03-means-inequality** (Book III, Part II, Hultsch Vol. 1 pp. 70–84).
Ordering `HM ≤ GM ≤ AM`, product identity `AM * HM = GM^2`, and equality characterization. -/
def Pappus03_MeansInequality : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    let AM := (a + b) / 2
    let GM := Real.sqrt (a * b)
    let HM := 2 * a * b / (a + b)
    HM ≤ GM ∧ GM ≤ AM ∧ AM * HM = GM ^ 2 ∧ (AM = GM ↔ a = b)

theorem Pappus03_MeansInequality_true : Pappus03_MeansInequality := by
  intro a b ha hb
  dsimp only
  have hab : 0 < a + b := by linarith
  have hsq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hGMpos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (by positivity)
  have hprod : ((a + b) / 2) * (2 * a * b / (a + b)) = (Real.sqrt (a * b)) ^ 2 := by
    rw [hsq]
    field_simp [ne_of_gt hab]
  have hAM_GM : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    by_contra hlt
    push Not at hlt
    have hpos_sum : 0 < Real.sqrt (a * b) + (a + b) / 2 := by linarith
    have hmul : 0 < (Real.sqrt (a * b) - (a + b) / 2) * (Real.sqrt (a * b) + (a + b) / 2) :=
      mul_pos (by linarith) hpos_sum
    have hdiff : (Real.sqrt (a * b) - (a + b) / 2) * (Real.sqrt (a * b) + (a + b) / 2) =
        -((a - b) ^ 2 / 4) := by
      have : (Real.sqrt (a * b) - (a + b) / 2) * (Real.sqrt (a * b) + (a + b) / 2) =
          (Real.sqrt (a * b)) ^ 2 - ((a + b) / 2) ^ 2 := by ring
      rw [this, hsq]; ring
    have hsq_nn : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    linarith
  have hHM_GM : 2 * a * b / (a + b) ≤ Real.sqrt (a * b) := by
    rw [div_le_iff₀ hab]
    have hmul : 2 * (Real.sqrt (a * b)) ^ 2 ≤ Real.sqrt (a * b) * (a + b) := by
      nlinarith [hAM_GM, hGMpos]
    linarith [hsq]
  refine ⟨hHM_GM, hAM_GM, hprod, ?_⟩
  constructor
  · intro heq
    have hsq_eq : ((a + b) / 2) ^ 2 = a * b := by rw [heq, hsq]
    have hzero : (a - b) ^ 2 = 0 := by linear_combination 4 * hsq_eq
    have := sq_eq_zero_iff.mp hzero
    linarith
  · intro hab_eq
    subst hab_eq
    have h1 : a * a = a ^ 2 := by ring
    rw [h1, Real.sqrt_sq (le_of_lt ha)]
    ring

/-- **pappus-synagoge-03-harmonic-ratio** (Book III, Part II, Hultsch Vol. 1 pp. 70–74).
Equivalence between the Greek harmonic proportion `a : b = (a - c) : (c - b)` and
`c = 2ab / (a + b)`. -/
def Pappus03_HarmonicRatio : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b →
    (a * (c - b) = b * (a - c) ↔ c = 2 * a * b / (a + b))

theorem Pappus03_HarmonicRatio_true : Pappus03_HarmonicRatio := by
  intro a b c ha hb
  have hab : a + b ≠ 0 := ne_of_gt (by linarith)
  constructor
  · intro h
    field_simp [hab]
    linarith
  · intro h
    rw [h]
    field_simp [hab]
    ring

/-- **pappus-synagoge-04-01-area-theorem** (Book IV, Prop. 1, Hultsch Vol. 1 pp. 176–178).
Pappus's Area Theorem generalizing Pythagoras to arbitrary triangles and parallelograms. -/
def Pappus04_01_AreaTheorem : Prop :=
  ∀ A B C u v Θ : ℝ × ℝ, ∀ t₁ t₂ : ℝ,
    Θ = (A.1 + u.1 + t₁ * (B.1 - A.1), A.2 + u.2 + t₁ * (B.2 - A.2)) →
    Θ = (C.1 + v.1 + t₂ * (B.1 - C.1), C.2 + v.2 + t₂ * (B.2 - C.2)) →
    det2 (B.1 - A.1, B.2 - A.2) u + det2 (C.1 - B.1, C.2 - B.2) v =
      det2 (C.1 - A.1, C.2 - A.2) (Θ.1 - B.1, Θ.2 - B.2)

theorem Pappus04_01_AreaTheorem_true : Pappus04_01_AreaTheorem := by
  rintro ⟨Ax, Ay⟩ ⟨Bx, By⟩ ⟨Cx, Cy⟩ ⟨ux, uy⟩ ⟨vx, vy⟩ ⟨Θx, Θy⟩ t₁ t₂ h1 h2
  have h1x : Θx = Ax + ux + t₁ * (Bx - Ax) := congrArg Prod.fst h1
  have h1y : Θy = Ay + uy + t₁ * (By - Ay) := congrArg Prod.snd h1
  have h2x : Θx = Cx + vx + t₂ * (Bx - Cx) := congrArg Prod.fst h2
  have h2y : Θy = Cy + vy + t₂ * (By - Cy) := congrArg Prod.snd h2
  have hux : ux = Θx - Ax - t₁ * (Bx - Ax) := by linarith
  have huy : uy = Θy - Ay - t₁ * (By - Ay) := by linarith
  have hvx : vx = Θx - Cx - t₂ * (Bx - Cx) := by linarith
  have hvy : vy = Θy - Cy - t₂ * (By - Cy) := by linarith
  unfold det2
  simp only
  rw [hux, huy, hvx, hvy]
  ring

/-- **pappus-synagoge-05-01-honeycomb-regular** (Book V, Preface & Prop. 1, Hultsch Vol. 1 pp. 304–312).
Strict area ordering of equilateral triangle, square, and regular hexagon of equal perimeter `P > 0`. -/
def Pappus05_01_HoneycombRegular : Prop :=
  ∀ P : ℝ, 0 < P →
    (Real.sqrt 3 / 36) * P ^ 2 < (1 / 16) * P ^ 2 ∧
    (1 / 16) * P ^ 2 < (Real.sqrt 3 / 24) * P ^ 2

theorem Pappus05_01_HoneycombRegular_true : Pappus05_01_HoneycombRegular := by
  intro P hP
  have h3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hP2 : 0 < P ^ 2 := by positivity
  have h3hi : Real.sqrt 3 < 9 / 4 := by nlinarith
  have h3lo : 3 / 2 < Real.sqrt 3 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- **pappus-synagoge-07-122-median-theorem** (Book VII, Prop. 122, Jones §7.188 p. 256).
Pappus–Apollonius Median Theorem: `AB^2 + AC^2 = 2 * (AM^2 + MC^2)`. -/
def Pappus07_122_MedianTheorem : Prop :=
  ∀ A B C : ℝ × ℝ,
    let M : ℝ × ℝ := ((B.1 + C.1) / 2, (B.2 + C.2) / 2)
    distSq B A + distSq C A = 2 * (distSq M A + distSq M C)

theorem Pappus07_122_MedianTheorem_true : Pappus07_122_MedianTheorem := by
  rintro ⟨Ax, Ay⟩ ⟨Bx, By⟩ ⟨Cx, Cy⟩
  dsimp only [distSq]
  ring

/-- **pappus-synagoge-07-129-cross-ratio-invariance** (Book VII, Prop. 129, Jones §§7.196–197 pp. 262–264).
Projective invariance of the cross-ratio under central projection of four concurrent rays onto any
transversal line, and under any non-degenerate Möbius (fractional linear) map. -/
def Pappus07_129_CrossRatioInvariance : Prop :=
  (∀ v₁ v₂ v₃ v₄ P₀ d : ℝ × ℝ, ∀ t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ : ℝ,
    t₁ ≠ 0 → t₂ ≠ 0 → t₃ ≠ 0 → t₄ ≠ 0 →
    det2 P₀ d ≠ 0 →
    s₁ - s₄ ≠ 0 → s₂ - s₃ ≠ 0 →
    det2 v₁ v₄ ≠ 0 → det2 v₂ v₃ ≠ 0 →
    (t₁ * v₁.1, t₁ * v₁.2) = (P₀.1 + s₁ * d.1, P₀.2 + s₁ * d.2) →
    (t₂ * v₂.1, t₂ * v₂.2) = (P₀.1 + s₂ * d.1, P₀.2 + s₂ * d.2) →
    (t₃ * v₃.1, t₃ * v₃.2) = (P₀.1 + s₃ * d.1, P₀.2 + s₃ * d.2) →
    (t₄ * v₄.1, t₄ * v₄.2) = (P₀.1 + s₄ * d.1, P₀.2 + s₄ * d.2) →
    ((s₁ - s₃) * (s₂ - s₄)) / ((s₁ - s₄) * (s₂ - s₃)) =
      (det2 v₁ v₃ * det2 v₂ v₄) / (det2 v₁ v₄ * det2 v₂ v₃)) ∧
  (∀ a b c d x₁ x₂ x₃ x₄ : ℚ,
    a * d - b * c ≠ 0 →
    c * x₁ + d ≠ 0 → c * x₂ + d ≠ 0 → c * x₃ + d ≠ 0 → c * x₄ + d ≠ 0 →
    x₁ - x₄ ≠ 0 → x₂ - x₃ ≠ 0 →
    let f : ℚ → ℚ := fun x => (a * x + b) / (c * x + d)
    ((f x₁ - f x₃) * (f x₂ - f x₄)) / ((f x₁ - f x₄) * (f x₂ - f x₃)) =
      ((x₁ - x₃) * (x₂ - x₄)) / ((x₁ - x₄) * (x₂ - x₃)))

theorem Pappus07_129_CrossRatioInvariance_true : Pappus07_129_CrossRatioInvariance := by
  constructor
  · intro v₁ v₂ v₃ v₄ P₀ d t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄
      ht₁ ht₂ ht₃ ht₄ hPd hs₁₄ hs₂₃ hv₁₄ hv₂₃ h1 h2 h3 h4
    have hpair :
        ∀ (u w : ℝ × ℝ) (tu tw su sw : ℝ),
          (tu * u.1, tu * u.2) = (P₀.1 + su * d.1, P₀.2 + su * d.2) →
          (tw * w.1, tw * w.2) = (P₀.1 + sw * d.1, P₀.2 + sw * d.2) →
          tu * tw * det2 u w = (sw - su) * det2 P₀ d := by
      intro u w tu tw su sw hu hw
      have hux : tu * u.1 = P₀.1 + su * d.1 := congrArg Prod.fst hu
      have huy : tu * u.2 = P₀.2 + su * d.2 := congrArg Prod.snd hu
      have hwx : tw * w.1 = P₀.1 + sw * d.1 := congrArg Prod.fst hw
      have hwy : tw * w.2 = P₀.2 + sw * d.2 := congrArg Prod.snd hw
      unfold det2
      calc tu * tw * (u.1 * w.2 - u.2 * w.1)
          = (tu * u.1) * (tw * w.2) - (tu * u.2) * (tw * w.1) := by ring
        _ = (P₀.1 + su * d.1) * (P₀.2 + sw * d.2) -
            (P₀.2 + su * d.2) * (P₀.1 + sw * d.1) := by rw [hux, huy, hwx, hwy]
        _ = (sw - su) * (P₀.1 * d.2 - P₀.2 * d.1) := by ring
    have e13 := hpair v₁ v₃ t₁ t₃ s₁ s₃ h1 h3
    have e24 := hpair v₂ v₄ t₂ t₄ s₂ s₄ h2 h4
    have e14 := hpair v₁ v₄ t₁ t₄ s₁ s₄ h1 h4
    have e23 := hpair v₂ v₃ t₂ t₃ s₂ s₃ h2 h3
    have hnum :
        t₁ * t₂ * t₃ * t₄ * (det2 v₁ v₃ * det2 v₂ v₄) =
        (s₁ - s₃) * (s₂ - s₄) * (det2 P₀ d) ^ 2 := by
      calc t₁ * t₂ * t₃ * t₄ * (det2 v₁ v₃ * det2 v₂ v₄)
          = (t₁ * t₃ * det2 v₁ v₃) * (t₂ * t₄ * det2 v₂ v₄) := by ring
        _ = ((s₃ - s₁) * det2 P₀ d) * ((s₄ - s₂) * det2 P₀ d) := by rw [e13, e24]
        _ = (s₁ - s₃) * (s₂ - s₄) * (det2 P₀ d) ^ 2 := by ring
    have hden :
        t₁ * t₂ * t₃ * t₄ * (det2 v₁ v₄ * det2 v₂ v₃) =
        (s₁ - s₄) * (s₂ - s₃) * (det2 P₀ d) ^ 2 := by
      calc t₁ * t₂ * t₃ * t₄ * (det2 v₁ v₄ * det2 v₂ v₃)
          = (t₁ * t₄ * det2 v₁ v₄) * (t₂ * t₃ * det2 v₂ v₃) := by ring
        _ = ((s₄ - s₁) * det2 P₀ d) * ((s₃ - s₂) * det2 P₀ d) := by rw [e14, e23]
        _ = (s₁ - s₄) * (s₂ - s₃) * (det2 P₀ d) ^ 2 := by ring
    have hmul :
        ((s₁ - s₃) * (s₂ - s₄)) * (det2 v₁ v₄ * det2 v₂ v₃) =
        (det2 v₁ v₃ * det2 v₂ v₄) * ((s₁ - s₄) * (s₂ - s₃)) := by
      have hnz : (t₁ * t₂ * t₃ * t₄) * (det2 P₀ d) ^ 2 ≠ 0 := by
        refine mul_ne_zero ?_ (pow_ne_zero 2 hPd)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht₁ ht₂) ht₃) ht₄
      apply mul_left_cancel₀ hnz
      calc (t₁ * t₂ * t₃ * t₄) * (det2 P₀ d) ^ 2 *
              (((s₁ - s₃) * (s₂ - s₄)) * (det2 v₁ v₄ * det2 v₂ v₃))
          = ((s₁ - s₃) * (s₂ - s₄) * (det2 P₀ d) ^ 2) *
              (t₁ * t₂ * t₃ * t₄ * (det2 v₁ v₄ * det2 v₂ v₃)) := by ring
        _ = (t₁ * t₂ * t₃ * t₄ * (det2 v₁ v₃ * det2 v₂ v₄)) *
              ((s₁ - s₄) * (s₂ - s₃) * (det2 P₀ d) ^ 2) := by rw [← hnum, hden]
        _ = (t₁ * t₂ * t₃ * t₄) * (det2 P₀ d) ^ 2 *
              ((det2 v₁ v₃ * det2 v₂ v₄) * ((s₁ - s₄) * (s₂ - s₃))) := by ring
    have hden1 : (s₁ - s₄) * (s₂ - s₃) ≠ 0 := mul_ne_zero hs₁₄ hs₂₃
    have hden2 : det2 v₁ v₄ * det2 v₂ v₃ ≠ 0 := mul_ne_zero hv₁₄ hv₂₃
    rw [div_eq_div_iff hden1 hden2]
    exact hmul
  · intro a b c d x₁ x₂ x₃ x₄ hdet h1 h2 h3 h4 hx14 hx23
    dsimp only
    have hsub : ∀ u v : ℚ, c * u + d ≠ 0 → c * v + d ≠ 0 →
        (a * u + b) / (c * u + d) - (a * v + b) / (c * v + d) =
        (a * d - b * c) * (u - v) / ((c * u + d) * (c * v + d)) := by
      intro u v hu hv
      rw [div_sub_div _ _ hu hv]
      congr 1
      ring
    rw [hsub x₁ x₃ h1 h3, hsub x₂ x₄ h2 h4, hsub x₁ x₄ h1 h4, hsub x₂ x₃ h2 h3]
    field_simp [hdet, h1, h2, h3, h4, hx14, hx23]

/-- **pappus-synagoge-07-138-hexagon-parallel** (Book VII, Prop. 138, Jones §7.206 pp. 270–272).
Pappus's Hexagon Theorem (parallel-lines case): for `A, B, C` on `y = 0` and `A', B', C'` on
`y = 1`, the cross-intersections `P = AB' ∩ A'B`, `Q = AC' ∩ A'C`, `R = BC' ∩ B'C` lie on their
defining lines and are collinear (`det2Q (Q - P) (R - P) = 0`). -/
def Pappus07_138_HexagonParallel : Prop :=
  ∀ a b c a' b' c' : ℚ,
    (a - b) + (a' - b') ≠ 0 →
    (a - c) + (a' - c') ≠ 0 →
    (b - c) + (b' - c') ≠ 0 →
    let P : ℚ × ℚ := ((a * a' - b * b') / ((a - b) + (a' - b')), (a - b) / ((a - b) + (a' - b')))
    let Q : ℚ × ℚ := ((a * a' - c * c') / ((a - c) + (a' - c')), (a - c) / ((a - c) + (a' - c')))
    let R : ℚ × ℚ := ((b * b' - c * c') / ((b - c) + (b' - c')), (b - c) / ((b - c) + (b' - c')))
    (P.1 - a = P.2 * (b' - a) ∧ P.1 - b = P.2 * (a' - b)) ∧
    (Q.1 - a = Q.2 * (c' - a) ∧ Q.1 - c = Q.2 * (a' - c)) ∧
    (R.1 - b = R.2 * (c' - b) ∧ R.1 - c = R.2 * (b' - c)) ∧
    det2Q (Q.1 - P.1, Q.2 - P.2) (R.1 - P.1, R.2 - P.2) = 0

theorem Pappus07_138_HexagonParallel_true : Pappus07_138_HexagonParallel := by
  intro a b c a' b' c' hdab hdac hdbc
  dsimp only [det2Q]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · field_simp [hdab]; ring
  · field_simp [hdab]; ring
  · field_simp [hdac]; ring
  · field_simp [hdac]; ring
  · field_simp [hdbc]; ring
  · field_simp [hdbc]; ring
  · field_simp [hdab, hdac, hdbc]; ring

/-- **pappus-synagoge-07-139-hexagon-general** (Book VII, Prop. 139, Jones §7.207 pp. 272–275).
Pappus's Hexagon Theorem (general intersecting-lines case): for `A=(a,0), B=(b,0), C=(c,0)` on
the `x`-axis and `A'=(0,a'), B'=(0,b'), C'=(0,c')` on the `y`-axis, the cross-intersections
`P = AB' ∩ A'B`, `Q = AC' ∩ A'C`, `R = BC' ∩ B'C` lie on their defining lines and are collinear. -/
def Pappus07_139_HexagonGeneral : Prop :=
  ∀ a b c a' b' c' : ℚ,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → a' ≠ 0 → b' ≠ 0 → c' ≠ 0 →
    a * a' - b * b' ≠ 0 →
    a * a' - c * c' ≠ 0 →
    b * b' - c * c' ≠ 0 →
    let P : ℚ × ℚ := (a * b * (a' - b') / (a * a' - b * b'), a' * b' * (a - b) / (a * a' - b * b'))
    let Q : ℚ × ℚ := (a * c * (a' - c') / (a * a' - c * c'), a' * c' * (a - c) / (a * a' - c * c'))
    let R : ℚ × ℚ := (b * c * (b' - c') / (b * b' - c * c'), b' * c' * (b - c) / (b * b' - c * c'))
    (P.1 / a + P.2 / b' = 1 ∧ P.1 / b + P.2 / a' = 1) ∧
    (Q.1 / a + Q.2 / c' = 1 ∧ Q.1 / c + Q.2 / a' = 1) ∧
    (R.1 / b + R.2 / c' = 1 ∧ R.1 / c + R.2 / b' = 1) ∧
    det2Q (Q.1 - P.1, Q.2 - P.2) (R.1 - P.1, R.2 - P.2) = 0

theorem Pappus07_139_HexagonGeneral_true : Pappus07_139_HexagonGeneral := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' hdab hdac hdbc
  dsimp only [det2Q]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · field_simp [ha, hb', hdab]; ring
  · field_simp [hb, ha', hdab]; ring
  · field_simp [ha, hc', hdac]; ring
  · field_simp [hc, ha', hdac]; ring
  · field_simp [hb, hc', hdbc]; ring
  · field_simp [hc, hb', hdbc]; ring
  · field_simp [hdab, hdac, hdbc]; ring

/-- **pappus-synagoge-07-148-segment-squares** (Book VII, Prop. 148, Jones §7.216 p. 280).
If `2 * (x + y + z) * y = (y + z)^2`, then `(x + y)^2 = x^2 + z^2`. -/
def Pappus07_148_SegmentSquares : Prop :=
  ∀ x y z : ℚ, 2 * (x + y + z) * y = (y + z) ^ 2 → (x + y) ^ 2 = x ^ 2 + z ^ 2

theorem Pappus07_148_SegmentSquares_true : Pappus07_148_SegmentSquares := by
  intro x y z h
  linear_combination h

/-- **pappus-synagoge-07-149-mean-proportional** (Book VII, Prop. 149, Jones §7.217 p. 280).
Three algebraic consequences of `a * c = b^2` (`AB * BG = BD^2`). -/
def Pappus07_149_MeanProportional : Prop :=
  ∀ a b c : ℚ, a * c = b ^ 2 →
    let AD := a + b
    let DG := b + c
    (AD + DG) * b = AD * DG ∧
    (AD + DG) * c = DG ^ 2 ∧
    (AD + DG) * a = AD ^ 2

theorem Pappus07_149_MeanProportional_true : Pappus07_149_MeanProportional := by
  intro a b c h
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -h
  · linear_combination h
  · linear_combination h

end OldestOpen1277.GreekHebrewIndianWave3
