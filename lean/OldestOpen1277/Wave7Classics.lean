import Mathlib

/-!
# Wave 7A: Bakhshālī Manuscript, Bhāskara II (*Siddhāntaśiromaṇi / Golādhyāya*), Xu Yue / Zhen Luan / Xiahou Yang, & Campanus's *Elements* Addenda

Formal statements and kernel-verified resolutions for the 43 Wave 7A problems extracted from
six primary texts in `survey-100-1277/problems/`:

1. **Bakhshālī Manuscript (c. 200–750 CE, Kaye 1927/1933)** — 10 entries covering the two-step
   Bakhshālī square-root rule (exact quadratic and quartic error identities + worked approximations
   for `√889`, `√41`, `√105`, `√481`), Sutra 50 indeterminate squares (`x + 5 = u^2, x - 7 = v^2`),
   AP meeting-traveler and term-count quadratics, return-journey meeting time, the *Regula Virginum*
   3-variable linear system, symmetric product-with-sum system, and three-merchants animal exchange.
2. **Bhāskara II (*Siddhāntaśiromaṇi: Golādhyāya & Jyotpatti*, 1150 CE, Wilkinson–Śāstrī 1861)** —
   10 entries covering sphere surface area `4 π r^2`, Bhāskara II's refutation of Lalla's erroneous
   `2 π^2 r^3` sphere-area rule, pyramid-dissection sphere volume `(1/3) r * S = (4/3) π r^3`,
   exact radical sines of `30°, 60°, 45°` and `18°, 36°` (`sin(π/10) = (√5 - 1)/4`,
   `sin^2(π/5) = (5 - √5)/8`), half-angle and chord-difference rules, root-free double-angle
   complement rule, *samāsa-bhāvanā* / *antara-bhāvanā* (`sin(α ± β)`), and Bhāskara II's
   *tātkālika* differential and mean-value theorem for sine.
3. **Xu Yue (*Shushu jiyi*, c. 190–220 CE)** — 3 entries covering Zhen Luan's 3×3 *Jiugong*
   (Lo Shu) magic square of constant 15, the three large-number scales (*xiashu*, *zhongshu*,
   *shangshu* squaring recurrence), and the three-pole river-width sighting theorem.
4. **Zhen Luan (*Wujing suanshu*, c. 550–570 CE)** — 6 entries covering the 19-year Metonic
   intercalation (`29 + 499/940` and `10 + 827/940` days), *Zhouyi Dayan* stalk counts (`55`, `360`,
   `11,520`), 12-pipe *sanfen sunyi* Pythagorean tuning and the Pythagorean comma `531441/524288`,
   *Zhouguan* well-field hierarchy (`9216`), *Liji* Nine Provinces partition, and the *Zuozhuan*
   445-*jiazi* age riddle (`26,660` days).
5. **Xiahou Yang (*Xiahou Yang suanjing*, c. 550–780 CE)** — 6 entries covering granary capacity
   with *hufa* `1.62`, decimal four-grade grain milling, grain-to-rice tax conversion, land tax
   plus 2% wastage, per-pace tax down to *cuo*, and the *gewei jia er* decimal shift shortcut.
6. **Campanus of Novara (*Elements* Commentary, c. 1255–1259 CE, Hervagius 1546)** — 8 entries
   covering both I.32 polygon angle-sum proofs, Campanus's I.32 pentagram tip-angle sum (`= π`),
   the II.14 square-gnomon construction, the III.15 & X.1 non-Archimedean horn-angle theorems
   (including refutation of Archimedean comparability), III.36 power of a point, Campanus's famous
   IX.16 infinite-descent proof that no integer divides in extreme-and-mean ratio, and its corollary
   that the golden ratio `φ = (1 + √5) / 2` is irrational.

Every theorem is proved without `sorry`, `native_decide`, or custom axioms, using standard Lean 4
(`v4.37.0-rc2`) + Mathlib tactics only.
-/

namespace OldestOpen1277.Wave7Classics

/-! ## Auxiliary Helpers -/

/-- Campanus's IX.16 infinite-descent core lemma: no triple of natural numbers `(a, b, c)`
with `c > 0`, `a = b + c`, satisfies `a * c = b ^ 2`. -/
private lemma campanus_descent : ∀ a b c : ℕ, 0 < c → a = b + c → a * c = b ^ 2 → False := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b c hc hab hsq
    have hcb : c < b := by nlinarith
    have hba : b < a := by omega
    have hbc_pos : 0 < b - c := by omega
    have hsum : b = c + (b - c) := by omega
    have hsq' : b * (b - c) = c ^ 2 := by
      have hz : (b : ℤ) * ((b : ℤ) - c) = (c : ℤ) ^ 2 := by
        have h1 : (a : ℤ) = (b : ℤ) + c := by exact_mod_cast hab
        have h2 : (a : ℤ) * c = (b : ℤ) ^ 2 := by exact_mod_cast hsq
        linear_combination -h2 + c * h1
      have hle : c ≤ b := le_of_lt hcb
      zify [hle]
      exact hz
    exact ih b hba c (b - c) hbc_pos hsum hsq'

/-- Campanus's III.15 horn-angle bound: for every slope `ε > 0`, there exists `x ∈ (0, 1)`
with `1 - √(1 - x^2) < ε * x`. -/
private lemma horn_angle_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 - Real.sqrt (1 - x ^ 2) < ε * x := by
  let x := min (1 / 2 : ℝ) (ε / (1 + ε ^ 2))
  have hden : 0 < 1 + ε ^ 2 := by nlinarith
  have hfrac_pos : 0 < ε / (1 + ε ^ 2) := div_pos hε hden
  have hx_pos : 0 < x := lt_min (by norm_num) hfrac_pos
  have hx_le_half : x ≤ 1 / 2 := min_le_left _ _
  have hx_le_frac : x ≤ ε / (1 + ε ^ 2) := min_le_right _ _
  have hx_lt_one : x < 1 := by linarith
  have hmul : (1 + ε ^ 2) * x ≤ ε := by
    have := mul_le_mul_of_nonneg_left hx_le_frac (le_of_lt hden)
    have hsimp : (1 + ε ^ 2) * (ε / (1 + ε ^ 2)) = ε := by
      field_simp [ne_of_gt hden]
    linarith
  have hεx_lt_one : ε * x < 1 := by nlinarith
  have h1mx_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hsq_lt : (1 - ε * x) ^ 2 < 1 - x ^ 2 := by nlinarith
  have hlt : 1 - ε * x < Real.sqrt (1 - x ^ 2) := by
    by_contra h
    push Not at h
    have hnn : 0 ≤ Real.sqrt (1 - x ^ 2) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx_nn
    have hle : Real.sqrt (1 - x ^ 2) ^ 2 ≤ (1 - ε * x) ^ 2 := by nlinarith
    linarith
  exact ⟨x, hx_pos, hx_lt_one, by linarith⟩

/-! ## Section 1: Bakhshālī Manuscript (c. 200–750 CE, Kaye 1927/1933) — 10 problems -/

/-- Bakhshālī §85: First square-root approximation `r1 = A + b/(2A)` satisfies exact
quadratic error identity `r1^2 = (A^2 + b) + (b/(2A))^2`; worked `√889 ≈ 865/29`. -/
def Bakhshali01_SqrtFirstError : Prop :=
  (∀ A b : ℝ, A ≠ 0 →
    let r1 := A + b / (2 * A)
    r1 ^ 2 = (A ^ 2 + b) + (b / (2 * A)) ^ 2) ∧
  ((29 : ℚ) ^ 2 + 48 = 889 ∧ (29 : ℚ) + 48 / (2 * 29) = 865 / 29)

theorem Bakhshali01_SqrtFirstError_true : Bakhshali01_SqrtFirstError := by
  refine ⟨?_, by norm_num⟩
  intro A b hA
  dsimp only
  field_simp [hA]
  ring

/-- Bakhshālī §85: Second square-root approximation `r2 = r1 - (b/(2A))^2 / (2*r1)` satisfies
exact quartic error identity `r2^2 = (A^2 + b) + ((b/(2A))^2 / (2*r1))^2`, and strictly
improves `r1` while remaining an upper bound when `A > 0, r1 > 0, b ≠ 0`. -/
def Bakhshali02_SqrtSecondError : Prop :=
  (∀ A b : ℝ, A ≠ 0 → A + b / (2 * A) ≠ 0 →
    let r1 := A + b / (2 * A)
    let e1 := (b / (2 * A)) ^ 2
    let r2 := r1 - e1 / (2 * r1)
    r2 ^ 2 = (A ^ 2 + b) + (e1 / (2 * r1)) ^ 2) ∧
  (∀ A b : ℝ, 0 < A → 0 < A + b / (2 * A) → b ≠ 0 →
    let r1 := A + b / (2 * A)
    let e1 := (b / (2 * A)) ^ 2
    let r2 := r1 - e1 / (2 * r1)
    r2 < r1 ∧ A ^ 2 + b < r2 ^ 2)

theorem Bakhshali02_SqrtSecondError_true : Bakhshali02_SqrtSecondError := by
  have hid : ∀ A b : ℝ, A ≠ 0 → A + b / (2 * A) ≠ 0 →
      let r1 := A + b / (2 * A)
      let e1 := (b / (2 * A)) ^ 2
      (r1 - e1 / (2 * r1)) ^ 2 = (A ^ 2 + b) + (e1 / (2 * r1)) ^ 2 := by
    intro A b hA hr1
    dsimp only
    have h1 : (A + b / (2 * A)) ^ 2 - (b / (2 * A)) ^ 2 = A ^ 2 + b := by
      field_simp [hA]
      ring
    have h2 : 2 * (A + b / (2 * A)) * ((b / (2 * A)) ^ 2 / (2 * (A + b / (2 * A)))) =
        (b / (2 * A)) ^ 2 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hr1)
    linear_combination h1 - h2
  refine ⟨hid, ?_⟩
  intro A b hA hr1 hb
  dsimp only
  have he1_pos : 0 < (b / (2 * A)) ^ 2 := by
    apply sq_pos_of_ne_zero
    exact div_ne_zero hb (mul_ne_zero two_ne_zero (ne_of_gt hA))
  have hcorr_pos : 0 < (b / (2 * A)) ^ 2 / (2 * (A + b / (2 * A))) :=
    div_pos he1_pos (by linarith)
  have hsq := hid A b (ne_of_gt hA) (ne_of_gt hr1)
  dsimp only at hsq
  have hsq_pos : 0 < ((b / (2 * A)) ^ 2 / (2 * (A + b / (2 * A)))) ^ 2 :=
    sq_pos_of_pos hcorr_pos
  exact ⟨by linarith, by linarith⟩

/-- Bakhshālī §85 Exs. iii–v (Kaye 1927, p. 46): Exact worked second-order square-root
approximations for `√41 ≈ 11833/1848`, `√105 ≈ 3361/328`, and `√481 ≈ 424642/19362`. -/
def Bakhshali03_SqrtWorkedExamples : Prop :=
  let r1_41 : ℚ := 6 + 5 / (2 * 6)
  let r2_41 : ℚ := r1_41 - (5 / (2 * 6)) ^ 2 / (2 * r1_41)
  let r1_105 : ℚ := 10 + 5 / (2 * 10)
  let r2_105 : ℚ := r1_105 - (5 / (2 * 10)) ^ 2 / (2 * r1_105)
  let r1_481 : ℚ := 21 + 40 / (2 * 21)
  let r2_481 : ℚ := r1_481 - (40 / (2 * 21)) ^ 2 / (2 * r1_481)
  (r1_41 = 77 / 12 ∧ r2_41 = 11833 / 1848 ∧ 0 < r2_41 ^ 2 - 41 ∧ r2_41 ^ 2 - 41 < 1 / 5000) ∧
  (r1_105 = 41 / 4 ∧ r2_105 = 3361 / 328 ∧ 0 < r2_105 ^ 2 - 105 ∧ r2_105 ^ 2 - 105 < 1 / 100000) ∧
  (r1_481 = 461 / 21 ∧ r2_481 = 424642 / 19362)

theorem Bakhshali03_SqrtWorkedExamples_true : Bakhshali03_SqrtWorkedExamples := by
  unfold Bakhshali03_SqrtWorkedExamples
  dsimp only
  norm_num

/-- Bakhshālī Sutra 50 (Kaye §81, p. 42): Indeterminate double-square formula
`x = (((a + b)/k - k)/2)^2 + b`, and unique integer solution `x = 11` for `x + 5 = u^2, x - 7 = v^2`. -/
def Bakhshali04_Sutra50IndetSquares : Prop :=
  (∀ a b k : ℝ, k ≠ 0 →
    let x := (((a + b) / k - k) / 2) ^ 2 + b
    x + a = (((a + b) / k + k) / 2) ^ 2 ∧
    x - b = (((a + b) / k - k) / 2) ^ 2) ∧
  (∀ x : ℤ, (∃ u v : ℤ, x + 5 = u ^ 2 ∧ x - 7 = v ^ 2) ↔ x = 11)

theorem Bakhshali04_Sutra50IndetSquares_true : Bakhshali04_Sutra50IndetSquares := by
  refine ⟨?_, ?_⟩
  · intro a b k hk
    dsimp only
    constructor
    · field_simp [hk]
      ring
    · ring
  · intro x
    constructor
    · rintro ⟨u, v, hu, hv⟩
      have hu2 : (u.natAbs : ℤ) ^ 2 = u ^ 2 := Int.natAbs_sq u
      have hv2 : (v.natAbs : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
      have hnat : u.natAbs ^ 2 = v.natAbs ^ 2 + 12 := by
        have hz : (u.natAbs : ℤ) ^ 2 = (v.natAbs : ℤ) ^ 2 + 12 := by linarith
        exact_mod_cast hz
      have hlt : v.natAbs < u.natAbs := by
        by_contra hle
        have : u.natAbs ^ 2 ≤ v.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hv5 : v.natAbs ≤ 5 := by
        have : (v.natAbs + 1) ^ 2 ≤ u.natAbs ^ 2 := Nat.pow_le_pow_left hlt 2
        have hexp : (v.natAbs + 1) ^ 2 = v.natAbs ^ 2 + 2 * v.natAbs + 1 := by ring
        omega
      have hle6 : u.natAbs ≤ 6 := by
        by_contra hgt
        have : 7 ^ 2 ≤ u.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have : v.natAbs ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left hv5 2
        omega
      have h4 : u.natAbs = 4 := by
        interval_cases h_u : u.natAbs <;> interval_cases h_v : v.natAbs <;> omega
      rw [h4] at hu2
      norm_num at hu2
      linarith
    · rintro rfl
      exact ⟨4, 2, by norm_num, by norm_num⟩

/-- Bakhshālī §85 Ex. (i) (Kaye 1927, p. 45): Uniform traveler overtaking AP traveler
`D*T + D*t = ((t - 1)*d/2 + a)*t`; worked `(D = 5, T = 6, a = 3, d = 4) → t = 5, dist = 55`. -/
def Bakhshali05_APMeetingQuad : Prop :=
  (∀ D T a d t : ℝ,
    D * T + D * t = ((t - 1) * d / 2 + a) * t ↔
    d * t ^ 2 - (2 * (D - a) + d) * t = 2 * D * T) ∧
  (∀ t : ℝ, 0 < t → (5 * 6 + 5 * t = ((t - 1) * 4 / 2 + 3) * t ↔ t = 5)) ∧
  ((5 : ℕ) * 6 + 5 * 5 = 55)

theorem Bakhshali05_APMeetingQuad_true : Bakhshali05_APMeetingQuad := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro D T a d t
    constructor <;> intro h
    · linear_combination -2 * h
    · linear_combination -(1 / 2 : ℝ) * h
  · intro t ht
    constructor
    · intro h
      have hfac : (t - 5) * (t + 3) = 0 := by linear_combination -(1 / 2 : ℝ) * h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl
      norm_num

/-- Bakhshālī §85 Rule (iii) (Kaye 1927, pp. 44–46): Completing the square for AP term count
and discriminants `Q = 481` (`a=1, d=1, s=60`) and `Q = 41` (`a=1, d=1, s=5`). -/
def Bakhshali06_APTermCount : Prop :=
  (∀ a d s t : ℝ, d ≠ 0 →
    (((t - 1) * d / 2 + a) * t = s ↔
      (2 * d * t + (2 * a - d)) ^ 2 = (2 * a - d) ^ 2 + 8 * d * s)) ∧
  ((2 * (1 : ℕ) - 1) ^ 2 + 8 * 1 * 60 = 481 ∧
   (2 * (1 : ℕ) - 1) ^ 2 + 8 * 1 * 5 = 41)

theorem Bakhshali06_APTermCount_true : Bakhshali06_APTermCount := by
  refine ⟨?_, by norm_num⟩
  intro a d s t hd
  constructor
  · intro h
    linear_combination 8 * d * h
  · intro h
    have hmul : (8 * d) * (((t - 1) * d / 2 + a) * t - s) = 0 := by linear_combination h
    have h8d : 8 * d ≠ 0 := mul_ne_zero (by norm_num) hd
    have hzero : ((t - 1) * d / 2 + a) * t - s = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h8d
    linarith

/-- Bakhshālī §84 (Kaye 1927, p. 44): Return-journey meeting time `t = 2l / (r1 + r2)` and
meeting point `x = 2*l*r2 / (r1 + r2)`. -/
def Bakhshali07_ReturnJourney : Prop :=
  ∀ l r1 r2 t x : ℝ, 0 < r1 → 0 < r2 →
    t * r1 = 2 * l - x → t * r2 = x →
    t = 2 * l / (r1 + r2) ∧ x = 2 * l * r2 / (r1 + r2)

theorem Bakhshali07_ReturnJourney_true : Bakhshali07_ReturnJourney := by
  intro l r1 r2 t x h1 h2 hr1 hr2
  have hsum : r1 + r2 ≠ 0 := by linarith
  have ht : t = 2 * l / (r1 + r2) := by
    rw [eq_div_iff hsum]
    linear_combination hr1 + hr2
  have hx : x = 2 * l * r2 / (r1 + r2) := by
    rw [← hr2, ht]
    field_simp [hsum]
  exact ⟨ht, hx⟩

/-- Bakhshālī §80(a) (Kaye 1927, p. 42): *Regula Virginum* system `x + y + z = 20` and
`6x + 3y + z = 40` has unique positive natural solution `(2, 5, 13)`. -/
def Bakhshali08_RegulaVirginum : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    (x + y + z = 20 ∧ 6 * x + 3 * y + z = 40 ↔ x = 2 ∧ y = 5 ∧ z = 13)

theorem Bakhshali08_RegulaVirginum_true : Bakhshali08_RegulaVirginum := by
  intro x y z hx hy hz
  omega

/-- Bakhshālī §79 Ex. 4 (Kaye 1927, p. 42): Symmetric product-with-sum system
`x*(x+y+z) = 60, y*(x+y+z) = 75, z*(x+y+z) = 90` (`x+y+z > 0`) → `(4, 5, 6)`. -/
def Bakhshali09_ProductSumSystem : Prop :=
  ∀ x y z : ℝ, 0 < x + y + z →
    (x * (x + y + z) = 60 ∧ y * (x + y + z) = 75 ∧ z * (x + y + z) = 90 ↔
      x = 4 ∧ y = 5 ∧ z = 6)

theorem Bakhshali09_ProductSumSystem_true : Bakhshali09_ProductSumSystem := by
  intro x y z hpos
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hS2 : (x + y + z) ^ 2 = 225 := by linear_combination hx + hy + hz
    have hfac : (x + y + z - 15) * (x + y + z + 15) = 0 := by linear_combination hS2
    have hS : x + y + z = 15 := by
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    rw [hS] at hx hy hz
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- Bakhshālī §79 Ex. 3 (Kaye 1927, p. 41): Three merchants with 7 horses, 9 mules, 10 camels
each give 1 animal to each other and equalize wealth: minimal positive solution `(21, 14, 12)`
with equal wealth `131`. -/
def Bakhshali10_ThreeMerchants : Prop :=
  (∀ h m c : ℕ,
    (5 * h + m + c = h + 7 * m + c ∧ h + 7 * m + c = h + m + 8 * c) ↔
    (4 * h = 6 * m ∧ 6 * m = 7 * c)) ∧
  (5 * (21 : ℕ) + 14 + 12 = 131 ∧
   21 + 7 * (14 : ℕ) + 12 = 131 ∧
   21 + 14 + 8 * (12 : ℕ) = 131)

theorem Bakhshali10_ThreeMerchants_true : Bakhshali10_ThreeMerchants := by
  refine ⟨fun h m c => by omega, by norm_num⟩

/-! ## Section 2: Bhāskara II (*Siddhāntaśiromaṇi: Golādhyāya & Jyotpatti*, 1150 CE) — 10 problems -/

/-- *Golādhyāya* III.52, 58–61 (Wilkinson–Śāstrī 1861, pp. 122–125): Sphere surface area
`S = C * d = 4 * (π r^2) = 4 π r^2`. -/
def Bhaskara2_SphereArea : Prop :=
  ∀ r : ℝ, (2 * Real.pi * r) * (2 * r) = 4 * (Real.pi * r ^ 2) ∧
    (2 * Real.pi * r) * (2 * r) = 4 * Real.pi * r ^ 2

theorem Bhaskara2_SphereArea_true : Bhaskara2_SphereArea := by
  intro r
  exact ⟨by ring, by ring⟩

/-- *Golādhyāya* III.53–57 (Wilkinson–Śāstrī 1861, pp. 122–123): Refutation of Lalla's
erroneous sphere surface-area rule `S = (π r^2) * (2 π r)` — FALSE. -/
def Bhaskara2_LallaSphereArea : Prop :=
  ∀ r : ℝ, 0 < r → (Real.pi * r ^ 2) * (2 * Real.pi * r) = 4 * Real.pi * r ^ 2

theorem Bhaskara2_LallaSphereArea_false : ¬ Bhaskara2_LallaSphereArea := by
  intro h
  have h1 := h 1 (by norm_num)
  norm_num at h1
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  nlinarith

/-- *Golādhyāya* III.61 *Vāsanābhāṣya* (Wilkinson–Śāstrī 1861, p. 125): Pyramid dissection
sphere volume `V = (1/3) r * S = (1/6) d * S = (4/3) π r^3`. -/
def Bhaskara2_SphereVolume : Prop :=
  ∀ r : ℝ,
    let S := 4 * Real.pi * r ^ 2
    let d := 2 * r
    (1 / 3) * r * S = (4 / 3) * Real.pi * r ^ 3 ∧
    (1 / 6) * d * S = (4 / 3) * Real.pi * r ^ 3

theorem Bhaskara2_SphereVolume_true : Bhaskara2_SphereVolume := by
  intro r
  dsimp only
  exact ⟨by ring, by ring⟩

/-- *Jyotpatti* v. 6 (Wilkinson–Śāstrī 1861, p. 264): Exact sines of `30°, 60°, 45°`. -/
def Bhaskara2_Jyot06_CardinalSines : Prop :=
  ∀ R : ℝ,
    R * Real.sin (Real.pi / 6) = R / 2 ∧
    R * Real.sin (Real.pi / 3) = R * Real.sqrt 3 / 2 ∧
    (R * Real.sin (Real.pi / 4)) ^ 2 = R ^ 2 / 2

theorem Bhaskara2_Jyot06_CardinalSines_true : Bhaskara2_Jyot06_CardinalSines := by
  intro R
  rw [Real.sin_pi_div_six, Real.sin_pi_div_three, Real.sin_pi_div_four]
  refine ⟨by ring, by ring, ?_⟩
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (R ^ 2 / 4) * h2

/-- *Jyotpatti* vv. 7 & 9 (Wilkinson–Śāstrī 1861, pp. 264–265): Exact radical sines of `18°`
(`sin(π/10) = (√5 - 1)/4`) and `36°` (`sin(π/5)^2 = (5 - √5)/8`). -/
def Bhaskara2_Jyot07_Sin18_36 : Prop :=
  Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 ∧
  Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8

theorem Bhaskara2_Jyot07_Sin18_36_true : Bhaskara2_Jyot07_Sin18_36 := by
  set θ := Real.pi / 10 with hθ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ]) (by linarith [hθ])
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ], by linarith [hθ]⟩
  have h23 : Real.sin (2 * θ) = Real.cos (3 * θ) := by
    have hsplit : 2 * θ = Real.pi / 2 - 3 * θ := by ring
    rw [hsplit, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
    have h : 2 * θ = θ + θ := by ring
    rw [h, Real.sin_add]
    ring
  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hcos3 : Real.cos (3 * θ) = (4 * Real.cos θ ^ 2 - 3) * Real.cos θ := by
    have h : 3 * θ = (θ + θ) + θ := by ring
    rw [h, Real.cos_add, Real.cos_add, Real.sin_add]
    linear_combination -(3 * Real.cos θ) * hpyth
  have hmul : (2 * Real.sin θ) * Real.cos θ = (4 * Real.cos θ ^ 2 - 3) * Real.cos θ := by
    linarith
  have heq : 2 * Real.sin θ = 4 * Real.cos θ ^ 2 - 3 :=
    mul_right_cancel₀ (ne_of_gt hcos_pos) hmul
  have hquad : 4 * Real.sin θ ^ 2 + 2 * Real.sin θ = 1 := by
    linear_combination 4 * hpyth + heq
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (Real.sin θ - (Real.sqrt 5 - 1) / 4) *
      (Real.sin θ + (Real.sqrt 5 + 1) / 4) = 0 := by
    linear_combination (1 / 4 : ℝ) * hquad - (1 / 16 : ℝ) * h5
  have hsin18 : Real.sin θ = (Real.sqrt 5 - 1) / 4 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · have hnn5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
      linarith
  refine ⟨hsin18, ?_⟩
  have h36 : Real.pi / 5 = 2 * θ := by ring
  rw [h36, hsin2]
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  have hstep : (2 * Real.sin θ * Real.cos θ) ^ 2 = 4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) := by
    linear_combination (4 * Real.sin θ ^ 2) * hcos_sq
  have hred : 4 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) = (1 - Real.sin θ) / 2 := by
    linear_combination (-(Real.sin θ) ^ 2 + Real.sin θ / 2 + 1 / 2) * hquad
  rw [hstep, hred, hsin18]
  ring

/-- *Jyotpatti* v. 10 (Wilkinson–Śāstrī 1861, p. 265): Half-angle sine identities via
versed sine `sin(θ/2)^2 = (sin θ^2 + (1 - cos θ)^2)/4 = (1 - cos θ)/2`. -/
def Bhaskara2_Jyot10_HalfAngle : Prop :=
  ∀ θ : ℝ,
    Real.sin (θ / 2) ^ 2 = (Real.sin θ ^ 2 + (1 - Real.cos θ) ^ 2) / 4 ∧
    Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2

theorem Bhaskara2_Jyot10_HalfAngle_true : Bhaskara2_Jyot10_HalfAngle := by
  intro θ
  have hhalf : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    have hsplit : θ = θ / 2 + θ / 2 := by ring
    have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [Real.cos_add]
      ring
    have hs := Real.sin_sq_add_cos_sq (θ / 2)
    linear_combination (1 / 2 : ℝ) * hs + (1 / 2 : ℝ) * hcos
  refine ⟨?_, hhalf⟩
  have hs := Real.sin_sq_add_cos_sq θ
  linear_combination hhalf - (1 / 4 : ℝ) * hs

/-- *Jyotpatti* vv. 12–13 (Wilkinson–Śāstrī 1861, pp. 265–266): Complementary half-angle
and chord-difference sine identities. -/
def Bhaskara2_Jyot12_ChordDiff : Prop :=
  (∀ θ : ℝ,
    Real.sin ((Real.pi / 2 - θ) / 2) ^ 2 = (1 - Real.sin θ) / 2 ∧
    Real.sin ((Real.pi / 2 + θ) / 2) ^ 2 = (1 + Real.sin θ) / 2) ∧
  (∀ α β : ℝ,
    ((Real.sin α - Real.sin β) ^ 2 + (Real.cos α - Real.cos β) ^ 2) / 4 =
      Real.sin ((α - β) / 2) ^ 2)

theorem Bhaskara2_Jyot12_ChordDiff_true : Bhaskara2_Jyot12_ChordDiff := by
  have hhalf : ∀ φ : ℝ, Real.sin (φ / 2) ^ 2 = (1 - Real.cos φ) / 2 :=
    fun φ => (Bhaskara2_Jyot10_HalfAngle_true φ).2
  refine ⟨?_, ?_⟩
  · intro θ
    constructor
    · rw [hhalf]
      have h : Real.cos (Real.pi / 2 - θ) = Real.sin θ := by
        rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [h]
    · rw [hhalf]
      have h : Real.cos (Real.pi / 2 + θ) = -Real.sin θ := by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [h]
      ring
  · intro α β
    rw [hhalf (α - β), Real.cos_sub]
    have ha := Real.sin_sq_add_cos_sq α
    have hb := Real.sin_sq_add_cos_sq β
    linear_combination (1 / 4 : ℝ) * ha + (1 / 4 : ℝ) * hb

/-- *Jyotpatti* vv. 14–15 (Wilkinson–Śāstrī 1861, pp. 266–267): Sine-cosine difference
formula and root-free double-angle complement formula `sin(π/2 - 2θ) = 1 - 2 sin(θ)^2`. -/
def Bhaskara2_Jyot14_DoubleAngle : Prop :=
  ∀ θ : ℝ,
    (Real.sin θ - Real.cos θ) ^ 2 / 2 = Real.sin (Real.pi / 4 - θ) ^ 2 ∧
    Real.sin (Real.pi / 2 - 2 * θ) = 1 - 2 * Real.sin θ ^ 2

theorem Bhaskara2_Jyot14_DoubleAngle_true : Bhaskara2_Jyot14_DoubleAngle := by
  intro θ
  constructor
  · rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -((Real.cos θ - Real.sin θ) ^ 2 / 4) * h2
  · rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have h2 : 2 * θ = θ + θ := by ring
    rw [h2, Real.cos_add]
    have hs := Real.sin_sq_add_cos_sq θ
    linear_combination hs

/-- *Jyotpatti* vv. 21–23 (Wilkinson–Śāstrī 1861, p. 268): *Samāsa-bhāvanā* and
*Antara-bhāvanā* (sine sum and difference laws scaled by radius `R ≠ 0`). -/
def Bhaskara2_Jyot21_SamasaAntara : Prop :=
  ∀ R α β : ℝ, R ≠ 0 →
    R * Real.sin (α + β) =
      (R * Real.sin α) * (R * Real.cos β) / R + (R * Real.cos α) * (R * Real.sin β) / R ∧
    R * Real.sin (α - β) =
      (R * Real.sin α) * (R * Real.cos β) / R - (R * Real.cos α) * (R * Real.sin β) / R

theorem Bhaskara2_Jyot21_SamasaAntara_true : Bhaskara2_Jyot21_SamasaAntara := by
  intro R α β hR
  constructor
  · rw [Real.sin_add]; field_simp [hR]
  · rw [Real.sin_sub]; field_simp [hR]

/-- *Siddhāntaśiromaṇi* *Tātkālika* (1150 CE): Exact derivative of sine `d/dx(sin x) = cos x`,
finite-difference sine formula, and Mean Value Theorem for sine. -/
def Bhaskara2_TatkalikaDerivSin : Prop :=
  (∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x) ∧
  (∀ x y : ℝ, Real.sin y - Real.sin x = 2 * Real.sin ((y - x) / 2) * Real.cos ((x + y) / 2)) ∧
  (∀ x y : ℝ, x < y → ∃ c ∈ Set.Ioo x y, Real.sin y - Real.sin x = Real.cos c * (y - x))

theorem Bhaskara2_TatkalikaDerivSin_true : Bhaskara2_TatkalikaDerivSin := by
  refine ⟨Real.hasDerivAt_sin, ?_, ?_⟩
  · intro x y
    have hy : y = (x + y) / 2 + (y - x) / 2 := by ring
    have hx : x = (x + y) / 2 - (y - x) / 2 := by ring
    calc Real.sin y - Real.sin x
        = Real.sin ((x + y) / 2 + (y - x) / 2) - Real.sin ((x + y) / 2 - (y - x) / 2) := by
            rw [← hy, ← hx]
      _ = 2 * Real.sin ((y - x) / 2) * Real.cos ((x + y) / 2) := by
            rw [Real.sin_add, Real.sin_sub]; ring
  · intro x y hxy
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hxy
        Real.continuous_sin.continuousOn (fun c _ => Real.hasDerivAt_sin c)
    refine ⟨c, hc, ?_⟩
    have hne : y - x ≠ 0 := by linarith
    exact ((eq_div_iff hne).mp hslope).symm

/-! ## Section 3A: Xu Yue (*Shushu jiyi*, c. 190–220 CE) — 3 problems -/

/-- *Shushu jiyi* (L97, Zhen Luan commentary): The 3×3 *Jiugong* (Lo Shu) magic square
`[[4, 9, 2], [3, 5, 7], [8, 1, 6]]` has all 8 line sums equal to 15 and distinct entries `1..9`. -/
def XuYue01_JiugongLoShu : Prop :=
  let g : Fin 3 → Fin 3 → ℕ
    | 0, 0 => 4 | 0, 1 => 9 | 0, 2 => 2
    | 1, 0 => 3 | 1, 1 => 5 | 1, 2 => 7
    | 2, 0 => 8 | 2, 1 => 1 | 2, 2 => 6
  (∀ i : Fin 3, g i 0 + g i 1 + g i 2 = 15) ∧
  (∀ j : Fin 3, g 0 j + g 1 j + g 2 j = 15) ∧
  (g 0 0 + g 1 1 + g 2 2 = 15 ∧ g 0 2 + g 1 1 + g 2 0 = 15) ∧
  (([4, 9, 2, 3, 5, 7, 8, 1, 6] : List ℕ).Nodup)

theorem XuYue01_JiugongLoShu_true : XuYue01_JiugongLoShu := by
  unfold XuYue01_JiugongLoShu
  decide

/-- *Shushu jiyi* (L53): Xu Yue & Zhen Luan's three large-number scales (*xiashu* `10^(4+k)`,
*zhongshu* `10^(8k)`, *shangshu* `10^(4*2^k)`), squaring recurrence, and ordering. -/
def XuYue02_ThreeScales : Prop :=
  (∀ k : ℕ, (10 ^ (4 * 2 ^ k)) ^ 2 = 10 ^ (4 * 2 ^ (k + 1))) ∧
  (∀ k : ℕ, 1 ≤ k → 10 ^ (4 + k) < 10 ^ (8 * k) ∧ 10 ^ (8 * k) ≤ 10 ^ (4 * 2 ^ k))

theorem XuYue02_ThreeScales_true : XuYue02_ThreeScales := by
  refine ⟨?_, ?_⟩
  · intro k
    rw [← pow_mul]
    congr 1
    rw [pow_succ]
    ring
  · intro k hk
    have hlt : 4 + k < 8 * k := by omega
    have hle : 8 * k ≤ 4 * 2 ^ k := by
      have hpow : ∀ n : ℕ, 2 * n ≤ 2 ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          cases m with
          | zero => simp
          | succ j =>
            have hj : 2 * (j + 1) ≤ 2 ^ (j + 1) := ih
            rw [pow_succ]
            omega
      have := hpow k
      omega
    exact ⟨Nat.pow_lt_pow_right (by decide : 1 < 10) hlt,
           Nat.pow_le_pow_right (by decide : 0 < 10) hle⟩

/-- *Shushu jiyi* (L125): Three-pole mental-calculation river-width sighting recovers the
exact river width `W` by symmetric reflection across the central pole. -/
def XuYue03_RiverWidthSighting : Prop :=
  ∀ d H a W h1 h2 : ℝ, 0 < d → 0 < H → 0 < d + a → 0 < d + a + W →
    (H - h1) / d = H / (d + a) →
    (H - h2) / d = H / (d + a + W) →
    H * d / (H - h2) - H * d / (H - h1) = W

theorem XuYue03_RiverWidthSighting_true : XuYue03_RiverWidthSighting := by
  intro d H a W h1 h2 hd hH hda hdaw eq1 eq2
  have h1ne : H - h1 ≠ 0 := by
    have hpos : 0 < (H - h1) / d := by rw [eq1]; exact div_pos hH hda
    have := mul_pos hpos hd
    rw [div_mul_cancel₀ _ (ne_of_gt hd)] at this
    exact ne_of_gt this
  have h2ne : H - h2 ≠ 0 := by
    have hpos : 0 < (H - h2) / d := by rw [eq2]; exact div_pos hH hdaw
    have := mul_pos hpos hd
    rw [div_mul_cancel₀ _ (ne_of_gt hd)] at this
    exact ne_of_gt this
  have hd1 : H * d / (H - h1) = d + a := by
    rw [div_eq_iff h1ne]
    have hmul : (H - h1) * (d + a) = H * d := by
      have := (div_eq_div_iff (ne_of_gt hd) (ne_of_gt hda)).mp eq1
      linarith
    linarith
  have hd2 : H * d / (H - h2) = d + a + W := by
    rw [div_eq_iff h2ne]
    have hmul : (H - h2) * (d + a + W) = H * d := by
      have := (div_eq_div_iff (ne_of_gt hd) (ne_of_gt hdaw)).mp eq2
      linarith
    linarith
  rw [hd1, hd2]
  ring

/-! ## Section 3B: Zhen Luan (*Wujing suanshu*, c. 550–570 CE) — 6 problems -/

/-- *Wujing suanshu* Juan 1 (L9–21): Quarter-day Metonic calendar identities (`29 + 499/940`
synodic month, `10 + 827/940` annual deficit, `19` deficits = `7` synodic months). -/
def ZhenLuan01_MetonicIntercalation : Prop :=
  let Y : ℚ := 365 + 1 / 4
  let M : ℚ := 29 + 499 / 940
  let D : ℚ := 10 + 827 / 940
  19 * Y = 235 * M ∧ Y - 12 * M = D ∧ 19 * D = 7 * M

theorem ZhenLuan01_MetonicIntercalation_true : ZhenLuan01_MetonicIntercalation := by
  unfold ZhenLuan01_MetonicIntercalation
  dsimp only
  norm_num

/-- *Wujing suanshu* Juan 1 (L41–45): *Zhouyi Dayan* yarrow-stalk counts (`25 + 30 = 55`,
`216 + 144 = 360`, and `192 * 36 + 192 * 24 = 11520`). -/
def ZhenLuan02_ZhouyiDayan : Prop :=
  (1 + 3 + 5 + 7 + 9 : ℕ) = 25 ∧
  (2 + 4 + 6 + 8 + 10 : ℕ) = 30 ∧
  25 + 30 = 55 ∧
  6 * 36 + 6 * 24 = 360 ∧
  64 * 6 = 384 ∧
  192 * 36 + 192 * 24 = 11520

theorem ZhenLuan02_ZhouyiDayan_true : ZhenLuan02_ZhouyiDayan := by
  unfold ZhenLuan02_ZhouyiDayan
  norm_num

/-- *Wujing suanshu* Juan 2 (L168–182): Twelve pitch-pipes (*sanfen sunyi*) base `3^11 = 177147`,
initial steps `9 → 6 → 8`, and the Pythagorean comma `(3/2)^12 / 2^7 = 531441/524288 > 1`. -/
def ZhenLuan03_TwelveLuRatios : Prop :=
  (3 : ℕ) ^ 11 = 177147 ∧
  (9 : ℚ) * (2 / 3) = 6 ∧
  (6 : ℚ) * (4 / 3) = 8 ∧
  ((3 / 2 : ℚ) ^ 12 / 2 ^ 7 = 531441 / 524288 ∧ 1 < (3 / 2 : ℚ) ^ 12 / 2 ^ 7)

theorem ZhenLuan03_TwelveLuRatios_true : ZhenLuan03_TwelveLuRatios := by
  unfold ZhenLuan03_TwelveLuRatios
  norm_num

/-- *Wujing suanshu* Juan 1 (L25): *Zhouguan* well-field hierarchy (`1 du = 4^5 * 9 = 9216 fu`). -/
def ZhenLuan04_WellFieldHierarchy : Prop :=
  (4 : ℕ) ^ 5 * 9 = 9216

theorem ZhenLuan04_WellFieldHierarchy_true : ZhenLuan04_WellFieldHierarchy := by
  unfold ZhenLuan04_WellFieldHierarchy
  norm_num

/-- *Wujing suanshu* Juan 1 (L81): *Liji* Nine Provinces square partition `3000^2 = 1000^2 + 8*1000^2`. -/
def ZhenLuan05_NineProvinces : Prop :=
  (3000 : ℕ) ^ 2 = 9 * 1000 ^ 2 ∧ (3000 : ℕ) ^ 2 = 1000 ^ 2 + 8 * 1000 ^ 2

theorem ZhenLuan05_NineProvinces_true : ZhenLuan05_NineProvinces := by
  unfold ZhenLuan05_NineProvinces
  norm_num

/-- *Wujing suanshu* Juan 2 (L230–232): *Zuozhuan* 445-*jiazi* old man riddle:
`444 * 60 + 20 = 26660` days, `4 * 26660 = 72 * 1461 + 1448`. -/
def ZhenLuan06_JiaziOldMan : Prop :=
  444 * 60 + 20 = 26660 ∧
  4 * 26660 = 72 * 1461 + 1448 ∧
  1461 - 1448 = 13

theorem ZhenLuan06_JiaziOldMan_true : ZhenLuan06_JiaziOldMan := by
  unfold ZhenLuan06_JiaziOldMan
  norm_num

/-! ## Section 3C: Xiahou Yang (*Xiahou Yang suanjing*, c. 550–780 CE) — 6 problems -/

/-- *Xiahou Yang suanjing* Juan 1 (L142): Square grain pit `13 × 6 × 10` divided by *hufa*
`1.62 = 81/50` gives `481 hu 4 dou 8 + 4/27 sheng = 13000/27 hu`. -/
def XiahouYang01_SquarePitGrain : Prop :=
  (13 * 6 * 10 : ℚ) / (81 / 50) = 481 + 48 / 100 + 4 / 2700

theorem XiahouYang01_SquarePitGrain_true : XiahouYang01_SquarePitGrain := by
  unfold XiahouYang01_SquarePitGrain
  norm_num

/-- *Xiahou Yang suanjing* Juan 1 (L283): Four-grade decimal milling of `5510.9 hu` millet. -/
def XiahouYang02_MillingRatios : Prop :=
  (55109 / 10 : ℚ) * (60 / 100) = 330654 / 100 ∧
  (55109 / 10 : ℚ) * (54 / 100) = 2975886 / 1000 ∧
  (55109 / 10 : ℚ) * (48 / 100) = 2645232 / 1000 ∧
  (55109 / 10 : ℚ) * (42 / 100) = 2314578 / 1000

theorem XiahouYang02_MillingRatios_true : XiahouYang02_MillingRatios := by
  unfold XiahouYang02_MillingRatios
  norm_num

/-- *Xiahou Yang suanjing* Juan 1 (L295): Converting `1843.83 hu` grain at `1.4/3` yields `860.454 hu`. -/
def XiahouYang03_GrainToRice : Prop :=
  (184383 / 100 : ℚ) * (14 / 30) = 860454 / 1000

theorem XiahouYang03_GrainToRice_true : XiahouYang03_GrainToRice := by
  unfold XiahouYang03_GrainToRice
  norm_num

/-- *Xiahou Yang suanjing* Juan 2 (L306): `379 mu` taxed at `0.03 hu/mu` (`11.37 hu`) plus
2% wastage (`0.2274 hu`). -/
def XiahouYang04_LandTaxWastage : Prop :=
  (379 : ℚ) * (3 / 100) = 1137 / 100 ∧
  (1137 / 100 : ℚ) * (2 / 100) = 2274 / 10000

theorem XiahouYang04_LandTaxWastage_true : XiahouYang04_LandTaxWastage := by
  unfold XiahouYang04_LandTaxWastage
  norm_num

/-- *Xiahou Yang suanjing* Juan 2 (L312): `3 sheng = 300 shao` per `240`-pace *mu* equals `1.25 shao/pace`. -/
def XiahouYang05_TaxPerPace : Prop :=
  (300 : ℚ) / 240 = 1 + 2 / 10 + 5 / 100

theorem XiahouYang05_TaxPerPace_true : XiahouYang05_TaxPerPace := by
  unfold XiahouYang05_TaxPerPace
  norm_num

/-- *Xiahou Yang suanjing* Juan 2 (L316): *Gewei jia er* 2% decimal shift shortcut
`g + 2*(g/100) = (51/50)*g`, worked `1263.9673 → 1289.246646`. -/
def XiahouYang06_WastageShortcut : Prop :=
  (∀ g : ℚ, g + 2 * (g / 100) = (51 / 50) * g) ∧
  ((12639673 / 10000 : ℚ) + 2 * ((12639673 / 10000) / 100) = 1289246646 / 1000000)

theorem XiahouYang06_WastageShortcut_true : XiahouYang06_WastageShortcut := by
  refine ⟨fun g => by ring, by norm_num⟩

/-! ## Section 4: Campanus of Novara (*Elements* Commentary, c. 1255–1259 CE) — 8 problems -/

/-- Campanus I.32 addendum (Hervagius 1546, pp. 26–27): Equivalence of Campanus's vertex-
triangulation and interior-point-triangulation formulas for polygon interior angle sum `(n - 2)π`. -/
def Campanus_I32_PolygonAngles : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((n - 2 : ℕ) : ℝ) * Real.pi = (2 * (n : ℝ) - 4) * (Real.pi / 2) ∧
    (n : ℝ) * Real.pi - 2 * Real.pi = ((n - 2 : ℕ) : ℝ) * Real.pi

theorem Campanus_I32_PolygonAngles_true : Campanus_I32_PolygonAngles := by
  intro n hn
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [hcast]
  exact ⟨by ring, by ring⟩

/-- Campanus I.32 addendum (Hervagius 1546, p. 27): The five tip angles of any pentagram
formed by extending a convex pentagon (exterior angles `e1..e5` summing to `2π`) sum to `π`. -/
def Campanus_I32_PentagramAngles : Prop :=
  (∀ e1 e2 e3 e4 e5 : ℝ, e1 + e2 + e3 + e4 + e5 = 2 * Real.pi →
    (Real.pi - e1 - e2) + (Real.pi - e2 - e3) + (Real.pi - e3 - e4) +
      (Real.pi - e4 - e5) + (Real.pi - e5 - e1) = Real.pi) ∧
  (5 * (Real.pi - 2 * (2 * Real.pi / 5)) = Real.pi)

theorem Campanus_I32_PentagramAngles_true : Campanus_I32_PentagramAngles := by
  refine ⟨?_, by ring⟩
  intro e1 e2 e3 e4 e5 hsum
  linarith

/-- Campanus II.14 addendum (Hervagius 1546, Book II): Constructing a gnomon around square
`a^2` equal in area to `b^2` via `c = √(a^2 + b^2)`. -/
def Campanus_II14_GnomonSquare : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    ∃ c : ℝ, a < c ∧ c ^ 2 - a ^ 2 = b ^ 2

theorem Campanus_II14_GnomonSquare_true : Campanus_II14_GnomonSquare := by
  intro a b ha hb
  refine ⟨Real.sqrt (a ^ 2 + b ^ 2), ?_, ?_⟩
  · have hnn : 0 ≤ a ^ 2 + b ^ 2 := by nlinarith
    have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hnn
    by_contra h
    push Not at h
    have hnn_s : 0 ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_nonneg _
    nlinarith
  · have hnn : 0 ≤ a ^ 2 + b ^ 2 := by nlinarith
    have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hnn
    linarith

/-- Campanus III.15 & X.1 addendum (Hervagius 1546): For every positive rectilinear slope
`ε > 0`, there exists `x ∈ (0, 1)` where the unit circle lies strictly below `y = ε x`. -/
def Campanus_III15_HornAngle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 < x ∧ x < 1 ∧ 1 - Real.sqrt (1 - x ^ 2) < ε * x

theorem Campanus_III15_HornAngle_true : Campanus_III15_HornAngle := by
  intro ε hε
  exact horn_angle_lt ε hε

/-- Campanus X.1 addendum (Hervagius 1546): Archimedean comparability of the horn angle with
the rectilinear slope `1` (`∃ N : ℕ, ∀ x ∈ (0, 1), x ≤ N * (1 - √(1 - x^2))`) — FALSE. -/
def Campanus_III15_HornArchimedean : Prop :=
  ∃ N : ℕ, ∀ x : ℝ, 0 < x → x < 1 → x ≤ (N : ℝ) * (1 - Real.sqrt (1 - x ^ 2))

theorem Campanus_III15_HornArchimedean_false : ¬ Campanus_III15_HornArchimedean := by
  rintro ⟨N, hN⟩
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨x, hx0, hx1, hlt⟩ := horn_angle_lt (1 / ((N : ℝ) + 1)) (div_pos one_pos hpos)
  have hle := hN x hx0 hx1
  have h1mx : 0 ≤ 1 - Real.sqrt (1 - x ^ 2) := by
    have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith
    linarith
  have hmul : ((N : ℝ) + 1) * (1 - Real.sqrt (1 - x ^ 2)) < x := by
    have := mul_lt_mul_of_pos_left hlt hpos
    have hsimp : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) * x) = x := by
      field_simp [ne_of_gt hpos]
    linarith
  have hNle : (N : ℝ) * (1 - Real.sqrt (1 - x ^ 2)) ≤ ((N : ℝ) + 1) * (1 - Real.sqrt (1 - x ^ 2)) := by
    nlinarith
  linarith

/-- Campanus III.36 addendum (Hervagius 1546): Power of an exterior point — all secant
rectangles `t1 * t2` from distance `d` to a circle of radius `R` equal `d^2 - R^2`. -/
def Campanus_III36_PowerOfPoint : Prop :=
  ∀ d R b t1 t2 : ℝ, t1 ≠ t2 →
    t1 ^ 2 - b * t1 + (d ^ 2 - R ^ 2) = 0 →
    t2 ^ 2 - b * t2 + (d ^ 2 - R ^ 2) = 0 →
    t1 * t2 = d ^ 2 - R ^ 2

theorem Campanus_III36_PowerOfPoint_true : Campanus_III36_PowerOfPoint := by
  intro d R b t1 t2 hne h1 h2
  have hdiff : (t1 - t2) * (t1 + t2 - b) = 0 := by linear_combination h1 - h2
  have hsum : t1 + t2 = b := by
    have hsub : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
    have := (mul_eq_zero.mp hdiff).resolve_left hsub
    linarith
  linear_combination -h1 + t1 * hsum

/-- Campanus IX.16 infinite-descent theorem (Hervagius 1546, Book IX Prop. 16):
No natural number can be divided into positive integers in extreme and mean ratio. -/
def Campanus_IX16_GoldenDescent : Prop :=
  ¬ ∃ a b c : ℕ, 0 < c ∧ a = b + c ∧ a * c = b ^ 2

theorem Campanus_IX16_GoldenDescent_true : Campanus_IX16_GoldenDescent := by
  rintro ⟨a, b, c, hc, hab, hsq⟩
  exact campanus_descent a b c hc hab hsq

/-- Corollary of Campanus IX.16: Irrationality of the golden ratio `φ = (1 + √5) / 2`. -/
def Campanus_IX16_PhiIrrational : Prop :=
  ¬ ∃ p q : ℕ, 0 < q ∧ (p : ℝ) / (q : ℝ) = (1 + Real.sqrt 5) / 2

theorem Campanus_IX16_PhiIrrational_true : Campanus_IX16_PhiIrrational := by
  rintro ⟨p, q, hq, heq⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpq : 2 * (p : ℝ) - (q : ℝ) = (q : ℝ) * Real.sqrt 5 := by
    have h1 : (p : ℝ) = ((1 + Real.sqrt 5) / 2) * (q : ℝ) := (div_eq_iff (ne_of_gt hqR)).mp heq
    linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquadR : (p : ℝ) ^ 2 = (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 := by
    have hsq : (2 * (p : ℝ) - (q : ℝ)) ^ 2 = ((q : ℝ) * Real.sqrt 5) ^ 2 := by rw [hpq]
    linear_combination (1 / 4 : ℝ) * hsq + ((q : ℝ) ^ 2 / 4) * h5
  have hquadN : p ^ 2 = p * q + q ^ 2 := by
    exact_mod_cast hquadR
  have hqp : q < p := by nlinarith
  have hc_pos : 0 < p - q := by omega
  have hsum : p = q + (p - q) := by omega
  have hprod : p * (p - q) = q ^ 2 := by
    have hle : q ≤ p := le_of_lt hqp
    zify [hle]
    have hqZ : (p : ℤ) ^ 2 = (p : ℤ) * (q : ℤ) + (q : ℤ) ^ 2 := by exact_mod_cast hquadN
    linarith
  exact campanus_descent p q (p - q) hc_pos hsum hprod

end OldestOpen1277.Wave7Classics
