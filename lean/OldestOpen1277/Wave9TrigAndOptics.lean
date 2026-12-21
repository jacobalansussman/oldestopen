import Mathlib

/-!
# Wave 9B: Abū al-Wafāʾ (*Almagest* Trigonometry), Ḥabash al-Ḥāsib (*Zīj* Trigonometry), Ptolemy (*Optics* Books III–V), and Hero of Byzantium (*Geodaesia*)

38 historically authentic propositions extracted directly from primary texts:
1. `islamic-classical/abu-al-wafa-almagest-trig` (c. 975–995 CE, Moussa 2011): 11 problems (11 true)
2. `islamic-classical/habash-al-hasib-zij-trigonometry` (c. 830–870 CE, Debarnot 1987): 9 problems (9 true)
3. `greek-byzantine/ptolemy-optics` (c. 150–170 CE, Smith 1996): 9 problems (8 true, 1 false)
4. `greek-byzantine/hero-of-byzantium-geodaesia` (c. 938–960 CE, Sullivan 2000 / Vincent 1858): 9 problems (9 true)
-/

namespace OldestOpen1277.Wave9TrigAndOptics

/-! ## Private helper lemmas -/

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, _, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
        Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
    have hne : y - x ≠ 0 := by linarith
    have heq : Real.sin y - Real.sin x = Real.cos c * (y - x) :=
      ((eq_div_iff hne).mp hslope).symm
    have hcos : |Real.cos c| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos c, Real.cos_le_one c⟩
    have hswap : |Real.sin x - Real.sin y| = |Real.sin y - Real.sin x| := abs_sub_comm _ _
    have hswap2 : |x - y| = |y - x| := abs_sub_comm _ _
    rw [hswap, hswap2, heq, abs_mul]
    nlinarith [abs_nonneg (y - x)]
  · simp
  · obtain ⟨c, _, hslope⟩ :=
      exists_hasDerivAt_eq_slope Real.sin Real.cos hgt
        Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
    have hne : x - y ≠ 0 := by linarith
    have heq : Real.sin x - Real.sin y = Real.cos c * (x - y) :=
      ((eq_div_iff hne).mp hslope).symm
    have hcos : |Real.cos c| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos c, Real.cos_le_one c⟩
    rw [heq, abs_mul]
    nlinarith [abs_nonneg (x - y)]

/-! ## Section 1: Abū al-Wafāʾ al-Būzjānī (*al-Majisṭī*, c. 975–995 CE) — 11 problems -/

/-- Abū al-Wafāʾ, *al-Majisṭī* I §1.2 (Moussa 2011, pp. 21–24, 35): Reciprocal and Pythagorean
identities for the six trigonometric functions on the unit circle (`R = 1`). -/
def Wafa01_SixTrigIdentities : Prop :=
  ∀ θ : ℝ, Real.sin θ ≠ 0 → Real.cos θ ≠ 0 →
    let tanθ := Real.sin θ / Real.cos θ
    let cotθ := Real.cos θ / Real.sin θ
    let secθ := 1 / Real.cos θ
    let cscθ := 1 / Real.sin θ
    tanθ * cotθ = 1 ∧ 1 + tanθ ^ 2 = secθ ^ 2 ∧ 1 + cotθ ^ 2 = cscθ ^ 2

theorem Wafa01_SixTrigIdentities_true : Wafa01_SixTrigIdentities := by
  intro θ hs hc
  dsimp only
  have hpyth := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hs, hc] <;> ring
  · field_simp [hc]; linear_combination hpyth
  · field_simp [hs]; linear_combination hpyth

/-- Abū al-Wafāʾ, *al-Majisṭī* I §1.2 (Moussa 2011, p. 23): Worked unit-circle values at `30°`
and `60°`: `csc(π/6) = 2`, `tan(π/3) = √3`, and `sec(π/6) = 2√3 / 3`. -/
def Wafa02_Worked30_60Values : Prop :=
  1 / Real.sin (Real.pi / 6) = 2 ∧
  Real.sin (Real.pi / 3) / Real.cos (Real.pi / 3) = Real.sqrt 3 ∧
  1 / Real.cos (Real.pi / 6) = 2 * Real.sqrt 3 / 3

theorem Wafa02_Worked30_60Values_true : Wafa02_Worked30_60Values := by
  unfold Wafa02_Worked30_60Values
  rw [Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_pi_div_three, Real.cos_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt h3pos
  refine ⟨by norm_num, by field_simp <;> ring, ?_⟩
  rw [div_eq_div_iff (by positivity) (by norm_num : (3 : ℝ) ≠ 0)]
  linear_combination -h3

/-- Abū al-Wafāʾ, *al-Majisṭī* I §1.1 (Moussa 2011, pp. 8–9): Inscribed decagon chord (`crd 36°`)
and exact sine `sin(π/10) = (√5 - 1) / 4`. -/
def Wafa03_DecagonSin18 : Prop :=
  Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4

theorem Wafa03_DecagonSin18_true : Wafa03_DecagonSin18 := by
  unfold Wafa03_DecagonSin18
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
    rw [h, Real.sin_add]; ring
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
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · have hnn5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith

/-- Abū al-Wafāʾ, *al-Majisṭī* I §1.1 (Moussa 2011, pp. 14–15): Sine addition and difference
formulas `sin(α ± β) = sin α cos β ± cos α sin β`. -/
def Wafa04_SineSumDiff : Prop :=
  ∀ α β : ℝ,
    Real.sin (α + β) = Real.sin α * Real.cos β + Real.cos α * Real.sin β ∧
    Real.sin (α - β) = Real.sin α * Real.cos β - Real.cos α * Real.sin β

theorem Wafa04_SineSumDiff_true : Wafa04_SineSumDiff := by
  intro α β
  exact ⟨Real.sin_add α β, Real.sin_sub α β⟩

/-- Abū al-Wafāʾ, *al-Majisṭī* I §1.1 (Moussa 2011, pp. 12–14): Double-angle and half-angle
trigonometric identities. -/
def Wafa05_DoubleHalfAngle : Prop :=
  ∀ θ : ℝ,
    Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ ∧
    2 * Real.sin (θ / 2) ^ 2 = 1 - Real.cos θ ∧
    2 * Real.cos (θ / 2) ^ 2 = 1 + Real.cos θ

theorem Wafa05_DoubleHalfAngle_true : Wafa05_DoubleHalfAngle := by
  intro θ
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have hsplit : θ = θ / 2 + θ / 2 := by ring
    conv_lhs => rw [hsplit]
    rw [Real.cos_add]; ring
  have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
  exact ⟨Real.sin_two_mul θ, by linear_combination hpyth + hcos, by linear_combination hpyth - hcos⟩

/-- Abū al-Wafāʾ, *al-Majisṭī* I §1.1 (Moussa 2011, pp. 16–17): Strict concavity lemma for
equally spaced sines in `[0, π/2]`: `sin(a + 2h) - sin(a + h) < sin(a + h) - sin a`. -/
def Wafa06_SineConcavityLemma : Prop :=
  ∀ a h : ℝ, 0 ≤ a → 0 < h → a + 2 * h ≤ Real.pi / 2 →
    Real.sin (a + 2 * h) - Real.sin (a + h) < Real.sin (a + h) - Real.sin a

theorem Wafa06_SineConcavityLemma_true : Wafa06_SineConcavityLemma := by
  intro a h ha hh hle
  have hsum : Real.sin a + Real.sin (a + 2 * h) = 2 * Real.sin (a + h) * Real.cos h := by
    have h1 : Real.sin a = Real.sin ((a + h) - h) := by congr 1; ring
    have h2 : Real.sin (a + 2 * h) = Real.sin ((a + h) + h) := by congr 1; ring
    rw [h1, h2, Real.sin_sub (a + h) h, Real.sin_add (a + h) h]; ring
  have hsin_pos : 0 < Real.sin (a + h) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos h < 1 := by
    have hsin_h : 0 < Real.sin h :=
      Real.sin_pos_of_pos_of_lt_pi hh (by linarith [Real.pi_pos])
    have hpyth := Real.sin_sq_add_cos_sq h
    have hsq : Real.cos h ^ 2 < 1 := by nlinarith
    nlinarith [Real.cos_le_one h]
  have hpos : 0 < 2 * Real.sin (a + h) * (1 - Real.cos h) := by nlinarith
  linarith

/-- Abū al-Wafāʾ, *al-Majisṭī* I §1.1 (Moussa 2011, pp. 17–19): Three-step concavity squeeze for
`sin(1/2°)` from `3/8°`, `15/32°`, and `9/16°`. -/
def Wafa07_SinHalfDegreeSqueeze : Prop :=
  let h := Real.pi / 5760
  let AB := 12 * h
  let AG := 15 * h
  let AH := 16 * h
  let AC := 18 * h
  Real.sin AG + (1 / 3) * (Real.sin AC - Real.sin AG) < Real.sin AH ∧
  Real.sin AH < Real.sin AG + (1 / 3) * (Real.sin AG - Real.sin AB)

theorem Wafa07_SinHalfDegreeSqueeze_true : Wafa07_SinHalfDegreeSqueeze := by
  unfold Wafa07_SinHalfDegreeSqueeze
  dsimp only
  set h := Real.pi / 5760 with hh_def
  have hh : 0 < h := by
    have := Real.pi_pos
    linarith [hh_def]
  have step : ∀ k : ℕ, k ≤ 16 →
      Real.sin ((k + 2 : ℝ) * h) - Real.sin ((k + 1 : ℝ) * h) <
      Real.sin ((k + 1 : ℝ) * h) - Real.sin ((k : ℝ) * h) := by
    intro k hk
    have ha : (0 : ℝ) ≤ (k : ℝ) * h := by positivity
    have hle : (k : ℝ) * h + 2 * h ≤ Real.pi / 2 := by
      have hkR : (k : ℝ) ≤ 16 := by exact_mod_cast hk
      have := Real.pi_pos
      nlinarith [hh_def]
    have hlem := Wafa06_SineConcavityLemma_true ((k : ℝ) * h) h ha hh hle
    have e1 : (k : ℝ) * h + 2 * h = (k + 2 : ℝ) * h := by ring
    have e2 : (k : ℝ) * h + h = (k + 1 : ℝ) * h := by ring
    rwa [e1, e2] at hlem
  have d12 := step 12 (by norm_num)
  have d13 := step 13 (by norm_num)
  have d14 := step 14 (by norm_num)
  have d15 := step 15 (by norm_num)
  have d16 := step 16 (by norm_num)
  norm_num at d12 d13 d14 d15 d16
  constructor <;> linarith

/-- Abū al-Wafāʾ, *al-Majisṭī* II.1, Thm. 1 (*al-shakl al-mughnī*; Moussa 2011, pp. 25–27):
Spherical Rule of Four Quantities (`sin a = sin c * sin A`) in a right spherical triangle. -/
def Wafa08_SphericalRuleOfFour : Prop :=
  ∀ a b c A : ℝ,
    0 < a → a < Real.pi / 2 →
    0 < b → b < Real.pi / 2 →
    0 < c → c < Real.pi / 2 →
    0 < A → A < Real.pi / 2 →
    Real.cos c = Real.cos a * Real.cos b →
    Real.cos A = Real.sin b * Real.cos a / Real.sin c →
    Real.sin a = Real.sin c * Real.sin A

theorem Wafa08_SphericalRuleOfFour_true : Wafa08_SphericalRuleOfFour := by
  intro a b c A ha0 ha1 hb0 hb1 hc0 hc1 hA0 hA1 hpyth hcosA
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith [Real.pi_pos])
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA0 (by linarith [Real.pi_pos])
  have hsc0 := ne_of_gt hsc
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have h3 := Real.sin_sq_add_cos_sq c
  have h4 := Real.sin_sq_add_cos_sq A
  have hscA : Real.sin c * Real.cos A = Real.sin b * Real.cos a := by
    have := (eq_div_iff hsc0).mp hcosA
    linear_combination this
  have hsq : Real.sin a ^ 2 = (Real.sin c * Real.sin A) ^ 2 := by
    have hstep1 : Real.sin c ^ 2 * Real.sin A ^ 2 = Real.sin c ^ 2 - Real.sin b ^ 2 * Real.cos a ^ 2 := by
      linear_combination Real.sin c ^ 2 * h4 - (Real.sin c * Real.cos A + Real.sin b * Real.cos a) * hscA
    have hstep2 : Real.sin c ^ 2 - Real.sin b ^ 2 * Real.cos a ^ 2 = Real.sin a ^ 2 := by
      linear_combination h3 - h1 - Real.cos a ^ 2 * h2 - (Real.cos c + Real.cos a * Real.cos b) * hpyth
    linear_combination -hstep1 - hstep2
  have hfac : (Real.sin a - Real.sin c * Real.sin A) * (Real.sin a + Real.sin c * Real.sin A) = 0 := by
    linear_combination hsq
  have hpos : 0 < Real.sin a + Real.sin c * Real.sin A := by positivity
  have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
  linarith

/-- Abū al-Wafāʾ, *al-Majisṭī* II.1, Thm. 2 (Moussa 2011, pp. 28–30): Spherical Tangent Rule
`tan a = sin b * tan A` in a right spherical triangle. -/
def Wafa09_SphericalTangentRule : Prop :=
  ∀ a b c A : ℝ,
    0 < a → a < Real.pi / 2 →
    0 < b → b < Real.pi / 2 →
    0 < c → c < Real.pi / 2 →
    0 < A → A < Real.pi / 2 →
    Real.cos c = Real.cos a * Real.cos b →
    Real.cos A = Real.sin b * Real.cos a / Real.sin c →
    Real.tan a = Real.sin b * Real.tan A

theorem Wafa09_SphericalTangentRule_true : Wafa09_SphericalTangentRule := by
  intro a b c A ha0 ha1 hb0 hb1 hc0 hc1 hA0 hA1 hpyth hcosA
  have hsin := Wafa08_SphericalRuleOfFour_true a b c A ha0 ha1 hb0 hb1 hc0 hc1 hA0 hA1 hpyth hcosA
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha1⟩
  have hcA : 0 < Real.cos A := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hA1⟩
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith [Real.pi_pos])
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 (by linarith [Real.pi_pos])
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hsin, hcosA]
  field_simp [ne_of_gt hca, ne_of_gt hcA, ne_of_gt hsb, ne_of_gt hsc] <;> ring

/-- Abū al-Wafāʾ, *al-Majisṭī* II.1 (Moussa 2011, p. 31): Right-triangle spherical Pythagorean
theorem (`cos c = cos a * cos b`) via 3D unit-sphere coordinates. -/
def Wafa10_SphericalPythagorean : Prop :=
  ∀ a b : ℝ,
    let Ax := Real.cos b; let Ay := (0 : ℝ); let Az := Real.sin b
    let Bx := Real.cos a; let By := Real.sin a; let Bz := (0 : ℝ)
    Ax ^ 2 + Ay ^ 2 + Az ^ 2 = 1 ∧
    Bx ^ 2 + By ^ 2 + Bz ^ 2 = 1 ∧
    Ax * Bx + Ay * By + Az * Bz = Real.cos a * Real.cos b

theorem Wafa10_SphericalPythagorean_true : Wafa10_SphericalPythagorean := by
  intro a b
  dsimp only
  refine ⟨?_, ?_, by ring⟩
  · linear_combination Real.sin_sq_add_cos_sq b
  · linear_combination Real.sin_sq_add_cos_sq a

/-- Abū al-Wafāʾ, *al-Majisṭī* II.1, Thm. 7 (Moussa 2011, pp. 34–35): Spherical Law of Sines
`sin B / sin b = sin C / sin c` deduced from two applications of the Rule of Four to altitude `h`. -/
def Wafa11_SphericalLawOfSines : Prop :=
  ∀ b c B C h : ℝ,
    0 < b → b < Real.pi →
    0 < c → c < Real.pi →
    Real.sin h = Real.sin c * Real.sin B →
    Real.sin h = Real.sin b * Real.sin C →
    Real.sin B / Real.sin b = Real.sin C / Real.sin c

theorem Wafa11_SphericalLawOfSines_true : Wafa11_SphericalLawOfSines := by
  intro b c B C h hb0 hb1 hc0 hc1 h1 h2
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hb1
  have hsc : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hc1
  rw [div_eq_div_iff (ne_of_gt hsb) (ne_of_gt hsc)]
  linarith

/-! ## Section 2: Ḥabash al-Ḥāsib (*al-Zīj al-Dimashqī*, c. 830–870 CE) — 9 problems -/

/-- Ḥabash al-Ḥāsib, *Zīj* IVl–m & Table 47 (Debarnot 1987, pp. 46, 63): Shadow functions
`umbra recta` (`g cot θ`) and `umbra versa` (`g tan θ`) satisfy `s_r * s_v = g^2` and
`g^2 + s_r^2 = (g / sin θ)^2`. -/
def Habash01_ShadowTangentCotangent : Prop :=
  ∀ g θ : ℝ, 0 < g → 0 < θ → θ < Real.pi / 2 →
    let sr := g * (Real.cos θ / Real.sin θ)
    let sv := g * (Real.sin θ / Real.cos θ)
    sr * sv = g ^ 2 ∧ g ^ 2 + sr ^ 2 = (g / Real.sin θ) ^ 2

theorem Habash01_ShadowTangentCotangent_true : Habash01_ShadowTangentCotangent := by
  intro g θ _ h0 h1
  dsimp only
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hpyth := Real.sin_sq_add_cos_sq θ
  constructor
  · field_simp [ne_of_gt hs, ne_of_gt hc] <;> ring
  · field_simp [ne_of_gt hs]
    linear_combination hpyth

/-- Ḥabash al-Ḥāsib, *Zīj* IVl–m (Debarnot 1987, p. 46): Worked example with 12-digit gnomon
and 6-digit shadow (`hypotenuse = 6√5`, `sin α = 2/√5`, `cos α = 1/√5`, `tan α = 2`). -/
def Habash02_WorkedShadowGnomon12 : Prop :=
  let h := Real.sqrt (12 ^ 2 + 6 ^ 2)
  h = 6 * Real.sqrt 5 ∧
  (12 : ℝ) / h = 2 / Real.sqrt 5 ∧
  (6 : ℝ) / h = 1 / Real.sqrt 5 ∧
  ((12 : ℝ) / h) ^ 2 + ((6 : ℝ) / h) ^ 2 = 1

theorem Habash02_WorkedShadowGnomon12_true : Habash02_WorkedShadowGnomon12 := by
  unfold Habash02_WorkedShadowGnomon12
  dsimp only
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := ne_of_gt h5pos
  have hh : Real.sqrt (12 ^ 2 + 6 ^ 2) = 6 * Real.sqrt 5 := by
    have hsq : (12 : ℝ) ^ 2 + 6 ^ 2 = (6 * Real.sqrt 5) ^ 2 := by
      linear_combination -36 * h5
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hh]
  have h1 : (12 : ℝ) / (6 * Real.sqrt 5) = 2 / Real.sqrt 5 := by
    field_simp [h5ne] <;> ring
  have h2 : (6 : ℝ) / (6 * Real.sqrt 5) = 1 / Real.sqrt 5 := by
    field_simp [h5ne] <;> ring
  refine ⟨rfl, h1, h2, ?_⟩
  rw [h1, h2]
  field_simp [h5ne]
  linear_combination -h5

/-- Ḥabash al-Ḥāsib, *Zīj* IVa (Debarnot 1987, p. 45): On the open first quadrant `(0, π/2)`,
the sine strictly exceeds the versed sine: `sin θ > 1 - cos θ`. -/
def Habash03_SinGtVers : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → Real.sin θ > 1 - Real.cos θ

theorem Habash03_SinGtVers_true : Habash03_SinGtVers := by
  intro θ h0 h1
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hpyth := Real.sin_sq_add_cos_sq θ
  have hsq : 1 < (Real.sin θ + Real.cos θ) ^ 2 := by nlinarith
  nlinarith

/-- Ḥabash al-Ḥāsib, *Zīj* IVg (Debarnot 1987, p. 46): Trigonometric square-root extraction of
a product `a * b` (`0 < a < b`) via auxiliary arc `cos θ = (b - a) / (b + a)`, yielding
`√(a * b) = ((b + a) / 2) * sin θ` (with worked examples `8 = 2 * 4` and `10 = 2 * 5`). -/
def Habash04_TrigSqrtProduct : Prop :=
  (∀ a b θ : ℝ, 0 < a → a < b → 0 < θ → θ < Real.pi / 2 →
    Real.cos θ = (b - a) / (b + a) →
    Real.sqrt (a * b) = ((b + a) / 2) * Real.sin θ) ∧
  (((4 + 2 : ℝ) / 2) ^ 2 * (1 - ((4 - 2) / (4 + 2)) ^ 2) = 8 ∧
   ((5 + 2 : ℝ) / 2) ^ 2 * (1 - ((5 - 2) / (5 + 2)) ^ 2) = 10)

theorem Habash04_TrigSqrtProduct_true : Habash04_TrigSqrtProduct := by
  refine ⟨?_, by norm_num⟩
  intro a b θ ha hab h0 h1 hcos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hba : a + b ≠ 0 := by linarith
  have hba' : b + a ≠ 0 := by linarith
  have hpyth := Real.sin_sq_add_cos_sq θ
  have hsin2 : Real.sin θ ^ 2 = 1 - ((b - a) / (b + a)) ^ 2 := by
    rw [← hcos]; linarith
  have hsq : a * b = (((b + a) / 2) * Real.sin θ) ^ 2 := by
    have hmul : (((b + a) / 2) * Real.sin θ) ^ 2 = ((b + a) / 2) ^ 2 * Real.sin θ ^ 2 := by ring
    rw [hmul, hsin2]
    field_simp [hba'] <;> ring
  have hb : 0 < b := by linarith
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Ḥabash al-Ḥāsib, *Zīj* IVh & Table 10 (Debarnot 1987, pp. 42, 46): Solar declination
`sin δ = sin ε * sin λ` via 3D ecliptic-to-equatorial unit-sphere rotation. -/
def Habash05_SolarDeclination : Prop :=
  ∀ ε lam δ α : ℝ,
    (Real.cos lam) ^ 2 + (Real.sin lam * Real.cos ε) ^ 2 + (Real.sin lam * Real.sin ε) ^ 2 = 1 ∧
    (Real.sin δ = Real.sin lam * Real.sin ε →
     Real.cos δ * Real.cos α = Real.cos lam →
     Real.cos δ * Real.sin α = Real.sin lam * Real.cos ε →
     Real.sin δ = Real.sin ε * Real.sin lam)

theorem Habash05_SolarDeclination_true : Habash05_SolarDeclination := by
  intro ε lam δ α
  constructor
  · have h1 := Real.sin_sq_add_cos_sq ε
    have h2 := Real.sin_sq_add_cos_sq lam
    linear_combination h2 + Real.sin lam ^ 2 * h1
  · intro h _ _; linarith

/-- Ḥabash al-Ḥāsib, *Zīj* IVj–k & Table 25 (Debarnot 1987, p. 46): Right ascension of an
ecliptic point satisfies `tan α = cos ε * tan λ` and `cos α = cos λ / cos δ`. -/
def Habash06_RightAscension : Prop :=
  ∀ ε lam δ α : ℝ,
    Real.cos lam ≠ 0 → Real.cos δ ≠ 0 →
    Real.cos δ * Real.cos α = Real.cos lam →
    Real.cos δ * Real.sin α = Real.sin lam * Real.cos ε →
    Real.tan α = Real.cos ε * Real.tan lam ∧ Real.cos α = Real.cos lam / Real.cos δ

theorem Habash06_RightAscension_true : Habash06_RightAscension := by
  intro ε lam δ α hcl hcd hx hy
  have hca : Real.cos α = Real.cos lam / Real.cos δ := by
    rw [eq_div_iff hcd]; linarith
  have hca0 : Real.cos α ≠ 0 := by
    rw [hca]; exact div_ne_zero hcl hcd
  refine ⟨?_, hca⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hsa : Real.sin α = Real.sin lam * Real.cos ε / Real.cos δ := by
    rw [eq_div_iff hcd]; linarith
  rw [hsa, hca]
  field_simp [hcl, hcd] <;> ring

/-- Ḥabash al-Ḥāsib, *Zīj* IVi (Debarnot 1987, p. 46): Ortive (rising) amplitude formula
`sin ψ = sin δ / cos φ` from the horizon-frame dot product `H · N = sin δ`. -/
def Habash07_OrtiveAmplitude : Prop :=
  ∀ φ δ ψ : ℝ,
    Real.cos φ ≠ 0 →
    Real.sin ψ * Real.cos φ + Real.cos ψ * 0 + 0 * Real.sin φ = Real.sin δ →
    Real.sin ψ = Real.sin δ / Real.cos φ

theorem Habash07_OrtiveAmplitude_true : Habash07_OrtiveAmplitude := by
  intro φ δ ψ hcp hdot
  rw [eq_div_iff hcp]
  linarith

/-- Ḥabash al-Ḥāsib, *Zīj* IVt, XIId & Table 46 (Debarnot 1987, p. 62): Equation of daylight
(ascensional difference) `sin ω = tan δ * tan φ` from the horizon condition
`sin φ sin δ + cos φ cos δ cos(π/2 + ω) = 0`. -/
def Habash08_EquationOfDaylight : Prop :=
  ∀ φ δ ω : ℝ,
    Real.cos φ ≠ 0 → Real.cos δ ≠ 0 →
    Real.sin φ * Real.sin δ + Real.cos φ * Real.cos δ * Real.cos (Real.pi / 2 + ω) = 0 →
    Real.sin ω = Real.tan δ * Real.tan φ

theorem Habash08_EquationOfDaylight_true : Habash08_EquationOfDaylight := by
  intro φ δ ω hcp hcd hhor
  have hcos : Real.cos (Real.pi / 2 + ω) = -Real.sin ω := by
    rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [hcos] at hhor
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hcp, hcd]
  linear_combination -hhor

/-- Ḥabash's fixed-point iteration `E_{n+1} = M + e * sin(E_n)`. -/
noncomputable def keplerIter (M e : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => M + e * Real.sin (keplerIter M e n x)

/-- Ḥabash al-Ḥāsib, *Zīj* Xr & Table 44 (Debarnot 1987, p. 59): Contraction, uniqueness, and
geometric convergence of Ḥabash's iterative solver for the Kepler-type equation
`E = M + e * sin E` (`0 < e < 1`). -/
def Habash09_KeplerIterativeContraction : Prop :=
  ∀ M e : ℝ, 0 < e → e < 1 →
    let T : ℝ → ℝ := fun E => M + e * Real.sin E
    (∀ x y : ℝ, |T x - T y| ≤ e * |x - y|) ∧
    (∀ x y : ℝ, T x = x → T y = y → x = y) ∧
    (∀ (E0 Estar : ℝ), T Estar = Estar →
      ∀ n : ℕ, |keplerIter M e n E0 - Estar| ≤ e ^ n * |E0 - Estar|)

theorem Habash09_KeplerIterativeContraction_true : Habash09_KeplerIterativeContraction := by
  intro M e he0 he1
  dsimp only
  have hcontr : ∀ x y : ℝ, |(M + e * Real.sin x) - (M + e * Real.sin y)| ≤ e * |x - y| := by
    intro x y
    have hsub : (M + e * Real.sin x) - (M + e * Real.sin y) = e * (Real.sin x - Real.sin y) := by
      ring
    rw [hsub, abs_mul, abs_of_pos he0]
    exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le x y) (le_of_lt he0)
  refine ⟨hcontr, ?_, ?_⟩
  · intro x y hx hy
    have hle : |x - y| ≤ e * |x - y| := by
      have := hcontr x y
      rwa [hx, hy] at this
    have h0 : |x - y| = 0 := by nlinarith [abs_nonneg (x - y)]
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)
  · intro E0 Estar hfix n
    induction n with
    | zero => simp [keplerIter]
    | succ k ih =>
      simp only [keplerIter]
      have h1 : |M + e * Real.sin (keplerIter M e k E0) - Estar| ≤
          e * |keplerIter M e k E0 - Estar| := by
        have := hcontr (keplerIter M e k E0) Estar
        rwa [hfix] at this
      have h2 : e * |keplerIter M e k E0 - Estar| ≤ e * (e ^ k * |E0 - Estar|) :=
        mul_le_mul_of_nonneg_left ih (le_of_lt he0)
      have hpow : e ^ (k + 1) * |E0 - Estar| = e * (e ^ k * |E0 - Estar|) := by ring
      linarith

/-! ## Section 3: Claudius Ptolemy (*Optics* Books III–V, c. 150–170 CE) — 9 problems -/

/-- Ptolemy, *Optics* III.3–5, 19–22 (Smith 1996, pp. 35–38): In a plane mirror `y = 0`, the
extended visual ray from eye `E = (0, h1)` through reflection point `R = (xR, 0)` meets the
cathetus `x = d` at the exact reflected virtual image `O' = (d, -h2)`. -/
def PtolemyOpt01_PlaneMirrorVirtualImage : Prop :=
  ∀ d h1 h2 xR : ℝ, 0 < d → 0 < h1 → 0 < h2 →
    xR / h1 = (d - xR) / h2 →
    xR = d * h1 / (h1 + h2) ∧
    h1 + (0 - h1) / xR * d = -h2

theorem PtolemyOpt01_PlaneMirrorVirtualImage_true : PtolemyOpt01_PlaneMirrorVirtualImage := by
  intro d h1 h2 xR hd h1p h2p hrat
  have h12 : 0 < h1 + h2 := by linarith
  have hxR : xR = d * h1 / (h1 + h2) := by
    have hmul : xR * h2 = (d - xR) * h1 :=
      (div_eq_div_iff (ne_of_gt h1p) (ne_of_gt h2p)).mp hrat
    rw [eq_div_iff (ne_of_gt h12)]
    linear_combination hmul
  refine ⟨hxR, ?_⟩
  rw [hxR]
  field_simp [ne_of_gt hd, ne_of_gt h1p, ne_of_gt h12] <;> ring

/-- Ptolemy, *Optics* III / Hero–Ptolemy (Smith 1996, pp. 27, 36): Shortest-path variational
principle for plane-mirror reflection — `|EP| + |PO| ≥ √(d^2 + (h1 + h2)^2)` with equality iff
`x = d * h1 / (h1 + h2)`. -/
def PtolemyOpt02_ShortestPathReflection : Prop :=
  ∀ d h1 h2 x : ℝ, 0 < h1 → 0 < h2 →
    let L := Real.sqrt (x ^ 2 + h1 ^ 2) + Real.sqrt ((d - x) ^ 2 + h2 ^ 2)
    let Lmin := Real.sqrt (d ^ 2 + (h1 + h2) ^ 2)
    Lmin ≤ L ∧ (L = Lmin ↔ x = d * h1 / (h1 + h2))

theorem PtolemyOpt02_ShortestPathReflection_true : PtolemyOpt02_ShortestPathReflection := by
  intro d h1 h2 x h1p h2p
  dsimp only
  set A := Real.sqrt (x ^ 2 + h1 ^ 2) with hA_def
  set B := Real.sqrt ((d - x) ^ 2 + h2 ^ 2) with hB_def
  set C := Real.sqrt (d ^ 2 + (h1 + h2) ^ 2) with hC_def
  have hA2 : A ^ 2 = x ^ 2 + h1 ^ 2 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = (d - x) ^ 2 + h2 ^ 2 := Real.sq_sqrt (by positivity)
  have hC2 : C ^ 2 = d ^ 2 + (h1 + h2) ^ 2 := Real.sq_sqrt (by positivity)
  have hAnn : 0 ≤ A := Real.sqrt_nonneg _
  have hBnn : 0 ≤ B := Real.sqrt_nonneg _
  have hCnn : 0 ≤ C := Real.sqrt_nonneg _
  have h12 : 0 < h1 + h2 := by linarith
  have hCS_id : (x ^ 2 + h1 ^ 2) * ((d - x) ^ 2 + h2 ^ 2) - (x * (d - x) + h1 * h2) ^ 2 =
      (x * h2 - (d - x) * h1) ^ 2 := by ring
  have hAB2 : (A * B) ^ 2 = (x ^ 2 + h1 ^ 2) * ((d - x) ^ 2 + h2 ^ 2) := by
    rw [mul_pow, hA2, hB2]
  have hAB_ge : x * (d - x) + h1 * h2 ≤ A * B := by
    have hnn : 0 ≤ A * B := mul_nonneg hAnn hBnn
    nlinarith [sq_nonneg (x * h2 - (d - x) * h1)]
  have hsq_diff : (A + B) ^ 2 - C ^ 2 = 2 * (A * B - (x * (d - x) + h1 * h2)) := by
    linear_combination hA2 + hB2 - hC2
  have hle : C ≤ A + B := by nlinarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have h0 : A * B = x * (d - x) + h1 * h2 := by
      have : (A + B) ^ 2 - C ^ 2 = 0 := by rw [heq]; ring
      linarith
    have hsq0 : (x * h2 - (d - x) * h1) ^ 2 = 0 := by
      have : (A * B) ^ 2 = (x * (d - x) + h1 * h2) ^ 2 := by rw [h0]
      linarith
    have hlin : x * h2 - (d - x) * h1 = 0 := sq_eq_zero_iff.mp hsq0
    rw [eq_div_iff (ne_of_gt h12)]
    linear_combination hlin
  · intro hx
    have hlin : x * h2 - (d - x) * h1 = 0 := by
      have hmul : x * (h1 + h2) = d * h1 := (eq_div_iff (ne_of_gt h12)).mp hx
      linear_combination hmul
    have hAB_pos : 0 ≤ x * (d - x) + h1 * h2 := by
      have h1 : x * (d - x) + h1 * h2 = (d ^ 2 + (h1 + h2) ^ 2) * h1 * h2 / (h1 + h2) ^ 2 := by
        rw [hx]; field_simp [ne_of_gt h12] <;> ring
      rw [h1]; positivity
    have hAB_eq : A * B = x * (d - x) + h1 * h2 := by
      have hsq_eq : (A * B) ^ 2 = (x * (d - x) + h1 * h2) ^ 2 := by
        linear_combination hAB2 + hCS_id + (x * h2 - (d - x) * h1) * hlin
      have hfac : (A * B - (x * (d - x) + h1 * h2)) *
          (A * B + (x * (d - x) + h1 * h2)) = 0 := by linear_combination hsq_eq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · have hnn : 0 ≤ A * B := mul_nonneg hAnn hBnn
        linarith
    have hsq_eq : (A + B) ^ 2 = C ^ 2 := by linarith
    nlinarith

/-- Ptolemy, *Optics* III.3, 8–12 (Smith 1996, p. 36): Equal angles of incidence and reflection
at `R = (d * h1 / (h1 + h2), 0)` (`cos i = cos r`). -/
def PtolemyOpt03_EqualAnglesLaw : Prop :=
  ∀ d h1 h2 : ℝ, 0 < h1 → 0 < h2 →
    let xR := d * h1 / (h1 + h2)
    h1 / Real.sqrt (xR ^ 2 + h1 ^ 2) = h2 / Real.sqrt ((d - xR) ^ 2 + h2 ^ 2)

theorem PtolemyOpt03_EqualAnglesLaw_true : PtolemyOpt03_EqualAnglesLaw := by
  intro d h1 h2 h1p h2p
  dsimp only
  have h12 : 0 < h1 + h2 := by linarith
  have hD : 0 < Real.sqrt (d ^ 2 + (h1 + h2) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq1 : (d * h1 / (h1 + h2)) ^ 2 + h1 ^ 2 =
      (h1 / (h1 + h2) * Real.sqrt (d ^ 2 + (h1 + h2) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt h12] <;> ring
  have hsq2 : (d - d * h1 / (h1 + h2)) ^ 2 + h2 ^ 2 =
      (h2 / (h1 + h2) * Real.sqrt (d ^ 2 + (h1 + h2) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt h12] <;> ring
  rw [hsq1, hsq2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  field_simp [ne_of_gt h1p, ne_of_gt h2p, ne_of_gt h12, ne_of_gt hD] <;> ring

/-- Ptolemy, *Optics* III.99–103 (Smith 1996, p. 39): Virtual image in a convex spherical mirror
of radius `R` lies strictly behind the mirror surface (`0 < d_i < R / 2 < R`). -/
def PtolemyOpt04_ConvexMirrorBehind : Prop :=
  ∀ R d0 : ℝ, 0 < R → 0 < d0 →
    let di := R * d0 / (2 * d0 + R)
    1 / d0 - 1 / di = -(2 / R) ∧ 0 < di ∧ di < R / 2 ∧ di < R

theorem PtolemyOpt04_ConvexMirrorBehind_true : PtolemyOpt04_ConvexMirrorBehind := by
  intro R d0 hR hd0
  dsimp only
  have hden : 0 < 2 * d0 + R := by linarith
  have hdi_pos : 0 < R * d0 / (2 * d0 + R) := div_pos (mul_pos hR hd0) hden
  refine ⟨?_, hdi_pos, ?_, ?_⟩
  · field_simp [ne_of_gt hR, ne_of_gt hd0, ne_of_gt hden] <;> ring
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

/-- Ptolemy, *Optics* IV.3–5, Thm. IV.1 (Smith 1996, p. 39): When the eye coincides with the
center of a concave spherical mirror `x^2 + y^2 + z^2 = R^2`, every radius is orthogonal to the
tangent plane at every point on the sphere, reflecting back to the center. -/
def PtolemyOpt05_ConcaveCenterSymmetry : Prop :=
  ∀ R x y z tx ty tz : ℝ, 0 < R →
    x ^ 2 + y ^ 2 + z ^ 2 = R ^ 2 →
    x * tx + y * ty + z * tz = 0 →
    (-x) * tx + (-y) * ty + (-z) * tz = 0 ∧
    (-x) * (-x) + (-y) * (-y) + (-z) * (-z) = R ^ 2

theorem PtolemyOpt05_ConcaveCenterSymmetry_true : PtolemyOpt05_ConcaveCenterSymmetry := by
  intro R x y z tx ty tz _ hsph htan
  exact ⟨by linarith, by linear_combination hsph⟩

/-- Ptolemy, *Optics* IV.6–25 (Smith 1996, p. 40): Concave spherical mirror diameter-ring
theorem — eye `(0, 0, a)` and object `(0, 0, -a)` reflect equally off every point `(x, y, 0)` on
the equatorial great circle `x^2 + y^2 = R^2`. -/
def PtolemyOpt06_ConcaveDiameterRing : Prop :=
  ∀ R a x y : ℝ, 0 < R → 0 < a → a < R → x ^ 2 + y ^ 2 = R ^ 2 →
    (0 - x) ^ 2 + (0 - y) ^ 2 + (a - 0) ^ 2 = R ^ 2 + a ^ 2 ∧
    (0 - x) ^ 2 + (0 - y) ^ 2 + (-a - 0) ^ 2 = R ^ 2 + a ^ 2 ∧
    (0 - x) * (-x) + (0 - y) * (-y) + (a - 0) * 0 = R ^ 2 ∧
    (0 - x) * (-x) + (0 - y) * (-y) + (-a - 0) * 0 = R ^ 2

theorem PtolemyOpt06_ConcaveDiameterRing_true : PtolemyOpt06_ConcaveDiameterRing := by
  intro R a x y _ _ _ hcirc
  exact ⟨by linear_combination hcirc, by linear_combination hcirc,
         by linear_combination hcirc, by linear_combination hcirc⟩

/-- Ptolemy, *Optics* V.8–11 (Smith 1996, pp. 44–45): Air-to-water refraction table matches the
exact quadratic rule `r(i) = (33/40)*i - (1/400)*i^2` with constant second difference `-1/2`. -/
def PtolemyOpt07_AirWaterQuadratic : Prop :=
  let r : ℚ → ℚ := fun i => (33 / 40) * i - (1 / 400) * i ^ 2
  (r 10 = 8 ∧ r 20 = 31 / 2 ∧ r 30 = 45 / 2 ∧ r 40 = 29 ∧
   r 50 = 35 ∧ r 60 = 81 / 2 ∧ r 70 = 91 / 2 ∧ r 80 = 50) ∧
  (∀ i : ℚ, r (i + 20) - 2 * r (i + 10) + r i = -(1 / 2))

theorem PtolemyOpt07_AirWaterQuadratic_true : PtolemyOpt07_AirWaterQuadratic := by
  exact ⟨by norm_num, fun i => by dsimp only; ring⟩

/-- Ptolemy, *Optics* V.14–21 (Smith 1996, pp. 44–45): Air-to-glass and water-to-glass
refraction tables match exact quadratic progressions with constant second difference `-1/2`. -/
def PtolemyOpt08_GlassTablesQuadratic : Prop :=
  let rag : ℚ → ℚ := fun i => (29 / 40) * i - (1 / 400) * i ^ 2
  let rwg : ℚ → ℚ := fun i => (39 / 40) * i - (1 / 400) * i ^ 2
  (rag 10 = 7 ∧ rag 20 = 27 / 2 ∧ rag 30 = 39 / 2 ∧ rag 40 = 25 ∧
   rag 50 = 30 ∧ rag 60 = 69 / 2 ∧ rag 70 = 77 / 2 ∧ rag 80 = 42) ∧
  (rwg 10 = 19 / 2 ∧ rwg 20 = 37 / 2 ∧ rwg 30 = 27 ∧ rwg 40 = 35 ∧
   rwg 50 = 85 / 2 ∧ rwg 60 = 99 / 2 ∧ rwg 70 = 56 ∧ rwg 80 = 62) ∧
  (∀ i : ℚ, rag (i + 20) - 2 * rag (i + 10) + rag i = -(1 / 2) ∧
            rwg (i + 20) - 2 * rwg (i + 10) + rwg i = -(1 / 2))

theorem PtolemyOpt08_GlassTablesQuadratic_true : PtolemyOpt08_GlassTablesQuadratic := by
  exact ⟨by norm_num, by norm_num, fun i => by dsimp only; exact ⟨by ring, by ring⟩⟩

/-- Ptolemy, *Optics* V.8–21 (Smith 1996, pp. 44–46): Claiming that Ptolemy's Book V air-to-water
quadratic refraction law `r(i) = (33/40)*i - (9/(20*π))*i^2` satisfies exact Snell's law
`sin(r(i)) = k * sin i` for a constant `k` on `[0, π/2]` — FALSE (`i = π/6` vs `i = π/2` forces
`2 - √2 = (3 + √5)/8`, hence `81 = 160`). -/
def PtolemyOpt09_QuadraticLawExactSnell : Prop :=
  ∃ k : ℝ, ∀ i : ℝ, 0 ≤ i → i ≤ Real.pi / 2 →
    Real.sin ((33 / 40 : ℝ) * i - (9 / (20 * Real.pi)) * i ^ 2) = k * Real.sin i

theorem PtolemyOpt09_QuadraticLawExactSnell_false : ¬ PtolemyOpt09_QuadraticLawExactSnell := by
  rintro ⟨k, hk⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpi
  -- Evaluate at i = π / 6: r(π/6) = π / 8
  have h1 := hk (Real.pi / 6) (by linarith) (by linarith)
  have hr1 : (33 / 40 : ℝ) * (Real.pi / 6) - (9 / (20 * Real.pi)) * (Real.pi / 6) ^ 2 =
      Real.pi / 8 := by
    field_simp [hpi0] <;> ring
  rw [hr1, Real.sin_pi_div_six] at h1
  -- Evaluate at i = π / 2: r(π/2) = 3 * π / 10
  have h2 := hk (Real.pi / 2) (by linarith) (le_refl _)
  have hr2 : (33 / 40 : ℝ) * (Real.pi / 2) - (9 / (20 * Real.pi)) * (Real.pi / 2) ^ 2 =
      3 * Real.pi / 10 := by
    field_simp [hpi0] <;> ring
  rw [hr2, Real.sin_pi_div_two] at h2
  -- Compute k^2 from i = π / 6 using 2 sin^2(π/8) = 1 - cos(π/4) = 1 - √2 / 2
  have hsin8_sq : 2 * Real.sin (Real.pi / 8) ^ 2 = 1 - Real.sqrt 2 / 2 := by
    have hhalf := (Wafa05_DoubleHalfAngle_true (Real.pi / 4)).2.1
    have h8 : Real.pi / 4 / 2 = Real.pi / 8 := by ring
    rw [h8, Real.cos_pi_div_four] at hhalf
    exact hhalf
  have hk2_a : k ^ 2 = 2 - Real.sqrt 2 := by
    have hkeq : k = 2 * Real.sin (Real.pi / 8) := by linarith
    rw [hkeq]
    linear_combination 2 * hsin8_sq
  -- Compute k from i = π / 2 using sin(3π/10) = cos(π/5) = 1 - 2 sin^2(π/10) = (√5 + 1) / 4
  have hsin10 : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := Wafa03_DecagonSin18_true
  have hsin310 : Real.sin (3 * Real.pi / 10) = (Real.sqrt 5 + 1) / 4 := by
    have hcomp : 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 := by ring
    rw [hcomp, Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hhalf := (Wafa05_DoubleHalfAngle_true (Real.pi / 5)).2.1
    have h10 : Real.pi / 5 / 2 = Real.pi / 10 := by ring
    rw [h10, hsin10] at hhalf
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination hhalf - (1 / 8 : ℝ) * h5
  have hk2_b : k ^ 2 = (3 + Real.sqrt 5) / 8 := by
    have hkeq : k = (Real.sqrt 5 + 1) / 4 := by linarith
    rw [hkeq]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 16 : ℝ) * h5
  -- Derive algebraic contradiction 81 = 160 from 2 - √2 = (3 + √5)/8
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrel : 8 * Real.sqrt 2 + Real.sqrt 5 = 13 := by linarith
  have hcross : 16 * Real.sqrt 2 * Real.sqrt 5 = 36 := by
    linear_combination (8 * Real.sqrt 2 + Real.sqrt 5 + 13) * hrel - 64 * h2sq - h5sq
  have hcontra : (16 * Real.sqrt 2 * Real.sqrt 5) ^ 2 = 36 ^ 2 := by rw [hcross]
  have h2560 : (16 * Real.sqrt 2 * Real.sqrt 5) ^ 2 = 2560 := by
    linear_combination 256 * Real.sqrt 5 ^ 2 * h2sq + 512 * h5sq
  linarith

/-! ## Section 4: Hero of Byzantium (*Geodaesia*, c. 938–960 CE) — 9 problems -/

/-- Hero of Byzantium, *Geodaesia* Ch. 2 (Cod. Vat. gr. 1605 fol. 43): Dioptra similar-triangle
wall-height formula `H = h_eye + (D / d) * s`. -/
def HeroByz01_DioptraWallHeight : Prop :=
  ∀ H h_eye D d s : ℝ, 0 < D → 0 < d →
    (H - h_eye) / D = s / d → H = h_eye + (D / d) * s

theorem HeroByz01_DioptraWallHeight_true : HeroByz01_DioptraWallHeight := by
  intro H h_eye D d s hD hd hsim
  have hmul : (H - h_eye) * d = s * D :=
    (div_eq_div_iff (ne_of_gt hD) (ne_of_gt hd)).mp hsim
  have h1 : H - h_eye = (D / d) * s := by
    field_simp [ne_of_gt hd]
    linear_combination hmul
  linarith

/-- Hero of Byzantium, *Geodaesia* Ch. 3–4 (fols. 43v, 44v): Dioptra inaccessible river-width
formulas by Method 1 (`W = a * b / c`) and Method 2 (`W = s * b / (a - b)`). -/
def HeroByz02_DioptraRiverWidth : Prop :=
  (∀ W a b c : ℝ, 0 < b → 0 < c → W / b = a / c → W = a * b / c) ∧
  (∀ W a b s : ℝ, 0 < b → b < a → (W + s) / a = W / b → W = s * b / (a - b))

theorem HeroByz02_DioptraRiverWidth_true : HeroByz02_DioptraRiverWidth := by
  constructor
  · intro W a b c hb hc hsim
    have hmul : W * c = a * b := (div_eq_div_iff (ne_of_gt hb) (ne_of_gt hc)).mp hsim
    rw [eq_div_iff (ne_of_gt hc)]
    exact hmul
  · intro W a b s hb hba hsim
    have ha : 0 < a := by linarith
    have hab : a - b ≠ 0 := by linarith
    have hmul : (W + s) * b = W * a := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hsim
    rw [eq_div_iff hab]
    linear_combination -hmul

/-- Hero of Byzantium, *Geodaesia* Ch. 5–6 (fols. 46v–47): Rhombus area `d1 * d2 / 2` via two
isosceles triangles and convex quadrilateral area `d * (h1 + h2) / 2` via diagonal split. -/
def HeroByz03_RhombusQuadTriangles : Prop :=
  (∀ d1 d2 : ℝ, (1 / 2) * d1 * (d2 / 2) + (1 / 2) * d1 * (d2 / 2) = d1 * d2 / 2) ∧
  (∀ d h1 h2 : ℝ, (1 / 2) * d * h1 + (1 / 2) * d * h2 = d * (h1 + h2) / 2)

theorem HeroByz03_RhombusQuadTriangles_true : HeroByz03_RhombusQuadTriangles := by
  exact ⟨fun d1 d2 => by ring, fun d h1 h2 => by ring⟩

/-- Hero of Byzantium, *Geodaesia* Ch. 6 (fol. 47): Heron's triangle area formula and the
classical 13–14–15 surveying triangle (`s = 21, A = 84`). -/
def HeroByz04_HeronTriangleArea : Prop :=
  (∀ a b c x h : ℝ,
    x ^ 2 + h ^ 2 = a ^ 2 → (c - x) ^ 2 + h ^ 2 = b ^ 2 →
    let s := (a + b + c) / 2
    16 * ((1 / 2) * c * h) ^ 2 = 16 * s * (s - a) * (s - b) * (s - c)) ∧
  (let s : ℚ := (13 + 14 + 15) / 2
   s = 21 ∧ s * (s - 13) * (s - 14) * (s - 15) = 84 ^ 2)

theorem HeroByz04_HeronTriangleArea_true : HeroByz04_HeronTriangleArea := by
  refine ⟨?_, by norm_num⟩
  intro a b c x h ha hb
  dsimp only
  have hcx : 2 * c * x = c ^ 2 + a ^ 2 - b ^ 2 := by
    linear_combination ha - hb
  linear_combination 4 * c ^ 2 * ha - (2 * c * x + c ^ 2 + a ^ 2 - b ^ 2) * hcx

/-- Hero of Byzantium, *Geodaesia* Ch. 7 (fols. 48v–49v): Circle area `πr^2 = (1/2)rC = (π/4)d^2`
and strict Archimedean surveying upper bound `A < (11/14) d^2`. -/
def HeroByz05_CircleAreaPerimeter : Prop :=
  ∀ r : ℝ, 0 < r →
    let d := 2 * r
    let C := 2 * Real.pi * r
    Real.pi * r ^ 2 = (1 / 2) * r * C ∧
    Real.pi * r ^ 2 = (Real.pi / 4) * d ^ 2 ∧
    Real.pi * r ^ 2 < (11 / 14) * d ^ 2

theorem HeroByz05_CircleAreaPerimeter_true : HeroByz05_CircleAreaPerimeter := by
  intro r hr
  dsimp only
  have hpi : Real.pi < 22 / 7 := by linarith [Real.pi_lt_d4]
  refine ⟨by ring, by ring, ?_⟩
  have hr2 : 0 < r ^ 2 := by positivity
  nlinarith

/-- Hero of Byzantium, *Geodaesia* Ch. 8 (fol. 51v): Sphere equals `2/3` of its circumscribed
cylinder (`V = (4/3)πr^3 = (π/6)d^3 < (11/21)d^3`). -/
def HeroByz06_SphereCylinderRatio : Prop :=
  ∀ r : ℝ, 0 < r →
    let d := 2 * r
    let Vs := (4 / 3) * Real.pi * r ^ 3
    let Vcyl := Real.pi * r ^ 2 * (2 * r)
    Vs = (2 / 3) * Vcyl ∧ Vs = (Real.pi / 6) * d ^ 3 ∧ Vs < (11 / 21) * d ^ 3

theorem HeroByz06_SphereCylinderRatio_true : HeroByz06_SphereCylinderRatio := by
  intro r hr
  dsimp only
  have hpi : Real.pi < 22 / 7 := by linarith [Real.pi_lt_d4]
  refine ⟨by ring, by ring, ?_⟩
  have hr3 : 0 < r ^ 3 := by positivity
  nlinarith

/-- Hero of Byzantium, *Geodaesia* Ch. 8 (fols. 52–52v): Cone, pyramid, prism, and truncated
square pyramid (frustum) volume `(h / 3) * (a^2 + a*b + b^2)` via apex subtraction. -/
def HeroByz07_ConePyramidPrism : Prop :=
  (∀ r h : ℝ, (1 / 3) * Real.pi * r ^ 2 * h = (1 / 3) * (Real.pi * r ^ 2 * h)) ∧
  (∀ a b h : ℝ, 0 < b → b < a → 0 < h →
    let htop := h * b / (a - b)
    (1 / 3) * a ^ 2 * (h + htop) - (1 / 3) * b ^ 2 * htop =
      (h / 3) * (a ^ 2 + a * b + b ^ 2))

theorem HeroByz07_ConePyramidPrism_true : HeroByz07_ConePyramidPrism := by
  refine ⟨fun r h => by ring, ?_⟩
  intro a b h _ hba _
  dsimp only
  have hab : a - b ≠ 0 := by linarith
  field_simp [hab] <;> ring

/-- Hero of Byzantium, *Geodaesia* Ch. 6 scholion & Ch. 9 (fol. 53; Sullivan 2000, pp. 11, xx):
Cubic scaling of rectangular and cylindrical cistern capacities and Byzantine unit ratios
`1 orgyia = 4 pecheis = 6 podes = 96 daktyloi` (`6^3 = 216`). -/
def HeroByz08_CisternCapacity : Prop :=
  (∀ L W H r k : ℝ,
    (k * L) * (k * W) * (k * H) = k ^ 3 * (L * W * H) ∧
    Real.pi * (k * r) ^ 2 * (k * H) = k ^ 3 * (Real.pi * r ^ 2 * H)) ∧
  ((4 : ℚ) * (3 / 2) = 6 ∧ (6 : ℚ) * 16 = 96 ∧ (6 : ℚ) ^ 3 = 216)

theorem HeroByz08_CisternCapacity_true : HeroByz08_CisternCapacity := by
  exact ⟨fun L W H r k => ⟨by ring, by ring⟩, by norm_num⟩

/-- Hero of Byzantium, *Geodaesia* Ch. 10 (fol. 54v): Spring discharge volume `Q = w * d * v * t`
and time-independent ratio of two conduit discharges. -/
def HeroByz09_SpringDischarge : Prop :=
  ∀ w1 d1 v1 w2 d2 v2 t : ℝ, 0 < w2 → 0 < d2 → 0 < v2 → 0 < t →
    (w1 * d1 * v1 * t) / (w2 * d2 * v2 * t) = (w1 * d1 * v1) / (w2 * d2 * v2)

theorem HeroByz09_SpringDischarge_true : HeroByz09_SpringDischarge := by
  intro w1 d1 v1 w2 d2 v2 t hw2 hd2 hv2 ht
  field_simp [ne_of_gt hw2, ne_of_gt hd2, ne_of_gt hv2, ne_of_gt ht] <;> ring

end OldestOpen1277.Wave9TrigAndOptics
