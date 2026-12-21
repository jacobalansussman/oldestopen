import Mathlib

/-!
# Indian Tier 1 & Classic Mathematical Sources (499–1150 CE)

Formal statements and verified resolutions for Wave 2A Indian mathematical classics in
`survey-100-1277/problems/indian/`:

1. **Āryabhaṭa I, *Āryabhaṭīya* — *Gaṇitapāda* (499 CE)** — 31 formalized claims spanning verses
   2.2–2.33, including decimal place value, square/cube root steps, exact geometry/gnomon/chord
   rules, arithmetic progressions, triangular/square/cube sums, quadratic formulas, *kuṭṭaka*,
   and kernel-checked refutations of the two famous false volume formulas:
   - `Aryabhata06b_PyramidVolume_false` (`V = (1/2) * B * h` vs. `(1/3) * B * h`),
   - `Aryabhata07b_SphereVolume_false` (`V = A * sqrt(A)` vs. `(4/3) * pi * r^3`).
2. **Brahmagupta, *Brāhmasphuṭasiddhānta* (628 CE, Ch. 12 & 18)** — 22 formalized claims,
   including cyclic quadrilateral area and diagonal formulas, rational cyclic quadrilaterals,
   Pythagorean triple parametrizations, exact pyramid/frustum volumes, signed & zero arithmetic
   (with refutations of `Brahmagupta12_40_SqrtTenPi_false` and
   `Brahmagupta18_34_ZeroDivZero_false`),
   quadratic formula, *bhāvanā* composition identity, `±4 -> +1` Pell reductions, Pell solutions
   for `N = 92` (`1151^2 - 92*120^2 = 1`) and `N = 83` (`82^2 - 83*9^2 = 1`), and the Ch. 18.72 /
   18.83 three-squares parametric rule and `(40, 24)` solution.
3. **Bhāskara II, *Bījagaṇita* (1150 CE)** — 17 formalized claims, including real square roots,
   *kuṭṭaka* (`221x + 65 = 195y`), *bhāvanā* (both signs), the *cakravāla* step identity and
   integrality theorem, Pell solutions `48842^2 - 67*5967^2 = 1` and
   `1766319049^2 - 61*226153980^2 = 1`, negative Pell `Nx^2 - 1 = y^2`, higher-degree Diophantine
   systems (`BG 108`, `BG 109`), Śrīdhara's rule, cubic & quartic equations, two-root quadratic,
   Bhāskara's proofs of the Pythagorean theorem, hundred birds, and CRT `59`.
4. **Bhāskara II, *Līlāvatī* (1150 CE)** — 16 formalized claims, including refutation of
   unconditional zero-cancellation (`BhaskaraLil46_ZeroCancel_false`), inversion (`x = 28`),
   binomial coefficients & prosody meters, power-sum tables, geometric series, Pythagorean puzzles,
   crossed bamboos, quadrilateral indeterminacy critique, simplified Brahmagupta diagonals, exact
   sphere surface area & volume, and all *aṅkapāśa* combinatorics.

Every resolution is proved without `sorry` or `native_decide`, using standard axioms only.
-/

namespace OldestOpen1277.IndianTier1

/-! ## 1. Āryabhaṭa I, *Āryabhaṭīya* — *Gaṇitapāda* (499 CE) -/

/-- **aryabhata-ganitapada-02** (AB 2.2). The ten decimal place-value denominations from `eka`
(`10^0`) to `vṛnda` (`10^9`) increase tenfold from place to place. -/
def Aryabhata02_DecimalPlaces : Prop :=
  (∀ k : ℕ, 10 ^ (k + 1) = 10 * 10 ^ k) ∧
  (10 : ℕ) ^ 0 = 1 ∧ (10 : ℕ) ^ 9 = 1000000000

theorem Aryabhata02_DecimalPlaces_true : Aryabhata02_DecimalPlaces := by
  refine ⟨fun k => ?_, by norm_num, by norm_num⟩
  rw [pow_succ']

/-- **aryabhata-ganitapada-03** (AB 2.3). Square (`varga`) is `a * a = a^2`, cube (`ghana`) is
`a * a * a = a^3`, and a 3-cube has `12` edges (`3 * 2^2`). -/
def Aryabhata03_SquareCube : Prop :=
  (∀ a : ℚ, a * a = a ^ 2 ∧ a * a * a = a ^ 3) ∧ (3 * 2 ^ 2 : ℕ) = 12

theorem Aryabhata03_SquareCube_true : Aryabhata03_SquareCube := by
  refine ⟨fun a => ⟨by ring, by ring⟩, by norm_num⟩

/-- **aryabhata-ganitapada-04** (AB 2.4). Decimal square-root extraction step identity
`(10*p + d)^2 - (10*p)^2 = 20*p*d + d^2`, with Clark's worked example `123^2 = 15129`. -/
def Aryabhata04_SqrtStep : Prop :=
  (∀ p d : ℤ, (10 * p + d) ^ 2 - (10 * p) ^ 2 = 20 * p * d + d ^ 2) ∧
  (123 : ℕ) ^ 2 = 15129

theorem Aryabhata04_SqrtStep_true : Aryabhata04_SqrtStep := by
  refine ⟨fun p d => by ring, by norm_num⟩

/-- **aryabhata-ganitapada-05** (AB 2.5). Decimal cube-root extraction step identity
`(10*p + d)^3 - (10*p)^3 = 300*p^2*d + 30*p*d^2 + d^3`, with worked example `123^3 = 1860867`. -/
def Aryabhata05_CbrtStep : Prop :=
  (∀ p d : ℤ, (10 * p + d) ^ 3 - (10 * p) ^ 3 = 300 * p ^ 2 * d + 30 * p * d ^ 2 + d ^ 3) ∧
  (123 : ℕ) ^ 3 = 1860867

theorem Aryabhata05_CbrtStep_true : Aryabhata05_CbrtStep := by
  refine ⟨fun p d => by ring, by norm_num⟩

/-- **aryabhata-ganitapada-06a** (AB 2.6a). Area of a triangle decomposed into two right triangles
on base `b = b₁ + b₂` with altitude `h` equals `(b / 2) * h`. -/
def Aryabhata06a_TriangleArea : Prop :=
  ∀ b₁ b₂ h : ℚ, (b₁ * h) / 2 + (b₂ * h) / 2 = ((b₁ + b₂) / 2) * h

theorem Aryabhata06a_TriangleArea_true : Aryabhata06a_TriangleArea := by
  intro b₁ b₂ h; ring

/-- **aryabhata-ganitapada-06b** (AB 2.6b — FALSE). Claim that the volume of a triangular pyramid
with base area `B` and height `h` equals `(1 / 2) * B * h` (matching the true volume
`(1 / 3) * B * h`). -/
def Aryabhata06b_PyramidVolume : Prop :=
  ∀ B h : ℚ, 0 < B → 0 < h → (1 / 2 : ℚ) * B * h = (1 / 3 : ℚ) * B * h

theorem Aryabhata06b_PyramidVolume_false : ¬ Aryabhata06b_PyramidVolume := by
  intro h
  have h1 := h 1 1 (by norm_num) (by norm_num)
  norm_num at h1

/-- **aryabhata-ganitapada-07a** (AB 2.7a). Circle area equals half circumference times half
diameter: `(2 * π * r / 2) * (2 * r / 2) = π * r ^ 2`. -/
def Aryabhata07a_CircleArea : Prop :=
  ∀ r : ℝ, (2 * Real.pi * r / 2) * (2 * r / 2) = Real.pi * r ^ 2

theorem Aryabhata07a_CircleArea_true : Aryabhata07a_CircleArea := by
  intro r; ring

/-- **aryabhata-ganitapada-07b** (AB 2.7b — FALSE). Claim that the exact volume of a sphere of
radius `r` equals `A * √A` where `A = π * r^2` (matching the true volume `(4 / 3) * π * r^3`). -/
def Aryabhata07b_SphereVolume : Prop :=
  ∀ r : ℝ, 0 < r →
    (Real.pi * r ^ 2) * Real.sqrt (Real.pi * r ^ 2) = (4 / 3 : ℝ) * Real.pi * r ^ 3

theorem Aryabhata07b_SphereVolume_false : ¬ Aryabhata07b_SphereVolume := by
  intro h
  have h1 := h 1 (by norm_num)
  simp only [one_pow, mul_one] at h1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrt : Real.sqrt Real.pi = 4 / 3 := by nlinarith
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt hpi)
  have hpi_eq : Real.pi = 16 / 9 := by
    rw [hrt] at hsq
    linarith
  linarith [Real.pi_gt_three]

/-- **aryabhata-ganitapada-08** (AB 2.8). Trapezoid diagonal-intersection heights
`h_a = a * h / (a + b)`, `h_b = b * h / (a + b)` sum to `h` with ratio `a / b`, and area is
`((a + b) / 2) * h`. -/
def Aryabhata08_Trapezoid : Prop :=
  ∀ a b h : ℚ, 0 < a → 0 < b →
    let ha := a * h / (a + b)
    let hb := b * h / (a + b)
    ha + hb = h ∧ ha * b = hb * a ∧
    (a * ha) / 2 + (b * hb) / 2 + (a * hb) / 2 + (b * ha) / 2 = ((a + b) / 2) * h

theorem Aryabhata08_Trapezoid_true : Aryabhata08_Trapezoid := by
  intro a b h ha hb
  have hab : a + b ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp; ring

/-- **aryabhata-ganitapada-09** (AB 2.9). The chord of one-sixth of a circle (`2 * r * sin(π / 6)`)
equals the radius `r`. -/
def Aryabhata09_HexagonChord : Prop :=
  ∀ r : ℝ, 2 * r * Real.sin (Real.pi / 6) = r

theorem Aryabhata09_HexagonChord_true : Aryabhata09_HexagonChord := by
  intro r
  rw [Real.sin_pi_div_six]
  ring

/-- **aryabhata-ganitapada-10** (AB 2.10). Āryabhaṭa's explicit value `((100 + 4) * 8 + 62000) /
20000 = 62832 / 20000 = 3927 / 1250 = 3.1416` approximates `π` within `10⁻⁴`. -/
def Aryabhata10_PiApprox : Prop :=
  (((100 + 4) * 8 + 62000 : ℚ) = 62832) ∧
  ((62832 : ℚ) / 20000 = 3927 / 1250) ∧
  |Real.pi - (62832 : ℝ) / 20000| < 1 / 10000

theorem Aryabhata10_PiApprox_true : Aryabhata10_PiApprox := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  rw [abs_lt]
  constructor <;> linarith

/-- **aryabhata-ganitapada-12** (AB 2.12). Exact trigonometric second-difference law underlying
Āryabhaṭa's sine-difference recursion, plus the first three integer steps `225, 224, 222`. -/
def Aryabhata12_SineSecondDiff : Prop :=
  (∀ x h : ℝ, Real.sin (x + h) - 2 * Real.sin x + Real.sin (x - h) =
    -(2 - 2 * Real.cos h) * Real.sin x) ∧
  (225 - ((225 - 225) + 225 / 225) = (224 : ℕ)) ∧
  (225 - ((225 - 224) + (225 + 224 + 112) / 225) = (222 : ℕ))

theorem Aryabhata12_SineSecondDiff_true : Aryabhata12_SineSecondDiff := by
  refine ⟨fun x h => ?_, by norm_num, by norm_num⟩
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- **aryabhata-ganitapada-14** (AB 2.14). Radius of the gnomon's own circle:
`R = √(g^2 + s^2)` satisfies `R^2 = g^2 + s^2`. -/
def Aryabhata14_GnomonRadius : Prop :=
  ∀ g s : ℝ, (Real.sqrt (g ^ 2 + s ^ 2)) ^ 2 = g ^ 2 + s ^ 2

theorem Aryabhata14_GnomonRadius_true : Aryabhata14_GnomonRadius := by
  intro g s
  exact Real.sq_sqrt (by positivity)

/-- **aryabhata-ganitapada-15** (AB 2.15). Shadow of a gnomon of height `g` at distance `d` from
a lamp of height `H > g`: `s = g * d / (H - g)` uniquely solves `s / g = (s + d) / H`. -/
def Aryabhata15_LampShadow : Prop :=
  ∀ g H d s : ℚ, 0 < g → g < H →
    (s / g = (s + d) / H ↔ s = g * d / (H - g))

theorem Aryabhata15_LampShadow_true : Aryabhata15_LampShadow := by
  intro g H d s hg hlt
  have hg0 : g ≠ 0 := by linarith
  have hH0 : H ≠ 0 := by linarith
  have hsub : H - g ≠ 0 := by linarith
  constructor
  · intro h
    field_simp at h ⊢
    nlinarith
  · intro hs
    rw [hs]
    field_simp
    ring

/-- **aryabhata-ganitapada-16** (AB 2.16). Double-gnomon lamp height and base distance from two
shadows `s₁ < s₂` with shadow-tip separation `D`. -/
def Aryabhata16_TwoShadows : Prop :=
  ∀ g s₁ s₂ D x₁ H : ℚ, 0 < g → 0 < s₁ → s₁ < s₂ → 0 < H →
    (s₁ / g = x₁ / H ∧ s₂ / g = (x₁ + D) / H) →
    x₁ = s₁ * D / (s₂ - s₁) ∧ H = x₁ * g / s₁

theorem Aryabhata16_TwoShadows_true : Aryabhata16_TwoShadows := by
  intro g s₁ s₂ D x₁ H hg hs₁ hlt hH ⟨h1, h2⟩
  have hg0 : g ≠ 0 := by linarith
  have hs10 : s₁ ≠ 0 := by linarith
  have hH0 : H ≠ 0 := by linarith
  have hdiff : s₂ - s₁ ≠ 0 := by linarith
  field_simp at h1 h2
  have hH_eq : (s₂ - s₁) * H = D * g := by
    have : (s₂ - s₁) * H - D * g = (s₂ * H - (x₁ + D) * g) - (s₁ * H - x₁ * g) := by ring
    linarith
  have hx1_eq : x₁ * (s₂ - s₁) = s₁ * D := by
    have : (x₁ * (s₂ - s₁)) * g = (s₁ * D) * g := by
      calc (x₁ * (s₂ - s₁)) * g = (g * x₁) * (s₂ - s₁) := by ring
        _ = (s₁ * H) * (s₂ - s₁) := by rw [← h1]
        _ = s₁ * ((s₂ - s₁) * H) := by ring
        _ = s₁ * (D * g) := by rw [hH_eq]
        _ = (s₁ * D) * g := by ring
    exact mul_right_cancel₀ hg0 this
  have hx1 : x₁ = s₁ * D / (s₂ - s₁) := by
    field_simp
    linarith
  refine ⟨hx1, ?_⟩
  field_simp
  linarith

/-- **aryabhata-ganitapada-17** (AB 2.17). Pythagorean relation and circle chord-arrow identity:
if a chord at distance `r - s` from the center has half-length `y` with `y^2 + (r - s)^2 = r^2`,
then `y^2 = s * (2 * r - s)`. -/
def Aryabhata17_PythagorasChord : Prop :=
  ∀ r s y : ℚ, y ^ 2 + (r - s) ^ 2 = r ^ 2 ↔ y ^ 2 = s * (2 * r - s)

theorem Aryabhata17_PythagorasChord_true : Aryabhata17_PythagorasChord := by
  intro r s y
  have he : (r - s) ^ 2 + s * (2 * r - s) = r ^ 2 := by ring
  constructor <;> intro h <;> linarith

/-- **aryabhata-ganitapada-18** (AB 2.18). Intersecting circles of diameters `d₁, d₂` with overlap
`g = s₁ + s₂` and common half-chord `s₁*(d₁ - s₁) = s₂*(d₂ - s₂)`. -/
def Aryabhata18_IntersectingCircles : Prop :=
  ∀ d₁ d₂ g s₁ s₂ : ℚ, d₁ + d₂ - 2 * g ≠ 0 →
    ((s₁ + s₂ = g ∧ s₁ * (d₁ - s₁) = s₂ * (d₂ - s₂)) ↔
    (s₁ = g * (d₂ - g) / (d₁ + d₂ - 2 * g) ∧ s₂ = g * (d₁ - g) / (d₁ + d₂ - 2 * g)))

theorem Aryabhata18_IntersectingCircles_true : Aryabhata18_IntersectingCircles := by
  intro d₁ d₂ g s₁ s₂ hne
  constructor
  · rintro ⟨hsum, hch⟩
    have hs2 : s₂ = g - s₁ := by linarith
    rw [hs2] at hch
    have hlin : s₁ * (d₁ + d₂ - 2 * g) = g * (d₂ - g) := by
      have : s₁ * (d₁ + d₂ - 2 * g) - g * (d₂ - g) =
          s₁ * (d₁ - s₁) - (g - s₁) * (d₂ - (g - s₁)) := by ring
      linarith
    have hs1_eq : s₁ = g * (d₂ - g) / (d₁ + d₂ - 2 * g) :=
      (eq_div_iff hne).mpr hlin
    refine ⟨hs1_eq, ?_⟩
    rw [hs2, hs1_eq, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    ring
  · rintro ⟨hs1, hs2⟩
    rw [hs1, hs2]
    constructor
    · rw [← add_div, div_eq_iff hne]; ring
    · have hD2 : (d₁ + d₂ - 2 * g) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      apply mul_right_cancel₀ hD2
      have hl : (d₁ - g * (d₂ - g) / (d₁ + d₂ - 2 * g)) * (d₁ + d₂ - 2 * g) =
          d₁ * (d₁ + d₂ - 2 * g) - g * (d₂ - g) := by
        rw [sub_mul, div_mul_cancel₀ _ hne]
      have hr : (d₂ - g * (d₁ - g) / (d₁ + d₂ - 2 * g)) * (d₁ + d₂ - 2 * g) =
          d₂ * (d₁ + d₂ - 2 * g) - g * (d₁ - g) := by
        rw [sub_mul, div_mul_cancel₀ _ hne]
      calc g * (d₂ - g) / (d₁ + d₂ - 2 * g) * (d₁ - g * (d₂ - g) / (d₁ + d₂ - 2 * g)) *
            (d₁ + d₂ - 2 * g) ^ 2
          = (g * (d₂ - g) / (d₁ + d₂ - 2 * g) * (d₁ + d₂ - 2 * g)) *
            ((d₁ - g * (d₂ - g) / (d₁ + d₂ - 2 * g)) * (d₁ + d₂ - 2 * g)) := by ring
        _ = g * (d₂ - g) * (d₁ * (d₁ + d₂ - 2 * g) - g * (d₂ - g)) := by
            rw [div_mul_cancel₀ _ hne, hl]
        _ = g * (d₁ - g) * (d₂ * (d₁ + d₂ - 2 * g) - g * (d₁ - g)) := by ring
        _ = (g * (d₁ - g) / (d₁ + d₂ - 2 * g) * (d₁ + d₂ - 2 * g)) *
            ((d₂ - g * (d₁ - g) / (d₁ + d₂ - 2 * g)) * (d₁ + d₂ - 2 * g)) := by
            rw [div_mul_cancel₀ _ hne, hr]
        _ = g * (d₁ - g) / (d₁ + d₂ - 2 * g) * (d₂ - g * (d₁ - g) / (d₁ + d₂ - 2 * g)) *
            (d₁ + d₂ - 2 * g) ^ 2 := by ring

/-- **aryabhata-ganitapada-19** (AB 2.19). Sum of `n` consecutive terms of an arithmetic
progression starting after `p` preceding terms, and `S = ((a + l) / 2) * n`. -/
def Aryabhata19_ArithProgSum : Prop :=
  ∀ (a d : ℚ) (p n : ℕ),
    (∑ k ∈ Finset.range n, (a + ((p + k : ℕ) : ℚ) * d)) =
      (n : ℚ) * (a + ((p : ℚ) + ((n : ℚ) - 1) / 2) * d)

theorem Aryabhata19_ArithProgSum_true : Aryabhata19_ArithProgSum := by
  intro a d p n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **aryabhata-ganitapada-20** (AB 2.20). Number of terms `n` of an arithmetic progression
recovered from `a`, `d > 0`, and `S = n * (2 * a + (n - 1) * d) / 2`. -/
def Aryabhata20_ArithProgTerms : Prop :=
  ∀ a d n S : ℝ, 0 < d → 0 < 2 * a + (2 * n - 1) * d →
    S = n * (2 * a + (n - 1) * d) / 2 →
    ((Real.sqrt (8 * d * S + (2 * a - d) ^ 2) - 2 * a) / d + 1) / 2 = n

theorem Aryabhata20_ArithProgTerms_true : Aryabhata20_ArithProgTerms := by
  intro a d n S hd hpos hS
  have hd0 : d ≠ 0 := by linarith
  have hdisc : 8 * d * S + (2 * a - d) ^ 2 = (2 * a + (2 * n - 1) * d) ^ 2 := by
    rw [hS]; ring
  rw [hdisc, Real.sqrt_sq (le_of_lt hpos)]
  field_simp
  ring

/-- **aryabhata-ganitapada-21** (AB 2.21). Sum of the first `n` triangular numbers equals
`n * (n + 1) * (n + 2) / 6` and `((n + 1) ^ 3 - (n + 1)) / 6`. -/
def Aryabhata21_TriangularSum : Prop :=
  ∀ n : ℕ,
    (6 * ∑ k ∈ Finset.range n, ((k + 1) * (k + 2) / 2 : ℚ)) =
      (n : ℚ) * (n + 1) * (n + 2) ∧
    (n : ℚ) * (n + 1) * (n + 2) = (n + 1 : ℚ) ^ 3 - (n + 1)

theorem Aryabhata21_TriangularSum_true : Aryabhata21_TriangularSum := by
  intro n
  refine ⟨?_, by ring⟩
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **aryabhata-ganitapada-22** (AB 2.22). Sums of the first `n` squares and the first `n`
cubes. -/
def Aryabhata22_SquaresCubesSum : Prop :=
  ∀ n : ℕ,
    6 * (∑ k ∈ Finset.range n, ((k + 1 : ℚ) ^ 2)) = (n : ℚ) * (n + 1) * (2 * n + 1) ∧
    4 * (∑ k ∈ Finset.range n, ((k + 1 : ℚ) ^ 3)) = ((n : ℚ) * (n + 1)) ^ 2

theorem Aryabhata22_SquaresCubesSum_true : Aryabhata22_SquaresCubesSum := by
  intro n
  constructor
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  · induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- **aryabhata-ganitapada-23** (AB 2.23). Polarization identity
`a * b = ((a + b)^2 - (a^2 + b^2)) / 2`. -/
def Aryabhata23_ProductIdentity : Prop :=
  ∀ a b : ℚ, ((a + b) ^ 2 - (a ^ 2 + b ^ 2)) / 2 = a * b

theorem Aryabhata23_ProductIdentity_true : Aryabhata23_ProductIdentity := by
  intro a b; ring

/-- **aryabhata-ganitapada-24** (AB 2.24). Recovering two nonnegative numbers `a ≥ b ≥ 0` from
their product `P = a * b` and difference `D = a - b`. -/
def Aryabhata24_FactorsFromProdDiff : Prop :=
  ∀ a b : ℝ, 0 ≤ b → b ≤ a →
    let P := a * b
    let D := a - b
    (Real.sqrt (4 * P + D ^ 2) + D) / 2 = a ∧
    (Real.sqrt (4 * P + D ^ 2) - D) / 2 = b

theorem Aryabhata24_FactorsFromProdDiff_true : Aryabhata24_FactorsFromProdDiff := by
  intro a b hb hba
  have hsq : 4 * (a * b) + (a - b) ^ 2 = (a + b) ^ 2 := by ring
  have hnn : 0 ≤ a + b := by linarith
  dsimp only
  rw [hsq, Real.sqrt_sq hnn]
  exact ⟨by ring, by ring⟩

/-- **aryabhata-ganitapada-25** (AB 2.25). Compound interest quadratic root
`x = (√(A*B*t + (A/2)^2) - A/2) / t`, plus Parameśvara's example `(A=100, t=6, B=16 => x=10)`. -/
def Aryabhata25_CompoundInterest : Prop :=
  (∀ A t x B : ℝ, 0 < A → 0 < t → 0 < x → B = x + t * x ^ 2 / A →
    (Real.sqrt (A * B * t + (A / 2) ^ 2) - A / 2) / t = x) ∧
  ((Real.sqrt (100 * 16 * 6 + (100 / 2 : ℝ) ^ 2) - 100 / 2) / 6 = 10)

theorem Aryabhata25_CompoundInterest_true : Aryabhata25_CompoundInterest := by
  constructor
  · intro A t x B hA ht hx hB
    have hA0 : A ≠ 0 := by linarith
    have ht0 : t ≠ 0 := by linarith
    have hdisc : A * B * t + (A / 2) ^ 2 = (t * x + A / 2) ^ 2 := by
      rw [hB]; field_simp; ring
    rw [hdisc, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  · have h1 : (100 * 16 * 6 + (100 / 2 : ℝ) ^ 2) = 110 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **aryabhata-ganitapada-26** (AB 2.26). Rule of three (`trairāśika`). -/
def Aryabhata26_RuleOfThree : Prop :=
  ∀ a b c x : ℚ, a ≠ 0 → c ≠ 0 → (b / a = x / c ↔ x = b * c / a)

theorem Aryabhata26_RuleOfThree_true : Aryabhata26_RuleOfThree := by
  intro a b c x ha hc
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro hx
    rw [hx]; field_simp

/-- **aryabhata-ganitapada-27** (AB 2.27). Common-denominator reduction and fraction
multiplication/division. -/
def Aryabhata27_Fractions : Prop :=
  ∀ a b c d : ℚ, b ≠ 0 → d ≠ 0 →
    a / b = (a * d) / (b * d) ∧
    c / d = (c * b) / (b * d) ∧
    (a / b) * (c / d) = (a * c) / (b * d) ∧
    (c ≠ 0 → (a / b) / (c / d) = (a * d) / (b * c))

theorem Aryabhata27_Fractions_true : Aryabhata27_Fractions := by
  intro a b c d hb hd
  refine ⟨?_, ?_, ?_, fun hc => ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp

/-- **aryabhata-ganitapada-28** (AB 2.28). Method of inversion (`viparīta`). -/
def Aryabhata28_Inversion : Prop :=
  ∀ x y m d a s : ℚ, m ≠ 0 → d ≠ 0 →
    ((((x * m) / d) + a) - s = y ↔ x = ((y + s - a) * d) / m)

theorem Aryabhata28_Inversion_true : Aryabhata28_Inversion := by
  intro x y m d a s hm hd
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro hx
    rw [hx]
    field_simp
    ring

/-- **aryabhata-ganitapada-29** (AB 2.29). Recovering the total sum `S` from the `n` partial sums
omitting one term each: `(∑ i, (S - x i)) / (n - 1) = S`. -/
def Aryabhata29_SumFromOmissions : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℚ), 2 ≤ n →
    let S := ∑ i ∈ Finset.range n, x i
    (∑ i ∈ Finset.range n, (S - x i)) / ((n : ℚ) - 1) = S

theorem Aryabhata29_SumFromOmissions_true : Aryabhata29_SumFromOmissions := by
  intro n x hn
  dsimp only
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  field_simp

/-- **aryabhata-ganitapada-30** (AB 2.30). Equal-wealth linear equation (`gulikāntara`). -/
def Aryabhata30_EqualWealth : Prop :=
  ∀ m p a b x : ℚ, m ≠ p → (m * x + a = p * x + b ↔ x = (b - a) / (m - p))

theorem Aryabhata30_EqualWealth_true : Aryabhata30_EqualWealth := by
  intro m p a b x hne
  have hsub : m - p ≠ 0 := sub_ne_zero.mpr hne
  constructor
  · intro h
    have hlin : x * (m - p) = b - a := by
      have : x * (m - p) - (b - a) = (m * x + a) - (p * x + b) := by ring
      linarith
    field_simp
    linarith
  · intro hx
    rw [hx]
    field_simp
    ring

/-- **aryabhata-ganitapada-31** (AB 2.31). Past and future meeting times of two bodies moving in
opposite or same direction. -/
def Aryabhata31_PlanetaryMeeting : Prop :=
  ∀ v₁ v₂ d : ℚ, 0 < v₁ → 0 < v₂ → v₂ < v₁ →
    (v₁ + v₂) * (d / (v₁ + v₂)) = d ∧
    (v₁ - v₂) * (d / (v₁ - v₂)) = d

theorem Aryabhata31_PlanetaryMeeting_true : Aryabhata31_PlanetaryMeeting := by
  intro v₁ v₂ d hv₁ hv₂ hlt
  have hsum : v₁ + v₂ ≠ 0 := by linarith
  have hdiff : v₁ - v₂ ≠ 0 := by linarith
  exact ⟨by field_simp, by field_simp⟩

/-- **aryabhata-ganitapada-32-33** (AB 2.32–2.33). *Kuṭṭaka* simultaneous-congruence existence
from coprime moduli, plus Parameśvara's worked example `8*1001 ≡ 4 (mod 29)` and
`17*1001 ≡ 7 (mod 45)`. -/
def Aryabhata32_33_Kuttaka : Prop :=
  (∀ a₁ a₂ r₁ r₂ : ℤ, (∃ u v : ℤ, u * a₁ + v * a₂ = 1) →
    ∃ N q₁ q₂ : ℤ, N = a₁ * q₁ + r₁ ∧ N = a₂ * q₂ + r₂) ∧
  ((8 * 1001) % 29 = (4 : ℕ) ∧ (17 * 1001) % 45 = (7 : ℕ))

theorem Aryabhata32_33_Kuttaka_true : Aryabhata32_33_Kuttaka := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rintro a₁ a₂ r₁ r₂ ⟨u, v, huv⟩
  refine ⟨r₁ + (r₂ - r₁) * u * a₁, (r₂ - r₁) * u, (r₁ - r₂) * v, by ring, ?_⟩
  linear_combination (r₂ - r₁) * huv

/-! ## 2. Brahmagupta, *Brāhmasphuṭasiddhānta* (628 CE, Ch. 12 & 18) -/

/-- **brahmagupta-bss-12-17** (BSS 12.17). Arithmetic progression last term and sum. -/
def Brahmagupta12_17_ArithProg : Prop :=
  ∀ (a d : ℚ) (n : ℕ),
    let l := a + ((n : ℚ) - 1) * d
    (∑ k ∈ Finset.range n, (a + (k : ℚ) * d)) = ((a + l) / 2) * (n : ℚ)

theorem Brahmagupta12_17_ArithProg_true : Brahmagupta12_17_ArithProg := by
  intro a d n
  dsimp only
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **brahmagupta-bss-12-18** (BSS 12.18). Number of terms of an arithmetic progression. -/
def Brahmagupta12_18_ArithProgTerms : Prop :=
  ∀ a d n S : ℝ, 0 < d → 0 < 2 * d * n + (2 * a - d) →
    S = n * (2 * a + (n - 1) * d) / 2 →
    (Real.sqrt (8 * d * S + (2 * a - d) ^ 2) - (2 * a - d)) / (2 * d) = n

theorem Brahmagupta12_18_ArithProgTerms_true : Brahmagupta12_18_ArithProgTerms := by
  intro a d n S hd hpos hS
  have hd0 : d ≠ 0 := by linarith
  have hdisc : 8 * d * S + (2 * a - d) ^ 2 = (2 * d * n + (2 * a - d)) ^ 2 := by
    rw [hS]; ring
  rw [hdisc, Real.sqrt_sq (le_of_lt hpos)]
  field_simp
  ring

/-- **brahmagupta-bss-12-19** (BSS 12.19). Sum of triangular numbers equals `T_n * (n + 2) / 3`. -/
def Brahmagupta12_19_TriangularSum : Prop :=
  ∀ n : ℕ,
    (∑ k ∈ Finset.range n, ((k + 1) * (k + 2) / 2 : ℚ)) =
      ((n : ℚ) * (n + 1) / 2) * (n + 2) / 3

theorem Brahmagupta12_19_TriangularSum_true : Brahmagupta12_19_TriangularSum := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **brahmagupta-bss-12-20** (BSS 12.20). Sums of squares (`T_n * (2n + 1) / 3`) and cubes
(`T_n ^ 2`). -/
def Brahmagupta12_20_SquaresCubes : Prop :=
  ∀ n : ℕ,
    let T : ℚ := (n : ℚ) * (n + 1) / 2
    (∑ k ∈ Finset.range n, ((k + 1 : ℚ) ^ 2)) = T * (2 * n + 1) / 3 ∧
    (∑ k ∈ Finset.range n, ((k + 1 : ℚ) ^ 3)) = T ^ 2

theorem Brahmagupta12_20_SquaresCubes_true : Brahmagupta12_20_SquaresCubes := by
  intro n
  dsimp only
  have h := Aryabhata22_SquaresCubesSum_true n
  constructor <;> linarith

/-- **brahmagupta-bss-12-21** (BSS 12.21). Brahmagupta's cyclic quadrilateral area theorem:
given sides `a, b, c, d`, diagonal `e`, and opposite angles `α` and `π - α` satisfying the law
of cosines on both triangles, the area `A = (1/2)ab sin α + (1/2)cd sin(π - α)` satisfies
`A^2 = (s - a)(s - b)(s - c)(s - d)` where `s = (a + b + c + d) / 2`. -/
def Brahmagupta12_21_CyclicQuadArea : Prop :=
  ∀ a b c d e α : ℝ,
    e ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos α →
    e ^ 2 = c ^ 2 + d ^ 2 - 2 * c * d * Real.cos (Real.pi - α) →
    let s := (a + b + c + d) / 2
    let A := (1 / 2) * a * b * Real.sin α + (1 / 2) * c * d * Real.sin (Real.pi - α)
    A ^ 2 = (s - a) * (s - b) * (s - c) * (s - d)

theorem Brahmagupta12_21_CyclicQuadArea_true : Brahmagupta12_21_CyclicQuadArea := by
  intro a b c d e α h1 h2
  dsimp only
  rw [Real.cos_pi_sub] at h2
  rw [Real.sin_pi_sub]
  have hcos : 2 * (a * b + c * d) * Real.cos α = a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 := by linarith
  have htrig : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hA : (1 / 2 * a * b * Real.sin α + 1 / 2 * c * d * Real.sin α) ^ 2 =
      (a * b + c * d) ^ 2 / 4 * Real.sin α ^ 2 := by ring
  rw [hA]
  linear_combination
    (a * b + c * d) ^ 2 / 4 * htrig - (1 / 16 : ℝ) * (2 * (a * b + c * d) * Real.cos α +
      (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2)) * hcos

/-- **brahmagupta-bss-12-22** (BSS 12.22). Base segments (`āvādhā`) and altitude of a triangle
from its three sides `a, b, c`. -/
def Brahmagupta12_22_TriangleSegments : Prop :=
  ∀ a b c p q h2 : ℚ, c ≠ 0 →
    ((p + q = c ∧ a ^ 2 - p ^ 2 = h2 ∧ b ^ 2 - q ^ 2 = h2) ↔
    (p = (c + (a ^ 2 - b ^ 2) / c) / 2 ∧
     q = (c - (a ^ 2 - b ^ 2) / c) / 2 ∧
     h2 = a ^ 2 - p ^ 2))

theorem Brahmagupta12_22_TriangleSegments_true : Brahmagupta12_22_TriangleSegments := by
  intro a b c p q h2 hc
  constructor
  · rintro ⟨hsum, ha, hb⟩
    have hq : q = c - p := by linarith
    rw [hq] at hb
    have hlin : 2 * c * p = c ^ 2 + a ^ 2 - b ^ 2 := by
      have : 2 * c * p - (c ^ 2 + a ^ 2 - b ^ 2) = (b ^ 2 - (c - p) ^ 2) - (a ^ 2 - p ^ 2) := by
        ring
      linarith
    have hp : p = (c + (a ^ 2 - b ^ 2) / c) / 2 := by field_simp; linarith
    refine ⟨hp, ?_, ha.symm⟩
    rw [hq, hp]; field_simp; ring
  · rintro ⟨hp, hq, hh⟩
    rw [hp] at hh
    rw [hp, hq]
    refine ⟨by field_simp; ring, hh.symm, ?_⟩
    rw [hh]; field_simp; ring

/-- **brahmagupta-bss-12-24** (BSS 12.24). Pythagorean theorem in all three solved forms. -/
def Brahmagupta12_24_Pythagoras : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 2 + b ^ 2 = c ^ 2 →
    Real.sqrt (c ^ 2 - b ^ 2) = a ∧
    Real.sqrt (c ^ 2 - a ^ 2) = b ∧
    Real.sqrt (a ^ 2 + b ^ 2) = c

theorem Brahmagupta12_24_Pythagoras_true : Brahmagupta12_24_Pythagoras := by
  intro a b c ha hb hc hpy
  refine ⟨?_, ?_, ?_⟩
  · rw [show c ^ 2 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq ha]
  · rw [show c ^ 2 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]
  · rw [hpy, Real.sqrt_sq hc]

/-- **brahmagupta-bss-12-27** (BSS 12.27). Triangle circumradius `R = a * b / (2 * h_c)` and
circumdiameter `D = 2 * R = a * b / h_c` from the extended law of sines. -/
def Brahmagupta12_27_Circumdiameter : Prop :=
  ∀ a b c h_c R sinC : ℝ, 0 < c → 0 < h_c → 0 < sinC →
    c = 2 * R * sinC → c * h_c = a * b * sinC →
    R = a * b / (2 * h_c) ∧ 2 * R = a * b / h_c

theorem Brahmagupta12_27_Circumdiameter_true : Brahmagupta12_27_Circumdiameter := by
  intro a b c h_c R sinC _ hh hsin hlaw harea
  have hh0 : h_c ≠ 0 := by linarith
  have hs0 : sinC ≠ 0 := by linarith
  have h1 : 2 * R * h_c * sinC = a * b * sinC := by
    calc 2 * R * h_c * sinC = (2 * R * sinC) * h_c := by ring
      _ = c * h_c := by rw [← hlaw]
      _ = a * b * sinC := harea
  have h2 : 2 * R * h_c = a * b := mul_right_cancel₀ hs0 h1
  refine ⟨?_, ?_⟩
  · field_simp; linarith
  · field_simp; linarith

/-- **brahmagupta-bss-12-28** (BSS 12.28). Brahmagupta's cyclic quadrilateral diagonal formulas
from Ptolemy's first (`p*q = a*c + b*d`) and second (`p/q = (a*d + b*c)/(a*b + c*d)`) relations. -/
def Brahmagupta12_28_CyclicQuadDiagonals : Prop :=
  ∀ a b c d p q : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < p → 0 < q →
    p * q = a * c + b * d →
    p * (a * b + c * d) = q * (a * d + b * c) →
    p = Real.sqrt ((a * c + b * d) * (a * d + b * c) / (a * b + c * d)) ∧
    q = Real.sqrt ((a * c + b * d) * (a * b + c * d) / (a * d + b * c))

theorem Brahmagupta12_28_CyclicQuadDiagonals_true : Brahmagupta12_28_CyclicQuadDiagonals := by
  intro a b c d p q ha hb hc hd hp hq hpt hrat
  have habcd : a * b + c * d ≠ 0 := by positivity
  have hadbc : a * d + b * c ≠ 0 := by positivity
  have hp_num : (a * c + b * d) * (a * d + b * c) = p ^ 2 * (a * b + c * d) := by
    calc (a * c + b * d) * (a * d + b * c)
        = p * q * (a * d + b * c) := by rw [hpt]
      _ = p * (q * (a * d + b * c)) := by ring
      _ = p * (p * (a * b + c * d)) := by rw [← hrat]
      _ = p ^ 2 * (a * b + c * d) := by ring
  have hq_num : (a * c + b * d) * (a * b + c * d) = q ^ 2 * (a * d + b * c) := by
    calc (a * c + b * d) * (a * b + c * d)
        = p * q * (a * b + c * d) := by rw [hpt]
      _ = q * (p * (a * b + c * d)) := by ring
      _ = q * (q * (a * d + b * c)) := by rw [hrat]
      _ = q ^ 2 * (a * d + b * c) := by ring
  have hp2 : (a * c + b * d) * (a * d + b * c) / (a * b + c * d) = p ^ 2 := by
    rw [hp_num]; field_simp
  have hq2 : (a * c + b * d) * (a * b + c * d) / (a * d + b * c) = q ^ 2 := by
    rw [hq_num]; field_simp
  rw [hp2, hq2, Real.sqrt_sq (le_of_lt hp), Real.sqrt_sq (le_of_lt hq)]
  exact ⟨rfl, rfl⟩

/-- **brahmagupta-bss-12-33** (BSS 12.33). Rational isosceles triangle & Pythagorean triple
parametrization `(m^2 - n^2, 2*m*n, m^2 + n^2)`. -/
def Brahmagupta12_33_PythagoreanTriples : Prop :=
  ∀ m n : ℚ, (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2

theorem Brahmagupta12_33_PythagoreanTriples_true : Brahmagupta12_33_PythagoreanTriples := by
  intro m n; ring

/-- **brahmagupta-bss-12-35** (BSS 12.35). Rational right triangle from leg `a` and nonzero
parameter `k`. -/
def Brahmagupta12_35_RightTriangleParam : Prop :=
  ∀ a k : ℚ, k ≠ 0 →
    a ^ 2 + ((a ^ 2 / k - k) / 2) ^ 2 = ((a ^ 2 / k + k) / 2) ^ 2

theorem Brahmagupta12_35_RightTriangleParam_true : Brahmagupta12_35_RightTriangleParam := by
  intro a k hk
  field_simp
  ring

/-- **brahmagupta-bss-12-38** (BSS 12.38). Brahmagupta's construction of rational cyclic
quadrilaterals from two Pythagorean triples `(a₁, b₁, c₁)` and `(a₂, b₂, c₂)` satisfies both
his diagonal formulas and his area formula identically. -/
def Brahmagupta12_38_RationalCyclicQuad : Prop :=
  ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℚ,
    a₁ ^ 2 + b₁ ^ 2 = c₁ ^ 2 → a₂ ^ 2 + b₂ ^ 2 = c₂ ^ 2 →
    let a := a₁ * c₂
    let b := b₂ * c₁
    let c := b₁ * c₂
    let d := a₂ * c₁
    let p := a₁ * b₂ + b₁ * a₂
    let q := a₁ * a₂ + b₁ * b₂
    let s := (a + b + c + d) / 2
    p ^ 2 * (a * d + b * c) = (a * c + b * d) * (a * b + c * d) ∧
    q ^ 2 * (a * b + c * d) = (a * c + b * d) * (a * d + b * c) ∧
    (p * q / 2) ^ 2 = (s - a) * (s - b) * (s - c) * (s - d)

theorem Brahmagupta12_38_RationalCyclicQuad_true : Brahmagupta12_38_RationalCyclicQuad := by
  intro a₁ b₁ c₁ a₂ b₂ c₂ h1 h2
  dsimp only
  set a := a₁ * c₂
  set b := b₂ * c₁
  set c := b₁ * c₂
  set d := a₂ * c₁
  set p := a₁ * b₂ + b₁ * a₂
  set q := a₁ * a₂ + b₁ * b₂
  have hacbd : a * c + b * d = p * q := by
    change a₁ * c₂ * (b₁ * c₂) + b₂ * c₁ * (a₂ * c₁) = (a₁ * b₂ + b₁ * a₂) * (a₁ * a₂ + b₁ * b₂)
    linear_combination -a₁ * b₁ * h2 - a₂ * b₂ * h1
  have hadbc : a * d + b * c = q * c₁ * c₂ := by
    change a₁ * c₂ * (a₂ * c₁) + b₂ * c₁ * (b₁ * c₂) = (a₁ * a₂ + b₁ * b₂) * c₁ * c₂
    ring
  have habcd : a * b + c * d = p * c₁ * c₂ := by
    change a₁ * c₂ * (b₂ * c₁) + b₁ * c₂ * (a₂ * c₁) = (a₁ * b₂ + b₁ * a₂) * c₁ * c₂
    ring
  have hS : a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2 := by
    change (a₁ * c₂) ^ 2 + (b₁ * c₂) ^ 2 = (b₂ * c₁) ^ 2 + (a₂ * c₁) ^ 2
    linear_combination c₂ ^ 2 * h1 - c₁ ^ 2 * h2
  refine ⟨?_, ?_, ?_⟩
  · rw [hacbd, hadbc, habcd]; ring
  · rw [hacbd, hadbc, habcd]; ring
  · have hA1 : (-a + b + c + d) * (a + b - c + d) = 2 * (p * q) := by
      linear_combination -hS + 2 * hacbd
    have hA2 : (a - b + c + d) * (a + b + c - d) = 2 * (p * q) := by
      linear_combination hS + 2 * hacbd
    have hprod :
        ((a + b + c + d) / 2 - a) * ((a + b + c + d) / 2 - b) *
        ((a + b + c + d) / 2 - c) * ((a + b + c + d) / 2 - d) =
        ((-a + b + c + d) * (a + b - c + d)) * ((a - b + c + d) * (a + b + c - d)) / 16 := by
      ring
    rw [hprod, hA1, hA2]
    ring

/-- **brahmagupta-bss-12-40** (BSS 12.40 — FALSE). Claim that the exact circumference of a circle
of diameter `d` is `√(10 * d^2)` (i.e. `π = √10`). -/
def Brahmagupta12_40_SqrtTenPi : Prop :=
  ∀ d : ℝ, 0 < d → Real.pi * d = Real.sqrt (10 * d ^ 2)

theorem Brahmagupta12_40_SqrtTenPi_false : ¬ Brahmagupta12_40_SqrtTenPi := by
  intro h
  have h1 := h 1 (by norm_num)
  simp only [mul_one, one_pow] at h1
  have hsq : Real.pi ^ 2 = 10 := by
    rw [h1]
    exact Real.sq_sqrt (by norm_num)
  have hhi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpos : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- **brahmagupta-bss-12-44-46** (BSS 12.44–46). Exact pyramid volume `(1/3) * B * h` and
rectangular frustum volume `V_prac + (V_autra - V_prac) / 3`. -/
def Brahmagupta12_44_46_FrustumVolume : Prop :=
  ∀ a₁ b₁ a₂ b₂ h : ℚ,
    let Vprac := ((a₁ + a₂) / 2) * ((b₁ + b₂) / 2) * h
    let Vautra := ((a₁ * b₁ + a₂ * b₂) / 2) * h
    Vprac + (Vautra - Vprac) / 3 =
      (h / 6) * (2 * a₁ * b₁ + 2 * a₂ * b₂ + a₁ * b₂ + a₂ * b₁)

theorem Brahmagupta12_44_46_FrustumVolume_true : Brahmagupta12_44_46_FrustumVolume := by
  intro a₁ b₁ a₂ b₂ h
  dsimp only
  ring

/-- **brahmagupta-bss-18-30-33** (BSS 18.30–33). Rules of zero and signed-number arithmetic for
addition, subtraction, and multiplication. -/
def Brahmagupta18_30_33_ZeroSignArith : Prop :=
  (∀ x : ℤ, x + 0 = x ∧ x + (-x) = 0 ∧ x - 0 = x ∧ x * 0 = 0) ∧
  (∀ x y : ℤ, 0 < x → 0 < y →
    0 < x * y ∧ 0 < (-x) * (-y) ∧ x * (-y) < 0 ∧ (-x) * y < 0)

theorem Brahmagupta18_30_33_ZeroSignArith_true : Brahmagupta18_30_33_ZeroSignArith := by
  refine ⟨fun x => ⟨add_zero x, add_neg_cancel x, sub_zero x, mul_zero x⟩, ?_⟩
  intro x y hx hy
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- **brahmagupta-bss-18-34** (BSS 18.34 — FALSE). Claim that `0 / 0 = 0` as a unique inverse to
multiplication (`q = 0` is the unique solution to `0 * q = 0`). -/
def Brahmagupta18_34_ZeroDivZero : Prop :=
  ∃! q : ℚ, (0 : ℚ) * q = 0

theorem Brahmagupta18_34_ZeroDivZero_false : ¬ Brahmagupta18_34_ZeroDivZero := by
  rintro ⟨q, _, huniq⟩
  have h0 : (0 : ℚ) = q := huniq 0 (by norm_num)
  have h1 : (1 : ℚ) = q := huniq 1 (by norm_num)
  linarith

/-- **brahmagupta-bss-18-44** (BSS 18.44). Brahmagupta's general quadratic formula
`x = (√(4*a*c + b^2) - b) / (2*a)` solves `a*x^2 + b*x = c`. -/
def Brahmagupta18_44_QuadraticFormula : Prop :=
  ∀ a b c : ℝ, a ≠ 0 → 0 ≤ 4 * a * c + b ^ 2 →
    let x := (Real.sqrt (4 * a * c + b ^ 2) - b) / (2 * a)
    a * x ^ 2 + b * x = c

theorem Brahmagupta18_44_QuadraticFormula_true : Brahmagupta18_44_QuadraticFormula := by
  intro a b c ha hdisc
  dsimp only
  have hsq : (Real.sqrt (4 * a * c + b ^ 2)) ^ 2 = 4 * a * c + b ^ 2 := Real.sq_sqrt hdisc
  have h1 : a * ((Real.sqrt (4 * a * c + b ^ 2) - b) / (2 * a)) ^ 2 +
      b * ((Real.sqrt (4 * a * c + b ^ 2) - b) / (2 * a)) =
      ((Real.sqrt (4 * a * c + b ^ 2)) ^ 2 - b ^ 2) / (4 * a) := by
    field_simp; ring
  rw [h1, hsq]
  field_simp
  ring

/-- **brahmagupta-bss-18-64-65** (BSS 18.64–65). Brahmagupta's *bhāvanā* composition identity
`(y₁^2 - N*x₁^2)*(y₂^2 - N*x₂^2) = (y₁*y₂ + N*x₁*x₂)^2 - N*(x₁*y₂ + x₂*y₁)^2`, and unit-additive
rational reduction when `k₁ = k₂ = k ≠ 0`. -/
def Brahmagupta18_64_65_Bhavana : Prop :=
  (∀ N x₁ y₁ x₂ y₂ : ℤ,
    (y₁ ^ 2 - N * x₁ ^ 2) * (y₂ ^ 2 - N * x₂ ^ 2) =
      (y₁ * y₂ + N * x₁ * x₂) ^ 2 - N * (x₁ * y₂ + x₂ * y₁) ^ 2) ∧
  (∀ N x₁ y₁ x₂ y₂ k : ℚ, k ≠ 0 →
    N * x₁ ^ 2 + k = y₁ ^ 2 → N * x₂ ^ 2 + k = y₂ ^ 2 →
    N * ((x₁ * y₂ + x₂ * y₁) / k) ^ 2 + 1 = ((y₁ * y₂ + N * x₁ * x₂) / k) ^ 2)

theorem Brahmagupta18_64_65_Bhavana_true : Brahmagupta18_64_65_Bhavana := by
  constructor
  · intro N x₁ y₁ x₂ y₂; ring
  · intro N x₁ y₁ x₂ y₂ k hk h1 h2
    have hid : (y₁ ^ 2 - N * x₁ ^ 2) * (y₂ ^ 2 - N * x₂ ^ 2) =
        (y₁ * y₂ + N * x₁ * x₂) ^ 2 - N * (x₁ * y₂ + x₂ * y₁) ^ 2 := by ring
    have hk1 : y₁ ^ 2 - N * x₁ ^ 2 = k := by linarith
    have hk2 : y₂ ^ 2 - N * x₂ ^ 2 = k := by linarith
    rw [hk1, hk2] at hid
    field_simp
    linarith

/-- **brahmagupta-bss-18-67-68** (BSS 18.67–68). Brahmagupta's auxiliary reductions from
`N*x^2 + 4 = y^2` and `N*x^2 - 4 = y^2` to unit Pell solutions `N*x'^2 + 1 = y'^2`. -/
def Brahmagupta18_67_68_FourToOne : Prop :=
  (∀ N x y : ℚ, N * x ^ 2 + 4 = y ^ 2 →
    N * (x * (y ^ 2 - 1) / 2) ^ 2 + 1 = (y * (y ^ 2 - 3) / 2) ^ 2) ∧
  (∀ N x y : ℚ, N * x ^ 2 - 4 = y ^ 2 →
    let H := (y ^ 2 + 3) * (y ^ 2 + 1) / 2
    N * (H * x * y) ^ 2 + 1 = ((H - 1) * (y ^ 2 + 2)) ^ 2)

theorem Brahmagupta18_67_68_FourToOne_true : Brahmagupta18_67_68_FourToOne := by
  constructor
  · intro N x y h
    have hNx : N * x ^ 2 = y ^ 2 - 4 := by linarith
    have hfac : N * (x * (y ^ 2 - 1) / 2) ^ 2 = (N * x ^ 2) * ((y ^ 2 - 1) ^ 2 / 4) := by ring
    rw [hfac, hNx]
    ring
  · intro N x y h
    dsimp only
    have hNx : N * x ^ 2 = y ^ 2 + 4 := by linarith
    have hfac : N * ((y ^ 2 + 3) * (y ^ 2 + 1) / 2 * x * y) ^ 2 =
        (N * x ^ 2) * (((y ^ 2 + 3) * (y ^ 2 + 1) / 2) ^ 2 * y ^ 2) := by ring
    rw [hfac, hNx]
    ring

/-- **brahmagupta-bss-18-71-81** (BSS 18.71 & 18.81). Parametric solution of `a*x + 1 = u^2` and
`b*x + 1 = v^2`, and Brahmagupta's worked challenge `a = 17, b = 13 => x = 15, u = 16, v = 14`. -/
def Brahmagupta18_71_81_TwoSquares : Prop :=
  (∀ a b : ℚ, a ≠ b →
    let x := 8 * (a + b) / (a - b) ^ 2
    a * x + 1 = ((3 * a + b) / (a - b)) ^ 2 ∧
    b * x + 1 = ((3 * b + a) / (a - b)) ^ 2) ∧
  (17 * 15 + 1 = (16 : ℕ) ^ 2 ∧ 13 * 15 + 1 = (14 : ℕ) ^ 2)

theorem Brahmagupta18_71_81_TwoSquares_true : Brahmagupta18_71_81_TwoSquares := by
  refine ⟨fun a b hab => ?_, by norm_num, by norm_num⟩
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  dsimp only
  exact ⟨by field_simp; ring, by field_simp; ring⟩

/-- **brahmagupta-bss-18-72-83** (BSS 18.72 & 18.83). Brahmagupta's parametric rule solving
`x + y = u^2`, `x - y = v^2`, `x * y + 1 = w^2`, plus Pṛthūdaka's integer instance `(40, 24)`. -/
def Brahmagupta18_72_83_ThreeSquares : Prop :=
  (∀ a b : ℚ, b ≠ 0 →
    let x := 2 * a ^ 2 * (a ^ 2 + b ^ 2) / b ^ 4
    let y := 2 * a ^ 2 * (a ^ 2 - b ^ 2) / b ^ 4
    x + y = (2 * a ^ 2 / b ^ 2) ^ 2 ∧
    x - y = (2 * a / b) ^ 2 ∧
    x * y + 1 = ((2 * a ^ 4 - b ^ 4) / b ^ 4) ^ 2) ∧
  (40 + 24 = (8 : ℕ) ^ 2 ∧ 40 - 24 = (4 : ℕ) ^ 2 ∧ 40 * 24 + 1 = (31 : ℕ) ^ 2)

theorem Brahmagupta18_72_83_ThreeSquares_true : Brahmagupta18_72_83_ThreeSquares := by
  refine ⟨fun a b hb => ?_, by norm_num, by norm_num, by norm_num⟩
  dsimp only
  exact ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- **brahmagupta-bss-18-75** (BSS 18.75). Brahmagupta's Pell equation solutions for `N = 92`
(`92 * 120^2 + 1 = 1151^2`) and `N = 83` (`83 * 9^2 + 1 = 82^2`). -/
def Brahmagupta18_75_Pell92_83 : Prop :=
  (92 : ℤ) * 120 ^ 2 + 1 = 1151 ^ 2 ∧
  (83 : ℤ) * 9 ^ 2 + 1 = 82 ^ 2

theorem Brahmagupta18_75_Pell92_83_true : Brahmagupta18_75_Pell92_83 := by
  unfold Brahmagupta18_75_Pell92_83
  norm_num

/-! ## 3. Bhāskara II, *Bījagaṇita* (1150 CE) -/

/-- **bhaskara-bijaganita-13** (BG 13). Every positive real has two opposite square roots, while
no negative real has a real square root. -/
def BhaskaraBG13_NegNoRealSqrt : Prop :=
  ∀ a : ℝ, 0 < a →
    ((Real.sqrt a) ^ 2 = a ∧ (-Real.sqrt a) ^ 2 = a ∧ Real.sqrt a ≠ -Real.sqrt a) ∧
    (¬ ∃ x : ℝ, x ^ 2 = -a)

theorem BhaskaraBG13_NegNoRealSqrt_true : BhaskaraBG13_NegNoRealSqrt := by
  intro a ha
  have hpos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  refine ⟨⟨Real.sq_sqrt (le_of_lt ha), ?_, by linarith⟩, ?_⟩
  · rw [neg_sq, Real.sq_sqrt (le_of_lt ha)]
  · rintro ⟨x, hx⟩
    have hnn : 0 ≤ x ^ 2 := sq_nonneg x
    linarith

/-- **bhaskara-bijaganita-50-60** (BG 50–52, 60). Divisibility obstruction for `a*x + c = b*y`
(`d | a, d | b, ¬ d | c => no integer solution`) and worked example `221*5 + 65 = 195*6`. -/
def BhaskaraBG50_60_Kuttaka : Prop :=
  (∀ a b c d : ℤ, d ∣ a → d ∣ b → ¬ d ∣ c → ¬ ∃ x y : ℤ, a * x + c = b * y) ∧
  ((221 : ℤ) * 5 + 65 = 195 * 6)

theorem BhaskaraBG50_60_Kuttaka_true : BhaskaraBG50_60_Kuttaka := by
  refine ⟨?_, by norm_num⟩
  rintro a b c d ⟨qa, rfl⟩ ⟨qb, rfl⟩ hnd ⟨x, y, hxy⟩
  apply hnd
  refine ⟨qb * y - qa * x, ?_⟩
  linarith

/-- **bhaskara-bijaganita-71** (BG 71). Both additive (`samāsabhāvanā`) and subtractive
(`antarabhāvanā`) composition identities for `N*x^2 + k = y^2`. -/
def BhaskaraBG71_BhavanaBothSigns : Prop :=
  ∀ N x₁ y₁ k₁ x₂ y₂ k₂ : ℤ,
    N * x₁ ^ 2 + k₁ = y₁ ^ 2 → N * x₂ ^ 2 + k₂ = y₂ ^ 2 →
    N * (x₁ * y₂ + x₂ * y₁) ^ 2 + k₁ * k₂ = (N * x₁ * x₂ + y₁ * y₂) ^ 2 ∧
    N * (x₁ * y₂ - x₂ * y₁) ^ 2 + k₁ * k₂ = (y₁ * y₂ - N * x₁ * x₂) ^ 2

theorem BhaskaraBG71_BhavanaBothSigns_true : BhaskaraBG71_BhavanaBothSigns := by
  intro N x₁ y₁ k₁ x₂ y₂ k₂ h1 h2
  have hk1 : y₁ ^ 2 - N * x₁ ^ 2 = k₁ := by linarith
  have hk2 : y₂ ^ 2 - N * x₂ ^ 2 = k₂ := by linarith
  constructor
  · have hpos : (y₁ ^ 2 - N * x₁ ^ 2) * (y₂ ^ 2 - N * x₂ ^ 2) =
        (N * x₁ * x₂ + y₁ * y₂) ^ 2 - N * (x₁ * y₂ + x₂ * y₁) ^ 2 := by ring
    rw [hk1, hk2] at hpos
    linarith
  · have hneg : (y₁ ^ 2 - N * x₁ ^ 2) * (y₂ ^ 2 - N * x₂ ^ 2) =
        (y₁ * y₂ - N * x₁ * x₂) ^ 2 - N * (x₁ * y₂ - x₂ * y₁) ^ 2 := by ring
    rw [hk1, hk2] at hneg
    linarith

/-- **bhaskara-bijaganita-74** (BG 74). Pell solutions for `N = 8` and `N = 11`. -/
def BhaskaraBG74_Pell8_11 : Prop :=
  (8 : ℤ) * 1 ^ 2 + 1 = 3 ^ 2 ∧
  (8 : ℤ) * 6 ^ 2 + 1 = 17 ^ 2 ∧
  (11 : ℤ) * 3 ^ 2 + 1 = 10 ^ 2

theorem BhaskaraBG74_Pell8_11_true : BhaskaraBG74_Pell8_11 := by
  unfold BhaskaraBG74_Pell8_11
  norm_num

/-- **bhaskara-bijaganita-75-cakravala** (BG 75). The *cakravāla* step identity (over `ℚ`) and
exact integer divisibility theorem (`k | (a*m + b)` and `gcd(a, k) = 1` imply `k | (b*m + N*a)`
and `k | (m^2 - N)`). -/
def BhaskaraBG75_CakravalaStep : Prop :=
  (∀ N a b k m : ℚ, k ≠ 0 → N * a ^ 2 + k = b ^ 2 →
    N * ((a * m + b) / k) ^ 2 + (m ^ 2 - N) / k = ((b * m + N * a) / k) ^ 2) ∧
  (∀ N a b k m : ℤ, N * a ^ 2 + k = b ^ 2 →
    (∃ u v : ℤ, u * a + v * k = 1) →
    k ∣ (a * m + b) →
    k ∣ (b * m + N * a) ∧ k ∣ (m ^ 2 - N))

theorem BhaskaraBG75_CakravalaStep_true : BhaskaraBG75_CakravalaStep := by
  constructor
  · intro N a b k m hk h
    have hk_eq : k = b ^ 2 - N * a ^ 2 := by linarith
    have hnum : N * (a * m + b) ^ 2 + (m ^ 2 - N) * k = (b * m + N * a) ^ 2 := by
      rw [hk_eq]; ring
    field_simp
    linarith
  · rintro N a b k m h ⟨u, v, huv⟩ ⟨q, hq⟩
    have hdiff : b ^ 2 - N * a ^ 2 = k := by linarith
    constructor
    · refine ⟨u * (b * q - 1) + v * (b * m + N * a), ?_⟩
      calc b * m + N * a
          = (u * a + v * k) * (b * m + N * a) := by rw [huv, one_mul]
        _ = u * (b * (a * m + b) - (b ^ 2 - N * a ^ 2)) + v * k * (b * m + N * a) := by ring
        _ = u * (b * (k * q) - k) + v * k * (b * m + N * a) := by rw [hq, hdiff]
        _ = k * (u * (b * q - 1) + v * (b * m + N * a)) := by ring
    · refine ⟨u ^ 2 * (q * (a * m - b) + 1) + (2 * u * v * a + v ^ 2 * k) * (m ^ 2 - N), ?_⟩
      have huv2 : u ^ 2 * a ^ 2 + k * (2 * u * v * a + v ^ 2 * k) = 1 := by
        calc u ^ 2 * a ^ 2 + k * (2 * u * v * a + v ^ 2 * k)
            = (u * a + v * k) ^ 2 := by ring
          _ = 1 := by rw [huv]; norm_num
      calc m ^ 2 - N
          = (u ^ 2 * a ^ 2 + k * (2 * u * v * a + v ^ 2 * k)) * (m ^ 2 - N) := by
            rw [huv2, one_mul]
        _ = u ^ 2 * ((a * m + b) * (a * m - b) + (b ^ 2 - N * a ^ 2)) +
            k * (2 * u * v * a + v ^ 2 * k) * (m ^ 2 - N) := by ring
        _ = u ^ 2 * ((k * q) * (a * m - b) + k) +
            k * (2 * u * v * a + v ^ 2 * k) * (m ^ 2 - N) := by rw [hq, hdiff]
        _ = k * (u ^ 2 * (q * (a * m - b) + 1) + (2 * u * v * a + v ^ 2 * k) * (m ^ 2 - N)) := by
            ring

/-- **bhaskara-bijaganita-76-pell-67** (BG 76a). Full *cakravāla* chain for `N = 67` culminating
in `48842^2 - 67 * 5967^2 = 1`. -/
def BhaskaraBG76a_Pell67 : Prop :=
  (67 : ℤ) * 1 ^ 2 - 3 = 8 ^ 2 ∧
  (67 : ℤ) * 5 ^ 2 + 6 = 41 ^ 2 ∧
  (67 : ℤ) * 11 ^ 2 - 7 = 90 ^ 2 ∧
  (67 : ℤ) * 27 ^ 2 - 2 = 221 ^ 2 ∧
  (48842 : ℤ) ^ 2 - 67 * 5967 ^ 2 = 1

theorem BhaskaraBG76a_Pell67_true : BhaskaraBG76a_Pell67 := by
  unfold BhaskaraBG76a_Pell67
  norm_num

/-- **bhaskara-bijaganita-76-pell-61** (BG 76b). Full *cakravāla* + *bhāvanā* chain for `N = 61`
culminating in Bhāskara II's famous solution `1766319049^2 - 61 * 226153980^2 = 1`. -/
def BhaskaraBG76b_Pell61 : Prop :=
  (61 : ℤ) * 1 ^ 2 + 3 = 8 ^ 2 ∧
  (61 : ℤ) * 5 ^ 2 - 4 = 39 ^ 2 ∧
  (61 : ℤ) * 3805 ^ 2 - 1 = 29718 ^ 2 ∧
  (1766319049 : ℤ) ^ 2 - 61 * 226153980 ^ 2 = 1

theorem BhaskaraBG76b_Pell61_true : BhaskaraBG76b_Pell61 := by
  unfold BhaskaraBG76b_Pell61
  norm_num

/-- **bhaskara-bijaganita-78-79** (BG 78–79). Negative Pell equation `N * x^2 - 1 = y^2`:
exact rational equivalence with `N` being a sum of two rational squares, plus `N = 13`
(`(1/3, 2/3)` and `(5, 18)`) and `N = 8` (rational `(1/2, 1)` but no integer solution). -/
def BhaskaraBG78_79_NegativePell : Prop :=
  (∀ N : ℚ, (∃ x y : ℚ, x ≠ 0 ∧ N * x ^ 2 - 1 = y ^ 2) ↔
    (∃ a b : ℚ, a ≠ 0 ∧ N = a ^ 2 + b ^ 2)) ∧
  ((13 : ℚ) * (1 / 3) ^ 2 - 1 = (2 / 3) ^ 2 ∧ (13 : ℤ) * 5 ^ 2 - 1 = 18 ^ 2) ∧
  ((8 : ℚ) * (1 / 2) ^ 2 - 1 = 1 ^ 2 ∧ ∀ x y : ℤ, 8 * x ^ 2 - 1 ≠ y ^ 2)

theorem BhaskaraBG78_79_NegativePell_true : BhaskaraBG78_79_NegativePell := by
  refine ⟨fun N => ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, ?_⟩⟩
  · constructor
    · rintro ⟨x, y, hx, hxy⟩
      refine ⟨1 / x, y / x, one_div_ne_zero hx, ?_⟩
      field_simp
      linarith
    · rintro ⟨a, b, ha, hN⟩
      refine ⟨1 / a, b / a, one_div_ne_zero ha, ?_⟩
      rw [hN]
      field_simp
      ring
  · intro x y h
    obtain ⟨q, rfl | rfl⟩ : ∃ q : ℤ, y = 2 * q ∨ y = 2 * q + 1 := ⟨y / 2, by omega⟩
    · have hsq : (2 * q) ^ 2 = 4 * q ^ 2 := by ring
      omega
    · have hsq : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
      omega

/-- **bhaskara-bijaganita-108** (BG 108). Bhāskara's solution `(12500, 10000)` to
`x + y = u^2`, `x - y = v^2`, `x * y = w^3`. -/
def BhaskaraBG108_SumDiffSqProdCube : Prop :=
  (12500 + 10000 = (150 : ℕ) ^ 2) ∧
  (12500 - 10000 = (50 : ℕ) ^ 2) ∧
  (12500 * 10000 = (500 : ℕ) ^ 3)

theorem BhaskaraBG108_SumDiffSqProdCube_true : BhaskaraBG108_SumDiffSqProdCube := by
  unfold BhaskaraBG108_SumDiffSqProdCube
  norm_num

/-- **bhaskara-bijaganita-109** (BG 109). Bhāskara's solution `(625, 1250)` to
`x^3 + y^3 = u^2` and `x^2 + y^2 = v^3`. -/
def BhaskaraBG109_CubesSqSquaresCube : Prop :=
  ((625 : ℕ) ^ 3 + 1250 ^ 3 = 46875 ^ 2) ∧
  ((625 : ℕ) ^ 2 + 1250 ^ 2 = 125 ^ 3)

theorem BhaskaraBG109_CubesSqSquaresCube_true : BhaskaraBG109_CubesSqSquaresCube := by
  unfold BhaskaraBG109_CubesSqSquaresCube
  norm_num

/-- **bhaskara-bijaganita-116** (BG 116). Śrīdhara's rule for completing the square. -/
def BhaskaraBG116_SridharaRule : Prop :=
  ∀ a b x : ℚ, 4 * a * (a * x ^ 2 + b * x) + b ^ 2 = (2 * a * x + b) ^ 2

theorem BhaskaraBG116_SridharaRule_true : BhaskaraBG116_SridharaRule := by
  intro a b x; ring

/-- **bhaskara-bijaganita-122** (BG 122). Cubic equation `x^3 + 12*x = 6*x^2 + 35` has unique real
root `x = 5`. -/
def BhaskaraBG122_Cubic : Prop :=
  ∀ x : ℝ, x ^ 3 + 12 * x = 6 * x ^ 2 + 35 ↔ x = 5

theorem BhaskaraBG122_Cubic_true : BhaskaraBG122_Cubic := by
  intro x
  constructor
  · intro h
    have hpoly : (x - 5) * ((x - 1 / 2) ^ 2 + 27 / 4) = x ^ 3 + 12 * x - (6 * x ^ 2 + 35) := by
      ring
    have hfac : (x - 5) * ((x - 1 / 2) ^ 2 + 27 / 4) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx | hpos
    · linarith
    · nlinarith [sq_nonneg (x - 1 / 2)]
  · rintro rfl; norm_num

/-- **bhaskara-bijaganita-123** (BG 123). Quartic equation `x^4 - 2*(x^2 + 200*x) = 9999` has
exact real solution set `{11, -9}`. -/
def BhaskaraBG123_Quartic : Prop :=
  ∀ x : ℝ, x ^ 4 - 2 * (x ^ 2 + 200 * x) = 9999 ↔ (x = 11 ∨ x = -9)

theorem BhaskaraBG123_Quartic_true : BhaskaraBG123_Quartic := by
  intro x
  constructor
  · intro h
    have hpoly : (x - 11) * (x + 9) * ((x + 1) ^ 2 + 100) =
        x ^ 4 - 2 * (x ^ 2 + 200 * x) - 9999 := by ring
    have hfac : (x - 11) * (x + 9) * ((x + 1) ^ 2 + 100) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hlin | hpos
    · rcases mul_eq_zero.mp hlin with h1 | h2
      · left; linarith
      · right; linarith
    · nlinarith [sq_nonneg (x + 1)]
  · rintro (rfl | rfl) <;> norm_num

/-- **bhaskara-bijaganita-124** (BG 124). Troop-of-monkeys quadratic `(x / 8)^2 + 12 = x` has
two positive roots `x = 16` and `x = 48`. -/
def BhaskaraBG124_MonkeysTwoRoots : Prop :=
  ∀ x : ℚ, (x / 8) ^ 2 + 12 = x ↔ (x = 16 ∨ x = 48)

theorem BhaskaraBG124_MonkeysTwoRoots_true : BhaskaraBG124_MonkeysTwoRoots := by
  intro x
  constructor
  · intro h
    have hpoly : (x - 16) * (x - 48) = 64 * ((x / 8) ^ 2 + 12 - x) := by ring
    have hfac : (x - 16) * (x - 48) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- **bhaskara-bijaganita-128-129** (BG 128–129). Both of Bhāskara II's proofs of the Pythagorean
theorem (the 4-triangle square dissection `2*a*b + (b - a)^2 = a^2 + b^2` and the altitude-segment
similarity proof `a^2/c + b^2/c = c ↔ a^2 + b^2 = c^2`), plus the `(15, 20, 25)` example. -/
def BhaskaraBG128_129_PythagorasProof : Prop :=
  (∀ a b : ℚ, 4 * (a * b / 2) + (b - a) ^ 2 = a ^ 2 + b ^ 2) ∧
  (∀ a b c : ℚ, c ≠ 0 → (a ^ 2 / c + b ^ 2 / c = c ↔ a ^ 2 + b ^ 2 = c ^ 2)) ∧
  ((15 : ℕ) ^ 2 + 20 ^ 2 = 25 ^ 2 ∧ 4 * (15 * 20 / 2) + (20 - 15) ^ 2 = (25 : ℕ) ^ 2)

theorem BhaskaraBG128_129_PythagorasProof_true : BhaskaraBG128_129_PythagorasProof := by
  refine ⟨fun a b => by ring, fun a b c hc => ?_, by norm_num, by norm_num⟩
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- **bhaskara-bijaganita-138** (BG 138). Bhāskara II's hundred-birds linear Diophantine system
verified on three positive solutions `(5, 21, 63, 11)`, `(10, 42, 36, 12)`, `(15, 63, 9, 13)`. -/
def BhaskaraBG138_HundredBirds : Prop :=
  let ok : ℚ → ℚ → ℚ → ℚ → Prop := fun x y z w =>
    x + y + z + w = 100 ∧ (3 / 5) * x + (5 / 7) * y + (7 / 9) * z + 3 * w = 100
  ok 5 21 63 11 ∧ ok 10 42 36 12 ∧ ok 15 63 9 13

theorem BhaskaraBG138_HundredBirds_true : BhaskaraBG138_HundredBirds := by
  unfold BhaskaraBG138_HundredBirds
  dsimp only
  norm_num

/-- **bhaskara-bijaganita-139** (BG 139). Exact solution set of `N % 6 = 5, N % 5 = 4, N % 4 = 3,
N % 3 = 2` is `N % 60 = 59`. -/
def BhaskaraBG139_CRT59 : Prop :=
  ∀ N : ℕ, (N % 6 = 5 ∧ N % 5 = 4 ∧ N % 4 = 3 ∧ N % 3 = 2) ↔ N % 60 = 59

theorem BhaskaraBG139_CRT59_true : BhaskaraBG139_CRT59 := by
  intro N
  omega

/-! ## 4. Bhāskara II, *Līlāvatī* (1150 CE) -/

/-- **bhaskara-lilavati-046-047** (Lil 46–47 — FALSE). Claim that there exists an operation
recovering every rational `x` from `x * 0` (i.e. `(x * 0) / 0 = x` unconditionally). -/
def BhaskaraLil46_ZeroCancel : Prop :=
  ∃ div0 : ℚ → ℚ, ∀ x : ℚ, div0 (x * 0) = x

theorem BhaskaraLil46_ZeroCancel_false : ¬ BhaskaraLil46_ZeroCancel := by
  rintro ⟨div0, h⟩
  have h0 : div0 0 = 0 := by simpa using h 0
  have h1 : div0 0 = 1 := by simpa using h 1
  linarith

/-- **bhaskara-lilavati-050** (Lil 50). Flagship inversion problem uniquely solved by `x = 28`
among nonnegative reals. -/
def BhaskaraLil50_Inversion28 : Prop :=
  ∀ x : ℝ, 0 ≤ x →
    ((Real.sqrt (((((3 * x + (3 / 4) * (3 * x)) / 7) * (2 / 3)) ^ 2) - 52) + 8) / 10 = 2 ↔
      x = 28)

theorem BhaskaraLil50_Inversion28_true : BhaskaraLil50_Inversion28 := by
  intro x hx
  have hsimp : ((3 * x + (3 / 4) * (3 * x)) / 7) * (2 / 3) = x / 2 := by ring
  rw [hsimp]
  constructor
  · intro h
    have hrt : Real.sqrt ((x / 2) ^ 2 - 52) = 12 := by linarith
    have hge : 0 ≤ (x / 2) ^ 2 - 52 := by
      by_contra hlt
      push Not at hlt
      have hz : Real.sqrt ((x / 2) ^ 2 - 52) = 0 := Real.sqrt_eq_zero_of_nonpos (le_of_lt hlt)
      linarith
    have hsq : (x / 2) ^ 2 - 52 = 144 := by
      have := Real.sq_sqrt hge
      rw [hrt] at this
      linarith
    have hprod : (x - 28) * (x + 28) = 4 * ((x / 2) ^ 2 - 196) := by ring
    have hzero : (x - 28) * (x + 28) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · linarith
    · linarith
  · rintro rfl
    have h1 : ((28 / 2 : ℝ) ^ 2 - 52) = 12 ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
    norm_num

/-- **bhaskara-lilavati-112-116** (Lil 112–116). Multiplicative recurrence for binomial
coefficients and Bhāskara's three worked counts (Gāyatrī `64` and `16777216`, 8 doors `255`,
6 tastes `63`). -/
def BhaskaraLil112_116_Binomials : Prop :=
  (∀ n k : ℕ, (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k) ∧
  ((∑ k ∈ Finset.range 7, Nat.choose 6 k) = 64) ∧
  ((2 : ℕ) ^ 24 = 16777216) ∧
  ((∑ k ∈ Finset.range 8, Nat.choose 8 (k + 1)) = 255) ∧
  ((∑ k ∈ Finset.range 6, Nat.choose 6 (k + 1)) = 63)

theorem BhaskaraLil112_116_Binomials_true : BhaskaraLil112_116_Binomials := by
  refine ⟨?_, by decide, by norm_num, by decide, by decide⟩
  intro n
  induction n with
  | zero =>
    intro k
    simp [Nat.choose]
  | succ m ih =>
    intro k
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

/-- **bhaskara-lilavati-117-120** (Lil 117–120). All four series sums at `n = 9` matching
Bhāskara's tables (`45`, `165`, `285`, `2025`). -/
def BhaskaraLil117_120_SeriesTables : Prop :=
  (∑ k ∈ Finset.range 9, (k + 1 : ℕ)) = 45 ∧
  (∑ k ∈ Finset.range 9, ((k + 1) * (k + 2) / 2 : ℕ)) = 165 ∧
  (∑ k ∈ Finset.range 9, (k + 1 : ℕ) ^ 2) = 285 ∧
  (∑ k ∈ Finset.range 9, (k + 1 : ℕ) ^ 3) = 2025

theorem BhaskaraLil117_120_SeriesTables_true : BhaskaraLil117_120_SeriesTables := by
  unfold BhaskaraLil117_120_SeriesTables
  decide

/-- **bhaskara-lilavati-130-131** (Lil 130–132). Exact geometric series sum formula, the 30-day
cowrie doubling problem (`2147483646` cowries = `104857` niṣkas `9` drammas `9` paṇas `2` kākiṇīs
`6` cowries), and the `a = 2, r = 3, n = 7` example (`2186`). -/
def BhaskaraLil130_131_GeomSeries : Prop :=
  (∀ (a r : ℚ) (n : ℕ), (r - 1) * (∑ k ∈ Finset.range n, a * r ^ k) = a * (r ^ n - 1)) ∧
  ((∑ k ∈ Finset.range 30, 2 * (2 : ℕ) ^ k) = 2147483646) ∧
  (104857 * 20480 + 9 * 1280 + 9 * 80 + 2 * 20 + 6 = (2147483646 : ℕ)) ∧
  ((∑ k ∈ Finset.range 7, 2 * (3 : ℕ) ^ k) = 2186)

theorem BhaskaraLil130_131_GeomSeries_true : BhaskaraLil130_131_GeomSeries := by
  have hgeom : ∀ (a r : ℚ) (n : ℕ),
      (r - 1) * (∑ k ∈ Finset.range n, a * r ^ k) = a * (r ^ n - 1) := by
    intro a r n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  refine ⟨hgeom, ?_, by norm_num, ?_⟩
  · have hq : ((∑ k ∈ Finset.range 30, 2 * (2 : ℕ) ^ k : ℕ) : ℚ) = 2147483646 := by
      push_cast
      have h30 := hgeom 2 2 30
      linarith
    exact_mod_cast hq
  · norm_num [Finset.sum_range_succ, Finset.sum_range_zero]

/-- **bhaskara-lilavati-133-134** (Lil 133–134). Prosody counts of `sama`, `ardhasama`, and
`viṣama` meters partitioning `2^(4n)`, verified for `anuṣṭubh` (`n = 8`). -/
def BhaskaraLil133_134_AnustubhMeters : Prop :=
  (∀ n : ℕ, (2 : ℕ) ^ n + (2 ^ (2 * n) - 2 ^ n) + (2 ^ (4 * n) - 2 ^ (2 * n)) = 2 ^ (4 * n)) ∧
  ((2 : ℕ) ^ 8 = 256 ∧ (2 : ℕ) ^ 16 - 2 ^ 8 = 65280 ∧ (2 : ℕ) ^ 32 - 2 ^ 16 = 4294901760)

theorem BhaskaraLil133_134_AnustubhMeters_true : BhaskaraLil133_134_AnustubhMeters := by
  refine ⟨fun n => ?_, by norm_num, by norm_num, by norm_num⟩
  have h1 : (2 : ℕ) ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 : ℕ) ^ (2 * n) ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **bhaskara-lilavati-138** (Lil 138). Sum-of-squares and difference-of-squares identities. -/
def BhaskaraLil138_PythagorasIdentity : Prop :=
  ∀ a b : ℚ, (a - b) ^ 2 + 2 * (a * b) = a ^ 2 + b ^ 2 ∧ (a + b) * (a - b) = a ^ 2 - b ^ 2

theorem BhaskaraLil138_PythagorasIdentity_true : BhaskaraLil138_PythagorasIdentity := by
  intro a b
  exact ⟨by ring, by ring⟩

/-- **bhaskara-lilavati-147-148** (Lil 147–148). Two-parameter Pythagorean triple formula and
Bhāskara's three worked triples `(4, 3, 5)`, `(12, 5, 13)`, `(16, 12, 20)`. -/
def BhaskaraLil147_PythagoreanParam : Prop :=
  (∀ m n : ℚ, (2 * m * n) ^ 2 + (m ^ 2 - n ^ 2) ^ 2 = (m ^ 2 + n ^ 2) ^ 2) ∧
  ((4 : ℕ) ^ 2 + 3 ^ 2 = 5 ^ 2 ∧ (12 : ℕ) ^ 2 + 5 ^ 2 = 13 ^ 2 ∧ (16 : ℕ) ^ 2 + 12 ^ 2 = 20 ^ 2)

theorem BhaskaraLil147_PythagoreanParam_true : BhaskaraLil147_PythagoreanParam := by
  refine ⟨fun m n => by ring, by norm_num, by norm_num, by norm_num⟩

/-- **bhaskara-lilavati-150-152-155** (Lil 150, 152, 155). Broken bamboo (`x = 12`), peacock and
snake (`d = 12`), and lotus in a pond (`h = 15/4`). -/
def BhaskaraLil150_152_155_RightTriangles : Prop :=
  (∀ x : ℚ, x ^ 2 + 16 ^ 2 = (32 - x) ^ 2 ↔ x = 12) ∧
  (∀ d : ℚ, 9 ^ 2 + d ^ 2 = (27 - d) ^ 2 ↔ d = 12) ∧
  (∀ h : ℚ, h ^ 2 + 2 ^ 2 = (h + 1 / 2) ^ 2 ↔ h = 15 / 4)

theorem BhaskaraLil150_152_155_RightTriangles_true : BhaskaraLil150_152_155_RightTriangles := by
  refine ⟨fun x => ?_, fun d => ?_, fun h => ?_⟩
  · constructor
    · intro hx
      have : (32 - x) ^ 2 = x ^ 2 - 64 * x + 1024 := by ring
      linarith
    · rintro rfl; norm_num
  · constructor
    · intro hd
      have : (27 - d) ^ 2 = d ^ 2 - 54 * d + 729 := by ring
      linarith
    · rintro rfl; norm_num
  · constructor
    · intro hh
      have : (h + 1 / 2) ^ 2 = h ^ 2 + h + 1 / 4 := by ring
      linarith
    · rintro rfl; norm_num

/-- **bhaskara-lilavati-161-162** (Lil 161–162). Crossed-bamboos intersection height
`h = a * b / (a + b)` independent of base separation `D > 0`, and worked example `(15, 10 => 6)`. -/
def BhaskaraLil161_162_CrossedBamboos : Prop :=
  (∀ a b D x₁ x₂ h : ℚ, 0 < a → 0 < b → 0 < D →
    x₁ + x₂ = D → h / a = x₂ / D → h / b = x₁ / D →
    h = a * b / (a + b) ∧ x₁ = a * D / (a + b) ∧ x₂ = b * D / (a + b)) ∧
  ((15 * 10 : ℚ) / (15 + 10) = 6)

theorem BhaskaraLil161_162_CrossedBamboos_true : BhaskaraLil161_162_CrossedBamboos := by
  refine ⟨?_, by norm_num⟩
  intro a b D x₁ x₂ h ha hb hD hsum h1 h2
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  have hD0 : D ≠ 0 := by linarith
  have hab0 : a + b ≠ 0 := by linarith
  field_simp at h1 h2
  have hcomb : h * (a + b) * D = a * b * D := by
    calc h * (a + b) * D = (h * D) * b + (h * D) * a := by ring
      _ = (a * x₂) * b + (b * x₁) * a := by nth_rw 1 [h1]; rw [h2]
      _ = a * b * (x₁ + x₂) := by ring
      _ = a * b * D := by rw [hsum]
  have hh_eq : h * (a + b) = a * b := mul_right_cancel₀ hD0 hcomb
  have hh : h = a * b / (a + b) := by field_simp; linarith
  refine ⟨hh, ?_, ?_⟩
  · have hx1_eq : x₁ * (a + b) = a * D := by
      have : (x₁ * (a + b)) * b = (a * D) * b := by
        calc (x₁ * (a + b)) * b = (b * x₁) * (a + b) := by ring
          _ = (h * D) * (a + b) := by rw [← h2]
          _ = (h * (a + b)) * D := by ring
          _ = (a * b) * D := by rw [hh_eq]
          _ = (a * D) * b := by ring
      exact mul_right_cancel₀ hb0 this
    field_simp; linarith
  · have hx2_eq : x₂ * (a + b) = b * D := by
      have : (x₂ * (a + b)) * a = (b * D) * a := by
        calc (x₂ * (a + b)) * a = (a * x₂) * (a + b) := by ring
          _ = (h * D) * (a + b) := by rw [← h1]
          _ = (h * (a + b)) * D := by ring
          _ = (a * b) * D := by rw [hh_eq]
          _ = (b * D) * a := by ring
      exact mul_right_cancel₀ ha0 this
    field_simp; linarith

/-- **bhaskara-lilavati-171-174** (Lil 171–174). Non-uniqueness of quadrilateral diagonals and
area from sides alone: the side-25 rhombus admits diagonals `(30, 40)` (area `600`), `(14, 48)`
(area `336`), and square area `625`. -/
def BhaskaraLil171_174_QuadIndeterminacy : Prop :=
  ((30 / 2 : ℚ) ^ 2 + (40 / 2) ^ 2 = 25 ^ 2 ∧ (30 * 40 / 2 : ℚ) = 600) ∧
  ((14 / 2 : ℚ) ^ 2 + (48 / 2) ^ 2 = 25 ^ 2 ∧ (14 * 48 / 2 : ℚ) = 336) ∧
  ((25 : ℚ) * 25 = 625 ∧ (600 : ℚ) ≠ 625 ∧ (336 : ℚ) ≠ 625)

theorem BhaskaraLil171_174_QuadIndeterminacy_true : BhaskaraLil171_174_QuadIndeterminacy := by
  unfold BhaskaraLil171_174_QuadIndeterminacy
  norm_num

/-- **bhaskara-lilavati-188-190** (Lil 188–190). Bhāskara II's simplified diagonals `56, 63` (and
third diagonal `65`) for the `(25, 39, 52, 60)` Brahmagupta cyclic quadrilateral constructed from
`(3, 4, 5)` and `(5, 12, 13)`. -/
def BhaskaraLil188_190_CyclicDiagonals : Prop :=
  ((3 * 12 + 4 * 5 : ℕ) = 56 ∧ (3 * 5 + 4 * 12 : ℕ) = 63 ∧ (5 * 13 : ℕ) = 65) ∧
  ((56 : ℚ) ^ 2 = (52 * 39 + 25 * 60) * (25 * 52 + 39 * 60) / (25 * 39 + 52 * 60)) ∧
  ((63 : ℚ) ^ 2 = (52 * 39 + 25 * 60) * (25 * 39 + 52 * 60) / (25 * 52 + 39 * 60))

theorem BhaskaraLil188_190_CyclicDiagonals_true : BhaskaraLil188_190_CyclicDiagonals := by
  unfold BhaskaraLil188_190_CyclicDiagonals
  norm_num

/-- **bhaskara-lilavati-199-201** (Lil 199, 201–202). Exact circle area `A = C*d/4`, sphere
surface area `S = 4*A = 4*π*r^2`, and sphere volume `V = S*d/6 = (4/3)*π*r^3`, plus Bhāskara's
worked `d = 7` calculations with `π ≈ 3927 / 1250`. -/
def BhaskaraLil199_201_SphereAreaVolume : Prop :=
  (∀ r : ℝ,
    let d := 2 * r
    let C := 2 * Real.pi * r
    let A := C * d / 4
    let S := 4 * A
    let V := S * d / 6
    A = Real.pi * r ^ 2 ∧ S = 4 * Real.pi * r ^ 2 ∧ V = (4 / 3) * Real.pi * r ^ 3) ∧
  (let p : ℚ := 3927 / 1250
   let C := 7 * p
   let A := C * 7 / 4
   let S := 4 * A
   let V := S * 7 / 6
   C = 21 + 1239 / 1250 ∧ A = 38 + 2423 / 5000 ∧
   S = 153 + 1173 / 1250 ∧ V = 179 + 1487 / 2500)

theorem BhaskaraLil199_201_SphereAreaVolume_true : BhaskaraLil199_201_SphereAreaVolume := by
  constructor
  · intro r
    dsimp only
    exact ⟨by ring, by ring, by ring⟩
  · dsimp only
    norm_num

/-- **bhaskara-lilavati-261-263** (Lil 261–263). *Aṅkapāśa* permutation counts and digit-permutation
sums for `{2,8}`, `{3,9,8}`, `{2..9}`, Śiva's 10 attributes (`10! = 3628800`), and Viṣṇu's 4
attributes (`4! = 24`). -/
def BhaskaraLil261_263_PermutationsAndSum : Prop :=
  (Nat.factorial 2 = 2 ∧ Nat.factorial 1 * (2 + 8) * 11 = 110) ∧
  (Nat.factorial 3 = 6 ∧ Nat.factorial 2 * (3 + 9 + 8) * 111 = 4440) ∧
  (Nat.factorial 8 = 40320 ∧
    Nat.factorial 7 * (2 + 3 + 4 + 5 + 6 + 7 + 8 + 9) * 11111111 = 2463999975360) ∧
  (Nat.factorial 10 = 3628800 ∧ Nat.factorial 4 = 24)

theorem BhaskaraLil261_263_PermutationsAndSum_true : BhaskaraLil261_263_PermutationsAndSum := by
  unfold BhaskaraLil261_263_PermutationsAndSum
  decide

/-- **bhaskara-lilavati-264-265** (Lil 264–265). *Aṅkapāśa* multiset permutation counts and
sums for `{2,2,1,1}` (`6` numbers summing to `9999`) and `{4,8,5,5,5}` (`20` numbers summing to
`1199988`). -/
def BhaskaraLil264_265_MultisetPermutations : Prop :=
  (Nat.factorial 4 / (Nat.factorial 2 * Nat.factorial 2) = 6 ∧
    2211 + 2121 + 2112 + 1212 + 1221 + 1122 = (9999 : ℕ) ∧
    (6 * (2 + 2 + 1 + 1) / 4) * 1111 = (9999 : ℕ)) ∧
  (Nat.factorial 5 / Nat.factorial 3 = 20 ∧
    (20 / 5) * (4 + 8 + 5 + 5 + 5) * 11111 = (1199988 : ℕ))

theorem BhaskaraLil264_265_MultisetPermutations_true : BhaskaraLil264_265_MultisetPermutations := by
  unfold BhaskaraLil264_265_MultisetPermutations
  decide

/-- **bhaskara-lilavati-266-270** (Lil 266–270). *Aṅkapāśa* `P(9, 6) = 60480`, digit-sum
composition count `C(12, 4) = 495` for `n = 5, S = 13`, and Bhāskara's sharp boundary condition
`S < n + 9` guaranteeing every positive summand is a valid decimal digit `≤ 9`. -/
def BhaskaraLil266_270_Compositions495 : Prop :=
  (9 * 8 * 7 * 6 * 5 * 4 = (60480 : ℕ)) ∧
  (Nat.choose 12 4 = 495) ∧
  (∀ n S : ℕ, S < n + 9 →
    ∀ d : ℕ → ℕ, (∀ i < n, 1 ≤ d i) → (∑ i ∈ Finset.range n, d i) = S →
    ∀ i < n, d i ≤ 9)

theorem BhaskaraLil266_270_Compositions495_true : BhaskaraLil266_270_Compositions495 := by
  refine ⟨by norm_num, by decide, ?_⟩
  intro n S hS d hpos hsum i hi
  have hmem : i ∈ Finset.range n := Finset.mem_range.mpr hi
  have hsplit := Finset.add_sum_erase (Finset.range n) d hmem
  have hrest : ((Finset.range n).erase i).card ≤ ∑ j ∈ (Finset.range n).erase i, d j := by
    calc ((Finset.range n).erase i).card
        = ∑ _j ∈ (Finset.range n).erase i, 1 := by simp
      _ ≤ ∑ j ∈ (Finset.range n).erase i, d j := by
          apply Finset.sum_le_sum
          intro j hj
          exact hpos j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
  have hcard : ((Finset.range n).erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem hmem, Finset.card_range]
  omega

end OldestOpen1277.IndianTier1
