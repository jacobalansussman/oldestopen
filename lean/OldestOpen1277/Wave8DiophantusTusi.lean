import Mathlib

/-!
# Wave 8B: Arabic Diophantus (Qusṭā ibn Lūqā), al-Ṭūsī (*al-Tadhkira*), Ibn Sahl (*Burning Mirrors & Lenses*), and Ibn al-Haytham (*Completion of the Conics*)

41 historically authentic propositions extracted directly from primary texts:
1. `islamic-classical/qusta-ibn-luqa-diophantus-arabic` (c. 860–900 CE, Sesiano 1982): 17 problems (17 true)
2. `islamic-postclassical/nasir-al-din-al-tusi-tadhkira` (1261 CE, Ragep 1993): 7 problems (6 true, 1 false)
3. `islamic-classical/ibn-sahl-burning-mirrors` (c. 984 CE, Rashed 1990): 7 problems (7 true)
4. `islamic-classical/ibn-al-haytham-knowns-completion-conics` (c. 1010–1038 CE, Hogendijk 1985): 10 problems (9 true, 1 false)
-/

namespace OldestOpen1277.Wave8DiophantusTusi

/-! ## Section 1: Qusṭā ibn Lūqā — Arabic Diophantus Books IV–VII (17 problems) -/

/-- Arabic *Arithmetica* IV.1 (Sesiano 1982, pp. 88, 180): Two positive cubes whose sum is a
square (`x = n^2 / (m^3 + 1)`), with Diophantus's worked solution `4^3 + 8^3 = 576 = 24^2`. -/
def DiophAr01_IV1_SumCubesSquare : Prop :=
  (∀ m n : ℚ, 0 < m → 0 < n →
    let x := n ^ 2 / (m ^ 3 + 1)
    0 < x ∧ x ^ 3 + (m * x) ^ 3 = (n * x) ^ 2) ∧
  (4 ^ 3 + 8 ^ 3 = 24 ^ 2)

theorem DiophAr01_IV1_SumCubesSquare_true : DiophAr01_IV1_SumCubesSquare := by
  refine ⟨?_, by norm_num⟩
  intro m n hm hn
  dsimp only
  have hden : 0 < m ^ 3 + 1 := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  field_simp [ne_of_gt hden]
  ring

/-- Arabic *Arithmetica* IV.2 (Sesiano 1982, pp. 89, 180): Two positive cubes whose difference is
a square (`x = n^2 / (m^3 - 1)` for `m > 1`), with worked solution `14^3 - 7^3 = 2401 = 49^2`. -/
def DiophAr02_IV2_DiffCubesSquare : Prop :=
  (∀ m n : ℚ, 1 < m → 0 < n →
    let x := n ^ 2 / (m ^ 3 - 1)
    0 < x ∧ (m * x) ^ 3 - x ^ 3 = (n * x) ^ 2) ∧
  (14 ^ 3 - 7 ^ 3 = 49 ^ 2)

theorem DiophAr02_IV2_DiffCubesSquare_true : DiophAr02_IV2_DiffCubesSquare := by
  refine ⟨?_, by norm_num⟩
  intro m n hm hn
  dsimp only
  have hden : 0 < m ^ 3 - 1 := by
    have h1 : 1 < m ^ 2 := by nlinarith
    have h2 : 1 < m ^ 3 := by nlinarith
    linarith
  refine ⟨div_pos (by positivity) hden, ?_⟩
  field_simp [ne_of_gt hden]

/-- Arabic *Arithmetica* IV.3 (Sesiano 1982, pp. 89, 180): Two positive squares whose sum is a
cube (`x = (m^2 + 1) / n^3`), with worked solution `5^2 + 10^2 = 125 = 5^3`. -/
def DiophAr03_IV3_SumSquaresCube : Prop :=
  (∀ m n : ℚ, 0 < m → 0 < n →
    let x := (m ^ 2 + 1) / n ^ 3
    0 < x ∧ x ^ 2 + (m * x) ^ 2 = (n * x) ^ 3) ∧
  (5 ^ 2 + 10 ^ 2 = 5 ^ 3)

theorem DiophAr03_IV3_SumSquaresCube_true : DiophAr03_IV3_SumSquaresCube := by
  refine ⟨?_, by norm_num⟩
  intro m n hm hn
  dsimp only
  have hden : 0 < n ^ 3 := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  field_simp [ne_of_gt hden]
  ring

/-- Arabic *Arithmetica* IV.4 (Sesiano 1982, pp. 89–90, 180–181): Two positive squares whose
difference is a cube (`x = (m^2 - 1) / n^3` for `m > 1`), worked solution `15^2 - 3^2 = 6^3`. -/
def DiophAr04_IV4_DiffSquaresCube : Prop :=
  (∀ m n : ℚ, 1 < m → 0 < n →
    let x := (m ^ 2 - 1) / n ^ 3
    0 < x ∧ (m * x) ^ 2 - x ^ 2 = (n * x) ^ 3) ∧
  (15 ^ 2 - 3 ^ 2 = 6 ^ 3)

theorem DiophAr04_IV4_DiffSquaresCube_true : DiophAr04_IV4_DiffSquaresCube := by
  refine ⟨?_, by norm_num⟩
  intro m n hm hn
  dsimp only
  have hnum : 0 < m ^ 2 - 1 := by nlinarith
  have hden : 0 < n ^ 3 := by positivity
  refine ⟨div_pos hnum hden, ?_⟩
  field_simp [ne_of_gt hden]

/-- Arabic *Arithmetica* IV.5 (Sesiano 1982, pp. 90, 181): Two positive squares whose product is
a cube (`x = n^3 / m^2`), with worked solution `2^2 * 4^2 = 64 = 4^3`. -/
def DiophAr05_IV5_ProdSquaresCube : Prop :=
  (∀ m n : ℚ, 0 < m → 0 < n →
    let x := n ^ 3 / m ^ 2
    0 < x ∧ x ^ 2 * (m * x) ^ 2 = (n * x) ^ 3) ∧
  (2 ^ 2 * 4 ^ 2 = 4 ^ 3)

theorem DiophAr05_IV5_ProdSquaresCube_true : DiophAr05_IV5_ProdSquaresCube := by
  refine ⟨?_, by norm_num⟩
  intro m n hm hn
  dsimp only
  have hden : 0 < m ^ 2 := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  field_simp [ne_of_gt hden]

/-- Arabic *Arithmetica* IV.6 (Sesiano 1982, pp. 90–91, 182): A square and a cube whose product
is a square (`x = n^2 / m^3`), with worked solution `2^2 * 4^3 = 256 = 16^2`. -/
def DiophAr06_IV6_SquareCubeProdSquare : Prop :=
  (∀ m n : ℚ, 0 < m → 0 < n →
    let x := n ^ 2 / m ^ 3
    0 < x ∧ x ^ 2 * (m * x) ^ 3 = (n * x ^ 2) ^ 2) ∧
  (2 ^ 2 * 4 ^ 3 = 16 ^ 2)

theorem DiophAr06_IV6_SquareCubeProdSquare_true : DiophAr06_IV6_SquareCubeProdSquare := by
  refine ⟨?_, by norm_num⟩
  intro m n hm hn
  dsimp only
  have hden : 0 < m ^ 3 := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  field_simp [ne_of_gt hden]

/-- Arabic *Arithmetica* IV.7 (Sesiano 1982, pp. 91, 182): A square and a cube whose product is
a cube (`x = m^3 / n^3`), with worked solution `8^2 * 32^3 = 128^3`. -/
def DiophAr07_IV7_SquareCubeProdCube : Prop :=
  (∀ m n : ℚ, 0 < m → 0 < n →
    let x := m ^ 3 / n ^ 3
    0 < x ∧ x ^ 2 * (m * x) ^ 3 = (n * x ^ 2) ^ 3) ∧
  (8 ^ 2 * 32 ^ 3 = 128 ^ 3)

theorem DiophAr07_IV7_SquareCubeProdCube_true : DiophAr07_IV7_SquareCubeProdCube := by
  refine ⟨?_, by norm_num⟩
  intro m n hm hn
  dsimp only
  have hden : 0 < n ^ 3 := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  field_simp [ne_of_gt hden]

/-- Arabic *Arithmetica* IV.9 (Sesiano 1982, pp. 92, 183): Two cubes whose product is a square
(`a^3 * (k^2 * a)^3 = (k^3 * a^3)^2`), with worked solution `2^3 * 8^3 = 4096 = 64^2`. -/
def DiophAr08_IV9_ProdCubesSquare : Prop :=
  (∀ a k : ℕ, a ^ 3 * (k ^ 2 * a) ^ 3 = (k ^ 3 * a ^ 3) ^ 2) ∧
  (2 ^ 3 * 8 ^ 3 = 64 ^ 2)

theorem DiophAr08_IV9_ProdCubesSquare_true : DiophAr08_IV9_ProdCubesSquare := by
  exact ⟨fun a k => by ring, by norm_num⟩

/-- Arabic *Arithmetica* IV.10 (Sesiano 1982, pp. 93, 184): For every `k : ℕ`, there exist
positive integers `x, z` with `x^3 + k*x^2 = z^2`; worked `k = 10` gives `6^3 + 10*6^2 = 24^2`. -/
def DiophAr09_IV10_CubePlusMultSquare : Prop :=
  (∀ k : ℕ, ∃ x z : ℕ, 0 < x ∧ x ^ 3 + k * x ^ 2 = z ^ 2) ∧
  (6 ^ 3 + 10 * 6 ^ 2 = 24 ^ 2)

theorem DiophAr09_IV10_CubePlusMultSquare_true : DiophAr09_IV10_CubePlusMultSquare := by
  refine ⟨?_, by norm_num⟩
  intro k
  let m : ℕ := k + 1
  have hlt : k < m ^ 2 := by
    have : m ^ 2 = k ^ 2 + 2 * k + 1 := by dsimp [m]; ring
    omega
  refine ⟨m ^ 2 - k, m * (m ^ 2 - k), by omega, ?_⟩
  have hle : k ≤ m ^ 2 := Nat.le_of_lt hlt
  zify [hle]
  ring

/-- Arabic *Arithmetica* IV.14 (Sesiano 1982, pp. 95–96, 186): For positive rationals `k, l`,
there exist positive rationals `a, u, v` with `k*a = u^3` and `l*a = v^2`; worked `k = 10, l = 5`
gives `a = 256/5, u = 8, v = 16`. -/
def DiophAr10_IV14_TwoMultiplesCubeSquare : Prop :=
  (∀ k l : ℚ, 0 < k → 0 < l →
    ∃ a u v : ℚ, 0 < a ∧ 0 < u ∧ 0 < v ∧ k * a = u ^ 3 ∧ l * a = v ^ 2) ∧
  ((10 : ℚ) * (256 / 5) = 8 ^ 3 ∧ (5 : ℚ) * (256 / 5) = 16 ^ 2)

theorem DiophAr10_IV14_TwoMultiplesCubeSquare_true : DiophAr10_IV14_TwoMultiplesCubeSquare := by
  refine ⟨?_, by norm_num⟩
  intro k l hk hl
  refine ⟨k ^ 2 / l ^ 3, k / l, k / l,
    div_pos (by positivity) (by positivity),
    div_pos hk hl, div_pos hk hl, ?_, ?_⟩
  · field_simp [ne_of_gt hl] <;> ring
  · field_simp [ne_of_gt hl] <;> ring

/-- Arabic *Arithmetica* V.2 (Sesiano 1982, pp. 127, 224–225): Fourth power plus `12` and `5`
times a cube are both squares (`a = 64, b = 32`). -/
def DiophAr11_V2_FourthPlusTwoCubes : Prop :=
  ∃ a b z1 z2 : ℕ, 0 < a ∧ 0 < b ∧
    b ^ 4 + 12 * a ^ 3 = z1 ^ 2 ∧ b ^ 4 + 5 * a ^ 3 = z2 ^ 2 ∧
    a = 64 ∧ b = 32 ∧ z1 = 2048 ∧ z2 = 1536

theorem DiophAr11_V2_FourthPlusTwoCubes_true : DiophAr11_V2_FourthPlusTwoCubes := by
  refine ⟨64, 32, 2048, 1536, by norm_num⟩

/-- Arabic *Arithmetica* V.3 (Sesiano 1982, pp. 127–128, 225–226): Fourth power minus `7` and
`12` times a cube are both squares (`a = 256, b = 128`). -/
def DiophAr12_V3_FourthMinusTwoCubes : Prop :=
  ∃ a b z1 z2 : ℕ, 0 < a ∧ 0 < b ∧
    12 * a ^ 3 < b ^ 4 ∧
    b ^ 4 - 7 * a ^ 3 = z1 ^ 2 ∧ b ^ 4 - 12 * a ^ 3 = z2 ^ 2

theorem DiophAr12_V3_FourthMinusTwoCubes_true : DiophAr12_V3_FourthMinusTwoCubes := by
  refine ⟨256, 128, 12288, 8192, by norm_num⟩

/-- Arabic *Arithmetica* VI.2 (Sesiano 1982, pp. 140, 244–245): `(a^3)^2 - (b^2)^2 = z^2` with
`a = 2*b`, solved by Diophantus with `b = 5/24, a = 5/12, z = 100/1728`. -/
def DiophAr13_VI2_CubeSqMinusFourth : Prop :=
  let b : ℚ := 5 / 24
  let a : ℚ := 5 / 12
  let z : ℚ := 100 / 1728
  a = 2 * b ∧ (a ^ 3) ^ 2 - (b ^ 2) ^ 2 = z ^ 2

theorem DiophAr13_VI2_CubeSqMinusFourth_true : DiophAr13_VI2_CubeSqMinusFourth := by
  unfold DiophAr13_VI2_CubeSqMinusFourth
  norm_num

/-- Arabic *Arithmetica* VI.3 (Sesiano 1982, pp. 140–141, 245): `(b^2)^2 - (a^3)^2 = z^2` with
`a = 2*b`, solved by Diophantus with `b = 1/10, a = 2/10, z = 6/1000`. -/
def DiophAr14_VI3_FourthMinusCubeSq : Prop :=
  let b : ℚ := 1 / 10
  let a : ℚ := 2 / 10
  let z : ℚ := 6 / 1000
  a = 2 * b ∧ (b ^ 2) ^ 2 - (a ^ 3) ^ 2 = z ^ 2

theorem DiophAr14_VI3_FourthMinusCubeSq_true : DiophAr14_VI3_FourthMinusCubeSq := by
  unfold DiophAr14_VI3_FourthMinusCubeSq
  norm_num

/-- Arabic *Arithmetica* VI.4 (Sesiano 1982, pp. 141, 245–246): `(a^3)^2 + a^3 * b^2 = z^2` with
`a = 5*b`, solved by `b = 125/251, a = 625/251, z = 126 * (125/251)^3` (true denominator
`251^3 = 15813251`). -/
def DiophAr15_VI4_CubeSqPlusCubeSquare : Prop :=
  let b : ℚ := 125 / 251
  let a : ℚ := 625 / 251
  let z : ℚ := 126 * (125 / 251) ^ 3
  a = 5 * b ∧ 251 ^ 3 = 15813251 ∧ (a ^ 3) ^ 2 + a ^ 3 * b ^ 2 = z ^ 2

theorem DiophAr15_VI4_CubeSqPlusCubeSquare_true : DiophAr15_VI4_CubeSqPlusCubeSquare := by
  unfold DiophAr15_VI4_CubeSqPlusCubeSquare
  norm_num

/-- Arabic *Arithmetica* VII.1 (Sesiano 1982, pp. 156–157, 263): Three cubes in `2 : 1`
geometric progression whose product is a square (`c = 2*k^2`), worked `8 * 64 * 512 = 512^2`. -/
def DiophAr16_VII1_ThreeCubesProdSquare : Prop :=
  (∀ k : ℕ,
    let c := 2 * k ^ 2
    c ^ 3 * (2 * c) ^ 3 * (4 * c) ^ 3 = (512 * k ^ 9) ^ 2) ∧
  (2 ^ 3 * 4 ^ 3 * 8 ^ 3 = 512 ^ 2)

theorem DiophAr16_VII1_ThreeCubesProdSquare_true : DiophAr16_VII1_ThreeCubesProdSquare := by
  exact ⟨fun k => by dsimp only; ring, by norm_num⟩

/-- Arabic *Arithmetica* VII.3 (Sesiano 1982, pp. 158, 264): A fourth power as the sum of three
cubes (`(u*s)^3 + (v*s)^3 + (w*s)^3 = s^4` for `s = u^3 + v^3 + w^3`), with Diophantus's worked
solution `73^3 + 146^3 + 292^3 = 73^4 = 5329^2 = 28398241`. -/
def DiophAr17_VII3_FourthSumThreeCubes : Prop :=
  (∀ u v w : ℕ,
    let s := u ^ 3 + v ^ 3 + w ^ 3
    (u * s) ^ 3 + (v * s) ^ 3 + (w * s) ^ 3 = s ^ 4) ∧
  (73 ^ 3 + 146 ^ 3 + 292 ^ 3 = 5329 ^ 2 ∧ 5329 ^ 2 = 28398241)

theorem DiophAr17_VII3_FourthSumThreeCubes_true : DiophAr17_VII3_FourthSumThreeCubes := by
  exact ⟨fun u v w => by dsimp only; ring, by norm_num⟩

/-! ## Section 2: Naṣīr al-Dīn al-Ṭūsī — *al-Tadhkira* (7 problems: 6 true, 1 false) -/

/-- *al-Tadhkira* II.11 [2–3] (Ragep 1993, pp. 194–199): The planar **Ṭūsī-couple theorem** —
rolling a circle of radius `r` inside one of radius `2r` (`+θ`, `-2θ`) produces pure rectilinear
oscillation `(2r cos θ, 0)` on `[-2r, 2r] × {0}`. -/
def Tusi01_PlanarCouple : Prop :=
  ∀ r : ℝ, 0 < r →
    (∀ θ : ℝ,
      r * Real.cos θ + r * Real.cos (-θ) = 2 * r * Real.cos θ ∧
      r * Real.sin θ + r * Real.sin (-θ) = 0 ∧
      -(2 * r) ≤ 2 * r * Real.cos θ ∧ 2 * r * Real.cos θ ≤ 2 * r) ∧
    (2 * r * Real.cos 0 = 2 * r ∧ 2 * r * Real.cos Real.pi = -(2 * r))

theorem Tusi01_PlanarCouple_true : Tusi01_PlanarCouple := by
  intro r hr
  constructor
  · intro θ
    have hc : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ
    have hs : Real.sin (-θ) = -Real.sin θ := Real.sin_neg θ
    have hlo : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hhi : Real.cos θ ≤ 1 := Real.cos_le_one θ
    refine ⟨by rw [hc]; ring, by rw [hs]; ring, by nlinarith, by nlinarith⟩
  · rw [Real.cos_zero, Real.cos_pi]
    constructor <;> ring

/-- *al-Tadhkira* II.11 [3] (Ragep 1993, pp. 198–199): Al-Ṭūsī's Euclidean isosceles-triangle
proof (`ZD = ZE = r`, `E` lies on diameter `y = 0` at signed distance `2r cos θ` from `D`). -/
def Tusi02_IsoscelesAngleProof : Prop :=
  ∀ r θ : ℝ,
    let Zx := r * Real.cos θ
    let Zy := r * Real.sin θ
    let Ex := r * Real.cos θ + r * Real.cos (-θ)
    let Ey := r * Real.sin θ + r * Real.sin (-θ)
    Zx ^ 2 + Zy ^ 2 = r ^ 2 ∧
    (Ex - Zx) ^ 2 + (Ey - Zy) ^ 2 = r ^ 2 ∧
    Ey = 0 ∧
    Ex ^ 2 + Ey ^ 2 = (2 * r * Real.cos θ) ^ 2

theorem Tusi02_IsoscelesAngleProof_true : Tusi02_IsoscelesAngleProof := by
  intro r θ
  dsimp only
  have hc := Real.cos_neg θ
  have hs := Real.sin_neg θ
  have htrig := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination r ^ 2 * htrig
  · rw [hc, hs]
    linear_combination r ^ 2 * htrig
  · rw [hs]; ring
  · rw [hc, hs]; ring

/-- Generalized planar Ṭūsī couple: a point at distance `s ≠ r` (`r > 0, s > 0`) from the small
circle's center traces an exact ellipse `x^2 / (r + s)^2 + y^2 / (r - s)^2 = 1`. -/
def Tusi03_OffRimEllipse : Prop :=
  ∀ r s θ : ℝ, 0 < r → 0 < s → r ≠ s →
    let x := r * Real.cos θ + s * Real.cos (-θ)
    let y := r * Real.sin θ + s * Real.sin (-θ)
    x = (r + s) * Real.cos θ ∧
    y = (r - s) * Real.sin θ ∧
    x ^ 2 / (r + s) ^ 2 + y ^ 2 / (r - s) ^ 2 = 1

theorem Tusi03_OffRimEllipse_true : Tusi03_OffRimEllipse := by
  intro r s θ hr hs hne
  dsimp only
  have hc := Real.cos_neg θ
  have hs' := Real.sin_neg θ
  have htrig := Real.sin_sq_add_cos_sq θ
  have hx : r * Real.cos θ + s * Real.cos (-θ) = (r + s) * Real.cos θ := by rw [hc]; ring
  have hy : r * Real.sin θ + s * Real.sin (-θ) = (r - s) * Real.sin θ := by rw [hs']; ring
  refine ⟨hx, hy, ?_⟩
  rw [hx, hy]
  have h1 : r + s ≠ 0 := by linarith
  have h2 : r - s ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h1, h2]
  linear_combination htrig

/-- *al-Tadhkira* II.11 [9] (Ragep 1993, pp. 206–207): Al-Ṭūsī's own proof that the lunar
Ṭūsī-couple deferent circuit `(R + e cos θ)(cos θ, sin θ)` (`R > e > 0`) is NOT a true circle
with diameter joining apogee `(R + e, 0)` and perigee `(-(R - e), 0)`. -/
def Tusi04_LunarCircuitNotCircle : Prop :=
  ∀ R e : ℝ, 0 < e → e < R →
    let xA := (R + e * Real.cos 0) * Real.cos 0
    let yA := (R + e * Real.cos 0) * Real.sin 0
    let xP := (R + e * Real.cos Real.pi) * Real.cos Real.pi
    let yP := (R + e * Real.cos Real.pi) * Real.sin Real.pi
    let xQ := (R + e * Real.cos (Real.pi / 2)) * Real.cos (Real.pi / 2)
    let yQ := (R + e * Real.cos (Real.pi / 2)) * Real.sin (Real.pi / 2)
    let xM := (xA + xP) / 2
    let yM := (yA + yP) / 2
    xA = R + e ∧ xP = -(R - e) ∧ xQ = 0 ∧ yQ = R ∧
    xM = e ∧ yM = 0 ∧
    (xQ - xM) ^ 2 + (yQ - yM) ^ 2 > R ^ 2

theorem Tusi04_LunarCircuitNotCircle_true : Tusi04_LunarCircuitNotCircle := by
  intro R e he hR
  dsimp only
  rw [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
  nlinarith

/-- *al-Tadhkira* II.5 [5] (Ragep 1993, pp. 132–134): Equivalence of the eccentric circle
`(x - e)^2 + y^2 = R^2` and the concentric deferent (`R`, `+θ`) carrying a counter-rotating
epicycle (`e`, `-θ`). -/
def Tusi05_EccentricEpicycleEquiv : Prop :=
  ∀ R e θ : ℝ, 0 < R → 0 < e →
    let x := R * Real.cos θ + e
    let y := R * Real.sin θ
    (x - e) ^ 2 + y ^ 2 = R ^ 2

theorem Tusi05_EccentricEpicycleEquiv_true : Tusi05_EccentricEpicycleEquiv := by
  intro R e θ _ _
  dsimp only
  linear_combination R ^ 2 * Real.sin_sq_add_cos_sq θ

/-- *al-Tadhkira* II.11 [19] (Ragep 1993, pp. 218–220): The spherical Ṭūsī-couple motion stays
identically on the unit sphere `S^2` and visits the great-circle endpoints `A = (sin 2α, 0, cos 2α)`,
pole `H = (0, 0, 1)`, and `G = (-sin 2α, 0, cos 2α)`. -/
def Tusi06_SphericalCoupleEndpoints : Prop :=
  ∀ α : ℝ,
    (∀ θ : ℝ,
      let X := 2 * Real.sin α * Real.cos θ * (Real.cos α * Real.cos θ ^ 2 + Real.sin θ ^ 2)
      let Y := -2 * Real.sin α * (1 - Real.cos α) * Real.sin θ * Real.cos θ ^ 2
      let Z := Real.cos α ^ 2 - Real.sin α ^ 2 * Real.cos (2 * θ)
      X ^ 2 + Y ^ 2 + Z ^ 2 = 1) ∧
    (2 * Real.sin α * Real.cos 0 * (Real.cos α * Real.cos 0 ^ 2 + Real.sin 0 ^ 2) =
        Real.sin (2 * α) ∧
     -2 * Real.sin α * (1 - Real.cos α) * Real.sin 0 * Real.cos 0 ^ 2 = 0 ∧
     Real.cos α ^ 2 - Real.sin α ^ 2 * Real.cos (2 * 0) = Real.cos (2 * α)) ∧
    (2 * Real.sin α * Real.cos (Real.pi / 2) *
        (Real.cos α * Real.cos (Real.pi / 2) ^ 2 + Real.sin (Real.pi / 2) ^ 2) = 0 ∧
     -2 * Real.sin α * (1 - Real.cos α) * Real.sin (Real.pi / 2) *
        Real.cos (Real.pi / 2) ^ 2 = 0 ∧
     Real.cos α ^ 2 - Real.sin α ^ 2 * Real.cos (2 * (Real.pi / 2)) = 1) ∧
    (2 * Real.sin α * Real.cos Real.pi *
        (Real.cos α * Real.cos Real.pi ^ 2 + Real.sin Real.pi ^ 2) = -Real.sin (2 * α) ∧
     -2 * Real.sin α * (1 - Real.cos α) * Real.sin Real.pi * Real.cos Real.pi ^ 2 = 0 ∧
     Real.cos α ^ 2 - Real.sin α ^ 2 * Real.cos (2 * Real.pi) = Real.cos (2 * α))

theorem Tusi06_SphericalCoupleEndpoints_true : Tusi06_SphericalCoupleEndpoints := by
  intro α
  have hsa : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    dsimp only
    have hst : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [Real.cos_two_mul θ]
    have hpol :
        (2 * Real.sin α * Real.cos θ * (Real.cos α * Real.cos θ ^ 2 + Real.sin θ ^ 2)) ^ 2 +
        (-2 * Real.sin α * (1 - Real.cos α) * Real.sin θ * Real.cos θ ^ 2) ^ 2 +
        (Real.cos α ^ 2 - Real.sin α ^ 2 * (2 * Real.cos θ ^ 2 - 1)) ^ 2 =
        4 * Real.sin α ^ 2 * Real.cos θ ^ 2 * (Real.cos α * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
        4 * Real.sin α ^ 2 * (1 - Real.cos α) ^ 2 * Real.sin θ ^ 2 * Real.cos θ ^ 4 +
        (Real.cos α ^ 2 - Real.sin α ^ 2 * (2 * Real.cos θ ^ 2 - 1)) ^ 2 := by ring
    rw [hpol, hsa, hst]
    ring
  · simp only [mul_zero, Real.cos_zero, Real.sin_zero,
        Real.sin_two_mul α, Real.cos_two_mul α]
    refine ⟨by ring, by ring, ?_⟩
    rw [hsa]; ring
  · have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hpi, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi]
    refine ⟨by ring, by ring, ?_⟩
    linarith [Real.sin_sq_add_cos_sq α]
  · rw [Real.cos_two_mul Real.pi, Real.cos_pi, Real.sin_pi, Real.sin_two_mul α, Real.cos_two_mul α]
    refine ⟨by ring, by ring, ?_⟩
    rw [hsa]; ring

/-- *al-Tadhkira* II.11 [19] (Ragep 1993, pp. 218–220): Al-Ṭūsī's claim that the spherical
Ṭūsī-couple endpoint oscillates strictly on the great-circle arc (`Y(α, θ) = 0`) with zero
longitudinal deviation — FALSE (refuted at `α = θ = π/4`). -/
def Tusi07_SphericalCoupleGreatCircle : Prop :=
  ∀ α θ : ℝ, 0 < α → α < Real.pi / 2 →
    -2 * Real.sin α * (1 - Real.cos α) * Real.sin θ * Real.cos θ ^ 2 = 0

theorem Tusi07_SphericalCoupleGreatCircle_false : ¬ Tusi07_SphericalCoupleGreatCircle := by
  intro h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval := h (Real.pi / 4) (Real.pi / 4) (by linarith) (by linarith)
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four] at hval
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by nlinarith
  have h1 : 0 < 1 - Real.sqrt 2 / 2 := by linarith
  have hprod : 0 < 2 * (Real.sqrt 2 / 2) * (1 - Real.sqrt 2 / 2) *
      (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) ^ 2 := by positivity
  linarith

/-! ## Section 3: Ibn Sahl — *On Burning Mirrors and Lenses* (7 problems, all true) -/

/-- Ibn Sahl, *On Burning Instruments* (Rashed 1990, pp. 470–471): Parabolic mirror latus rectum
`CD = 4f`, passage through `B = (f, 2f)`, and tangent axis-intercept `L = (-x, 0)` (subtangent
bisection `CL = CK = x`). -/
def IbnSahl01_ParabolicLatusRectum : Prop :=
  ∀ f x y : ℝ, 0 < f → 0 < x → y ^ 2 = 4 * f * x →
    (2 * f) ^ 2 = (4 * f) * f ∧
    ∃ xL : ℝ, 2 * y * 0 = 4 * f * (xL + x) ∧ xL = -x

theorem IbnSahl01_ParabolicLatusRectum_true : IbnSahl01_ParabolicLatusRectum := by
  intro f x y _ _ _
  exact ⟨by ring, -x, by ring, rfl⟩

/-- Ibn Sahl, *On Burning Instruments* (Rashed 1990, pp. 470–471): Parabolic burning mirror law
of reflection — `HA = LA = x + f`, and tangent `t = (2x, y)` makes equal angles with the axial
ray `(1, 0)` and the focal ray `H - A = (x - f, y)`. -/
def IbnSahl02_ParabolicMirrorReflection : Prop :=
  ∀ f x y : ℝ, 0 < f → 0 < x → y ^ 2 = 4 * f * x →
    let HA := Real.sqrt ((x - f) ^ 2 + y ^ 2)
    let LA := f - (-x)
    HA = LA ∧
    (2 * x) * (x - f) + y * y = ((2 * x) * 1 + y * 0) * HA

theorem IbnSahl02_ParabolicMirrorReflection_true : IbnSahl02_ParabolicMirrorReflection := by
  intro f x y hf hx hy
  dsimp only
  have hsq : (x - f) ^ 2 + y ^ 2 = (x + f) ^ 2 := by linear_combination hy
  have hHA : Real.sqrt ((x - f) ^ 2 + y ^ 2) = x + f := by
    rw [hsq, Real.sqrt_sq (by linarith)]
  rw [hHA]
  constructor
  · ring
  · linear_combination hy

/-- Ibn Sahl, *On Burning Instruments* (Rashed 1990, pp. 487–488): Focus-directrix characterization
and constant cord-sum for Ibn Sahl's continuous mechanical parabola-drawing device. -/
def IbnSahl03_ParabolaFocusDirectrix : Prop :=
  ∀ f x y c : ℝ, 0 < f → 0 ≤ x → x ≤ c → y ^ 2 = 4 * f * x →
    Real.sqrt ((x - f) ^ 2 + y ^ 2) = x + f ∧
    Real.sqrt ((x - f) ^ 2 + y ^ 2) + (c - x) = c + f

theorem IbnSahl03_ParabolaFocusDirectrix_true : IbnSahl03_ParabolaFocusDirectrix := by
  intro f x y c hf hx _ hy
  have hsq : (x - f) ^ 2 + y ^ 2 = (x + f) ^ 2 := by linear_combination hy
  have hrt : Real.sqrt ((x - f) ^ 2 + y ^ 2) = x + f := by
    rw [hsq, Real.sqrt_sq (by linarith)]
  exact ⟨hrt, by linarith⟩

/-- Ibn Sahl, *On Burning Instruments* (Rashed 1990, pp. 476–477): Ellipsoidal burning mirror —
`PF1 + PF2 = 2a` and tangent `t = (-a^2 y, b^2 x)` reflects rays from focus `F1 = (-c, 0)` to
focus `F2 = (c, 0)`. -/
def IbnSahl04_EllipsoidalMirrorReflection : Prop :=
  ∀ a b c x y : ℝ, 0 < b → b < a → 0 < c → c ^ 2 = a ^ 2 - b ^ 2 →
    x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1 →
    let PF1 := Real.sqrt ((x + c) ^ 2 + y ^ 2)
    let PF2 := Real.sqrt ((x - c) ^ 2 + y ^ 2)
    let tx := -(a ^ 2 * y)
    let ty := b ^ 2 * x
    PF1 + PF2 = 2 * a ∧
    (tx * (x + c) + ty * y) / PF1 = -((tx * (x - c) + ty * y) / PF2)

theorem IbnSahl04_EllipsoidalMirrorReflection_true : IbnSahl04_EllipsoidalMirrorReflection := by
  intro a b c x y hb hba hc hc2 hell
  dsimp only
  have ha : 0 < a := by linarith
  have ha0 := ne_of_gt ha
  have hb0 := ne_of_gt hb
  have hell2 : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
    have h1 := hell
    field_simp [ha0, hb0] at h1
    linear_combination h1
  have hca : c < a := by nlinarith
  have hx_le : x ^ 2 ≤ a ^ 2 := by
    have hnn : 0 ≤ a ^ 2 * y ^ 2 := by positivity
    have hbx : b ^ 2 * x ^ 2 ≤ b ^ 2 * a ^ 2 := by linarith
    have hb2 : 0 < b ^ 2 := by positivity
    nlinarith
  have hx_lo : -a ≤ x := by nlinarith
  have hx_hi : x ≤ a := by nlinarith
  have hpos1 : 0 < a + c * x / a := by
    have h1 : 0 < a ^ 2 + c * x := by nlinarith
    have h2 : a + c * x / a = (a ^ 2 + c * x) / a := by field_simp [ha0] <;> ring
    rw [h2]; exact div_pos h1 ha
  have hpos2 : 0 < a - c * x / a := by
    have h1 : 0 < a ^ 2 - c * x := by nlinarith
    have h2 : a - c * x / a = (a ^ 2 - c * x) / a := by field_simp [ha0] <;> ring
    rw [h2]; exact div_pos h1 ha
  have hsq1 : (x + c) ^ 2 + y ^ 2 = (a + c * x / a) ^ 2 := by
    have hmul : a ^ 2 * ((x + c) ^ 2 + y ^ 2) = (a ^ 2 + c * x) ^ 2 := by
      linear_combination hell2 - (x ^ 2 - a ^ 2) * hc2
    have hrhs : (a + c * x / a) ^ 2 = (a ^ 2 + c * x) ^ 2 / a ^ 2 := by
      field_simp [ha0] <;> ring
    rw [hrhs, eq_div_iff (pow_ne_zero 2 ha0)]
    linear_combination hmul
  have hsq2 : (x - c) ^ 2 + y ^ 2 = (a - c * x / a) ^ 2 := by
    have hmul : a ^ 2 * ((x - c) ^ 2 + y ^ 2) = (a ^ 2 - c * x) ^ 2 := by
      linear_combination hell2 - (x ^ 2 - a ^ 2) * hc2
    have hrhs : (a - c * x / a) ^ 2 = (a ^ 2 - c * x) ^ 2 / a ^ 2 := by
      field_simp [ha0] <;> ring
    rw [hrhs, eq_div_iff (pow_ne_zero 2 ha0)]
    linear_combination hmul
  have hPF1 : Real.sqrt ((x + c) ^ 2 + y ^ 2) = a + c * x / a := by
    rw [hsq1, Real.sqrt_sq (le_of_lt hpos1)]
  have hPF2 : Real.sqrt ((x - c) ^ 2 + y ^ 2) = a - c * x / a := by
    rw [hsq2, Real.sqrt_sq (le_of_lt hpos2)]
  rw [hPF1, hPF2]
  constructor
  · ring
  · have hdot1 : -(a ^ 2 * y) * (x + c) + b ^ 2 * x * y = -(a * c * y) * (a + c * x / a) := by
      have hmul : a * (-(a ^ 2 * y) * (x + c) + b ^ 2 * x * y) = -(a * c * y) * (a ^ 2 + c * x) := by
        linear_combination (a * x * y) * hc2
      have hrhs : -(a * c * y) * (a + c * x / a) = -(a * c * y) * (a ^ 2 + c * x) / a := by
        field_simp [ha0] <;> ring
      rw [hrhs, eq_div_iff ha0]
      linear_combination hmul
    have hdot2 : -(a ^ 2 * y) * (x - c) + b ^ 2 * x * y = (a * c * y) * (a - c * x / a) := by
      have hmul : a * (-(a ^ 2 * y) * (x - c) + b ^ 2 * x * y) = (a * c * y) * (a ^ 2 - c * x) := by
        linear_combination (a * x * y) * hc2
      have hrhs : (a * c * y) * (a - c * x / a) = (a * c * y) * (a ^ 2 - c * x) / a := by
        field_simp [ha0] <;> ring
      rw [hrhs, eq_div_iff ha0]
      linear_combination hmul
    rw [hdot1, hdot2, mul_div_cancel_right₀ _ (ne_of_gt hpos1),
        mul_div_cancel_right₀ _ (ne_of_gt hpos2)]

/-- Ibn Sahl, *On Burning Instruments* (Rashed 1990, p. 478): **Snell's Law of Refraction** via
Ibn Sahl's characteristic crystal ratio `sin i1 / sin i2 = (CG / CH) / (CG / CE) = CE / CH = 1 / n`. -/
def IbnSahl05_SnellsLawRatio : Prop :=
  ∀ CG CH CE n : ℝ, 0 < CG → 0 < CH → 0 < CE → 0 < n →
    CE / CH = 1 / n → (CG / CH) / (CG / CE) = 1 / n

theorem IbnSahl05_SnellsLawRatio_true : IbnSahl05_SnellsLawRatio := by
  intro CG CH CE n hCG hCH hCE hn hrat
  have hsimp : (CG / CH) / (CG / CE) = CE / CH := by
    field_simp [ne_of_gt hCG, ne_of_gt hCH, ne_of_gt hCE] <;> ring
  rw [hsimp, hrat]

/-- Ibn Sahl, *On Burning Instruments* (Rashed 1990, pp. 478–481): Hyperbola eccentricity
`a / c = 1 / n`, latus rectum `2 b^2 / a = 2a(n^2 - 1)`, and focal difference `TA - TL = 2a`. -/
def IbnSahl06_HyperbolaEccentricity : Prop :=
  ∀ a b c n x y : ℝ, 0 < a → 0 < b → 1 < n → c = n * a → b ^ 2 = c ^ 2 - a ^ 2 →
    a ≤ x → x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 1 →
    a / c = 1 / n ∧
    2 * b ^ 2 / a = 2 * a * (n ^ 2 - 1) ∧
    Real.sqrt ((x + c) ^ 2 + y ^ 2) - Real.sqrt ((x - c) ^ 2 + y ^ 2) = 2 * a

theorem IbnSahl06_HyperbolaEccentricity_true : IbnSahl06_HyperbolaEccentricity := by
  intro a b c n x y ha hb hn hc hb2 hax hhyp
  have ha0 := ne_of_gt ha
  have hb0 := ne_of_gt hb
  have hn0 : n ≠ 0 := by linarith
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero hn0 ha0
  have hhyp2 : b ^ 2 * x ^ 2 - a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
    have h1 := hhyp
    field_simp [ha0, hb0] at h1
    linear_combination h1
  have hsq1 : (x + c) ^ 2 + y ^ 2 = (n * x + a) ^ 2 := by
    have hmul : a ^ 2 * ((x + c) ^ 2 + y ^ 2) = a ^ 2 * (n * x + a) ^ 2 := by
      rw [hc] at hb2 ⊢
      linear_combination -hhyp2 + (x ^ 2 - a ^ 2) * hb2
    exact mul_left_cancel₀ (pow_ne_zero 2 ha0) hmul
  have hsq2 : (x - c) ^ 2 + y ^ 2 = (n * x - a) ^ 2 := by
    have hmul : a ^ 2 * ((x - c) ^ 2 + y ^ 2) = a ^ 2 * (n * x - a) ^ 2 := by
      rw [hc] at hb2 ⊢
      linear_combination -hhyp2 + (x ^ 2 - a ^ 2) * hb2
    exact mul_left_cancel₀ (pow_ne_zero 2 ha0) hmul
  have hnn1 : 0 ≤ n * x + a := by nlinarith
  have hnn2 : 0 ≤ n * x - a := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; field_simp [ha0, hn0] <;> ring
  · rw [hb2, hc]; field_simp [ha0] <;> ring
  · rw [hsq1, hsq2, Real.sqrt_sq hnn1, Real.sqrt_sq hnn2]; ring

/-- Ibn Sahl, *On Burning Instruments* (Rashed 1990, pp. 479–480): **Plano-convex hyperboloidal
anaclastic burning lens** — an axial ray `(1, 0)` hitting `x^2/a^2 - y^2/b^2 = 1` (`c = n*a`)
at `T = (x, y)` (`x ≥ a, y > 0`) refracts to focus `A = (-c, 0)` with exact Snell's Law
`|(T - A) × N| / |T - A| = n * |(1, 0) × N|`. -/
def IbnSahl07_HyperboloidalLens : Prop :=
  ∀ a b c n x y : ℝ, 0 < a → 0 < b → 1 < n → c = n * a → b ^ 2 = c ^ 2 - a ^ 2 →
    a ≤ x → 0 < y → x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 = 1 →
    let Nx := b ^ 2 * x
    let Ny := -(a ^ 2 * y)
    let TA := Real.sqrt ((x + c) ^ 2 + y ^ 2)
    let crossIn := 1 * Ny - 0 * Nx
    let crossOut := (x + c) * Ny - y * Nx
    |crossOut| / TA = n * |crossIn|

theorem IbnSahl07_HyperboloidalLens_true : IbnSahl07_HyperboloidalLens := by
  intro a b c n x y ha hb hn hc hb2 hax hy hhyp
  dsimp only
  have ha0 := ne_of_gt ha
  have hb0 := ne_of_gt hb
  have hhyp2 : b ^ 2 * x ^ 2 - a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2 := by
    have h1 := hhyp
    field_simp [ha0, hb0] at h1
    linear_combination h1
  have hsq : (x + c) ^ 2 + y ^ 2 = (n * x + a) ^ 2 := by
    have hmul : a ^ 2 * ((x + c) ^ 2 + y ^ 2) = a ^ 2 * (n * x + a) ^ 2 := by
      rw [hc] at hb2 ⊢
      linear_combination -hhyp2 + (x ^ 2 - a ^ 2) * hb2
    exact mul_left_cancel₀ (pow_ne_zero 2 ha0) hmul
  have hposTA : 0 < n * x + a := by nlinarith
  have hTA : Real.sqrt ((x + c) ^ 2 + y ^ 2) = n * x + a := by
    rw [hsq, Real.sqrt_sq (le_of_lt hposTA)]
  have hcross : (x + c) * -(a ^ 2 * y) - y * (b ^ 2 * x) = -(n * a ^ 2 * y * (n * x + a)) := by
    rw [hc] at hb2 ⊢
    linear_combination -(x * y) * hb2
  have hcin : 1 * -(a ^ 2 * y) - 0 * (b ^ 2 * x) = -(a ^ 2 * y) := by ring
  rw [hTA, hcross, hcin, abs_neg, abs_neg]
  have hpos1 : 0 < n * a ^ 2 * y * (n * x + a) := by positivity
  have hpos2 : 0 < a ^ 2 * y := by positivity
  rw [abs_of_pos hpos1, abs_of_pos hpos2]
  field_simp [ne_of_gt hposTA] <;> ring

/-! ## Section 4: Ibn al-Haytham — *Completion of the Conics* (10 problems: 9 true, 1 false) -/

/-- *Completion of the Conics* P1 (Props. 1–2; Hogendijk 1985, p. 7): For parabola `y^2 = r*x`,
every tangent satisfies `BK / KA > 2`, and every `α > 2` is realized uniquely at
`x0 = r / (α^2 - 4)`. -/
def HaythamConics01_ParabolaTangentRatio : Prop :=
  ∀ r : ℝ, 0 < r →
    (∀ x0 y0 : ℝ, 0 < x0 → y0 ^ 2 = r * x0 →
      2 < Real.sqrt ((2 * x0) ^ 2 + y0 ^ 2) / x0) ∧
    (∀ α : ℝ, 2 < α →
      ∃ x0 y0 : ℝ, 0 < x0 ∧ y0 ^ 2 = r * x0 ∧
        Real.sqrt ((2 * x0) ^ 2 + y0 ^ 2) / x0 = α)

theorem HaythamConics01_ParabolaTangentRatio_true : HaythamConics01_ParabolaTangentRatio := by
  intro r hr
  constructor
  · intro x0 y0 hx0 hy0
    have hgt : (2 * x0) ^ 2 < (2 * x0) ^ 2 + y0 ^ 2 := by
      have : 0 < r * x0 := mul_pos hr hx0
      linarith
    have hlt : 2 * x0 < Real.sqrt ((2 * x0) ^ 2 + y0 ^ 2) := by
      calc 2 * x0 = Real.sqrt ((2 * x0) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt ((2 * x0) ^ 2 + y0 ^ 2) := Real.sqrt_lt_sqrt (by positivity) hgt
    rw [lt_div_iff₀ hx0]
    exact hlt
  · intro α hα
    have hden : 0 < α ^ 2 - 4 := by nlinarith
    let x0 : ℝ := r / (α ^ 2 - 4)
    have hx0 : 0 < x0 := div_pos hr hden
    refine ⟨x0, Real.sqrt (r * x0), hx0, Real.sq_sqrt (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    have hrad : (2 * x0) ^ 2 + r * x0 = (α * x0) ^ 2 := by
      dsimp [x0]
      field_simp [ne_of_gt hden]
      ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    field_simp [ne_of_gt hx0] <;> ring

/-- *Completion of the Conics* P1 (Props. 3–4; Hogendijk 1985, p. 8): Harmonic polar product
`EF · EK = EA^2` on central conics (`x^2 / a^2 ± y^2 / b^2 = 1`). -/
def HaythamConics02_CentralConicPolar : Prop :=
  ∀ a x0 xK : ℝ, 0 < a → x0 ≠ 0 →
    (x0 / a ^ 2) * xK = 1 → x0 * xK = a ^ 2

theorem HaythamConics02_CentralConicPolar_true : HaythamConics02_CentralConicPolar := by
  intro a x0 xK ha _ htan
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
  field_simp [ha2] at htan
  linear_combination htan

/-- *Completion of the Conics* P2 (Prop. 7n–p; Hogendijk 1985, pp. 13, 16): Ibn al-Haytham's
claim that for an ellipse `x^2/a^2 + y^2/b^2 = 1` (`0 < b ≤ a`), a tangent `BS` with
`BS / SD = α` exists for every positive ratio `α > 0` — FALSE (impossible for all `α ≥ 1`). -/
def HaythamConics03_P2EllipseDiorismos : Prop :=
  ∀ a b α : ℝ, 0 < b → b ≤ a → 0 < α →
    ∃ x y : ℝ, 0 < x ∧ x < a ∧
      x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1 ∧
      (a ^ 2 / x - x) ^ 2 + y ^ 2 = α ^ 2 * (a ^ 2 / x + a) ^ 2

theorem HaythamConics03_P2EllipseDiorismos_false : ¬ HaythamConics03_P2EllipseDiorismos := by
  intro h
  obtain ⟨x, y, hx0, hx2, hell, hrat⟩ := h 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hxne : x ≠ 0 := ne_of_gt hx0
  have hy2 : y ^ 2 = 1 - x ^ 2 / 4 := by linarith
  have heq : (4 - x ^ 2) ^ 2 + x ^ 2 * y ^ 2 = (4 + 2 * x) ^ 2 := by
    have h1 := hrat
    field_simp [hxne] at h1
    linear_combination h1
  have hpoly : (3 / 4 : ℝ) * x ^ 2 * (x ^ 2 - 4) - 8 * x ^ 2 - 16 * x = 0 := by
    linear_combination heq - x ^ 2 * hy2
  have hx2lt : x ^ 2 - 4 < 0 := by nlinarith
  have hneg : (3 / 4 : ℝ) * x ^ 2 * (x ^ 2 - 4) - 8 * x ^ 2 - 16 * x < 0 := by nlinarith
  linarith

/-- *Completion of the Conics* P3 (Props. 8–9; Hogendijk 1985, p. 17): Apollonius circle locus
`TA^2 = α^2 * TE^2` (`0 < α < 1`) with center `F = (-d α^2 / (2(1 - α^2)), 0)` and radius
`d α / (2(1 - α^2))`. -/
def HaythamConics04_P3TangentRadiusCircle : Prop :=
  ∀ d α x y : ℝ, 0 < d → 0 < α → α < 1 →
    let xF := -(d * α ^ 2) / (2 * (1 - α ^ 2))
    let R := d * α / (2 * (1 - α ^ 2))
    (x ^ 2 + y ^ 2 = α ^ 2 * ((x - d / 2) ^ 2 + y ^ 2)) ↔
    ((x - xF) ^ 2 + y ^ 2 = R ^ 2)

theorem HaythamConics04_P3TangentRadiusCircle_true : HaythamConics04_P3TangentRadiusCircle := by
  intro d α x y _ hα0 hα1
  dsimp only
  have h1a : 0 < 1 - α ^ 2 := by nlinarith
  have h1a0 : 1 - α ^ 2 ≠ 0 := ne_of_gt h1a
  have hdiff :
      (x ^ 2 + y ^ 2) - α ^ 2 * ((x - d / 2) ^ 2 + y ^ 2) =
      (1 - α ^ 2) * ((x - -(d * α ^ 2) / (2 * (1 - α ^ 2))) ^ 2 + y ^ 2 -
        (d * α / (2 * (1 - α ^ 2))) ^ 2) := by
    field_simp [h1a0]
    ring
  constructor
  · intro h
    have h0 : (1 - α ^ 2) * ((x - -(d * α ^ 2) / (2 * (1 - α ^ 2))) ^ 2 + y ^ 2 -
        (d * α / (2 * (1 - α ^ 2))) ^ 2) = 0 := by linarith
    have hfac := (mul_eq_zero.mp h0).resolve_left h1a0
    linarith
  · intro h
    have h0 : (x - -(d * α ^ 2) / (2 * (1 - α ^ 2))) ^ 2 + y ^ 2 -
        (d * α / (2 * (1 - α ^ 2))) ^ 2 = 0 := by linarith
    rw [h0, mul_zero] at hdiff
    linarith

/-- *Completion of the Conics* P4 (Props. 10–11; Hogendijk 1985, p. 17): For two tangents to
parabola `y^2 = r*x` at `G = (x1, y1)` and `A = (x2, y2)` intersecting at `D`, the axis-parallel
through `A` meets tangent `GD` at `T1` with `D` the exact midpoint of `G T1` (`GD = DT1`). -/
def HaythamConics05_P4ParabolaTangentBisection : Prop :=
  ∀ r x1 y1 x2 y2 xD yD xT1 : ℝ, 0 < r → y1 ≠ y2 → y1 ≠ 0 →
    y1 ^ 2 = r * x1 → y2 ^ 2 = r * x2 →
    2 * y1 * yD = r * (xD + x1) →
    2 * y2 * yD = r * (xD + x2) →
    2 * y1 * y2 = r * (xT1 + x1) →
    2 * xD = x1 + xT1 ∧ 2 * yD = y1 + y2 ∧
    (xD - x1) ^ 2 + (yD - y1) ^ 2 = (xT1 - xD) ^ 2 + (y2 - yD) ^ 2

theorem HaythamConics05_P4ParabolaTangentBisection_true :
    HaythamConics05_P4ParabolaTangentBisection := by
  intro r x1 y1 x2 y2 xD yD xT1 hr hne hy1 hp1 hp2 ht1 ht2 hT1
  have hr0 := ne_of_gt hr
  have hyD : 2 * yD = y1 + y2 := by
    have hsub : (y1 - y2) * (2 * yD - (y1 + y2)) = 0 := by
      linear_combination ht1 - ht2 + hp2 - hp1
    have h0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hxD : 2 * xD = x1 + xT1 := by
    have hmul : r * (2 * xD - (x1 + xT1)) = 0 := by
      linear_combination -2 * ht1 + hT1 + 2 * hp1 + 2 * y1 * hyD
    have h0 := (mul_eq_zero.mp hmul).resolve_left hr0
    linarith
  refine ⟨hxD, hyD, ?_⟩
  linear_combination (xT1 - x1) * hxD + (y2 - y1) * hyD

/-- *Completion of the Conics* P8 (Props. 24–25; Hogendijk 1985, p. 25): Constructing diameter `d`
from prescribed product `d * r = c` using Apollonius VII.12–13 invariant `d^2 ± dr = d0^2 ± a0^2`. -/
def HaythamConics06_P8DiameterLatusProduct : Prop :=
  (∀ d r d0 a0 c : ℝ, d ^ 2 - d * r = d0 ^ 2 - a0 ^ 2 → d * r = c →
    d ^ 2 = d0 ^ 2 - a0 ^ 2 + c) ∧
  (∀ d r d0 a0 c : ℝ, d ^ 2 + d * r = d0 ^ 2 + a0 ^ 2 → d * r = c →
    d ^ 2 = d0 ^ 2 + a0 ^ 2 - c)

theorem HaythamConics06_P8DiameterLatusProduct_true : HaythamConics06_P8DiameterLatusProduct := by
  exact ⟨fun d r d0 a0 c h1 h2 => by linarith, fun d r d0 a0 c h1 h2 => by linarith⟩

/-- *Completion of the Conics* P9 (Prop. 26; Hogendijk 1985, p. 26): For a hyperbola with
`d^2 - d*r = d0^2 - a0^2` and prescribed sum `d + r = c`, `x = d - r` satisfies the quadratic
`x * (x + c) = 2 * (d0^2 - a0^2)`. -/
def HaythamConics07_P9HyperbolaSum : Prop :=
  ∀ d r d0 a0 c x : ℝ,
    d ^ 2 - d * r = d0 ^ 2 - a0 ^ 2 → d + r = c → x = d - r →
    x * (x + c) = 2 * (d0 ^ 2 - a0 ^ 2)

theorem HaythamConics07_P9HyperbolaSum_true : HaythamConics07_P9HyperbolaSum := by
  intro d r d0 a0 c x hinv hsum hx
  subst hx
  linear_combination 2 * hinv - (d - r) * hsum

/-- *Completion of the Conics* P9 (Prop. 27a–k; Hogendijk 1985, p. 26): For an ellipse with
`d^2 + d*r = d0^2 + a0^2` and prescribed sum `d + r = c > 0`, `d = (d0^2 + a0^2) / c`. -/
def HaythamConics08_P9EllipseSum : Prop :=
  ∀ d r d0 a0 c : ℝ, 0 < c →
    d ^ 2 + d * r = d0 ^ 2 + a0 ^ 2 → d + r = c →
    d = (d0 ^ 2 + a0 ^ 2) / c

theorem HaythamConics08_P9EllipseSum_true : HaythamConics08_P9EllipseSum := by
  intro d r d0 a0 c hc hinv hsum
  rw [eq_div_iff (ne_of_gt hc)]
  linear_combination hinv - d * hsum

/-- *Completion of the Conics* P10 (Prop. 27l–p; Hogendijk 1985, p. 26): Diameter `d` from
prescribed ratio `d / r = c` on an ellipse (`c > 0`) and on a non-equilateral hyperbola
(`c > 0, c ≠ 1`). -/
def HaythamConics09_P10Ratio : Prop :=
  (∀ d r d0 a0 c : ℝ, 0 < r → 0 < c →
    d ^ 2 + d * r = d0 ^ 2 + a0 ^ 2 → d / r = c →
    d ^ 2 = (c / (c + 1)) * (d0 ^ 2 + a0 ^ 2)) ∧
  (∀ d r d0 a0 c : ℝ, 0 < r → 0 < c → c ≠ 1 →
    d ^ 2 - d * r = d0 ^ 2 - a0 ^ 2 → d / r = c →
    d ^ 2 = (c / (c - 1)) * (d0 ^ 2 - a0 ^ 2))

theorem HaythamConics09_P10Ratio_true : HaythamConics09_P10Ratio := by
  constructor
  · intro d r d0 a0 c hr hc hinv hrat
    have hd : d = c * r := (div_eq_iff (ne_of_gt hr)).mp hrat
    have hc1 : c + 1 ≠ 0 := by linarith
    have hmul : (c + 1) * d ^ 2 = c * (d0 ^ 2 + a0 ^ 2) := by
      linear_combination c * hinv + d * hd
    field_simp [hc1]
    linear_combination hmul
  · intro d r d0 a0 c hr hc hc1 hinv hrat
    have hd : d = c * r := (div_eq_iff (ne_of_gt hr)).mp hrat
    have hcm : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
    have hmul : (c - 1) * d ^ 2 = c * (d0 ^ 2 - a0 ^ 2) := by
      linear_combination c * hinv - d * hd
    field_simp [hcm]
    linear_combination hmul

/-- *Completion of the Conics* P11 (Props. 28–29; Hogendijk 1985, pp. 26–27): For a secant
through external axis point `D = (-h, 0)` cutting parabola `y^2 = r*x` at distinct points
`B = (xB, yB)` and `G = (xG, yG)` with slope `m` (`m^2 = r / z`), the chord satisfies
`BG^2 = (z + r) * (z - 4h)`. -/
def HaythamConics10_P11ParabolaChord : Prop :=
  ∀ r h z m xB yB xG yG : ℝ, 0 < r → 0 < h → 0 < z →
    m ^ 2 = r / z → xB ≠ xG →
    yB ^ 2 = r * xB → yG ^ 2 = r * xG →
    yB = m * (xB + h) → yG = m * (xG + h) →
    (xG - xB) ^ 2 + (yG - yB) ^ 2 = (z + r) * (z - 4 * h)

theorem HaythamConics10_P11ParabolaChord_true : HaythamConics10_P11ParabolaChord := by
  intro r h z m xB yB xG yG hr _ hz hm2 hne hpB hpG hlB hlG
  have hr0 := ne_of_gt hr
  have hz0 := ne_of_gt hz
  have hqB : xB ^ 2 + (2 * h - z) * xB + h ^ 2 = 0 := by
    have h1 : (r / z) * (xB + h) ^ 2 = r * xB := by
      have : yB ^ 2 = m ^ 2 * (xB + h) ^ 2 := by rw [hlB]; ring
      rw [hm2] at this
      linarith
    field_simp [hz0] at h1
    linear_combination h1
  have hqG : xG ^ 2 + (2 * h - z) * xG + h ^ 2 = 0 := by
    have h1 : (r / z) * (xG + h) ^ 2 = r * xG := by
      have : yG ^ 2 = m ^ 2 * (xG + h) ^ 2 := by rw [hlG]; ring
      rw [hm2] at this
      linarith
    field_simp [hz0] at h1
    linear_combination h1
  have hsum : xB + xG = z - 2 * h := by
    have hsub : (xB - xG) * (xB + xG - (z - 2 * h)) = 0 := by
      linear_combination hqB - hqG
    have h0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hprod : xB * xG = h ^ 2 := by
    linear_combination -hqB + xB * hsum
  have hdx2 : (xG - xB) ^ 2 = z * (z - 4 * h) := by
    linear_combination (xB + xG + z - 2 * h) * hsum - 4 * hprod
  have hdy2 : (yG - yB) ^ 2 = (r / z) * (xG - xB) ^ 2 := by
    rw [hlB, hlG]
    have : (m * (xG + h) - m * (xB + h)) ^ 2 = m ^ 2 * (xG - xB) ^ 2 := by ring
    rw [this, hm2]
  rw [hdy2, hdx2]
  field_simp [hz0]

end OldestOpen1277.Wave8DiophantusTusi
