import Mathlib

/-!
# Wave 6A: Liu Hui (*Jiuzhang suanshu zhu*), Bhāskara I (*Āryabhaṭīyabhāṣya* & *Mahābhāskarīya*), *Liber Mahameleth*, & Domninus of Larissa

Formal statements and kernel-verified resolutions for the 45 Wave 6A problems extracted from
five primary texts in `survey-100-1277/problems/`:

1. **Liu Hui (*Jiuzhang suanshu zhu*, 263 CE)** — 13 entries covering circle-cutting (*geyuan*)
   polygon side-doubling and area recurrences, the 96-gon/192-gon double inequality
   `314 + 64/625 < 100π < 314 + 169/625`, the refined ratios `157/50 < π < 3927/1250`,
   inscribed-to-circumscribed square ratio `1/2`, sphere-inscribed cube `d^2 = 3s^2`,
   *mouhe fanggai* bicylinder cross-section ratio `π/4`, Liu Hui's refutation of the classical
   Nine Chapters sphere volume `(9/16) d^3`, *qiandu*–*yangma*–*bienao* cuboid dissection,
   *chutong* frustum block dissection, *gougu* inscribed square and circle dissections, and
   the *chongcha* (Sea Island) double-difference surveying theorem.
2. **Bhāskara I (*Āryabhaṭīyabhāṣya*, 629 CE)** — 9 entries covering *sāgrakuṭṭākāra*
   congruences (`uddeśaka` 1–4, including the famous `N ≡ 1 (mod 2,3,4,5,6), 7 ∣ N ↔ N ≡ 301 (mod 420)`),
   *niragrakuṭṭākāra* linear Diophantine equations (`8x + 6 = 13y`, `11x - 3 = 23y`), the
   astronomical solar *ahargaṇa* pulveriser (`576x - 86688 = 210389y`), and the two Valabhī
   travel-meeting examples on *Gaṇitapāda* 31.
3. **Bhāskara I (*Mahābhāskarīya*, 629 CE)** — 5 entries covering the general parametric
   pulveriser solution lattice (`I.50`), unit-additive pulveriser scaling with the worked
   solar-minute example (`I.51 & VIII.23`), and Bhāskara I's famous rational sine approximation
   (`VII.17–19`: degree-radian equivalence, reflection symmetry, exactness at `0, π/6, π/2, 5π/6, π`,
   tight rational error bounds at `π/4` and `π/3`, and refutation as an exact global identity).
4. ***Liber Mahameleth* (c. 1140–1160 CE, Sesiano 2014)** — 12 entries covering Euclid-II.6
   quadratic commercial problems (`B.31`, `B.38`, `B.102`, `B.130`, `B.138`), market trading
   capital (`B.85`), spherical volume cubic scaling (`B.122–123`), Archimedes's crown hydrostatic
   alloy decomposition (`B.124`), arithmetic-progression worker hiring (`B.251`), solvable
   must-boiling equations (`B.184–185`), and three of the treatise's explicit impossibility
   results (`B.87` trading capital, `B.183` over-evaporated must, and `B.313` strict convex-
   combination bounds).
5. **Domninus of Larissa (*How to Take a Ratio Out of a Ratio*, c. 430–480 CE, Ruelle 1883)** —
   6 entries covering general ratio composition/subtraction, all four fourth-proportional
   constructions on Domninus's canonical example (`12:3` minus `6:4` = `8:3`), the equal-term
   shortcut (`12:3` minus `12:4` = `4:3`), and superparticular harmonic decompositions.

Every theorem is proved without `sorry`, `native_decide`, or custom axioms, using standard Lean 4
(`v4.37.0-rc2`) + Mathlib tactics only.
-/

namespace OldestOpen1277.Wave6Classics

/-! ## Auxiliary Helpers -/

/-- Bhāskara I's rational sine approximation (*Mahābhāskarīya* VII.17–19) in radians:
`B(x) = 16 x (π - x) / (5 π^2 - 4 x (π - x))`. -/
noncomputable def bhaskaraSin (x : ℝ) : ℝ :=
  16 * x * (Real.pi - x) / (5 * Real.pi ^ 2 - 4 * x * (Real.pi - x))

/-! ## Section 1: Liu Hui (*Jiuzhang suanshu zhu*, 263 CE) — 13 problems -/

/-- *Jiuzhang suanshu zhu* Juan 1 (*geyuan*, L513–527): Inscribed polygon side-doubling
recurrence `(s/2)^2 + (R - h)^2 = 2 R (R - h)` where `h = √(R^2 - (s/2)^2)`. -/
def LiuHui01_GeyuanDoubling : Prop :=
  (∀ R s : ℝ, 0 < R → 0 ≤ s → s ≤ 2 * R →
    let h := Real.sqrt (R ^ 2 - (s / 2) ^ 2)
    (s / 2) ^ 2 + (R - h) ^ 2 = 2 * R * (R - h)) ∧
  ((10 : ℝ) ^ 2 - (10 / 2) ^ 2 = 75 ∧
    (10 / 2 : ℝ) ^ 2 + (10 - Real.sqrt 75) ^ 2 = 200 - 20 * Real.sqrt 75)

theorem LiuHui01_GeyuanDoubling_true : LiuHui01_GeyuanDoubling := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro R s hR hs hs2
    dsimp only
    have hnn : 0 ≤ R ^ 2 - (s / 2) ^ 2 := by nlinarith
    have hsq : Real.sqrt (R ^ 2 - (s / 2) ^ 2) ^ 2 = R ^ 2 - (s / 2) ^ 2 := Real.sq_sqrt hnn
    linear_combination hsq
  · have h75 : Real.sqrt 75 ^ 2 = 75 := Real.sq_sqrt (by norm_num)
    linear_combination h75

/-- *Jiuzhang suanshu zhu* Juan 1 (*geyuan*, L497–505): Area of the inscribed `2n`-gon equals
`n * (s_n / 2) * R`, yielding exact area `300` for the dodecagon inscribed in a circle of
radius `R = 10` (starting from hexagon side `s_6 = 10`). -/
def LiuHui01_GeyuanAreaRecurrence : Prop :=
  (∀ n : ℕ, ∀ R s : ℝ, (2 * n : ℝ) * ((1 / 2) * R * (s / 2)) = (n : ℝ) * (s / 2) * R) ∧
  ((6 : ℚ) * (10 / 2) * 10 = 300)

theorem LiuHui01_GeyuanAreaRecurrence_true : LiuHui01_GeyuanAreaRecurrence := by
  refine ⟨fun n R s => by ring, by norm_num⟩

/-- *Jiuzhang suanshu zhu* Juan 1 (*geyuan*, L549–575): Liu Hui's 96-gon / 192-gon double
inequality `314 + 64/625 < 100π < 314 + 169/625` (`3.141024 < π < 3.142704`) and exact
*chami* difference arithmetic. -/
def LiuHui01_PiInequality192gon : Prop :=
  ((314 + 64 / 625 : ℚ) - (313 + 584 / 625) = 105 / 625) ∧
  ((313 + 584 / 625 : ℚ) + 2 * (105 / 625) = 314 + 169 / 625) ∧
  ((314 + 64 / 625 : ℝ) < 100 * Real.pi ∧ 100 * Real.pi < (314 + 169 / 625 : ℝ))

theorem LiuHui01_PiInequality192gon_true : LiuHui01_PiInequality192gon := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    linarith
  · have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    linarith

/-- *Jiuzhang suanshu zhu* Juan 1 (L583–597): Liu Hui's ratios `157/50 = 3.14` and
`3927/1250 = 3.1416` bracket `π` with `|3927/1250 - π| < 1/10000`. -/
def LiuHui01_Pi3927_1250 : Prop :=
  (157 / 50 : ℝ) < Real.pi ∧
  Real.pi < (3927 / 1250 : ℝ) ∧
  |(3927 / 1250 : ℝ) - Real.pi| < 1 / 10000

theorem LiuHui01_Pi3927_1250_true : LiuHui01_Pi3927_1250 := by
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

/-- *Jiuzhang suanshu zhu* Juan 1 (L581): The square inscribed in a circle has area equal to
half the circumscribed square (`2 s^2 = d^2 → s^2 = d^2 / 2`). -/
def LiuHui01_InscribedSquares : Prop :=
  ∀ d s : ℝ, s ^ 2 + s ^ 2 = d ^ 2 → s ^ 2 = d ^ 2 / 2

theorem LiuHui01_InscribedSquares_true : LiuHui01_InscribedSquares := by
  intro d s h
  linarith

/-- *Jiuzhang suanshu zhu* Juan 4 (L2491–2497): The cube of edge `s` inscribed in a sphere
of diameter `d` satisfies `d^2 = 3 s^2` (worked `s = 5 → f^2 = 50, d^2 = 75`). -/
def LiuHui04_InscribedCubeSphere : Prop :=
  (∀ s f d : ℝ, f ^ 2 = s ^ 2 + s ^ 2 → d ^ 2 = f ^ 2 + s ^ 2 → s ^ 2 = d ^ 2 / 3) ∧
  ((5 : ℕ) ^ 2 + 5 ^ 2 = 50 ∧ 50 + (5 : ℕ) ^ 2 = 75)

theorem LiuHui04_InscribedCubeSphere_true : LiuHui04_InscribedCubeSphere := by
  refine ⟨?_, by norm_num⟩
  intro s f d hf hd
  linarith

/-- *Jiuzhang suanshu zhu* Juan 4 (*mouhe fanggai*, L2475–2485): Constant cross-section ratio
`π / 4` between the inscribed sphere and the *mouhe fanggai* bicylinder, linking bicylinder
volume `(16/3) R^3` to sphere volume `(4/3) π R^3`. -/
def LiuHui04_MouheFanggaiRatio : Prop :=
  (∀ R z : ℝ, |z| < R →
    (Real.pi * (R ^ 2 - z ^ 2)) / (4 * (R ^ 2 - z ^ 2)) = Real.pi / 4) ∧
  (∀ R : ℝ, (Real.pi / 4) * ((16 / 3) * R ^ 3) = (4 / 3) * Real.pi * R ^ 3)

theorem LiuHui04_MouheFanggaiRatio_true : LiuHui04_MouheFanggaiRatio := by
  refine ⟨?_, fun R => by ring⟩
  intro R z hz
  have hlt : z ^ 2 < R ^ 2 := by
    have h1 : -R < z := (abs_lt.mp hz).1
    have h2 : z < R := (abs_lt.mp hz).2
    nlinarith
  have hne : R ^ 2 - z ^ 2 ≠ 0 := by linarith
  field_simp [hne]

/-- *Jiuzhang suanshu zhu* Juan 4 (L2465–2483): Refutation of the Han-era Nine Chapters
sphere volume rule `V = (9/16) d^3` — FALSE. -/
def LiuHui04_SphereNineSixteenths : Prop :=
  ∀ d : ℝ, 0 < d → (9 / 16 : ℝ) * d ^ 3 = (Real.pi / 6) * d ^ 3

theorem LiuHui04_SphereNineSixteenths_false : ¬ LiuHui04_SphereNineSixteenths := by
  intro h
  have h1 := h 1 (by norm_num)
  norm_num at h1
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  linarith

/-- *Jiuzhang suanshu zhu* Juan 5 (L2915–2927): Liu Hui's cuboid dissection into *qiandu*
(`abc/2`), *yangma* (`abc/3`), and *bienao* (`abc/6`) with invariant ratio `2 : 1`. -/
def LiuHui05_YangmaBienao : Prop :=
  ∀ a b c : ℝ,
    let Vq := a * b * c / 2
    let Vy := a * b * c / 3
    let Vb := a * b * c / 6
    Vy = 2 * Vb ∧ Vy + Vb = Vq ∧ 3 * Vy = a * b * c ∧ 6 * Vb = a * b * c

theorem LiuHui05_YangmaBienao_true : LiuHui05_YangmaBienao := by
  intro a b c
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- *Jiuzhang suanshu zhu* Juan 5 (*chutong*, L3017–3025): Block-dissection proof of the
rectangular frustum volume formula, plus worked `(1, 2, 3, 4, 1) → 19/3`. -/
def LiuHui05_ChutongDissection : Prop :=
  (∀ a1 b1 a2 b2 h : ℝ,
    a1 * b1 * h +
      (1 / 2) * (a2 - a1) * b1 * h +
      (1 / 2) * (b2 - b1) * a1 * h +
      (1 / 3) * (a2 - a1) * (b2 - b1) * h =
    (h / 6) * ((2 * a1 + a2) * b1 + (2 * a2 + a1) * b2)) ∧
  (((1 : ℚ) / 6) * ((2 * 1 + 3) * 2 + (2 * 3 + 1) * 4) = 19 / 3)

theorem LiuHui05_ChutongDissection_true : LiuHui05_ChutongDissection := by
  refine ⟨fun a1 b1 a2 b2 h => by ring, by norm_num⟩

/-- *Jiuzhang suanshu zhu* Juan 9 Prob. 15 (*gougu rongfang*, L6181–6197): Square inscribed
in right triangle `(a, b)` has side `s = ab / (a + b)`; worked `(5, 12) → 60/17 = 3 + 9/17`. -/
def LiuHui09_GouguInscribedSquare : Prop :=
  (∀ a b s : ℝ, 0 < a → 0 < b → (a - s) * (b - s) = s ^ 2 → s = a * b / (a + b)) ∧
  ((5 : ℚ) * 12 / (5 + 12) = 3 + 9 / 17)

theorem LiuHui09_GouguInscribedSquare_true : LiuHui09_GouguInscribedSquare := by
  refine ⟨?_, by norm_num⟩
  intro a b s ha hb hsim
  have hab : a + b ≠ 0 := by linarith
  rw [eq_div_iff hab]
  linear_combination -hsim

/-- *Jiuzhang suanshu zhu* Juan 9 Prob. 16 (*gougu rongyuan*, L6199–6219): Circle inscribed
in right triangle `(a, b, c)` has diameter `d = 2ab/(a+b+c) = a + b - c`; worked `(8, 15, 17) → 6`. -/
def LiuHui09_GouguInscribedCircle : Prop :=
  (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 →
    d * (a + b + c) = 2 * a * b → d = 2 * a * b / (a + b + c) ∧ d = a + b - c) ∧
  ((8 : ℚ) ^ 2 + 15 ^ 2 = 17 ^ 2 ∧ 2 * (8 : ℚ) * 15 / (8 + 15 + 17) = 6)

theorem LiuHui09_GouguInscribedCircle_true : LiuHui09_GouguInscribedCircle := by
  refine ⟨?_, by norm_num⟩
  intro a b c d ha hb hc hpyth harea
  have hsum : a + b + c ≠ 0 := by linarith
  have hd1 : d = 2 * a * b / (a + b + c) := by
    rw [eq_div_iff hsum]
    exact harea
  have h2ab : 2 * a * b = (a + b - c) * (a + b + c) := by linear_combination -hpyth
  have hd2 : d = a + b - c := by
    rw [hd1, h2ab]
    field_simp [hsum]
  exact ⟨hd1, hd2⟩

/-- *Jiuzhang suanshu zhu* Preface & *Chongcha* (Sea Island): Double-difference surveying
theorem `H = h*D/(s2 - s1) + h` and `X = s1*D/(s2 - s1)`. -/
def LiuHui09_ChongchaHaidao : Prop :=
  ∀ h D H X s1 s2 : ℝ, 0 < h → s1 < s2 →
    (H - h) * s1 = h * X → (H - h) * s2 = h * (X + D) →
    H = h * D / (s2 - s1) + h ∧ X = s1 * D / (s2 - s1)

theorem LiuHui09_ChongchaHaidao_true : LiuHui09_ChongchaHaidao := by
  intro h D H X s1 s2 hh hs h1 h2
  have hsd : s2 - s1 ≠ 0 := by linarith
  have hHh : H - h = h * D / (s2 - s1) := by
    rw [eq_div_iff hsd]
    linear_combination h2 - h1
  have hH : H = h * D / (s2 - s1) + h := by linarith
  have hXmul : h * (X * (s2 - s1)) = h * (s1 * D) := by
    linear_combination -s2 * h1 + s1 * h2
  have hXeq : X * (s2 - s1) = s1 * D := mul_left_cancel₀ (ne_of_gt hh) hXmul
  have hX : X = s1 * D / (s2 - s1) := (eq_div_iff hsd).mpr hXeq
  exact ⟨hH, hX⟩

/-! ## Section 2A: Bhāskara I (*Āryabhaṭīyabhāṣya*, 629 CE) — 9 problems -/

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 32–33, *Uddeśaka* 1 (L2219–2226):
`N % 5 = 1 ∧ N % 7 = 2 ↔ N % 35 = 16`. -/
def Bhaskara1ABh_Kuttaka01 : Prop :=
  (∀ N : ℕ, (N % 5 = 1 ∧ N % 7 = 2) ↔ N % 35 = 16) ∧
  (16 % 5 = 1 ∧ 16 % 7 = 2)

theorem Bhaskara1ABh_Kuttaka01_true : Bhaskara1ABh_Kuttaka01 := by
  refine ⟨fun N => by omega, by norm_num⟩

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 32–33, *Uddeśaka* 2 (L2228–2235):
`N % 12 = 5 ∧ N % 31 = 7 ↔ N % 372 = 317`. -/
def Bhaskara1ABh_Kuttaka02 : Prop :=
  (∀ N : ℕ, (N % 12 = 5 ∧ N % 31 = 7) ↔ N % 372 = 317) ∧
  (317 % 12 = 5 ∧ 317 % 31 = 7)

theorem Bhaskara1ABh_Kuttaka02_true : Bhaskara1ABh_Kuttaka02 := by
  refine ⟨fun N => by omega, by norm_num⟩

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 32–33, *Uddeśaka* 3 (L2237–2244):
`N % 8 = 5 ∧ N % 9 = 4 ∧ N % 7 = 1 ↔ N % 504 = 85`. -/
def Bhaskara1ABh_Kuttaka03 : Prop :=
  (∀ N : ℕ, (N % 8 = 5 ∧ N % 9 = 4 ∧ N % 7 = 1) ↔ N % 504 = 85) ∧
  (85 % 8 = 5 ∧ 85 % 9 = 4 ∧ 85 % 7 = 1)

theorem Bhaskara1ABh_Kuttaka03_true : Bhaskara1ABh_Kuttaka03 := by
  refine ⟨fun N => by omega, by norm_num⟩

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 32–33, *Uddeśaka* 4 (L2246–2253):
Bhāskara I's famous remainder problem `N ≡ 1 (mod 2,3,4,5,6), 7 ∣ N ↔ N % 420 = 301`
(family `301 + 420t`, least positive solution `301`). -/
def Bhaskara1ABh_Kuttaka04_Eggs301 : Prop :=
  (∀ N : ℕ,
    (N % 2 = 1 ∧ N % 3 = 1 ∧ N % 4 = 1 ∧ N % 5 = 1 ∧ N % 6 = 1 ∧ N % 7 = 0) ↔
    N % 420 = 301) ∧
  (∀ N : ℕ, N % 420 = 301 ↔ ∃ t : ℕ, N = 301 + 420 * t)

theorem Bhaskara1ABh_Kuttaka04_Eggs301_true : Bhaskara1ABh_Kuttaka04_Eggs301 := by
  refine ⟨fun N => by omega, ?_⟩
  intro N
  constructor
  · intro h
    exact ⟨N / 420, by omega⟩
  · rintro ⟨t, rfl⟩
    omega

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 32–33, *Uddeśaka* 5 (L2261–2272):
`8x + 6 = 13y ↔ ∃ t : ℤ, x = 9 + 13t ∧ y = 6 + 8t`. -/
def Bhaskara1ABh_Kuttaka05 : Prop :=
  (∀ x y : ℤ, 8 * x + 6 = 13 * y ↔ ∃ t : ℤ, x = 9 + 13 * t ∧ y = 6 + 8 * t) ∧
  (8 * (9 : ℤ) + 6 = 13 * 6)

theorem Bhaskara1ABh_Kuttaka05_true : Bhaskara1ABh_Kuttaka05 := by
  refine ⟨?_, by norm_num⟩
  intro x y
  constructor
  · intro h
    exact ⟨5 * (y - 6) - 3 * (x - 9), by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    omega

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 32–33, *Uddeśaka* 6 (L2274–2281):
`11x - 3 = 23y ↔ ∃ t : ℤ, x = 17 + 23t ∧ y = 8 + 11t`. -/
def Bhaskara1ABh_Kuttaka06 : Prop :=
  (∀ x y : ℤ, 11 * x - 3 = 23 * y ↔ ∃ t : ℤ, x = 17 + 23 * t ∧ y = 8 + 11 * t) ∧
  (11 * (17 : ℤ) - 3 = 23 * 8)

theorem Bhaskara1ABh_Kuttaka06_true : Bhaskara1ABh_Kuttaka06 := by
  refine ⟨?_, by norm_num⟩
  intro x y
  constructor
  · intro h
    exact ⟨(x - 17) - 2 * (y - 8), by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    omega

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 32–33, *Uddeśaka* 7 (L2287–2308):
Solar *grahakuṭṭākāra* `576 * 105345 - 86688 = 210389 * 288` and unit-subtractive basis
`576 * 94602 - 1 = 210389 * 259` with `(94602 * 86688) % 210389 = 105345`. -/
def Bhaskara1ABh_Kuttaka07_SolarAhargana : Prop :=
  576 * (105345 : ℤ) - 86688 = 210389 * 288 ∧
  576 * (94602 : ℤ) - 1 = 210389 * 259 ∧
  (94602 * 86688 : ℕ) % 210389 = 105345

theorem Bhaskara1ABh_Kuttaka07_SolarAhargana_true : Bhaskara1ABh_Kuttaka07_SolarAhargana := by
  unfold Bhaskara1ABh_Kuttaka07_SolarAhargana
  norm_num

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 31, *Uddeśaka* 1 (L2180–2190): Two travelers moving
toward each other (Valabhī `3/2`, Harukaccha `5/4`, distance `18`) meet in `6 + 6/11` days. -/
def Bhaskara1ABh_TravelOpposite : Prop :=
  (∀ v1 v2 D t : ℝ, 0 < v1 → 0 < v2 → (v1 + v2) * t = D → t = D / (v1 + v2)) ∧
  ((18 : ℚ) / (3 / 2 + 5 / 4) = 6 + 6 / 11)

theorem Bhaskara1ABh_TravelOpposite_true : Bhaskara1ABh_TravelOpposite := by
  refine ⟨?_, by norm_num⟩
  intro v1 v2 D t h1 h2 hmeet
  have hsum : v1 + v2 ≠ 0 := by linarith
  rw [eq_div_iff hsum]
  linear_combination hmeet

/-- *Āryabhaṭīyabhāṣya* on *Gaṇitapāda* 31, *Uddeśaka* 2 (L2192–2201): Two travelers moving
in the same direction (`3/2` vs `2/3`, distance `24`) meet in `28 + 4/5` days. -/
def Bhaskara1ABh_TravelSameDir : Prop :=
  (∀ v1 v2 D t : ℝ, v2 < v1 → (v1 - v2) * t = D → t = D / (v1 - v2)) ∧
  ((24 : ℚ) / (3 / 2 - 2 / 3) = 28 + 4 / 5)

theorem Bhaskara1ABh_TravelSameDir_true : Bhaskara1ABh_TravelSameDir := by
  refine ⟨?_, by norm_num⟩
  intro v1 v2 D t hlt hmeet
  have hsub : v1 - v2 ≠ 0 := by linarith
  rw [eq_div_iff hsub]
  linear_combination hmeet

/-! ## Section 2B: Bhāskara I (*Mahābhāskarīya*, 629 CE) — 5 problems -/

/-- *Mahābhāskarīya* I.50 (Shukla 1960, pp. 40–41): Parametric solution lattice of the
linear pulveriser `a*x - c = b*y` (both soundness and completeness for coprime `a, b`). -/
def Bhaskara1MBh_PulveriserFamily : Prop :=
  ∀ a b c α β : ℤ, IsCoprime a b → a * α - c = b * β →
    ∀ x y : ℤ, a * x - c = b * y ↔ ∃ m : ℤ, x = m * b + α ∧ y = m * a + β

theorem Bhaskara1MBh_PulveriserFamily_true : Bhaskara1MBh_PulveriserFamily := by
  intro a b c α β hcop h0 x y
  constructor
  · intro h
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u * (y - β) + v * (x - α), ?_, ?_⟩
    · linear_combination u * h - u * h0 - (x - α) * huv
    · linear_combination -v * h + v * h0 - (y - β) * huv
  · rintro ⟨m, rfl, rfl⟩
    linear_combination h0

/-- *Mahābhāskarīya* I.51 & VIII.23 (Shukla 1960, pp. 40–41): Unit-additive pulveriser
scaling `a*x0 + 1 = b*y0 → a*(c*x0) + c = b*(c*y0)`, plus worked solar-minute pulveriser
`207360 * 43203 - 71 = 210389 * 42581` with `43203 = 60 * 720 + 3`. -/
def Bhaskara1MBh_UnitScaling : Prop :=
  (∀ a b c x0 y0 : ℤ, a * x0 + 1 = b * y0 → a * (c * x0) + c = b * (c * y0)) ∧
  (207360 * (43203 : ℤ) - 71 = 210389 * 42581 ∧ (43203 : ℕ) = 60 * 720 + 3)

theorem Bhaskara1MBh_UnitScaling_true : Bhaskara1MBh_UnitScaling := by
  refine ⟨?_, by norm_num⟩
  intro a b c x0 y0 h
  linear_combination c * h

/-- *Mahābhāskarīya* VII.17–19 (Shukla 1960, pp. 207–209): Bhāskara I's rational sine
formula equals the degree form, is symmetric `B(π - x) = B(x)`, and equals `Real.sin x`
exactly at all five cardinal nodes `0, π/6, π/2, 5π/6, π`. -/
def Bhaskara1MBh_SineExactNodes : Prop :=
  (∀ x : ℝ, 0 ≤ x → x ≤ Real.pi →
    let θ := 180 * x / Real.pi
    4 * θ * (180 - θ) / (40500 - θ * (180 - θ)) = bhaskaraSin x) ∧
  (∀ x : ℝ, bhaskaraSin (Real.pi - x) = bhaskaraSin x) ∧
  (bhaskaraSin 0 = Real.sin 0 ∧
   bhaskaraSin (Real.pi / 6) = Real.sin (Real.pi / 6) ∧
   bhaskaraSin (Real.pi / 2) = Real.sin (Real.pi / 2) ∧
   bhaskaraSin (5 * Real.pi / 6) = Real.sin (5 * Real.pi / 6) ∧
   bhaskaraSin Real.pi = Real.sin Real.pi)

theorem Bhaskara1MBh_SineExactNodes_true : Bhaskara1MBh_SineExactNodes := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpipos : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx0 hx1
    dsimp only
    unfold bhaskaraSin
    have hden1 : 5 * Real.pi ^ 2 - 4 * x * (Real.pi - x) ≠ 0 := by
      have hid : 5 * Real.pi ^ 2 - 4 * x * (Real.pi - x) =
          4 * Real.pi ^ 2 + (2 * x - Real.pi) ^ 2 := by ring
      have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos hpipos
      have hsq : 0 ≤ (2 * x - Real.pi) ^ 2 := sq_nonneg _
      linarith
    have hnum :
        4 * (180 * x / Real.pi) * (180 - 180 * x / Real.pi) =
          8100 * (16 * x * (Real.pi - x)) / Real.pi ^ 2 := by
      field_simp [hpi]
      ring
    have hfac :
        40500 - 180 * x / Real.pi * (180 - 180 * x / Real.pi) =
          8100 * (5 * Real.pi ^ 2 - 4 * x * (Real.pi - x)) / Real.pi ^ 2 := by
      field_simp [hpi]
      ring
    rw [hnum, hfac, div_div_div_cancel_right₀ (pow_ne_zero 2 hpi),
      mul_div_mul_left _ _ (by norm_num : (8100 : ℝ) ≠ 0)]
  · intro x
    unfold bhaskaraSin
    congr 1 <;> ring
  · unfold bhaskaraSin
    simp [Real.sin_zero]
  · unfold bhaskaraSin
    rw [Real.sin_pi_div_six]
    field_simp [hpi]
    ring
  · unfold bhaskaraSin
    rw [Real.sin_pi_div_two]
    field_simp [hpi]
    ring
  · unfold bhaskaraSin
    have h56 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [h56, Real.sin_sub, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_six]
    field_simp [hpi]
    ring
  · unfold bhaskaraSin
    simp [Real.sin_pi]

/-- *Mahābhāskarīya* VII.17–19: Exact values `B(π/4) = 12/17` and `B(π/3) = 32/37`, with
tight rational accuracy bounds `|B(π/4) - sin(π/4)| < 1/750` and `|B(π/3) - sin(π/3)| < 1/800`. -/
def Bhaskara1MBh_SineAccuracy : Prop :=
  bhaskaraSin (Real.pi / 4) = 12 / 17 ∧
  |bhaskaraSin (Real.pi / 4) - Real.sin (Real.pi / 4)| < 1 / 750 ∧
  bhaskaraSin (Real.pi / 3) = 32 / 37 ∧
  |bhaskaraSin (Real.pi / 3) - Real.sin (Real.pi / 3)| < 1 / 800

theorem Bhaskara1MBh_SineAccuracy_true : Bhaskara1MBh_SineAccuracy := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hb4 : bhaskaraSin (Real.pi / 4) = 12 / 17 := by
    unfold bhaskaraSin
    field_simp [hpi]
    ring
  have hb3 : bhaskaraSin (Real.pi / 3) = 32 / 37 := by
    unfold bhaskaraSin
    field_simp [hpi]
    ring
  refine ⟨hb4, ?_, hb3, ?_⟩
  · rw [hb4, Real.sin_pi_div_four, abs_lt]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    constructor
    · by_contra h
      push Not at h
      have hprod : 0 ≤ (Real.sqrt 2 - 2 * (12 / 17 + 1 / 750)) *
          (Real.sqrt 2 + 2 * (12 / 17 + 1 / 750)) :=
        mul_nonneg (by linarith) (by linarith)
      have hexp : (Real.sqrt 2 - 2 * (12 / 17 + 1 / 750)) *
          (Real.sqrt 2 + 2 * (12 / 17 + 1 / 750)) =
          Real.sqrt 2 ^ 2 - (2 * (12 / 17 + 1 / 750)) ^ 2 := by ring
      linarith [show (2 * (12 / 17 + 1 / 750 : ℝ)) ^ 2 > 2 by norm_num]
    · by_contra h
      push Not at h
      have hprod : 0 ≤ (2 * (12 / 17 - 1 / 750) - Real.sqrt 2) *
          (2 * (12 / 17 - 1 / 750) + Real.sqrt 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hexp : (2 * (12 / 17 - 1 / 750) - Real.sqrt 2) *
          (2 * (12 / 17 - 1 / 750) + Real.sqrt 2) =
          (2 * (12 / 17 - 1 / 750)) ^ 2 - Real.sqrt 2 ^ 2 := by ring
      linarith [show (2 * (12 / 17 - 1 / 750 : ℝ)) ^ 2 < 2 by norm_num]
  · rw [hb3, Real.sin_pi_div_three, abs_lt]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    constructor
    · by_contra h
      push Not at h
      have hprod : 0 ≤ (Real.sqrt 3 - 2 * (32 / 37 + 1 / 800)) *
          (Real.sqrt 3 + 2 * (32 / 37 + 1 / 800)) :=
        mul_nonneg (by linarith) (by linarith)
      have hexp : (Real.sqrt 3 - 2 * (32 / 37 + 1 / 800)) *
          (Real.sqrt 3 + 2 * (32 / 37 + 1 / 800)) =
          Real.sqrt 3 ^ 2 - (2 * (32 / 37 + 1 / 800)) ^ 2 := by ring
      linarith [show (2 * (32 / 37 + 1 / 800 : ℝ)) ^ 2 > 3 by norm_num]
    · by_contra h
      push Not at h
      have hprod : 0 ≤ (2 * (32 / 37 - 1 / 800) - Real.sqrt 3) *
          (2 * (32 / 37 - 1 / 800) + Real.sqrt 3) :=
        mul_nonneg (by linarith) (by linarith)
      have hexp : (2 * (32 / 37 - 1 / 800) - Real.sqrt 3) *
          (2 * (32 / 37 - 1 / 800) + Real.sqrt 3) =
          (2 * (32 / 37 - 1 / 800)) ^ 2 - Real.sqrt 3 ^ 2 := by ring
      linarith [show (2 * (32 / 37 - 1 / 800 : ℝ)) ^ 2 < 3 by norm_num]

/-- *Mahābhāskarīya* VII.17–19: Claiming Bhāskara I's rational formula is exact everywhere
on `[0, π]` is FALSE (fails at `x = π/4` where `12/17 ≠ √2/2`). -/
def Bhaskara1MBh_SineExactEverywhere : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi → bhaskaraSin x = Real.sin x

theorem Bhaskara1MBh_SineExactEverywhere_false : ¬ Bhaskara1MBh_SineExactEverywhere := by
  intro h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpipos : 0 < Real.pi := Real.pi_pos
  have h4 := h (Real.pi / 4) (by linarith) (by linarith)
  have hb4 : bhaskaraSin (Real.pi / 4) = 12 / 17 := by
    unfold bhaskaraSin
    field_simp [hpi]
    ring
  rw [hb4, Real.sin_pi_div_four] at h4
  have hsq : (12 / 17 : ℝ) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by rw [h4]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = Real.sqrt 2 ^ 2 / 4 := by ring
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linarith [show (12 / 17 : ℝ) ^ 2 = 144 / 289 by norm_num]

/-! ## Section 3: *Liber Mahameleth* (c. 1140–1160 CE, Sesiano 2014) — 12 problems -/

/-- *Liber Mahameleth* B.31 (Sesiano 2014, p. lxxiv, 796): Elements II.6 quadratic identity
and worked system `u * v = 93, u - v = 28` (`u, v > 0`) → `u = 31, v = 3`. -/
def LM_B031_PriceQuantityQuad : Prop :=
  (∀ u v : ℝ, ((u + v) / 2) ^ 2 = ((u - v) / 2) ^ 2 + u * v) ∧
  (∀ u v : ℝ, 0 < u → 0 < v → (u - v = 28 ∧ u * v = 93 ↔ u = 31 ∧ v = 3))

theorem LM_B031_PriceQuantityQuad_true : LM_B031_PriceQuantityQuad := by
  refine ⟨fun u v => by ring, ?_⟩
  intro u v hu hv
  constructor
  · rintro ⟨hsub, hprod⟩
    have hfac : (v - 3) * (v + 31) = 0 := by linear_combination -v * hsub + hprod
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- *Liber Mahameleth* B.38 (Sesiano 2014, pp. 806–807): Second quadratic normal form
`r = 2q, q + r^2 = 18` (`q, r > 0`) → `r = 4, P = 16, q = 2`. -/
def LM_B038_RootPriceQuad : Prop :=
  ∀ q r : ℝ, 0 < q → 0 < r → (r = 2 * q ∧ q + r ^ 2 = 18 ↔ q = 2 ∧ r = 4)

theorem LM_B038_RootPriceQuad_true : LM_B038_RootPriceQuad := by
  intro q r hq hr
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : (r - 4) * (2 * r + 9) = 0 := by linear_combination h1 + 2 * h2
    rcases mul_eq_zero.mp hfac with ha | hb
    · exact ⟨by linarith, by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- *Liber Mahameleth* B.85 (Sesiano 2014, p. 831): Trading with `(2/3) C` at profit rate
`1/10` caficium per nummus to earn `10` caficii yields capital `C = 150`. -/
def LM_B085_TradingCapital : Prop :=
  ∀ C : ℚ, (1 / 10 : ℚ) * ((2 / 3) * C) = 10 ↔ C = 150

theorem LM_B085_TradingCapital_true : LM_B085_TradingCapital := by
  intro C
  constructor <;> intro h <;> linarith

/-- *Liber Mahameleth* B.87 (Sesiano 2014, p. 832): Explicit impossibility proof — trading
with `α * C + 10` (`α > 0, C > 0`) at rate `1/10` caficium/nummus strictly exceeds `1` caficium. -/
def LM_B087_ImpossibleTrading : Prop :=
  (∀ α C : ℝ, 0 < α → 0 < C → 1 < (1 / 10 : ℝ) * (α * C + 10)) ∧
  (¬ ∃ C : ℝ, 0 < C ∧ (1 / 10 : ℝ) * ((3 / 4) * C + 10) = 1)

theorem LM_B087_ImpossibleTrading_true : LM_B087_ImpossibleTrading := by
  have hgt : ∀ α C : ℝ, 0 < α → 0 < C → 1 < (1 / 10 : ℝ) * (α * C + 10) := by
    intro α C hα hC
    have hpos : 0 < α * C := mul_pos hα hC
    linarith
  refine ⟨hgt, ?_⟩
  rintro ⟨C, hC, heq⟩
  have h1 := hgt (3 / 4) C (by norm_num) hC
  linarith

/-- *Liber Mahameleth* B.102 (Sesiano 2014, p. 840): Profit-rate quadratic
`(7/2) r^2 + 3r = 20` (`r > 0`) has unique positive root `r = 2` (quantity `4`, price `6`). -/
def LM_B102_CaficiiQuadratic : Prop :=
  ∀ r : ℝ, 0 < r → ((7 / 2 : ℝ) * r ^ 2 + 3 * r = 20 ↔ r = 2)

theorem LM_B102_CaficiiQuadratic_true : LM_B102_CaficiiQuadratic := by
  intro r hr
  constructor
  · intro h
    have hfac : (r - 2) * (7 * r + 20) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · rintro rfl
    norm_num

/-- *Liber Mahameleth* B.122–B.123 (Sesiano 2014, pp. 852–853): Cubic scaling of spherical
volume `(D/d)^3` (`10^3 / 5^3 = 8`) and proportional pricing (`100 / 8 = 12 + 1/2`). -/
def LM_B122_SphereCubicScaling : Prop :=
  (∀ D d : ℝ, d ≠ 0 → ((Real.pi / 6) * D ^ 3) / ((Real.pi / 6) * d ^ 3) = (D / d) ^ 3) ∧
  ((10 : ℚ) ^ 3 / 5 ^ 3 = 8 ∧ (100 : ℚ) * (5 / 10) ^ 3 = 12 + 1 / 2)

theorem LM_B122_SphereCubicScaling_true : LM_B122_SphereCubicScaling := by
  refine ⟨?_, by norm_num⟩
  intro D d hd
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hd]

/-- *Liber Mahameleth* B.124 (Sesiano 2014, pp. 853–854): Archimedes's crown hydrostatic
gold-silver alloy decomposition, with worked `(S = 432, W = 500, G = 540) → (340, 160)`. -/
def LM_B124_ArchimedesCrownAlloy : Prop :=
  (∀ S W G : ℝ, 0 < S → S < G →
    let g := G * (W - S) / (G - S)
    let s := S * (G - W) / (G - S)
    g + s = W ∧ g / G + s / S = 1) ∧
  ((540 : ℚ) * (500 - 432) / (540 - 432) = 340 ∧
   (432 : ℚ) * (540 - 500) / (540 - 432) = 160)

theorem LM_B124_ArchimedesCrownAlloy_true : LM_B124_ArchimedesCrownAlloy := by
  refine ⟨?_, by norm_num⟩
  intro S W G hS hSG
  dsimp only
  have hG : G ≠ 0 := by linarith
  have hSne : S ≠ 0 := ne_of_gt hS
  have hdiff : G - S ≠ 0 := by linarith
  constructor
  · field_simp [hdiff]
    ring
  · field_simp [hG, hSne, hdiff]
    ring

/-- *Liber Mahameleth* B.130 & B.138 (Sesiano 2014, pp. 858, 862): Drapery area-weight
quadratics `w*(w + 2) = 80 → (8, 10)` and `w*(w + 2) = 24 → (4, 6)`. -/
def LM_B130_ClothQuadratics : Prop :=
  (∀ w : ℝ, 0 < w → (w * (w + 2) = 80 ↔ w = 8)) ∧
  (∀ w : ℝ, 0 < w → (w * (w + 2) = 24 ↔ w = 4))

theorem LM_B130_ClothQuadratics_true : LM_B130_ClothQuadratics := by
  constructor
  · intro w hw
    constructor
    · intro h
      have hfac : (w - 8) * (w + 10) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl; norm_num
  · intro w hw
    constructor
    · intro h
      have hfac : (w - 4) * (w + 6) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · linarith
    · rintro rfl; norm_num

/-- *Liber Mahameleth* B.183 (Sesiano 2014, p. 883): Impossible must-boiling problem —
evaporating `7` measures out of `10` when total desired evaporation is `20/3` — FALSE. -/
def LM_B183_ImpossibleBoiling : Prop :=
  ∃ e : ℚ, 0 ≤ e ∧ (7 : ℚ) + e = 10 - 10 / 3

theorem LM_B183_ImpossibleBoiling_false : ¬ LM_B183_ImpossibleBoiling := by
  rintro ⟨e, he, h⟩
  linarith

/-- *Liber Mahameleth* B.184 & B.185 (Sesiano 2014, pp. 883–887): Solvable must-boiling
problems (`(10 - 2)/3 = 8/3`, and `(x - 4) * (x / (x - 2)) * (1/3) = 5/2` for `x > 4` iff `x = 10`). -/
def LM_B184_BoilingMust : Prop :=
  ((10 - 2 : ℚ) / 3 = 2 + 2 / 3) ∧
  (∀ x : ℝ, 4 < x → ((x - 4) * (x / (x - 2)) * (1 / 3) = 5 / 2 ↔ x = 10))

theorem LM_B184_BoilingMust_true : LM_B184_BoilingMust := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  have hx2 : x - 2 ≠ 0 := by linarith
  constructor
  · intro h
    have hmul : (x - 4) * x = (15 / 2) * (x - 2) := by
      have h1 : (x - 4) * x / (x - 2) = 15 / 2 := by
        have hstep : (x - 4) * (x / (x - 2)) * (1 / 3) = (x - 4) * x / (x - 2) / 3 := by ring
        rw [hstep] at h
        linarith
      exact (div_eq_iff hx2).mp h1
    have hfac : (x - 10) * (2 * x - 3) = 0 := by linear_combination 2 * hmul
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · rintro rfl
    norm_num

/-- *Liber Mahameleth* B.251 (Sesiano 2014, pp. 948–949): Arithmetic-progression worker
wages `∑_{k=0}^{n-1} (3 + 2k) = n*(n + 2)`; total `120` gives unique `n = 10` and last wage `21`. -/
def LM_B251_WorkersAPQuad : Prop :=
  (∀ n : ℕ, (∑ k ∈ Finset.range n, (3 + 2 * k)) = n * (n + 2)) ∧
  (∀ n : ℕ, n * (n + 2) = 120 ↔ n = 10) ∧
  (3 + 2 * (10 - 1 : ℕ) = 21)

theorem LM_B251_WorkersAPQuad_true : LM_B251_WorkersAPQuad := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  · intro n
    constructor
    · intro h
      have hlt : n < 11 := by nlinarith
      have hgt : 9 < n := by nlinarith
      omega
    · rintro rfl; norm_num

/-- *Liber Mahameleth* B.313 (Sesiano 2014, pp. 1012–1013): Strict convex-combination
impossibility bounds `a < a*x + b*y < b` for `x, y > 0, x + y = 1`, and worked exchange
`(20, 30, 24) → (3/5, 2/5)` giving `12` coins of each money. -/
def LM_B313_ConvexMixtureBounds : Prop :=
  (∀ a b x y : ℝ, a < b → 0 < x → 0 < y → x + y = 1 →
    a < a * x + b * y ∧ a * x + b * y < b) ∧
  (∀ x y : ℚ, x + y = 1 ∧ 20 * x + 30 * y = 24 ↔ x = 3 / 5 ∧ y = 2 / 5) ∧
  ((20 : ℚ) * (3 / 5) = 12 ∧ (30 : ℚ) * (2 / 5) = 12)

theorem LM_B313_ConvexMixtureBounds_true : LM_B313_ConvexMixtureBounds := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro a b x y hab hx hy hxy
    constructor
    · have h1 : a * x + b * y - a = (b - a) * y := by linear_combination a * hxy
      have hpos : 0 < (b - a) * y := mul_pos (by linarith) hy
      linarith
    · have h2 : b - (a * x + b * y) = (b - a) * x := by linear_combination -b * hxy
      have hpos : 0 < (b - a) * x := mul_pos (by linarith) hx
      linarith
  · intro x y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num

/-! ## Section 4: Domninus of Larissa (*Ratio Out of a Ratio*, c. 430–480 CE, Ruelle 1883) — 6 problems -/

/-- Domninus §§1–6, 22–23 (Ruelle 1883, pp. 84–93): Ratio subtraction equals fraction
division `(a/b) / (c/d) = (a*d)/(b*c)`, inverting ratio composition. -/
def Domninus01_RatioCompositionDiv : Prop :=
  ∀ a b c d : ℚ, b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (a / b) / (c / d) = (a * d) / (b * c) ∧
    ((a * d) / (b * c)) * (c / d) = a / b

theorem Domninus01_RatioCompositionDiv_true : Domninus01_RatioCompositionDiv := by
  intro a b c d hb hc hd
  constructor <;> field_simp [hb, hc, hd]

/-- Domninus Method 1 (§§7–13, Ruelle pp. 87–89): Matching antecedent of greater ratio
(`m = a*d/c`); on `12:3` minus `6:4`, `m = 8` leaves `8:3` with `(3/2)*(8/3) = 4`. -/
def Domninus02_Method1GreaterAntecedent : Prop :=
  (∀ a b c d : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    let m := a * d / c
    a / m = c / d ∧ (a / m) * (m / b) = a / b ∧ m / b = (a * d) / (b * c)) ∧
  ((12 : ℚ) * 4 / 6 = 8 ∧ (12 : ℚ) / 8 = 6 / 4 ∧ (3 / 2 : ℚ) * (8 / 3) = 12 / 3)

theorem Domninus02_Method1GreaterAntecedent_true : Domninus02_Method1GreaterAntecedent := by
  refine ⟨?_, by norm_num⟩
  intro a b c d ha hb hc hd
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha, hb, hc, hd]

/-- Domninus Method 2 (§§14–15, Ruelle pp. 89–90, 93): Matching consequent of greater ratio
(`m = b*c/d`); on `12:3` minus `6:4`, `m = 9/2` leaves `12 / (9/2) = 8/3`. -/
def Domninus03_Method2GreaterConsequent : Prop :=
  (∀ a b c d : ℚ, b ≠ 0 → c ≠ 0 → d ≠ 0 →
    let m := b * c / d
    m / b = c / d ∧ (a / m) * (m / b) = a / b ∧ a / m = (a * d) / (b * c)) ∧
  ((3 : ℚ) * 6 / 4 = 9 / 2 ∧ (9 / 2 : ℚ) / 3 = 6 / 4 ∧ (12 : ℚ) / (9 / 2) = 8 / 3)

theorem Domninus03_Method2GreaterConsequent_true : Domninus03_Method2GreaterConsequent := by
  refine ⟨?_, by norm_num⟩
  intro a b c d hb hc hd
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hb, hc, hd]

/-- Domninus Method 3 (§§16–18, Ruelle pp. 90–91, 94): Matching antecedent of lesser ratio
(`m = b*c/a`); on `12:3` minus `6:4`, `m = 3/2` leaves `4 / (3/2) = 8/3`. -/
def Domninus04_Method3LesserAntecedent : Prop :=
  (∀ a b c d : ℚ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    let m := b * c / a
    c / m = a / b ∧ (c / d) * (d / m) = c / m ∧ d / m = (a * d) / (b * c)) ∧
  ((3 : ℚ) * 6 / 12 = 3 / 2 ∧ (6 : ℚ) / (3 / 2) = 12 / 3 ∧ (4 : ℚ) / (3 / 2) = 8 / 3)

theorem Domninus04_Method3LesserAntecedent_true : Domninus04_Method3LesserAntecedent := by
  refine ⟨?_, by norm_num⟩
  intro a b c d ha hb hc hd
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha, hb, hc, hd]

/-- Domninus Method 4 (§§19–20, Ruelle pp. 91–92, 94): Matching consequent of lesser ratio
(`m = a*d/b`); on `12:3` minus `6:4`, `m = 16` leaves `16/6 = 8/3`. -/
def Domninus05_Method4LesserConsequent : Prop :=
  (∀ a b c d : ℚ, b ≠ 0 → c ≠ 0 → d ≠ 0 →
    let m := a * d / b
    m / d = a / b ∧ (m / c) * (c / d) = m / d ∧ m / c = (a * d) / (b * c)) ∧
  ((12 : ℚ) * 4 / 3 = 16 ∧ (16 : ℚ) / 4 = 12 / 3 ∧ (16 : ℚ) / 6 = 8 / 3)

theorem Domninus05_Method4LesserConsequent_true : Domninus05_Method4LesserConsequent := by
  refine ⟨?_, by norm_num⟩
  intro a b c d hb hc hd
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hb, hc, hd]

/-- Domninus §21 (Ruelle pp. 92, 94): Equal-antecedent / equal-consequent shortcut
(`12:3` minus `12:4` = `4:3`) and superparticular harmonic decompositions (`3/2 = (4/3)*(9/8)`
and `2 = (3/2)*(4/3)`). -/
def Domninus06_EqualTermShortcut : Prop :=
  (∀ a b d : ℚ, a ≠ 0 → b ≠ 0 → d ≠ 0 → (a / b) / (a / d) = d / b) ∧
  (∀ a b c : ℚ, b ≠ 0 → c ≠ 0 → (a / b) / (c / b) = a / c) ∧
  ((12 / 3 : ℚ) / (12 / 4) = 4 / 3 ∧
   (3 / 2 : ℚ) / (4 / 3) = 9 / 8 ∧
   (2 : ℚ) / (3 / 2) = 4 / 3)

theorem Domninus06_EqualTermShortcut_true : Domninus06_EqualTermShortcut := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro a b d ha hb hd; field_simp [ha, hb, hd]
  · intro a b c hb hc; field_simp [hb, hc]

end OldestOpen1277.Wave6Classics
