import Mathlib

/-!
# Chinese Canons & Li Ye — Wave 2B (468–1259 CE)

Formal statements and verified resolutions for Wave 2B Chinese mathematical sources in
`survey-100-1277/problems/chinese/`:

1. **Zhang Qiujian (張丘建), *Zhang Qiujian suanjing* (張丘建算經, c. 468–486 CE)** —
   14 flagship statements including the complete classification of positive integer solutions to
   the **Hundred Fowls** problem (`ZhangHundredFowls3_38`, *百雞術*), arithmetic and geometric
   progressions (`ZhangTenOfficials1_18`, `ZhangWeavingAP1_22`, `ZhangWeavingAP1_23`,
   `ZhangCoinAP1_32`, `ZhangGeometricHorse2_03`), Pythagorean surveying (`ZhangReedInPond1_13`),
   linear systems (`ZhangGoldSilver1_29`, `ZhangBrocadeSystem3_12`, `ZhangThreeBrothers3_13`,
   `ZhangCompoundLoan3_34`, `ZhangWashingBowls3_37`), and refutations of the inscribed-timber
   overestimate (`ZhangTimberSquare1_19_false`) and the scribal `208` vs `108` sphere-to-cube
   corruption (`ZhangSphereToCube3_31AsWritten_false`).
2. **Wang Xiaotong (王孝通), *Jigu suanjing* (輯古算經 / 緝古算經, 626 CE)** —
   9 flagship statements verifying cubic civil-engineering and granary equations with unique
   positive roots (`JiguPlatform02`, `JiguDragonTail04`, `JiguSquareFrustum07`, `JiguGranary11`,
   `JiguGranary12`), right-triangle cubic equations (`JiguRightTriangle15`, `JiguRightTriangle17`),
   Wang Xiaotong's general biquadratic/quartic right-triangle identity (`JiguBiquadratic20`), and
   a refutation of the Problem 1 transmitted `530/700` scribal omission (`JiguMoon01AsWritten_false`).
3. **Zhen Luan (甄鸞), *Wucao suanjing* (五曹算經, c. 550–570 CE)** —
   9 flagship statements including the kernel-checked refutation of the famous false quadrilateral
   area rule `((a + c) / 2) * ((b + d) / 2)` (`WucaoQuadrilateralRule_false`) both via an explicit
   isosceles-trapezoid counterexample and Brahmagupta's cyclic upper bound on `(35, 45, 25, 15)`,
   refutations of the flawed waist-drum and drum field rules (`WucaoWaistDrum_false`,
   `WucaoDrumField_false`), and verified true problems from each of the five departments
   (`WucaoSquareField1_1`, `WucaoTroopConscription2_1`, `WucaoMilledGrain3_1`, `WucaoGranary4_7`,
   `WucaoSilkWeights5_1`, `WucaoMixedSilk5_7`).
4. **Li Ye (李冶), *Yigu yanduan* (益古演段, 1259 CE)** —
   11 flagship *tianyuan* geometric-algebraic polynomial problems (`Yigu01`, `Yigu03`, `Yigu11`,
   `Yigu21`, `Yigu23`, `Yigu31`, `Yigu43`, `Yigu45`, `Yigu55`, `Yigu62`, `Yigu64`), including the
   three-π problem (`3`, `22/7`, `157/50`) and the decimal quadratic `0.2304 s^2 + 56.24 s = 1550`.

Every resolution is proved without `sorry` or `native_decide`, using standard axioms only.
-/

namespace OldestOpen1277.ChineseWave2

/-! ## 1. Zhang Qiujian, *Zhang Qiujian suanjing* (張丘建算經, c. 468–486 CE) -/

/-- **zhang-qiujian-suanjing-1-13** (Juan 1, Problem 13). A reed protruding `3 chi` above water,
pulled `9 chi` horizontally (`10 - 1`) to the water's edge, uniquely has length `15 chi` and
water depth `12 chi`. -/
def ZhangReedInPond1_13 : Prop :=
  ∀ x d : ℚ, (x - d = 3 ∧ d ^ 2 + 9 ^ 2 = x ^ 2) ↔ (x = 15 ∧ d = 12)

theorem ZhangReedInPond1_13_true : ZhangReedInPond1_13 := by
  intro x d
  constructor
  · rintro ⟨h1, h2⟩
    have hd : d = x - 3 := by linarith
    rw [hd] at h2
    have hid : (x - 3) ^ 2 + 9 ^ 2 - x ^ 2 = 90 - 6 * x := by ring
    have hx : x = 15 := by linarith
    exact ⟨hx, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **zhang-qiujian-suanjing-1-18** (Juan 1, Problem 18). Ten officials receive gold in decreasing
arithmetic progression `a_k = a₁ - (k - 1) * d` (`k = 1..10`) with top three summing to `4 jin`
and bottom four summing to `3 jin`; this uniquely determines `d = 7/78`, `a₁ = 1 + 33/78`,
`a₁₀ = 48/78`, and middle three sum `a₄ + a₅ + a₆ = 3 + 15/78`. -/
def ZhangTenOfficials1_18 : Prop :=
  ∀ a₁ d : ℚ,
    (a₁ + (a₁ - d) + (a₁ - 2 * d) = 4 ∧
     (a₁ - 6 * d) + (a₁ - 7 * d) + (a₁ - 8 * d) + (a₁ - 9 * d) = 3) ↔
    (a₁ = 1 + 33 / 78 ∧ d = 7 / 78 ∧
     (a₁ - 3 * d) + (a₁ - 4 * d) + (a₁ - 5 * d) = 3 + 15 / 78 ∧
     a₁ - 9 * d = 48 / 78)

theorem ZhangTenOfficials1_18_true : ZhangTenOfficials1_18 := by
  intro a₁ d
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, _, _⟩
    constructor <;> linarith

/-- **zhang-qiujian-suanjing-1-19** (Juan 1, Problem 19 — FALSE). Zhang's estimate `15 cun` for
a square beam cut from a `21 cun` diameter round log fails because `15^2 + 15^2 = 450 > 441 = 21^2`
(already critiqued in Li Chunfeng's Tang commentary). -/
def ZhangTimberSquare1_19 : Prop :=
  (15 : ℕ) ^ 2 + 15 ^ 2 ≤ 21 ^ 2

theorem ZhangTimberSquare1_19_false : ¬ ZhangTimberSquare1_19 := by
  unfold ZhangTimberSquare1_19
  norm_num

/-- **zhang-qiujian-suanjing-1-22** (Juan 1, Problem 22). A skilled weaver weaving `5 chi` on
day 1 and increasing by `d chi/day` for `30` days to total `9 pi 3 zhang = 390 chi` uniquely has
`d = 16 / 29 chi` (`5 + 15/29 cun`). -/
def ZhangWeavingAP1_22 : Prop :=
  ∀ d : ℚ, ((30 : ℚ) / 2 * (2 * 5 + 29 * d) = 390) ↔ (10 * d = 5 + 15 / 29)

theorem ZhangWeavingAP1_22_true : ZhangWeavingAP1_22 := by
  intro d
  constructor <;> intro h <;> linarith

/-- **zhang-qiujian-suanjing-1-23** (Juan 1, Problem 23). An unskilled weaver decreasing uniformly
from `5 chi` on day 1 to `1 chi` on day 30 weaves `90 chi = 2 pi 1 zhang` (`1 pi = 40 chi`). -/
def ZhangWeavingAP1_23 : Prop :=
  ((5 + 1 : ℚ) / 2) * 30 = 2 * 40 + 10

theorem ZhangWeavingAP1_23_true : ZhangWeavingAP1_23 := by
  unfold ZhangWeavingAP1_23
  norm_num

/-- **zhang-qiujian-suanjing-1-29** (Juan 1, Problem 29). Seven gold cubes balance nine silver
cubes (`7g = 9s`), and swapping one cube makes the gold side `7 liang` lighter
(`(8s + g) - (6g + s) = 7`), uniquely yielding `g = 15 + 18/24` and `s = 12 + 6/24` liang. -/
def ZhangGoldSilver1_29 : Prop :=
  ∀ g s : ℚ,
    (7 * g = 9 * s ∧ (8 * s + g) - (6 * g + s) = 7) ↔
    (g = 15 + 18 / 24 ∧ s = 12 + 6 / 24)

theorem ZhangGoldSilver1_29_true : ZhangGoldSilver1_29 := by
  intro g s
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **zhang-qiujian-suanjing-1-32** (Juan 1, Problem 32). Giving `3, 4, 5, ..., 3 + (n - 1)` coins
to `n` people with average `100` coins per person uniquely yields `n = 195`. -/
def ZhangCoinAP1_32 : Prop :=
  ∀ n : ℚ, ((3 + (3 + (n - 1))) / 2 = 100) ↔ (n = 195)

theorem ZhangCoinAP1_32_true : ZhangCoinAP1_32 := by
  intro n
  constructor <;> intro h <;> linarith

/-- **zhang-qiujian-suanjing-2-03** (Juan 2, Problem 3). A horse halving its daily distance for
7 days totaling `700 li` travels `352 96/127, 176 48/127, ..., 5 65/127 li`. -/
def ZhangGeometricHorse2_03 : Prop :=
  ∀ a : ℚ,
    (a + a / 2 + a / 4 + a / 8 + a / 16 + a / 32 + a / 64 = 700) ↔
    (a = 352 + 96 / 127 ∧ a / 64 = 5 + 65 / 127)

theorem ZhangGeometricHorse2_03_true : ZhangGeometricHorse2_03 := by
  intro a
  constructor
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, _⟩
    linarith

/-- **zhang-qiujian-suanjing-3-12** (Juan 3, Problem 12). The 3×3 *fangcheng* brocade price
system uniquely yields `x = 9, y = 7, z = 4`. -/
def ZhangBrocadeSystem3_12 : Prop :=
  ∀ x y z : ℚ,
    (3 * x + 2 * y + z = 45 ∧ 2 * x + 3 * y + z = 43 ∧ x + 2 * y + 3 * z = 35) ↔
    (x = 9 ∧ y = 7 ∧ z = 4)

theorem ZhangBrocadeSystem3_12_true : ZhangBrocadeSystem3_12 := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **zhang-qiujian-suanjing-3-13** (Juan 3, Problem 13). Three brothers' silk holdings satisfying
`x + (y + z)/2 = 79`, `y + (x + z)/2 = 68`, `z + (x + y)/2 = 57` uniquely equal `(56, 34, 12)`. -/
def ZhangThreeBrothers3_13 : Prop :=
  ∀ x y z : ℚ,
    (x + (y + z) / 2 = 79 ∧ y + (x + z) / 2 = 68 ∧ z + (x + y) / 2 = 57) ↔
    (x = 56 ∧ y = 34 ∧ z = 12)

theorem ZhangThreeBrothers3_13_true : ZhangThreeBrothers3_13 := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **zhang-qiujian-suanjing-3-31** (Juan 3, Problem 31 — FALSE as written). Converting a sphere
of diameter `132 chi` to a cube under `V = (9/16) d^3` gives `s^3 = 1,293,732`, where
`108^3 + 34,020 = 1,293,732` and `3 * 108^2 + 1 = 34,993`; the transmitted Siku answer `208`
exceeds the true cube root (`208^3 > 1,293,732`). -/
def ZhangSphereToCube3_31AsWritten : Prop :=
  (208 : ℕ) ^ 3 ≤ 132 ^ 3 * 9 / 16

theorem ZhangSphereToCube3_31AsWritten_false : ¬ ZhangSphereToCube3_31AsWritten := by
  unfold ZhangSphereToCube3_31AsWritten
  norm_num

/-- **zhang-qiujian-suanjing-3-34** (Juan 3, Problem 34). Four-stage compound loan repayment
leaving `5,950` net profit uniquely determines initial principal `x = 150`. -/
def ZhangCompoundLoan3_34 : Prop :=
  ∀ x : ℚ, (((((2 * x - 100) * 3 - 200) * 4 - 300) * 5 - 400) - x = 5950) ↔ (x = 150)

theorem ZhangCompoundLoan3_34_true : ZhangCompoundLoan3_34 := by
  intro x
  constructor <;> intro h <;> linarith

/-- **zhang-qiujian-suanjing-3-37** (Juan 3, Problem 37). Washing 65 bowls (`n/2 + n/3 + n/4 = 65`)
uniquely gives `n = 60` guests. -/
def ZhangWashingBowls3_37 : Prop :=
  ∀ n : ℚ, (n / 2 + n / 3 + n / 4 = 65) ↔ (n = 60)

theorem ZhangWashingBowls3_37_true : ZhangWashingBowls3_37 := by
  intro n
  constructor <;> intro h <;> linarith

/-- **zhang-qiujian-suanjing-3-38** (Juan 3, Problem 38, 百雞術 — Hundred Fowls).
Roosters cost `5`, hens `3`, and `3` chicks cost `1`; buying `100` fowls for `100` coins
(`x + y + z = 100` and `15x + 9y + z = 300`) has as its complete set of positive integer
solutions `(4, 18, 78)`, `(8, 11, 81)`, and `(12, 4, 84)`. -/
def ZhangHundredFowls3_38 : Prop :=
  ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
    ((x + y + z = 100 ∧ 15 * x + 9 * y + z = 300) ↔
     ((x = 4 ∧ y = 18 ∧ z = 78) ∨
      (x = 8 ∧ y = 11 ∧ z = 81) ∨
      (x = 12 ∧ y = 4 ∧ z = 84)))

theorem ZhangHundredFowls3_38_true : ZhangHundredFowls3_38 := by
  intro x y z hx hy hz
  constructor
  · rintro ⟨hsum, hcost⟩
    have h74 : 7 * x + 4 * y = 100 := by omega
    have hmod : x % 4 = 0 := by omega
    have hle : x ≤ 12 := by omega
    have hcases : x = 4 ∨ x = 8 ∨ x = 12 := by omega
    rcases hcases with rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · right; right; omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> omega

/-! ## 2. Wang Xiaotong, *Jigu suanjing* (輯古算經 / 緝古算經, 626 CE) -/

/-- **wang-xiaotong-jigu-suanjing-01** (Problem 1 — FALSE as written). Midnight lunar longitude
equals `(10 + 481/700) - (9000 - 700) * (10000 / 20000) / 700 = 4 + 531/700` deg; the
transmitted Siku answer `4 + 530/700` drops the final digit `1`. -/
def JiguMoon01AsWritten : Prop :=
  (10 + 481 / 700 : ℚ) - (9000 - 700) * (10000 / 20000) / 700 = 4 + 530 / 700

theorem JiguMoon01AsWritten_false : ¬ JiguMoon01AsWritten := by
  unfold JiguMoon01AsWritten
  norm_num

/-- **wang-xiaotong-jigu-suanjing-02** (Problem 2, 仰觀臺及羨道). The observatory frustum cubic
in top width `x > 0` (`V = 1,740,000` chi³) has unique positive root `x = 70` chi, matching
County A (`531,750` chi³), County B (`1,208,250` chi³), and the ramp (`352,800` chi³). -/
def JiguPlatform02 : Prop :=
  (∀ x : ℚ, 0 < x →
    (((x + 110) / 6) * ((2 * (x + 30) + (x + 70)) * x +
      (2 * (x + 70) + (x + 30)) * (x + 20)) = 4640 * 75 * 5 ↔ x = 70)) ∧
  ((45 / 6 : ℚ) * ((2 * 130 + 140) * 85 + (2 * 140 + 130) * 90) = 1418 * 75 * 5 ∧
   (135 / 6 : ℚ) * ((2 * 100 + 130) * 70 + (2 * 130 + 100) * 85) = 3222 * 75 * 5 ∧
   (180 * 140 * (36 + 2 * 24) / 6 : ℚ) = 56 * 6300 ∧
   (90 * 70 * (30 + 2 * 24) / 6 : ℚ) = 13 * 6300)

theorem JiguPlatform02_true : JiguPlatform02 := by
  refine ⟨?_, by norm_num⟩
  intro x hx
  constructor
  · intro h
    have hfac : (x - 70) * (x ^ 2 + 240 * x + 71900 / 3) = 0 := by
      have hid :
        (x - 70) * (x ^ 2 + 240 * x + 71900 / 3) =
          (((x + 110) / 6) * ((2 * (x + 30) + (x + 70)) * x +
            (2 * (x + 70) + (x + 30)) * (x + 20)) - 4640 * 75 * 5) := by ring
      linarith
    have hpos : 0 < x ^ 2 + 240 * x + 71900 / 3 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **wang-xiaotong-jigu-suanjing-04** (Problem 4, 龍尾隄). The dragon-tail dyke cubic
`x^3 + 62x^2 + 696x = 38,448` has unique positive root `x = 18` chi (bottom width `18`, top `24`,
height `30`, length `66` chi, total volume `19,800` chi³). -/
def JiguDragonTail04 : Prop :=
  (∀ x : ℚ, 0 < x → (x ^ 3 + 62 * x ^ 2 + 696 * x = 38448 ↔ x = 18)) ∧
  ((66 * 30 * (24 + 2 * 18) / 6 : ℚ) = (2375 + 2378 + 5247) * (198 / 100))

theorem JiguDragonTail04_true : JiguDragonTail04 := by
  refine ⟨?_, by norm_num⟩
  intro x hx
  constructor
  · intro h
    have hfac : (x - 18) * (x ^ 2 + 80 * x + 2136) = 0 := by
      have hid : (x - 18) * (x ^ 2 + 80 * x + 2136) = (x ^ 3 + 62 * x ^ 2 + 696 * x) - 38448 := by
        ring
      linarith
    have hpos : 0 < x ^ 2 + 80 * x + 2136 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **wang-xiaotong-jigu-suanjing-07** (Problem 7, 亭倉). The square-frustum granary cubic
`x^3 + 15x^2 + 66x = 360` has unique positive root `x = 3` chi (bottom `9`, height `12`), and the
removed upper frustum of height `6` chi holds `50.4 shi = 126` chi³. -/
def JiguSquareFrustum07 : Prop :=
  (∀ x : ℚ, 0 < x → (x ^ 3 + 15 * x ^ 2 + 66 * x = 360 ↔ x = 3)) ∧
  ((12 / 3 : ℚ) * (3 ^ 2 + 3 * 9 + 9 ^ 2) = (1872 / 10) * (5 / 2) ∧
   (6 / 3 : ℚ) * (3 ^ 2 + 3 * 6 + 6 ^ 2) = (504 / 10) * (5 / 2))

theorem JiguSquareFrustum07_true : JiguSquareFrustum07 := by
  refine ⟨?_, by norm_num⟩
  intro x hx
  constructor
  · intro h
    have hfac : (x - 3) * (x ^ 2 + 18 * x + 120) = 0 := by
      have hid : (x - 3) * (x ^ 2 + 18 * x + 120) = (x ^ 3 + 15 * x ^ 2 + 66 * x) - 360 := by ring
      linarith
    have hpos : 0 < x ^ 2 + 18 * x + 120 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **wang-xiaotong-jigu-suanjing-11** (Problem 11). Four square granaries (`a = h + 5`) and three
circular pits (`d = h + 15`, `π = 22/7`, `hu-fa = 2.5`) holding `16,348.8 shi` satisfy a cubic
in `h > 0` with unique positive root `h = 13` chi (`a = 18`, `d = 28`). -/
def JiguGranary11 : Prop :=
  ∀ h : ℚ, 0 < h →
    (((4 * (h + 5) ^ 2 + 3 * (11 / 14) * (h + 15) ^ 2) * h) / (5 / 2) = 163488 / 10 ↔ h = 13)

theorem JiguGranary11_true : JiguGranary11 := by
  intro h hh
  constructor
  · intro heq
    have hpoly : 89 * h ^ 3 + 1550 * h ^ 2 + 8825 * h = 572208 := by
      have h14 : 35 * (((4 * (h + 5) ^ 2 + 3 * (11 / 14) * (h + 15) ^ 2) * h) / (5 / 2)) =
        89 * h ^ 3 + 1550 * h ^ 2 + 8825 * h := by ring
      linarith
    have hfac : (h - 13) * (89 * h ^ 2 + 2707 * h + 44016) = 0 := by
      have hid :
        (h - 13) * (89 * h ^ 2 + 2707 * h + 44016) =
          (89 * h ^ 3 + 1550 * h ^ 2 + 8825 * h) - 572208 := by ring
      linarith
    have hpos : 0 < 89 * h ^ 2 + 2707 * h + 44016 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **wang-xiaotong-jigu-suanjing-12** (Problem 12). One square granary (`a, h = a + 3`) and one
circular pit (`d = a, depth = a - 2`, `π = 22/7`, `hu-fa = 2.5`) holding `3,072 shi` uniquely
yield `a = 16`, granary height `19`, and pit depth `14` chi. -/
def JiguGranary12 : Prop :=
  ∀ a : ℚ, 0 < a →
    ((a ^ 2 * (a + 3) + (11 / 14) * a ^ 2 * (a - 2)) / (5 / 2) = 3072 ↔ a = 16)

theorem JiguGranary12_true : JiguGranary12 := by
  intro a ha
  constructor
  · intro heq
    have hpoly : 5 * a ^ 3 + 4 * a ^ 2 = 21504 := by
      have h7 : 7 * ((a ^ 2 * (a + 3) + (11 / 14) * a ^ 2 * (a - 2)) / (5 / 2)) =
        5 * a ^ 3 + 4 * a ^ 2 := by ring
      linarith
    have hfac : (a - 16) * (5 * a ^ 2 + 84 * a + 1344) = 0 := by
      have hid : (a - 16) * (5 * a ^ 2 + 84 * a + 1344) = (5 * a ^ 3 + 4 * a ^ 2) - 21504 := by
        ring
      linarith
    have hpos : 0 < 5 * a ^ 2 + 84 * a + 1344 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **wang-xiaotong-jigu-suanjing-15** (Problem 15). Right triangle with `a * b = 706 + 1/50` and
`c - a = 36 + 9/10`: Wang Xiaotong's cubic `a^3 + ((c - a)/2) a^2 = (ab)^2 / (2(c - a))` has
unique positive root `a = 14 + 7/20`, giving the Pythagorean triple `(14 7/20, 49 1/5, 51 1/4)`. -/
def JiguRightTriangle15 : Prop :=
  let P : ℚ := 706 + 1 / 50
  let d : ℚ := 36 + 9 / 10
  (∀ a : ℚ, 0 < a → (a ^ 3 + (d / 2) * a ^ 2 = P ^ 2 / (2 * d) ↔ a = 14 + 7 / 20)) ∧
  ((14 + 7 / 20 : ℚ) * (49 + 1 / 5) = P ∧
   (51 + 1 / 4 : ℚ) - (14 + 7 / 20) = d ∧
   (14 + 7 / 20 : ℚ) ^ 2 + (49 + 1 / 5) ^ 2 = (51 + 1 / 4) ^ 2)

theorem JiguRightTriangle15_true : JiguRightTriangle15 := by
  unfold JiguRightTriangle15
  dsimp only
  refine ⟨?_, by norm_num⟩
  intro a ha
  constructor
  · intro heq
    have hfac : (a - 287 / 20) * (a ^ 2 + 164 / 5 * a + 11767 / 25) = 0 := by
      have hid :
        (a - 287 / 20) * (a ^ 2 + 164 / 5 * a + 11767 / 25) =
          (a ^ 3 + ((36 + 9 / 10) / 2) * a ^ 2) - (706 + 1 / 50) ^ 2 / (2 * (36 + 9 / 10)) := by
        ring
      linarith
    have hpos : 0 < a ^ 2 + 164 / 5 * a + 11767 / 25 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **wang-xiaotong-jigu-suanjing-17** (Problem 17). Right triangle with `a * c = 1337 + 1/20` and
`c - b = 1 + 1/10`: Wang Xiaotong's cubic in `b > 0` has unique positive root `b = 92 + 2/5`,
yielding the Pythagorean triple `(14 3/10, 92 2/5, 93 1/2)`. -/
def JiguRightTriangle17 : Prop :=
  let P : ℚ := 1337 + 1 / 20
  let d : ℚ := 1 + 1 / 10
  (∀ b : ℚ, 0 < b →
    (b ^ 3 + (5 / 2) * d * b ^ 2 + 2 * d ^ 2 * b = P ^ 2 / (2 * d) - (1 / 2) * d ^ 3 ↔
      b = 92 + 2 / 5)) ∧
  ((14 + 3 / 10 : ℚ) * (93 + 1 / 2) = P ∧
   (93 + 1 / 2 : ℚ) - (92 + 2 / 5) = d ∧
   (14 + 3 / 10 : ℚ) ^ 2 + (92 + 2 / 5) ^ 2 = (93 + 1 / 2) ^ 2)

theorem JiguRightTriangle17_true : JiguRightTriangle17 := by
  unfold JiguRightTriangle17
  dsimp only
  refine ⟨?_, by norm_num⟩
  intro b hb
  constructor
  · intro heq
    have hfac : (b - 462 / 5) * (b ^ 2 + 1903 / 20 * b + 219857 / 25) = 0 := by
      have hid :
        (b - 462 / 5) * (b ^ 2 + 1903 / 20 * b + 219857 / 25) =
          (b ^ 3 + (5 / 2) * (1 + 1 / 10) * b ^ 2 + 2 * (1 + 1 / 10) ^ 2 * b) -
            ((1337 + 1 / 20) ^ 2 / (2 * (1 + 1 / 10)) - (1 / 2) * (1 + 1 / 10) ^ 3) := by
        ring
      linarith
    have hpos : 0 < b ^ 2 + 1903 / 20 * b + 219857 / 25 := by nlinarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **wang-xiaotong-jigu-suanjing-20** (Problem 20 — biquadratic/quartic right-triangle identity).
For any right triangle `a^2 + b^2 = c^2`, eliminating `c` from `P = b * c` yields Wang Xiaotong's
depressed biquadratic (quartic) equation `b^4 + a^2 * b^2 = P^2`, solved as a quadratic in `b^2`
followed by square-root extraction (`又開方`). -/
def JiguBiquadratic20 : Prop :=
  ∀ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 → b ^ 4 + a ^ 2 * b ^ 2 = (b * c) ^ 2

theorem JiguBiquadratic20_true : JiguBiquadratic20 := by
  intro a b c hpyth
  calc
    b ^ 4 + a ^ 2 * b ^ 2 = b ^ 2 * (a ^ 2 + b ^ 2) := by ring
    _ = b ^ 2 * c ^ 2 := by rw [hpyth]
    _ = (b * c) ^ 2 := by ring

/-! ## 3. Zhen Luan, *Wucao suanjing* (五曹算經, c. 550–570 CE) -/

/-- **zhen-luan-wucao-suanjing-1-01** (Juan 1, Tiancao Problem 1). Square field `56 × 56 bu` has
area `3,136 sq bu = 13 mu 16 sq bu` (`1 mu = 240 sq bu`). -/
def WucaoSquareField1_1 : Prop :=
  (56 : ℕ) * 56 = 13 * 240 + 16

theorem WucaoSquareField1_1_true : WucaoSquareField1_1 := by
  unfold WucaoSquareField1_1
  norm_num

/-- **zhen-luan-wucao-suanjing-1-05** (Juan 1, Tiancao Problem 5, 腰鼓田 — FALSE). Zhen Luan's
unweighted 3-width average `((30 + 30 + 12) / 3) * 82 = 1,968` disagrees with the exact area of
two equal-height trapezoids `((30 + 2 * 12 + 30) / 4) * 82 = 1,722` sq bu (`7 mu 42 bu`). -/
def WucaoWaistDrum : Prop :=
  ((30 + 30 + 12 : ℚ) / 3) * 82 = ((30 + 12 : ℚ) / 2) * 41 + ((12 + 30 : ℚ) / 2) * 41

theorem WucaoWaistDrum_false : ¬ WucaoWaistDrum := by
  unfold WucaoWaistDrum
  norm_num

/-- **zhen-luan-wucao-suanjing-1-06** (Juan 1, Tiancao Problem 6, 鼓田 — FALSE). Zhen Luan's
unweighted 3-width average `((40 + 40 + 52) / 3) * 85 = 3,740` disagrees with the exact area of
two equal-height trapezoids `((40 + 2 * 52 + 40) / 4) * 85 = 3,910` sq bu (`16 mu 70 bu`). -/
def WucaoDrumField : Prop :=
  ((40 + 40 + 52 : ℚ) / 3) * 85 = ((40 + 52 : ℚ) / 2) * (85 / 2) + ((52 + 40 : ℚ) / 2) * (85 / 2)

theorem WucaoDrumField_false : ¬ WucaoDrumField := by
  unfold WucaoDrumField
  norm_num

/-- **zhen-luan-wucao-suanjing-1-14** (Juan 1, Tiancao Problem 14, 四不等田 — FALSE).
Refutation of Zhen Luan's notorious surveyor rule `((a + c) / 2) * ((b + d) / 2)`:
1. Explicit counterexample: an isosceles trapezoid with parallel bases `6, 12`, legs `5, 5`, and
   exact altitude `4` (`3^2 + 4^2 = 5^2`) has exact area `36`, whereas Zhen Luan's formula yields
   `((6 + 12) / 2) * ((5 + 5) / 2) = 45 ≠ 36`.
2. Direct impossibility for Zhen Luan's own `(35, 45, 25, 15)` field: by Brahmagupta's formula,
   the maximum possible area of ANY quadrilateral with sides `(35, 45, 25, 15)` satisfies
   `A_max^2 = (s - 35)(s - 45)(s - 25)(s - 15) = 590,625 < 640,000 = 800^2`. -/
def WucaoQuadrilateralRule : Prop :=
  (((6 + 12 : ℚ) / 2) * ((5 + 5 : ℚ) / 2) = ((6 + 12 : ℚ) / 2) * 4) ∨
  (let s : ℚ := (35 + 45 + 25 + 15) / 2
   (800 : ℚ) ^ 2 ≤ (s - 35) * (s - 45) * (s - 25) * (s - 15))

theorem WucaoQuadrilateralRule_false : ¬ WucaoQuadrilateralRule := by
  rintro (h1 | h2)
  · norm_num at h1
  · dsimp only at h2
    norm_num at h2

/-- **zhen-luan-wucao-suanjing-2-01** (Juan 2, Bingcao Problem 1). `23,692 / 5,923 = 4` adult
males per conscripted soldier. -/
def WucaoTroopConscription2_1 : Prop :=
  (5923 : ℕ) * 4 = 23692

theorem WucaoTroopConscription2_1_true : WucaoTroopConscription2_1 := by
  unfold WucaoTroopConscription2_1
  norm_num

/-- **zhen-luan-wucao-suanjing-3-01** (Juan 3, Jicao Problem 1). `750 hu` of unhusked millet at
the `30 : 50` milling ratio yields `450 hu` of coarse rice. -/
def WucaoMilledGrain3_1 : Prop :=
  (750 : ℚ) * 30 / 50 = 450

theorem WucaoMilledGrain3_1_true : WucaoMilledGrain3_1 := by
  unfold WucaoMilledGrain3_1
  norm_num

/-- **zhen-luan-wucao-suanjing-4-07** (Juan 4, Cangcao Problem 7). A `130 × 60 × 100 cun` granary
minus two longitudinal beams (`2 × 5^2 × 130`), three crossbeams (`3 × 4^2 × 60`), and one round
pillar (`30^2 × 100 / 12` under `π = 3`) holds `763,120` cubic cun `= 471 hu` remainder `100`
cubic cun (`1 hu = 1,620` cubic cun). -/
def WucaoGranary4_7 : Prop :=
  let net : ℕ := 130 * 60 * 100 - (2 * 5 ^ 2 * 130 + 3 * 4 ^ 2 * 60 + 30 ^ 2 * 100 / 12)
  net = 763120 ∧ net = 471 * 1620 + 100

theorem WucaoGranary4_7_true : WucaoGranary4_7 := by
  unfold WucaoGranary4_7
  dsimp only
  norm_num

/-- **zhen-luan-wucao-suanjing-5-01** (Juan 5, Jincao Problem 1). `565` households each paying
`1 jin 11 liang 8 zhu = 656 zhu` of silk total `370,640 zhu = 8 shi 5 jin 3 liang 8 zhu`. -/
def WucaoSilkWeights5_1 : Prop :=
  let perHousehold : ℕ := (1 * 16 + 11) * 24 + 8
  perHousehold = 656 ∧
  565 * perHousehold = ((8 * 4 * 30 + 5) * 16 + 3) * 24 + 8

theorem WucaoSilkWeights5_1_true : WucaoSilkWeights5_1 := by
  unfold WucaoSilkWeights5_1
  dsimp only
  norm_num

/-- **zhen-luan-wucao-suanjing-5-07** (Juan 5, Jincao Problem 7). Spending `131,810 wen` on equal
weights of fine (`56 wen/liang`) and coarse (`42 wen/liang`) silk uniquely buys `1,345 liang =
2 jun 24 jin 1 liang` of each grade. -/
def WucaoMixedSilk5_7 : Prop :=
  ∀ x : ℚ, ((56 + 42) * x = 131810) ↔ (x = (2 * 30 + 24) * 16 + 1)

theorem WucaoMixedSilk5_7_true : WucaoMixedSilk5_7 := by
  intro x
  constructor <;> intro h <;> linarith

/-! ## 4. Li Ye (李冶), *Yigu yanduan* (益古演段, 1259 CE) -/

/-- **li-ye-yigu-yanduan-01** (Juan 1, Problem 1). Square field with circular pond (`π = 3`),
margin `20 bu`, remaining area `13.75 mu = 3,300 sq bu`: `(d + 40)^2 - (3/4)d^2 = 3,300` has
unique positive root `d = 20 bu`, outer square side `60 bu`. -/
def Yigu01 : Prop :=
  ∀ d : ℚ, 0 < d → (((d + 40) ^ 2 - (3 / 4) * d ^ 2 = (1375 / 100) * 240) ↔ d = 20)

theorem Yigu01_true : Yigu01 := by
  intro d hd
  constructor
  · intro heq
    have hfac : (d - 20) * (d + 340) = 0 := by
      have hid : (d - 20) * (d + 340) = 4 * (((d + 40) ^ 2 - (3 / 4) * d ^ 2) - 3300) := by ring
      linarith
    have hpos : 0 < d + 340 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **li-ye-yigu-yanduan-03** (Juan 1, Problem 3). Square field (`s = 120`) with circular pond
(`d = 64`) under `π = 3` and `√2 ≈ 7/5`: corner-to-rim slant is `52 bu` and remaining area is
`11,328 sq bu`. -/
def Yigu03 : Prop :=
  ((7 / 5 : ℚ) * 120 - 64) / 2 = 52 ∧
  (120 : ℚ) ^ 2 - (3 / 4) * 64 ^ 2 = 11328

theorem Yigu03_true : Yigu03 := by
  unfold Yigu03
  norm_num

/-- **li-ye-yigu-yanduan-11** (Juan 1, Problem 11). Circular field (`d = s + 64`, `π = 3`)
containing a square pond of side `s > 0` (`2 s^2 ≤ d^2`) with remaining area
`25 mu 204 sq bu = 6,204`: uniquely solved by `s = 36`, `d = 100 bu`. -/
def Yigu11 : Prop :=
  ∀ s : ℚ, 0 < s → 2 * s ^ 2 ≤ (s + 64) ^ 2 →
    (((3 / 4) * (s + 64) ^ 2 - s ^ 2 = 25 * 240 + 204) ↔ s = 36)

theorem Yigu11_true : Yigu11 := by
  intro s _ hfit
  constructor
  · intro heq
    have hfac : (s - 36) * (s - 348) = 0 := by
      have hid :
        (s - 36) * (s - 348) = -4 * (((3 / 4) * (s + 64) ^ 2 - s ^ 2) - (25 * 240 + 204)) := by
        ring
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · have hs : s = 348 := by linarith
      rw [hs] at hfit
      norm_num at hfit
  · rintro rfl
    norm_num

/-- **li-ye-yigu-yanduan-21** (Juan 1, Problem 21). Three squares in arithmetic progression
`m + d, m, m - d` (`d > 0`) with sum of sides `108` and total area `4,770` uniquely yield
`m = 36, d = 21` (sides `57, 36, 15 bu`). -/
def Yigu21 : Prop :=
  ∀ m d : ℚ, 0 < d →
    (((m + d) + m + (m - d) = 108 ∧ (m + d) ^ 2 + m ^ 2 + (m - d) ^ 2 = 4770) ↔
      (m = 36 ∧ d = 21))

theorem Yigu21_true : Yigu21 := by
  intro m d hd
  constructor
  · rintro ⟨h1, h2⟩
    have hm : m = 36 := by linarith
    rw [hm] at h2
    have hfac : (d - 21) * (d + 21) = 0 := by
      have hid : 2 * ((d - 21) * (d + 21)) = ((36 + d) ^ 2 + 36 ^ 2 + (36 - d) ^ 2) - 4770 := by
        ring
      linarith
    have hpos : 0 < d + 21 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact ⟨hm, by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **li-ye-yigu-yanduan-23** (Juan 2, Problem 23). Square (`s = d + 10`) plus circle (`π = 22/7`)
with total area `1,307.5 sq bu` has unique positive root `d = 21 bu`, `s = 31 bu`. -/
def Yigu23 : Prop :=
  ∀ d : ℚ, 0 < d → (((d + 10) ^ 2 + (11 / 14) * d ^ 2 = 1307 + 1 / 2) ↔ d = 21)

theorem Yigu23_true : Yigu23 := by
  intro d hd
  constructor
  · intro heq
    have hfac : (d - 21) * (25 * d + 805) = 0 := by
      have hid :
        (d - 21) * (25 * d + 805) = 14 * (((d + 10) ^ 2 + (11 / 14) * d ^ 2) - (1307 + 1 / 2)) := by
        ring
      linarith
    have hpos : 0 < 25 * d + 805 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **li-ye-yigu-yanduan-31** (Juan 2, Problem 31). Rectangle `126 × 32` (diagonal `130`) with
central circular pond `d = 12` (`π = 3`) satisfies `126^2 + 32^2 = 130^2`, `(130 + 12)/2 = 71`,
`126 - 32 = 94`, and remaining area `3,924 sq bu`. -/
def Yigu31 : Prop :=
  (126 : ℚ) ^ 2 + 32 ^ 2 = 130 ^ 2 ∧
  ((130 + 12 : ℚ) / 2) = 71 ∧
  (126 - 32 : ℚ) = 94 ∧
  (126 : ℚ) * 32 - (3 / 4) * 12 ^ 2 = 3924

theorem Yigu31_true : Yigu31 := by
  unfold Yigu31
  norm_num

/-- **li-ye-yigu-yanduan-43** (Juan 3, Problem 43). Three circles using all three classical Chinese
`π` values (`3`, `22/7`, `157/50`) with diameters `d, d + 9, d + 18` totaling
`20 mu 52 23/175 sq bu` uniquely have `d = 36` (diameters `36, 45, 54 bu`). -/
def Yigu43 : Prop :=
  ∀ d : ℚ, 0 < d →
    (((3 / 4) * d ^ 2 + (11 / 14) * (d + 9) ^ 2 + (157 / 200) * (d + 18) ^ 2 =
      20 * 240 + 52 + 23 / 175) ↔ d = 36)

theorem Yigu43_true : Yigu43 := by
  intro d hd
  constructor
  · intro heq
    have hfac : (d - 36) * ((3249 / 1400) * d + 22041 / 175) = 0 := by
      have hid :
        (d - 36) * ((3249 / 1400) * d + 22041 / 175) =
          ((3 / 4) * d ^ 2 + (11 / 14) * (d + 9) ^ 2 + (157 / 200) * (d + 18) ^ 2) -
            (20 * 240 + 52 + 23 / 175) := by ring
      linarith
    have hpos : 0 < (3249 / 1400) * d + 22041 / 175 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **li-ye-yigu-yanduan-45** (Juan 3, Problem 45). Concentric squares (`S = 17, s = 7`) satisfy
`S^2 - s^2 = 240 = 1 mu` and SE-to-SW corner distance `((17+7)/2)^2 + ((17-7)/2)^2 = 13^2`. -/
def Yigu45 : Prop :=
  (17 : ℚ) ^ 2 - 7 ^ 2 = 240 ∧
  ((17 + 7 : ℚ) / 2) ^ 2 + ((17 - 7 : ℚ) / 2) ^ 2 = 13 ^ 2

theorem Yigu45_true : Yigu45 := by
  unfold Yigu45
  norm_num

/-- **li-ye-yigu-yanduan-55** (Juan 3, Problem 55). Annular field (`π = 22/7`) with outer diameter
`91` (`C = 286`), inner diameter `35` (`c = 110`), width `28`: area is `23.1 mu = 5,544 sq bu`
and `286 + 110 + 28 = 424`. -/
def Yigu55 : Prop :=
  (11 / 14 : ℚ) * (91 ^ 2 - 35 ^ 2) = (231 / 10) * 240 ∧
  (22 / 7 : ℚ) * 91 = 286 ∧
  (22 / 7 : ℚ) * 35 = 110 ∧
  (286 + 110 + (91 - 35) / 2 : ℚ) = 424

theorem Yigu55_true : Yigu55 := by
  unfold Yigu55
  norm_num

/-- **li-ye-yigu-yanduan-62** (Juan 3, Problem 62). Li Ye's decimal *tianyuan* quadratic
`(1.48 s + 19)^2 - 1.96 s^2 = 1.96 * 975` (`0.2304 s^2 + 56.24 s = 1,550`) has unique positive
root `s = 25 bu`, yielding outer square side `S = (1.48 * 25 + 19) / 1.4 = 40 bu`. -/
def Yigu62 : Prop :=
  (∀ s : ℚ, 0 < s →
    (((148 / 100) * s + 19) ^ 2 - (49 / 25) * s ^ 2 = (49 / 25) * (4 * 240 + 15) ↔ s = 25)) ∧
  (((148 / 100 : ℚ) * 25 + 19) / (7 / 5) = 40 ∧
   (40 : ℚ) ^ 2 - 25 ^ 2 = 4 * 240 + 15)

theorem Yigu62_true : Yigu62 := by
  refine ⟨?_, by norm_num⟩
  intro s hs
  constructor
  · intro heq
    have hfac : (s - 25) * ((144 / 625) * s + 62) = 0 := by
      have hid :
        (s - 25) * ((144 / 625) * s + 62) =
          (((148 / 100) * s + 19) ^ 2 - (49 / 25) * s ^ 2) - (49 / 25) * (4 * 240 + 15) := by
        ring
      linarith
    have hpos : 0 < (144 / 625) * s + 62 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl
    norm_num

/-- **li-ye-yigu-yanduan-64** (Juan 3, Problem 64). Final problem of *Yigu yanduan*: square field
`S = 115` with annular moat (`C_out = 180, D = 60`, `C_in = 108, d = 36`, `π = 3`, `√2 ≈ 7/5`)
gives remaining area `47 mu 217 sq bu = 11,497` and corner-to-moat slant `50.5 bu`. -/
def Yigu64 : Prop :=
  (115 : ℚ) ^ 2 - (3 / 4) * (60 ^ 2 - 36 ^ 2) = 47 * 240 + 217 ∧
  (3 * 60 - 3 * 36 : ℚ) = 72 ∧
  ((7 / 5 : ℚ) * 115 - 60) / 2 = 50 + 1 / 2

theorem Yigu64_true : Yigu64 := by
  unfold Yigu64
  norm_num

end OldestOpen1277.ChineseWave2
