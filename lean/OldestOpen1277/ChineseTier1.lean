import Mathlib

/-!
# Chinese Tier 1 & Classic Problem Books (263–1247 CE)

Formal statements and verified resolutions for Wave 1 Chinese mathematical sources in
`survey-100-1277/problems/chinese/`:

1. **Liu Hui (劉徽), *Haidao suanjing* (海島算經, 263 CE)** — all 9 double-difference (*chongcha*)
   surveying problems (`Haidao01`–`Haidao09`).
2. **Sunzi (孫子), *Sunzi suanjing* (孫子算經, c. 280–470 CE)** — 16 flagship worked problems
   (including `SunziCRT` *物不知數*, `SunziPheasantRabbit` *雉兔同籠*, `SunziWashingBowls`,
   `SunziThreeMenCoins`, `SunziNineDikes`, `SunziThreeDaughters`, plus kernel-checked refutations
   of the two transmitted textual/conceptual errors `SunziQuailsSparrows_false` and
   `SunziBeastsBirdsAsWritten_false`).
3. **Shen Kuo (沈括), *Mengxi bitan* (夢溪筆談, Ch. 18, c. 1086–1093 CE)** — Go board count
   `3 ^ 361` (`ShenKuoGoBoard`), exact *xiji shu* discrete frustum summation identity
   (`ShenKuoXijiShu`), and *huiyuan shu* chord identity & worked arc example (`ShenKuoHuiyuanShu`).
4. **Qin Jiushao (秦九韶), *Shushu jiuzhang* (數書九章, 1247 CE)** — all 7 numerical Chapter 1
   *Dayan* Chinese Remainder Theorem problems (`QinDayan1_3`–`QinDayan1_9`), plus rain/snow
   mensuration (`QinRainGauge2_6`, `QinSnowSlope2_9`), kite-field quartic (`QinJiantian3_2`),
   general Heron-equivalent *Sanxie qiuji* identity (`QinSanxie3_3`), degree-10 circular city
   polynomial (`QinYaodu4_5`), triangular log stack (`QinJimu9_1`), and 3×3 maritime aromatics
   linear system (`QinPrices9_9`).

Every resolution is proved without `sorry` or `native_decide`.
-/

namespace OldestOpen1277.ChineseTier1

/-! ## 1. Liu Hui, *Haidao suanjing* (海島算經, 263 CE) — all 9 problems -/

/-- **liu-hui-haidao-01** (Problem 1, 望海島). Two poles of height `3 zhang = 5 bu` separated by
`1000 bu`, ground retreats `123 bu` and `127 bu`: island height is `4 li 55 bu = 1255 bu` and
distance from the front pole is `102 li 150 bu = 30750 bu`. -/
def Haidao01 : Prop :=
  let h : ℚ := 5
  let d : ℚ := 1000
  let a₁ : ℚ := 123
  let a₂ : ℚ := 127
  h * d / (a₂ - a₁) + h = 4 * 300 + 55 ∧
  a₁ * d / (a₂ - a₁) = 102 * 300 + 150

theorem Haidao01_true : Haidao01 := by
  unfold Haidao01
  dsimp only
  norm_num

/-- **liu-hui-haidao-02** (Problem 2, 望松生山上). Poles `20 chi` high, `50 bu = 300 chi` apart,
front retreat `7 bu 4 chi = 46 chi`, pine base enters front pole by `2 chi 8 cun = 28/10 chi`,
rear retreat `8 bu 5 chi = 53 chi`: pine height is `12 zhang 2 chi 8 cun = 1228/10 chi`, and
distance to mountain is `1 li 28 4/7 bu`. -/
def Haidao02 : Prop :=
  let d : ℚ := 50 * 6
  let a₁ : ℚ := 7 * 6 + 4
  let a₂ : ℚ := 8 * 6 + 5
  let r : ℚ := 28 / 10
  r * d / (a₂ - a₁) + r = 12 * 10 + 2 + 8 / 10 ∧
  (a₁ * d / (a₂ - a₁)) / 6 = 300 + 28 + 4 / 7

theorem Haidao02_true : Haidao02 := by
  unfold Haidao02
  dsimp only
  norm_num

/-- **liu-hui-haidao-03** (Problem 3, 南望方邑). Poles `6 zhang = 60 chi` apart east-west, front
retreat `5 bu = 30 chi`, rope intercept `22.65 chi`, rear retreat `13 bu 2 chi = 80 chi`: town
side is `3 li 43 3/4 bu` and distance is `4 li 45 bu`. -/
def Haidao03 : Prop :=
  let w : ℚ := 60
  let a₁ : ℚ := 5 * 6
  let a₂ : ℚ := 13 * 6 + 2
  let r : ℚ := 2265 / 100
  let jc : ℚ := r * a₂ / w
  let fa : ℚ := jc - a₁
  ((a₂ - a₁) * r / fa) / 6 = 3 * 300 + 43 + 3 / 4 ∧
  ((a₂ - jc) * a₁ / fa) / 6 = 4 * 300 + 45

theorem Haidao03_true : Haidao03 := by
  unfold Haidao03
  dsimp only
  norm_num

/-- **liu-hui-haidao-04** (Problem 4, 望深谷). Carpenter's square vertical leg `6 chi`, lower gu
`9.1 chi`, vertical separation `30 chi`, upper gu `8.5 chi`: valley depth is `41 zhang 9 chi =
419 chi`. -/
def Haidao04 : Prop :=
  let gou : ℚ := 6
  let gLo : ℚ := 91 / 10
  let sep : ℚ := 30
  let gHi : ℚ := 85 / 10
  sep * gHi / (gLo - gHi) - gou = 41 * 10 + 9 ∧
  sep * gLo / (gLo - gHi) - (gou + sep) = 41 * 10 + 9

theorem Haidao04_true : Haidao04 := by
  unfold Haidao04
  dsimp only
  norm_num

/-- **liu-hui-haidao-05** (Problem 5, 登山望樓). Gou `6 chi`, lower gu `12 chi`, separation
`30 chi`, upper gu `11.4 chi`, small pole intercept `0.8 chi`: tower height is `8 zhang = 80 chi`. -/
def Haidao05 : Prop :=
  let gou : ℚ := 6
  let gLo : ℚ := 12
  let sep : ℚ := 30
  let gHi : ℚ := 114 / 10
  let sm : ℚ := 8 / 10
  (sep * gLo / gou) * sm / (gLo - gHi) = 8 * 10

theorem Haidao05_true : Haidao05 := by
  unfold Haidao05
  dsimp only
  norm_num

/-- **liu-hui-haidao-06** (Problem 6, 東南望波口). Poles `90 chi` apart, front retreat `60 chi`,
south bank intercept `40.2 chi`, north bank inner intercept `12 chi`, rear retreat `135 chi`: river
mouth width is `1 li 200 bu = 500 bu`. -/
def Haidao06 : Prop :=
  let w : ℚ := 90
  let a₁ : ℚ := 60
  let rs : ℚ := 402 / 10
  let rn : ℚ := 12
  let a₂ : ℚ := 135
  let fa : ℚ := a₂ * rs / w - a₁
  ((a₂ - a₁) * rn / fa) / 6 = 300 + 200

theorem Haidao06_true : Haidao06 := by
  unfold Haidao06
  dsimp only
  norm_num

/-- **liu-hui-haidao-07** (Problem 7, 望清淵白石). Water's edge intercepts `4.5` and `4 chi`,
white stone intercepts `2.4` and `2.2 chi`, separation `4 chi`: water depth is `1 zhang 2 chi =
12 chi` (checked for both Liu Hui's general formula and the text's numerical second formula). -/
def Haidao07 : Prop :=
  let wLo : ℚ := 45 / 10
  let sLo : ℚ := 24 / 10
  let sep : ℚ := 4
  let wHi : ℚ := 4
  let sHi : ℚ := 22 / 10
  (((wLo - wHi) * sHi - (sLo - sHi) * wHi) * sep) / ((wLo - wHi) * (sLo - sHi)) = 12 ∧
  (wLo - sLo) * sep / ((wLo - wHi) + (sLo - sHi)) = 12

theorem Haidao07_true : Haidao07 := by
  unfold Haidao07
  dsimp only
  norm_num

/-- **liu-hui-haidao-08** (Problem 8, 登山望津). Gou `12 chi`, lower gu `23.1 chi`, inner intercept
`10.8 chi`, north displacement `22 bu = 132 chi`, climb `51 bu = 306 chi`, upper gu `22 chi`:
ferry width is `2 li 102 bu = 702 bu`. -/
def Haidao08 : Prop :=
  let gou : ℚ := 12
  let gLo : ℚ := 231 / 10
  let ing : ℚ := 108 / 10
  let north : ℚ := 22 * 6
  let up : ℚ := 51 * 6
  let gHi : ℚ := 22
  let fa : ℚ := gou * gLo / gHi - gou
  ((up - north * gou / gHi) * ing / fa) / 6 = 2 * 300 + 102

theorem Haidao08_true : Haidao08 := by
  unfold Haidao08
  dsimp only
  norm_num

/-- **liu-hui-haidao-09** (Problem 9, 登山臨邑). Gou `3.5 chi`, NE lower gu `12 chi`, NW transverse
`5 chi`, SE lower gu `18 chi`, separation `40 chi`, SE upper gu `17.5 chi`: town NS length is
`1 li 100 bu` and EW width is `1 li 33 1/3 bu`. -/
def Haidao09 : Prop :=
  let gou : ℚ := 35 / 10
  let ne : ℚ := 12
  let nw : ℚ := 5
  let seLo : ℚ := 18
  let sep : ℚ := 40
  let seHi : ℚ := 175 / 10
  let fa : ℚ := gou * seLo / seHi - gou
  ((seLo - ne) * sep / fa) / 6 = 300 + 100 ∧
  (nw * sep / fa) / 6 = 300 + 33 + 1 / 3

theorem Haidao09_true : Haidao09 := by
  unfold Haidao09
  dsimp only
  norm_num

/-! ## 2. Sunzi, *Sunzi suanjing* (孫子算經, c. 280–470 CE) — 16 flagship problems -/

/-- **sunzi-suanjing-2-19** (Juan 2, Problem 19, 開方). Square root extraction of `234567`:
`484 ^ 2 + 311 = 234567`, `234567 < 485 ^ 2`, and denominator `2 * 484 = 968`. -/
def SunziSqrt234567 : Prop :=
  484 ^ 2 + 311 = 234567 ∧ 234567 < 485 ^ 2 ∧ 2 * 484 = 968

theorem SunziSqrt234567_true : SunziSqrt234567 := by
  unfold SunziSqrt234567
  norm_num

/-- **sunzi-suanjing-2-26** (Juan 2, Problem 26, 三人持錢). Three men holding `a, b, c` with
`a + (b+c)/2 = 90`, `b + (a+c)/2 = 70`, `c + (a+b)/2 = 56`: unique solution `(72, 32, 4)`. -/
def SunziThreeMenCoins : Prop :=
  ∀ a b c : ℚ,
    (a + (b + c) / 2 = 90 ∧ b + (a + c) / 2 = 70 ∧ c + (a + b) / 2 = 56) ↔
    (a = 72 ∧ b = 32 ∧ c = 4)

theorem SunziThreeMenCoins_true : SunziThreeMenCoins := by
  intro a b c
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- **sunzi-suanjing-2-28** (Juan 2, Problem 28, 盜庫絹). Excess-and-deficit silk division:
`6 * n + 6 = s ∧ 7 * n - 7 = s` has unique solution `n = 13` thieves, `s = 84` bolts. -/
def SunziStolenSilk : Prop :=
  ∀ n s : ℤ, (6 * n + 6 = s ∧ 7 * n - 7 = s) ↔ (n = 13 ∧ s = 84)

theorem SunziStolenSilk_true : SunziStolenSilk := by
  intro n s
  constructor <;> omega

/-- **sunzi-suanjing-3-05** (Juan 3, Problem 5, 棋局十九道). A 19×19 Go board has `361` points. -/
def SunziGoBoard : Prop :=
  (19 : ℕ) * 19 = 361

theorem SunziGoBoard_true : SunziGoBoard := by
  unfold SunziGoBoard
  norm_num

/-- **sunzi-suanjing-3-14** (Juan 3, Problem 14, 三人共車). `3 * (c - 2) = p ∧ 2 * c + 9 = p`
has unique solution `c = 15` carts and `p = 39` people. -/
def SunziSharedCarts : Prop :=
  ∀ c p : ℤ, (3 * (c - 2) = p ∧ 2 * c + 9 = p) ↔ (c = 15 ∧ p = 39)

theorem SunziSharedCarts_true : SunziSharedCarts := by
  intro c p
  constructor <;> omega

/-- **sunzi-suanjing-3-16** (Juan 3, Problem 16, 婦人蕩桮). `n / 2 + n / 3 + n / 4 = 65` has
unique solution `n = 60` guests. -/
def SunziWashingBowls : Prop :=
  ∀ n : ℚ, (n / 2 + n / 3 + n / 4 = 65) ↔ n = 60

theorem SunziWashingBowls_true : SunziWashingBowls := by
  intro n
  constructor
  · intro h; linarith
  · rintro rfl; norm_num

/-- **sunzi-suanjing-3-17** (Juan 3, Problem 17, 引繩度木). Rope `r` and wood `w` satisfy
`r - w = 4.5` and `w - r / 2 = 1`: unique solution `w = 6.5` chi, `r = 11` chi. -/
def SunziRopeAndWood : Prop :=
  ∀ r w : ℚ, (r - w = 45 / 10 ∧ w - r / 2 = 1) ↔ (r = 11 ∧ w = 65 / 10)

theorem SunziRopeAndWood_true : SunziRopeAndWood := by
  intro r w
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- **sunzi-suanjing-3-21** (Juan 3, Problem 21, 尺有鶉寸有鷃). Transmitted claim that a
`1000 × 500 bu` field contains `18,000,000` square chi and `180,000,000` square cun (false:
`1 sq chi = 100 sq cun`, so it contains `1,800,000,000` square cun). -/
def SunziQuailsSparrows : Prop :=
  (1000 : ℕ) * 500 * (6 * 6) = 18000000 ∧
  (1000 : ℕ) * 500 * (60 * 60) = 180000000

theorem SunziQuailsSparrows_false : ¬ SunziQuailsSparrows := by
  unfold SunziQuailsSparrows
  norm_num

/-- **sunzi-suanjing-3-23** (Juan 3, Problem 23, 方物一束). A square bundle of outer perimeter `32`
has side `32 / 4 + 1 = 9` and `81 = 32 + 24 + 16 + 8 + 1` items. -/
def SunziSquareBundle : Prop :=
  (32 / 4 + 1 : ℕ) ^ 2 = 81 ∧ (32 + 24 + 16 + 8 + 1 : ℕ) = 81

theorem SunziSquareBundle_true : SunziSquareBundle := by
  unfold SunziSquareBundle
  norm_num

/-- **sunzi-suanjing-3-25** (Juan 3, Problem 25 / trad. III.26, 物不知數). Foundational Chinese
Remainder Theorem problem: `23` is the least natural number congruent to `2 (mod 3)`, `3 (mod 5)`,
and `2 (mod 7)`, and Sunzi's general multipliers `(70, 21, 15)` solve all remainder triples. -/
def SunziCRT : Prop :=
  (23 ≡ 2 [MOD 3] ∧ 23 ≡ 3 [MOD 5] ∧ 23 ≡ 2 [MOD 7]) ∧
  (∀ x : ℕ, x < 23 → ¬ (x ≡ 2 [MOD 3] ∧ x ≡ 3 [MOD 5] ∧ x ≡ 2 [MOD 7])) ∧
  (∀ r₁ r₂ r₃ : ℕ,
    (70 * r₁ + 21 * r₂ + 15 * r₃) ≡ r₁ [MOD 3] ∧
    (70 * r₁ + 21 * r₂ + 15 * r₃) ≡ r₂ [MOD 5] ∧
    (70 * r₁ + 21 * r₂ + 15 * r₃) ≡ r₃ [MOD 7])

theorem SunziCRT_true : SunziCRT := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [Nat.ModEq]
    norm_num
  · intro x hx ⟨h3, h5, h7⟩
    dsimp [Nat.ModEq] at h3 h5 h7
    omega
  · intro r₁ r₂ r₃
    dsimp [Nat.ModEq]
    exact ⟨by omega, by omega, by omega⟩

/-- **sunzi-suanjing-3-26** (Juan 3, Problem 26, 禽獸首足). As written in the transmitted text
(beasts 6 heads 4 feet, birds 2 heads 2 feet), `8` beasts and `7` birds do NOT have `76` heads
(`6 * 8 + 2 * 7 = 62 ≠ 76`; emending birds to 4 heads gives `6 * 8 + 4 * 7 = 76`). -/
def SunziBeastsBirdsAsWritten : Prop :=
  (6 : ℕ) * 8 + 2 * 7 = 76 ∧ (4 : ℕ) * 8 + 2 * 7 = 46

theorem SunziBeastsBirdsAsWritten_false : ¬ SunziBeastsBirdsAsWritten := by
  unfold SunziBeastsBirdsAsWritten
  norm_num

/-- **sunzi-suanjing-3-27** (Juan 3, Problem 27, 甲乙持錢). `a + b / 2 = 48 ∧ b + 2 * a / 3 = 48`
has unique solution `a = 36`, `b = 24`. -/
def SunziTwoMenCoins : Prop :=
  ∀ a b : ℚ, (a + b / 2 = 48 ∧ b + 2 * a / 3 = 48) ↔ (a = 36 ∧ b = 24)

theorem SunziTwoMenCoins_true : SunziTwoMenCoins := by
  intro a b
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-- **sunzi-suanjing-3-28** (Juan 3, Problem 28, 百鹿入城). `n + n / 3 = 100` has unique solution
`n = 75` households. -/
def SunziHundredDeer : Prop :=
  ∀ n : ℚ, (n + n / 3 = 100) ↔ n = 75

theorem SunziHundredDeer_true : SunziHundredDeer := by
  intro n
  constructor
  · intro h; linarith
  · rintro rfl; norm_num

/-- **sunzi-suanjing-3-30** (Juan 3, Problem 30 / trad. III.31, 雉兔同籠). Pheasants and rabbits
in one cage: `x + y = 35 ∧ 2 * x + 4 * y = 94` has unique solution `x = 23`, `y = 12`. -/
def SunziPheasantRabbit : Prop :=
  ∀ x y : ℤ, (x + y = 35 ∧ 2 * x + 4 * y = 94) ↔ (x = 23 ∧ y = 12)

theorem SunziPheasantRabbit_true : SunziPheasantRabbit := by
  intro x y
  constructor <;> omega

/-- **sunzi-suanjing-3-33** (Juan 3, Problem 33, 出門望見九堤). Powers of `9` from `9 ^ 2` to
`9 ^ 8`. -/
def SunziNineDikes : Prop :=
  (9 : ℕ) ^ 2 = 81 ∧
  (9 : ℕ) ^ 3 = 729 ∧
  (9 : ℕ) ^ 4 = 6561 ∧
  (9 : ℕ) ^ 5 = 59049 ∧
  (9 : ℕ) ^ 6 = 531441 ∧
  (9 : ℕ) ^ 7 = 4782969 ∧
  (9 : ℕ) ^ 8 = 43046721

theorem SunziNineDikes_true : SunziNineDikes := by
  unfold SunziNineDikes
  norm_num

/-- **sunzi-suanjing-3-34** (Juan 3, Problem 34, 三女歸寧). Three daughters returning every 5, 4,
and 3 days meet after `lcm(5, 4, 3) = 60` days. -/
def SunziThreeDaughters : Prop :=
  Nat.lcm 5 (Nat.lcm 4 3) = 60

theorem SunziThreeDaughters_true : SunziThreeDaughters := by
  unfold SunziThreeDaughters
  decide

/-! ## 3. Shen Kuo, *Mengxi bitan* (夢溪筆談, Ch. 18, c. 1086–1093 CE) — all 3 entries -/

/-- **shen-kuo-mengxi-bitan-18-go-board** (Ch. 18, 棊局都數). Small square grid counts `3 ^ (k^2)`
for `k = 2, 3, 4, 5`, row-by-row identity `(3 ^ 19) ^ 19 = 3 ^ 361`, and Shen Kuo's 43-'wan'
(`10000 ^ 43 < 3 ^ 361 < 10000 ^ 44`) magnitude bound. -/
def ShenKuoGoBoard : Prop :=
  (3 : ℕ) ^ 4 = 81 ∧
  (3 : ℕ) ^ 9 = 19683 ∧
  (3 : ℕ) ^ 16 = 43046721 ∧
  (3 : ℕ) ^ 25 = 847288609443 ∧
  ((3 : ℕ) ^ 19) ^ 19 = 3 ^ 361 ∧
  (10000 : ℕ) ^ 43 < 3 ^ 361 ∧
  (3 : ℕ) ^ 361 < 10000 ^ 44

theorem ShenKuoGoBoard_true : ShenKuoGoBoard := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by rw [← pow_mul], ?_, ?_⟩
  · have hpow : (116 * 10 ^ 7 : ℕ) < 3 ^ 19 := by norm_num
    have hbase : 10 * (100 : ℕ) ^ 19 < 116 ^ 19 := by norm_num
    calc (10000 : ℕ) ^ 43
        = (10 ^ 4) ^ 43 := by rw [show (10000 : ℕ) = 10 ^ 4 by norm_num]
      _ = 10 ^ (4 * 43) := (pow_mul 10 4 43).symm
      _ = 10 ^ (1 + 2 * 19 + 7 * 19) := rfl
      _ = 10 ^ 1 * (10 ^ 2) ^ 19 * (10 ^ 7) ^ 19 := by rw [pow_add, pow_add, pow_mul, pow_mul]
      _ = (10 * 100 ^ 19) * (10 ^ 7) ^ 19 := by
          rw [pow_one, show (10 : ℕ) ^ 2 = 100 by norm_num]
      _ < 116 ^ 19 * (10 ^ 7) ^ 19 := Nat.mul_lt_mul_of_pos_right hbase (by positivity)
      _ = (116 * 10 ^ 7) ^ 19 := (mul_pow 116 (10 ^ 7) 19).symm
      _ < (3 ^ 19) ^ 19 := Nat.pow_lt_pow_left hpow (by norm_num)
      _ = 3 ^ 361 := by rw [← pow_mul]
  · have hpow : (3 : ℕ) ^ 19 < 117 * 10 ^ 7 := by norm_num
    have hbase : (117 : ℕ) ^ 19 < 100 * 100 ^ 19 := by norm_num
    calc (3 : ℕ) ^ 361
        = (3 ^ 19) ^ 19 := by rw [← pow_mul]
      _ < (117 * 10 ^ 7) ^ 19 := Nat.pow_lt_pow_left hpow (by norm_num)
      _ = 117 ^ 19 * (10 ^ 7) ^ 19 := mul_pow 117 (10 ^ 7) 19
      _ < (100 * 100 ^ 19) * (10 ^ 7) ^ 19 := Nat.mul_lt_mul_of_pos_right hbase (by positivity)
      _ = 10 ^ 2 * (10 ^ 2) ^ 19 * (10 ^ 7) ^ 19 := by
          rw [show (100 : ℕ) = 10 ^ 2 by norm_num]
      _ = 10 ^ (2 + 2 * 19 + 7 * 19) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      _ < 10 ^ (4 * 44) := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      _ = (10 ^ 4) ^ 44 := pow_mul 10 4 44
      _ = 10000 ^ 44 := by rw [show (10 : ℕ) ^ 4 = 10000 by norm_num]

/-- **shen-kuo-mengxi-bitan-18-xiji-shu** (Ch. 18, 隙積術). Exact closed-form identity for a
truncated rectangular pyramid stack of `n` layers `(a + k) × (b + k)`, plus Shen Kuo's worked
wine-jar stack (`a = b = 2`, `n = 11`, total `649`). -/
def ShenKuoXijiShu : Prop :=
  (∀ (a b : ℤ) (n : ℕ),
    6 * ∑ k ∈ Finset.range n, (a + (k : ℤ)) * (b + (k : ℤ)) =
      (n : ℤ) * ((2 * b + (b + (n : ℤ) - 1)) * a +
                 (2 * (b + (n : ℤ) - 1) + b) * (a + (n : ℤ) - 1) +
                 ((a + (n : ℤ) - 1) - a))) ∧
  (∑ k ∈ Finset.range 11, ((2 : ℤ) + (k : ℤ)) * ((2 : ℤ) + (k : ℤ)) = 649)

theorem ShenKuoXijiShu_true : ShenKuoXijiShu := by
  constructor
  · intro a b n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

/-- **shen-kuo-mengxi-bitan-18-huiyuan-shu** (Ch. 18, 會圓術). Exact half-chord Pythagorean
identity `(d/2)^2 - (d/2 - v)^2 = v * (d - v)` and Shen Kuo's worked example (`d = 10 bu`,
`v = 2 bu`, chord `8 bu`, approximate arc `8 + 4/5 = 44/5 bu = 8 bu 4 chi` at 5 chi/bu). -/
def ShenKuoHuiyuanShu : Prop :=
  (∀ d v : ℚ, (d / 2) ^ 2 - (d / 2 - v) ^ 2 = v * (d - v)) ∧
  ((5 : ℚ) ^ 2 - (5 - 2) ^ 2 = 4 ^ 2 ∧
   (2 * 4 : ℚ) + 2 * 2 ^ 2 / 10 = 8 + 4 / 5)

theorem ShenKuoHuiyuanShu_true : ShenKuoHuiyuanShu := by
  constructor
  · intro d v; ring
  · norm_num

/-! ## 4. Qin Jiushao, *Shushu jiuzhang* (數書九章, 1247 CE) — 14 flagship problems -/

/-- **qin-jiushao-shushu-jiuzhang-1-03** (Ch. 1, Problem 3, 推庫額錢). Seven rural treasuries:
`26950` wen is the least positive solution to the 7-modulus non-coprime CRT system mod
`(12, 11, 10, 9, 8, 7, 6)` with remainders `(10, 0, 0, 4, 6, 0, 4)`, and converts at the 77-wen
official string to `35000` wen (`35 guan`). -/
def QinDayan1_3 : Prop :=
  (26950 ≡ 10 [MOD 12] ∧
   26950 ≡ 0 [MOD 11] ∧
   26950 ≡ 0 [MOD 10] ∧
   26950 ≡ 4 [MOD 9] ∧
   26950 ≡ 6 [MOD 8] ∧
   26950 ≡ 0 [MOD 7] ∧
   26950 ≡ 4 [MOD 6]) ∧
  26950 * 100 = 35000 * 77 ∧
  (∀ x : ℕ, 0 < x →
    x ≡ 10 [MOD 12] → x ≡ 0 [MOD 11] → x ≡ 0 [MOD 10] →
    x ≡ 4 [MOD 9] → x ≡ 6 [MOD 8] → x ≡ 0 [MOD 7] → x ≡ 4 [MOD 6] →
    26950 ≤ x)

theorem QinDayan1_3_true : QinDayan1_3 := by
  refine ⟨?_, by norm_num, ?_⟩
  · dsimp [Nat.ModEq]
    norm_num
  · intro x _ _ h11 h10 h9 h8 h7 _
    dsimp [Nat.ModEq] at h11 h10 h9 h8 h7
    have d8 : 8 ∣ x + 770 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h8])
    have d9 : 9 ∣ x + 770 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h9])
    have d5 : 5 ∣ x + 770 :=
      dvd_add (dvd_trans ⟨2, rfl⟩ (Nat.dvd_of_mod_eq_zero h10)) ⟨154, rfl⟩
    have d7 : 7 ∣ x + 770 := dvd_add (Nat.dvd_of_mod_eq_zero h7) ⟨110, rfl⟩
    have d11 : 11 ∣ x + 770 := dvd_add (Nat.dvd_of_mod_eq_zero h11) ⟨70, rfl⟩
    have d72 : 72 ∣ x + 770 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 d9
    have d360 : 360 ∣ x + 770 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d72 d5
    have d2520 : 2520 ∣ x + 770 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d360 d7
    have d27720 : 27720 ∣ x + 770 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2520 d11
    have hle : 26950 + 770 ≤ x + 770 := Nat.le_of_dvd (Nat.add_pos_right x (by norm_num)) d27720
    exact Nat.le_of_add_le_add_right hle

/-- **qin-jiushao-shushu-jiuzhang-1-04** (Ch. 1, Problem 4, 分糶推原). Three farmers selling equal
rice shares (`24600 sheng = 246 shi` each, `738 shi` total) in `83`-, `110`-, and `135`-sheng
measures leaving remainders `32, 70, 30` sheng. -/
def QinDayan1_4 : Prop :=
  (24600 ≡ 32 [MOD 83] ∧ 24600 ≡ 70 [MOD 110] ∧ 24600 ≡ 30 [MOD 135]) ∧
  24600 = 296 * 83 + 32 ∧
  24600 = 223 * 110 + 70 ∧
  24600 = 182 * 135 + 30 ∧
  3 * 246 = 738

theorem QinDayan1_4_true : QinDayan1_4 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  dsimp [Nat.ModEq]
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-1-05** (Ch. 1, Problem 5, 積足尋原). Foundation width `W = 1230`
fen (`1 zhang 2 chi 3 cun`) and depth `D = 3710` fen (`3 zhang 7 chi 1 cun`) simultaneously
satisfying all 8 non-coprime brick-tiling congruences mod `(130, 110, 120, 60, 25, 100, 50, 20)`. -/
def QinDayan1_5 : Prop :=
  (1230 ≡ 60 [MOD 130] ∧ 1230 ≡ 20 [MOD 110] ∧ 1230 ≡ 30 [MOD 120] ∧ 1230 ≡ 30 [MOD 60] ∧
   1230 ≡ 5 [MOD 25] ∧ 1230 ≡ 30 [MOD 100] ∧ 1230 ≡ 30 [MOD 50] ∧ 1230 ≡ 10 [MOD 20]) ∧
  (3710 ≡ 70 [MOD 130] ∧ 3710 ≡ 80 [MOD 110] ∧ 3710 ≡ 110 [MOD 120] ∧ 3710 ≡ 50 [MOD 60] ∧
   3710 ≡ 10 [MOD 25] ∧ 3710 ≡ 10 [MOD 100] ∧ 3710 ≡ 10 [MOD 50] ∧ 3710 ≡ 10 [MOD 20])

theorem QinDayan1_5_true : QinDayan1_5 := by
  unfold QinDayan1_5
  dsimp [Nat.ModEq]
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-1-06** (Ch. 1, Problem 6, 推計土功). Four-county dike section
`L = 1026 zhang` satisfies `L ≡ 0 (mod 54), 0 (mod 57), 51 (mod 75), 18 (mod 72)`, and total dike
length `4 * 10260 = 41040 chi = 19 li 235 bu 5 chi` (at `360 bu/li`, `5.8 chi/bu`). -/
def QinDayan1_6 : Prop :=
  (1026 ≡ 0 [MOD 54] ∧ 1026 ≡ 0 [MOD 57] ∧ 1026 ≡ 51 [MOD 75] ∧ 1026 ≡ 18 [MOD 72]) ∧
  (4 * 1026 * 10 : ℚ) = (19 * 360 + 235) * (58 / 10) + 5

theorem QinDayan1_6_true : QinDayan1_6 := by
  refine ⟨?_, by norm_num⟩
  dsimp [Nat.ModEq]
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-1-07** (Ch. 1, Problem 7, 餘米推數). Three identical rice bins of
capacity `M = 3193 ge` satisfy `M ≡ 1 (mod 19), 14 (mod 17), 1 (mod 12)`; total stolen rice is
`3192 + 3179 + 3192 = 9563 ge = 9 shi 5 dou 6 sheng 3 ge`. -/
def QinDayan1_7 : Prop :=
  (3193 ≡ 1 [MOD 19] ∧ 3193 ≡ 14 [MOD 17] ∧ 3193 ≡ 1 [MOD 12]) ∧
  (3193 - 1) + (3193 - 14) + (3193 - 1) = 9563 ∧
  (∀ m : ℕ, 0 < m → m ≡ 1 [MOD 19] → m ≡ 14 [MOD 17] → m ≡ 1 [MOD 12] → 3193 ≤ m)

theorem QinDayan1_7_true : QinDayan1_7 := by
  refine ⟨?_, by norm_num, ?_⟩
  · dsimp [Nat.ModEq]
    norm_num
  · intro m _ h19 h17 h12
    dsimp [Nat.ModEq] at h19 h17 h12
    have d19 : 19 ∣ m + 683 := Nat.dvd_of_mod_eq_zero (by omega)
    have d17 : 17 ∣ m + 683 := Nat.dvd_of_mod_eq_zero (by omega)
    have d12 : 12 ∣ m + 683 := Nat.dvd_of_mod_eq_zero (by omega)
    have d323 : 323 ∣ m + 683 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d19 d17
    have d3876 : 3876 ∣ m + 683 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) d323 d12
    have hle : 3876 ≤ m + 683 := Nat.le_of_dvd (by omega) d3876
    omega

/-- **qin-jiushao-shushu-jiuzhang-1-08** (Ch. 1, Problem 8, 程行計地). Distance `3300 li` at speeds
`300, 240, 180 li/day` gives travel times `11`, `13 + 3/4`, and `18 + 1/3` days. -/
def QinDayan1_8 : Prop :=
  (3300 / 300 : ℚ) = 11 ∧
  (3300 / 240 : ℚ) = 13 + 3 / 4 ∧
  (3300 / 180 : ℚ) = 18 + 1 / 3

theorem QinDayan1_8_true : QinDayan1_8 := by
  unfold QinDayan1_8
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-1-09** (Ch. 1, Problem 9, 程行相及). Courier catch-up times
(`8` days / `2000 li`; `5/2` days / `750 li`) and simultaneous whole-day distance
`lcm(300, 250, 200) = 3000 li`. -/
def QinDayan1_9 : Prop :=
  (250 * 8 : ℚ) = 200 * (8 + 2) ∧
  (250 * 8 : ℚ) = 2000 ∧
  (300 * (5 / 2) : ℚ) = 250 * (5 / 2 + 1 / 2) ∧
  (300 * (5 / 2) : ℚ) = 750 ∧
  Nat.lcm 300 (Nat.lcm 250 200) = 3000

theorem QinDayan1_9_true : QinDayan1_9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  decide

/-- **qin-jiushao-shushu-jiuzhang-2-06** (Ch. 2, Problem 6, 天池測雨). Conical-frustum rain gauge
(mouth `28 cun`, base `12 cun`, height `18 cun`) with water depth `9 cun` (surface diameter
`20 cun`) gives flat-ground rainfall `3 cun`. -/
def QinRainGauge2_6 : Prop :=
  let dW : ℚ := 12 + (28 - 12) * (9 / 18)
  dW = 20 ∧ (9 / 3 : ℚ) * (dW ^ 2 + dW * 12 + 12 ^ 2) / 28 ^ 2 = 3

theorem QinRainGauge2_6_true : QinRainGauge2_6 := by
  unfold QinRainGauge2_6
  dsimp only
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-2-09** (Ch. 2, Problem 9, 峻積驗雪). Beam leaning against a
`12 chi` wall with foot `5 chi` away has length `13 chi`; `0.4 chi` snow depth on the beam gives
`1.04 chi` (`1 chi 4 fen`) level-ground snow depth. -/
def QinSnowSlope2_9 : Prop :=
  (12 : ℚ) ^ 2 + 5 ^ 2 = 13 ^ 2 ∧ (4 / 10 : ℚ) * 13 / 5 = 104 / 100

theorem QinSnowSlope2_9_true : QinSnowSlope2_9 := by
  unfold QinSnowSlope2_9
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-3-02** (Ch. 3, Problem 2, 尖田求積). Kite-shaped field (sides
`25, 39`, middle diagonal `30`): area `840` solves Qin Jiushao's quartic polynomial
`x ^ 4 - 763200 * x ^ 2 + 40642560000 = 0`. -/
def QinJiantian3_2 : Prop :=
  (840 : ℤ) ^ 4 - 763200 * 840 ^ 2 + 40642560000 = 0 ∧
  (15 : ℕ) ^ 2 + 20 ^ 2 = 25 ^ 2 ∧
  (15 : ℕ) ^ 2 + 36 ^ 2 = 39 ^ 2 ∧
  (15 : ℕ) * (20 + 36) = 840

theorem QinJiantian3_2_true : QinJiantian3_2 := by
  unfold QinJiantian3_2
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-3-03** (Ch. 3, Problem 3, 三斜求積). General algebraic equivalence
between Qin Jiushao's *Sanxie qiuji* formula and Heron's formula, plus the `(13, 14, 15)` li
triangle yielding area `84 sq li = 315 qing`. -/
def QinSanxie3_3 : Prop :=
  (∀ a b c : ℚ,
    4 * (a ^ 2 * c ^ 2 - ((a ^ 2 + c ^ 2 - b ^ 2) / 2) ^ 2) =
      (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) ∧
  ((1 / 4 : ℚ) * (13 ^ 2 * 15 ^ 2 - ((13 ^ 2 + 15 ^ 2 - 14 ^ 2) / 2) ^ 2) = 84 ^ 2 ∧
   (84 : ℚ) * 300 ^ 2 / (240 * 100) = 315)

theorem QinSanxie3_3_true : QinSanxie3_3 := by
  constructor
  · intro a b c; ring
  · norm_num

/-- **qin-jiushao-shushu-jiuzhang-4-05** (Ch. 4, Problem 5, 遥度城). Qin Jiushao's famous degree-10
polynomial for a circular walled city (`a = 3 li` north, `b = 9 li` east) has exact root `x = 3`,
giving diameter `D = x ^ 2 = 9 li` and circumference `3 * D = 27 li`. -/
def QinYaodu4_5 : Prop :=
  (3 : ℤ) ^ 10 + 15 * 3 ^ 8 + 72 * 3 ^ 6 - 864 * 3 ^ 4 - 11664 * 3 ^ 2 - 34992 = 0 ∧
  (3 : ℕ) ^ 2 = 9 ∧
  (3 : ℕ) * 9 = 27

theorem QinYaodu4_5_true : QinYaodu4_5 := by
  unfold QinYaodu4_5
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-9-01** (Ch. 9, Problem 1, 積木計餘). Triangular log pile with
middle layer `9` has `18 * 17 / 2 = 153` original logs and `153 - 9 * 8 / 2 = 117` remaining. -/
def QinJimu9_1 : Prop :=
  (18 * 17 / 2 : ℕ) = 153 ∧ (153 - 9 * 8 / 2 : ℕ) = 117

theorem QinJimu9_1_true : QinJimu9_1 := by
  unfold QinJimu9_1
  norm_num

/-- **qin-jiushao-shushu-jiuzhang-9-09** (Ch. 9, Problem 9, 推求物價). Three consignments of
aloeswood `x`, tortoiseshell `y`, and frankincense `z` valued at `1,470,000 guan` each uniquely
determine `x = 300`, `y = 180`, `z = 64`. -/
def QinPrices9_9 : Prop :=
  ∀ x y z : ℚ,
    (3500 * x + 2200 * y + 375 * z = 1470000 ∧
     2970 * x + 2130 * y + (3056 + 1 / 4) * z = 1470000 ∧
     3200 * x + 1500 * y + 3750 * z = 1470000) ↔
    (x = 300 ∧ y = 180 ∧ z = 64)

theorem QinPrices9_9_true : QinPrices9_9 := by
  intro x y z
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end OldestOpen1277.ChineseTier1
