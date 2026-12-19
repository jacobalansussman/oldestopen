import Mathlib

/-!
# Unit r3u29, half b: Vedanga Jyotisa (Yajus), Eudorus, Taixuan jing, San tong li

Conventions.
- Vedanga Jyotisa: the text's yuga model. A yuga has 124 parvas (alternately full and new moon,
  starting after a new moon, so parva `n` ends at full moon iff `n` is odd), 1830 days and 1860
  tithis; the Sun passes 135 naksatras and the Moon 1809 naksatras in it, uniformly, both at the
  start of Sravistha at the start of the yuga. A naksatra has 124 parts (bhamsas); a day has 124
  parts (diurnal parts) and 603 kalas; the diurnal circle and the zodiac have 124 parts. At the end
  of parva `n` the Sun has gone `135 n` naksatra-parts, the Moon `1809 n`, and the time is
  `1830 n` diurnal parts from the yuga start. A naksatra of the Moon lasts 1830*603/1809 = 610 kalas.
  The yuga has 10 ayanas of equal length, and an equinox (visuva) is in the middle of each.
- Hour angles (Y-VJ 16, as the editor reads it): the Sun's hour angle at a parva is its time of day
  in diurnal parts; Sravistha's hour angle is the Sun's hour angle plus the Sun's zodiacal position
  (`5 n` parts of 124 after `n` parvas).
- San tong li: a tong is 1539 years = 562120 days (year = 365 385/1539 days), a yuan 3 tong = 4617
  years; a month is 2392/81 days; 19 years have 235 months. Sexagenary days are numbered 0..59 from
  jiazi (jiachen = 40, jiashen = 20). The Sun moves 1 du a day, the Moon 254/19 du a day; a circuit
  is 562120/1539 du.
- Taixuan: a head is (fang, zhou, bu, jia), each in {1,2,3}; the 81 heads are ordered with fang
  changing slowest and jia fastest (Zhong = (1,1,1,1) first). Appraisals: 9 per head, in order; each
  day after the winter solstice has a daytime then a night appraisal.
- Means: the arithmetic mean `m` of `a < b` has `m - a = b - m`; the subcontrary (harmonic) mean
  exceeds and is exceeded by the same part of the extremes: `(m - a)/a = (b - m)/b`.
-/

namespace OldestOpen.Listed.r3u29

namespace Hb

/-- Number of points of the triangular lattice (axial coordinates shifted by `k`) in a regular
hexagon with `k` steps from centre to corner (`k + 1` rods on a side). -/
def hexCount (k : ℕ) : ℕ :=
  ((Finset.range (2 * k + 1) ×ˢ Finset.range (2 * k + 1)).filter
    (fun p => k ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 3 * k)).card

/-- Taixuan head number by the rule of Taixuan 8. -/
def headNum (f z b j : ℕ) : ℕ := j + 3 * (b - 1) + 9 * (z - 1) + 27 * (f - 1)

end Hb

/-- `vedanga-jyotisa-yajus-recension-y15`: For every parva n, 8*(n div 12) + 11*(n mod 12) is congruent mod 124 to the Sun's naksatra-parts 135n, and that value plus 62 at a full moon (n odd; nothing at a new moon) is congruent mod 124 to the Moon's naksatra-parts 1809n. -/
def c26 : Prop :=
  ∀ n : ℕ, (8 * (n / 12) + 11 * (n % 12)) ≡ 135 * n [MOD 124] ∧
    (8 * (n / 12) + 11 * (n % 12) + (if n % 2 = 1 then 62 else 0)) ≡ 1809 * n [MOD 124]

theorem c26_true : c26 := by
  intro n
  unfold Nat.ModEq
  constructor
  · omega
  · split_ifs <;> omega

/-- `vedanga-jyotisa-yajus-recension-y16`: For every parva n, n div 9 + 7*(n mod 9) + 62 if the quotient is odd + 62 if n is odd (full moon) is congruent mod 124 to the Sun's hour angle (1830n, time of day in 124ths) plus Sravistha's hour angle (the Sun's hour angle plus its zodiacal position 5n). -/
def c27 : Prop :=
  ∀ n : ℕ,
    (n / 9 + 7 * (n % 9) + (if (n / 9) % 2 = 1 then 62 else 0) + (if n % 2 = 1 then 62 else 0))
      ≡ (1830 * n) + ((1830 * n) + 5 * n) [MOD 124]

theorem c27_true : c27 := by
  intro n
  unfold Nat.ModEq
  split_ifs <;> omega

/-- `vedanga-jyotisa-yajus-recension-y19`: Mod 603: 19·(p/8) - 72·(p mod 8) ≡ 610·N kalas (the written dvi-saptati), at parva n with N=1809n/124, p=1809n mod 124; refuted at n=17. -/
def c28 : Prop :=
  ∀ n : ℕ, (19 * (((1809 * n) % 124) / 8 : ℕ) - 72 * (((1809 * n) % 124) % 8 : ℕ) : ℤ)
    ≡ 610 * ((1809 * n / 124 : ℕ) : ℤ) [ZMOD 603]

theorem c28_false : ¬ c28 := by
  intro h
  have := h 17
  norm_num [Int.ModEq] at this

/-- `vedanga-jyotisa-yajus-recension-y22`: For every parva n and number t of tithis after it, (1830n mod 124) - 2t is congruent mod 124 to 1830n + 122t, the time of day (in 124ths) at the end of the t-th tithi (a tithi being 122/124 day). -/
def c29 : Prop :=
  ∀ n t : ℕ, (((1830 * n) % 124 : ℕ) : ℤ) - 2 * t ≡ 1830 * n + 122 * t [ZMOD 124]

theorem c29_true : c29 := by
  intro n t
  unfold Int.ModEq
  omega

/-- `vedanga-jyotisa-yajus-recension-y23`: For every k >= 1, the middle of the k-th of the 10 equal ayanas of the 1860-tithi yuga, (2k-1)*1860/20 tithis, equals 6(2k-1) parvas of 15 tithis plus 6(2k-1)/2 tithis. -/
def c30 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (2 * k - 1) * 1860 / 20 = 15 * (6 * (2 * k - 1)) + 6 * (2 * k - 1) / 2

theorem c30_true : c30 := by
  intro k hk
  omega

/-- `vedanga-jyotisa-yajus-recension-y25`: For all p parvas and t tithis, the Sun's position 135p + 9t naksatra-parts equals 124*(p + (11p+9t) div 124) + (11p+9t) mod 124. -/
def c31 : Prop :=
  ∀ p t : ℕ, 135 * p + 9 * t = 124 * (p + (11 * p + 9 * t) / 124) + (11 * p + 9 * t) % 124

theorem c31_true : c31 := by
  intro p t
  omega

/-- `vedanga-jyotisa-yajus-recension-y42`: For positive rationals a,b,r,x with x/b = r/a, x = r·b/a. -/
def c32 : Prop :=
  ∀ a b r x : ℚ, 0 < a → 0 < b → 0 < r → 0 < x → x / b = r / a → x = r * b / a

theorem c32_true : c32 := by
  intro a b r x ha hb _ _ h
  field_simp at h ⊢
  linarith

/-- eudorus-of-alexandria-timaeus-psychogony-fragments-f2 (Plut. De an. procr. 1019E): "If, setting
out the extremes, you take half of each and add them, the sum will be the (arithmetic) mean, in the
double and in the triple intervals alike." -/
def c33 : Prop :=
  ∀ a b : ℚ, 0 < a → (b = 2 * a ∨ b = 3 * a) → (a / 2 + b / 2) - a = b - (a / 2 + b / 2)

theorem c33_true : c33 := by
  intro a b _ _
  ring

/-- eudorus-of-alexandria-timaeus-psychogony-fragments-f3 (1019E-F): "For the subcontrary, in the
double intervals, if setting out the extremes you take a third of the smaller and half of the
greater, the sum becomes the mean." (Over ℚ: the rule computes halves and thirds.) -/
def c34 : Prop :=
  ∀ a b : ℚ, 0 < a → b = 2 * a → ((a / 3 + b / 2) - a) / a = (b - (a / 3 + b / 2)) / b

theorem c34_true : c34 := by
  intro a b ha hb
  subst hb
  field_simp
  ring

/-- eudorus-of-alexandria-timaeus-psychogony-fragments-f4 (1019F): "In the triple, conversely, one
must take half of the smaller and a third of the greater; the sum so formed becomes the mean. For let 6 be the least term in the triple ratio and 18 the greatest: taking
half of 6, 3, and a third of 18, 6, you will have 9, exceeding and exceeded by the same part of the extremes."
(Over ℚ: the rule computes halves and thirds.) -/
def c35 : Prop :=
  (∀ a b : ℚ, 0 < a → b = 3 * a → ((a / 2 + b / 3) - a) / a = (b - (a / 2 + b / 3)) / b) ∧
  (6 : ℚ) / 2 + 18 / 3 = 9 ∧ ((9 : ℚ) - 6) / 6 = (18 - 9) / 18

theorem c35_true : c35 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro a b ha hb
  subst hb
  field_simp
  ring

/-- yang-xiong-taixuan-jing-head-number (Taixuan 8, 玄數): "To reckon the head: jia 1 put 1, 2 put
2, 3 put 3; bu 1 add nothing, 2 add 3, 3 add 6; zhou 1 add nothing, 2 add 9, 3 add 18; fang 1 add
nothing, 2 add 27, 3 add 54." Stated: the sum is the head's place in the order of the 81 heads
(strictly increasing in that order, with values exactly 1..81). -/
def c36 : Prop :=
  (∀ f z b j : ℕ, 1 ≤ f → f ≤ 3 → 1 ≤ z → z ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ j → j ≤ 3 →
      1 ≤ Hb.headNum f z b j ∧ Hb.headNum f z b j ≤ 81) ∧
  (∀ f z b j f' z' b' j' : ℕ, 1 ≤ f → f ≤ 3 → 1 ≤ z → z ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ j → j ≤ 3 →
      1 ≤ f' → f' ≤ 3 → 1 ≤ z' → z' ≤ 3 → 1 ≤ b' → b' ≤ 3 → 1 ≤ j' → j' ≤ 3 →
      (f < f' ∨ (f = f' ∧ (z < z' ∨ (z = z' ∧ (b < b' ∨ (b = b' ∧ j < j')))))) →
      Hb.headNum f z b j < Hb.headNum f' z' b' j') ∧
  (∀ n : ℕ, 1 ≤ n → n ≤ 81 → ∃ f z b j : ℕ, 1 ≤ f ∧ f ≤ 3 ∧ 1 ≤ z ∧ z ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3 ∧
      1 ≤ j ∧ j ≤ 3 ∧ Hb.headNum f z b j = n)

theorem c36_true : c36 := by
  refine ⟨?_, ?_, ?_⟩
  · intro f z b j _ _ _ _ _ _ _ _
    unfold Hb.headNum; omega
  · intro f z b j f' z' b' j' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    unfold Hb.headNum; omega
  · intro n h1 h2
    refine ⟨(n - 1) / 27 + 1, (n - 1) % 27 / 9 + 1, (n - 1) % 9 / 3 + 1, (n - 1) % 3 + 1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try unfold Hb.headNum) <;> omega

/-- yang-xiong-taixuan-jing-zan-day (Taixuan 8, 玄數): "Set the head's number, take away that of the
Grand Beginning (Zhong); reduce and multiply by nine; add the appraisal; halve: the days from the
winter solstice. Even is the night of the day obtained, odd the daytime of the next day." Stated:
with `s = 9 (h - 1) + a` (the appraisal's place in the order), the day-slot `s` (day `d` has slots
`2d - 1` daytime and `2d` night) is the night of day `s/2` if `s` is even, the daytime of day
`s/2 + 1` if odd. (Counting the stars from Qianniu is about the sky and is not stated.) -/
def c37 : Prop :=
  ∀ h a : ℕ, 1 ≤ h → h ≤ 81 → 1 ≤ a → a ≤ 9 →
    ((9 * (h - 1) + a) % 2 = 0 → 2 * ((9 * (h - 1) + a) / 2) = 9 * (h - 1) + a) ∧
    ((9 * (h - 1) + a) % 2 = 1 → 2 * ((9 * (h - 1) + a) / 2 + 1) - 1 = 9 * (h - 1) + a)

theorem c37_true : c37 := by
  intro h a _ _ _ _
  constructor <;> intro _ <;> omega

/-- san-tong-li-a-271rods (Hanshu 21A, 備數): "Its reckoning uses bamboo rods, diameter 1 fen,
length 6 cun; 271 of them make a hexagon, one handful." Stated: 271 is the number of rods (equal
circles packed in the triangular lattice) filling a regular hexagon. -/
def c41 : Prop := ∃ k : ℕ, Hb.hexCount k = 271

set_option maxRecDepth 100000 in
theorem c41_true : c41 := ⟨9, by rfl⟩

/-- san-tong-li-a-whole-cun (Hanshu 21A): "Because the three tong communicate, the pipe lengths of
Huangzhong, Linzhong and Taizu are all whole cun with no remaining parts." Stated with the text's
rule (Huangzhong 9 cun; take away a third to make Linzhong; add a third of Linzhong to make
Taizu): the lengths are the whole numbers 9, 6, 8. -/
def c43 : Prop :=
  (9 : ℚ) * (1 - 1 / 3) = 6 ∧ (9 : ℚ) * (1 - 1 / 3) * (1 + 1 / 3) = 8

theorem c43_true : c43 := by
  constructor <;> norm_num

/-- san-tong-li-e-tong-years (Hanshu 21B, 統術): "Set the years since the Grand Epoch; remove the
yuan (4617); a remainder less than a tong (1539) is the years since Heavenly tong jiazi; if it
fills a tong remove it, the remainder is years since Earthly tong jiachen; again, the remainder is
years since Human tong jiashen." Stated: the tong containing year `Y` starts on sexagenary day
jiazi (0), jiachen (40), jiashen (20) as `k = (Y mod 4617)/1539` is 0, 1, 2, and the remainder is
the years since its start. -/
def c45 : Prop :=
  ∀ Y : ℕ, (Y % 4617) / 1539 < 3 ∧ (Y % 4617) - 1539 * ((Y % 4617) / 1539) = Y % 1539 ∧
    (Y / 1539 * 562120) % 60 =
      (if (Y % 4617) / 1539 = 0 then 0 else if (Y % 4617) / 1539 = 1 then 40 else 20)

theorem c45_true : c45 := by
  intro Y
  refine ⟨by omega, by omega, ?_⟩
  have hk : Y / 1539 = 3 * (Y / 4617) + (Y % 4617) / 1539 := by omega
  have hk3 : (Y % 4617) / 1539 < 3 := by omega
  rw [hk]
  generalize Y / 4617 = m
  generalize (Y % 4617) / 1539 = k at hk3 ⊢
  interval_cases k <;> norm_num <;> omega

/-- san-tong-li-e-leap (Hanshu 21B, 統術): "Multiply the years of the Human tong by the zhang months
(235); divide by the zhang years (19): the quotient is the accumulated months, the remainder the
leap remainder. If the leap remainder is 12 or more, the year has a leap month." -/
def c46 : Prop :=
  ∀ Y : ℕ, 12 ≤ 235 * Y % 19 → 235 * (Y + 1) / 19 = 235 * Y / 19 + 13

theorem c46_true : c46 := by
  intro Y h
  omega

/-- san-tong-li-e-new-moon (Hanshu 21B, 統術): "Multiply the accumulated months by the month
divisor (2392), divide by the day divisor (81): accumulated days, the rest the small remainder. If
the small remainder is 38 or more, the month is long. For the next month add 29 days and 43; for
the quarter add 7 days and 31; for the full moon double the quarter." -/
def c47 : Prop :=
  2392 = 29 * 81 + 43 ∧ 4 * (7 * 81 + 31) = 2392 ∧ 2 * (7 * 81 + 31) = 2392 / 2 ∧
    ∀ M : ℕ, 38 ≤ 2392 * M % 81 → 2392 * (M + 1) / 81 = 2392 * M / 81 + 30

theorem c47_true : c47 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro M h
  omega

/-- san-tong-li-e-solstice (Hanshu 21B, 統術): "Multiply the years of the tong by the ce remainder
(8080), divide by the tong divisor (1539): the great remainder, the rest the small remainder;
reduce by sixty: the winter solstice day." Stated: this gives the same sexagenary day and small
remainder as `Y` years of 562120/1539 days. -/
def c48 : Prop :=
  ∀ Y : ℕ, (8080 * Y / 1539) % 60 = (562120 * Y / 1539) % 60 ∧
    8080 * Y % 1539 = 562120 * Y % 1539

theorem c48_true : c48 := by
  intro Y
  have e : 562120 * Y = 8080 * Y + 1539 * (360 * Y) := by ring
  rw [e, Nat.add_mul_div_left _ _ (by norm_num : 0 < 1539), Nat.add_mul_mod_self_left]
  exact ⟨by omega, rfl⟩

/-- san-tong-li-e-conj (Hanshu 21B, 統術): "Set the accumulated days, multiply by the tong divisor
(1539), multiply the small remainder by 19 and add; remove the circuit (562120); divide by 1539 for
du, counted from Qianniu. For the Sun at midnight, multiply the small remainder by 19 and subtract.
For the Moon at midnight, multiply the small remainder by the moon-circuit (254), divide by 1539,
subtract." Stated: the conjunction at day `D + s/81` (`s` the small remainder, below 81); the Sun (1 du a
day from Qianniu) is then, the circuit `562120/1539` du removed, at `((1539 D + 19 s) mod 562120)/1539` du; in
`s/81` day the Sun goes `19 s/1539` du and the Moon (254/19 du a day) `254 s/1539` du. -/
def c49 : Prop :=
  ∀ D s : ℕ, s < 81 →
    let p : ℚ := D + s / 81
    let c : ℚ := 562120 / 1539
    p - c * ⌊p / c⌋ = (((D * 1539 + 19 * s) % 562120 : ℕ) : ℚ) / 1539 ∧
    (s : ℚ) / 81 = 19 * s / 1539 ∧ (254 / 19 : ℚ) * (s / 81) = 254 * s / 1539

theorem c49_true : c49 := by
  intro D s _
  dsimp only
  refine ⟨?_, by ring, by ring⟩
  have hqr := Nat.div_add_mod (D * 1539 + 19 * s) 562120
  have hr := Nat.mod_lt (D * 1539 + 19 * s) (by norm_num : 562120 > 0)
  generalize (D * 1539 + 19 * s) / 562120 = q at hqr
  generalize (D * 1539 + 19 * s) % 562120 = r at hqr hr ⊢
  have e1 : (562120 : ℚ) * q + r = D * 1539 + 19 * s := by exact_mod_cast hqr
  have e2 : (r : ℚ) < 562120 := by exact_mod_cast hr
  have e3 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
  have hx : ((D : ℚ) + s / 81) / (562120 / 1539) = (562120 * q + r) / 562120 := by
    rw [e1]; field_simp; ring
  have hfl : ⌊((D : ℚ) + s / 81) / (562120 / 1539)⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff, hx]
    push_cast
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_lt_iff₀ (by norm_num)]; linarith
  rw [hfl]
  push_cast
  linear_combination (-1 / 1539 : ℚ) * e1

/-- san-tong-li-e-hour (Hanshu 21B, 統術): "Multiply the small remainder by 12 as dividend, divide
by its denominator; count from zi: the double-hour." Stated: time `s/D` of a day lies in the
double-hour numbered `12 s / D` (from zi = 0, the day in 12 equal parts from midnight); a small remainder is
below its denominator. -/
def c50 : Prop :=
  ∀ D s : ℕ, 0 < D → s < D → (12 * s / D) * D ≤ 12 * s ∧ 12 * s < (12 * s / D + 1) * D

theorem c50_true : c50 := by
  intro D s hD _
  exact ⟨Nat.div_mul_le_self _ _, by
    have := Nat.lt_div_mul_add (a := 12 * s) hD
    rw [Nat.add_mul, Nat.one_mul]; exact this⟩

/-- `vedanga-jyotisa-yajus-recension-y13`: For year y (1..5) and p<24 parvas gone, (y-1)·12·2+p plus 2 per 60 equals the parva count of the yuga model with an intercalary month after the 30th ordinary month. -/
def c25 : Prop :=
  ∀ y p : ℕ, 1 ≤ y → y ≤ 5 → p < 24 →
    (let m := (y - 1) * 12 * 2 + p; m + 2 * (m / 60)) =
      2 * (((y - 1) * 24 + p) / 2 + if 30 ≤ ((y - 1) * 24 + p) / 2 then 1 else 0) + ((y - 1) * 24 + p) % 2

theorem c25_true : c25 := by
  intro y p h1 h2 h3
  dsimp only
  split_ifs <;> omega

namespace Hb

/-- Pipe lengths in the Hanshu's order of generation (黃鐘, 林鐘, 太族, 南呂, 姑洗, 應鐘, 蕤賓, 大呂, 夷則,
夾鐘, 亡射, 中呂), alternately losing and gaining a third ("參分蕤賓損一，下生大呂"), with Huangzhong 81
(the Hanshu's number of Huangzhong, its length 9 multiplied by itself). -/
def luLen : ℕ → ℚ
  | 0 => 81
  | k + 1 => if k % 2 = 0 then luLen k * (2 / 3) else luLen k * (4 / 3)

end Hb

/-- san-tong-li-a-huangzhong-gong (Hanshu 21A). "When Huangzhong is the gong, Taizu, Guxi, Linzhong and Nanlü
all answer it with correct notes, with no remainder of hu and wei ...; when it is not Huangzhong but another
pipe, even if it is gong in its own month, the pipes answering it have empty accumulations of hu and wei and do
not get their correct (length)." Stated with Huangzhong 81 (R8): the answering pipes of a gong of length `x` are
`x·2/3` (zhi, Linzhong), `x·8/9` (shang, Taizu), `x·16/27` (yu, Nanlü), `x·64/81` (jue, Guxi); for
Huangzhong they are whole numbers, for every other pipe some of them is not. -/
def c42 : Prop :=
  (Hb.luLen 1 = Hb.luLen 0 * (2 / 3) ∧ Hb.luLen 2 = Hb.luLen 0 * (8 / 9) ∧
    Hb.luLen 3 = Hb.luLen 0 * (16 / 27) ∧ Hb.luLen 4 = Hb.luLen 0 * (64 / 81)) ∧
  (∀ r ∈ ([2 / 3, 8 / 9, 16 / 27, 64 / 81] : List ℚ), ∃ z : ℤ, Hb.luLen 0 * r = z) ∧
  ∀ g : ℕ, 0 < g → g < 12 →
    ∃ r ∈ ([2 / 3, 8 / 9, 16 / 27, 64 / 81] : List ℚ), ¬ ∃ z : ℤ, Hb.luLen g * r = z

theorem c42_true : c42 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · norm_num [Hb.luLen]
  · norm_num [Hb.luLen]
  · norm_num [Hb.luLen]
  · norm_num [Hb.luLen]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨54, by norm_num [Hb.luLen]⟩
    · exact ⟨72, by norm_num [Hb.luLen]⟩
    · exact ⟨48, by norm_num [Hb.luLen]⟩
    · exact ⟨64, by norm_num [Hb.luLen]⟩
  · intro g h0 h12
    refine ⟨64 / 81, by simp, ?_⟩
    rintro ⟨z, hz⟩
    interval_cases g <;> norm_num [Hb.luLen] at hz <;> field_simp at hz <;> norm_cast at hz <;> omega

end OldestOpen.Listed.r3u29
