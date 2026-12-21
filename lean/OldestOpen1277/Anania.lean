import Mathlib

/-!
# Anania Shirakatsi, *Book of Arithmetic* (*T'vabanut'yun*, c. 650–670 CE)

Formal statements and machine-checked proofs for all 24 canonical arithmetic problems,
the 3 additional parchment problems published by Matevosyan (1974), and all 5 feast puzzles
(*Khrakhchanakank*) from Anania Shirakatsi's *Book of Arithmetic*
(`catalog/hebrew-syriac-armenian-other/anania-shirakatsi-arithmetic.yaml`).

Source: V. Aslanyan, *The Mathematical Work of Anania Shirakatsi*, arXiv:2404.15945 (2024, CC BY),
based on H. Orbeli (1918), A. G. Abrahamyan & G. B. Petrosyan (1979), and A. Matevosyan (1974).

Note: Three transmitted problems (Problems 4, 5, and 15) carry scribal/transmission discrepancies
between their problem data and stated answers; per `docs/RULES.md` §2 these are formalized as
transmitted and refuted (`Prob04_false`, `Prob05_false`, `Prob15_false`), with companion checks
recording the reconstructed readings.
-/

namespace OldestOpen1277.Anania

/-- **anania-prob-01** (Problem 1): Zorak Kamsarakan's three attacks on Persian troops -/
def Prob01 : Prop :=
  ∀ x : ℚ, x / 2 + x / 4 + x / 11 + 280 = x ↔ x = 1760

theorem Prob01_true : Prob01 := by
  unfold Prob01
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-02** (Problem 2): Pearl merchant travelling from Balkh through Ganjak, Nakhchavan, and Dvin -/
def Prob02 : Prop :=
  ∀ x m : ℚ,
    (x / 2 + x / 4 + x / 12 + 24 = x ∧ m = x / 2 * 50 + x / 4 * 70 + x / 12 * 50) ↔
    (x = 144 ∧ m = 6720)

theorem Prob02_true : Prob02 := by
  unfold Prob02
  intro x m
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **anania-prob-03** (Problem 3): The robbery of Emperor Marcian's treasury -/
def Prob03 : Prop :=
  ∀ x : ℚ, x / 2 + x / 4 + (421 + 3600 / 7200) = x ↔ x = 1686

theorem Prob03_true : Prob03 := by
  unfold Prob03
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-04** (Problem 4): Salaries of the clergy of Hagia Sophia (stated answer 3,200) (refuted as transmitted). -/
def Prob04 : Prop :=
  (3200 : ℚ) / 5 + 3200 / 10 + 200 + 2000 = 3200

theorem Prob04_false : ¬ Prob04 := by
  unfold Prob04
  norm_num

/-- **anania-prob-05** (Problem 5): Salaries of the cavalry (stated answer 240 kendinars) (refuted as transmitted). -/
def Prob05 : Prop :=
  (240 : ℚ) / 5 + 240 / 8 + 150 = 240

theorem Prob05_false : ¬ Prob05 := by
  unfold Prob05
  norm_num

/-- **anania-prob-06** (Problem 6): Lettuces eaten by a Roman visitor -/
def Prob06 : Prop :=
  ∀ x : ℚ, x / 5 + x / 15 + 110 = x ↔ x = 150

theorem Prob06_true : Prob06 := by
  unfold Prob06
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-07** (Problem 7): School of fish in the river Akhuryan at Marmet -/
def Prob07 : Prop :=
  ∀ x : ℚ, x / 2 + x / 4 + x / 7 + 45 = x ↔ x = 420

theorem Prob07_true : Prob07 := by
  unfold Prob07
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-08** (Problem 8): Pursuing the messenger sent to the Persian King -/
def Prob08 : Prop :=
  ∀ t : ℚ, 80 * t = 50 * (t + 15) ↔ t = 25

theorem Prob08_true : Prob08 := by
  unfold Prob08
  intro t
  constructor <;> intro h <;> linarith

/-- **anania-prob-09** (Problem 9): Weight of the wild boar hunted in Gen -/
def Prob09 : Prop :=
  ∀ x : ℚ, x / 4 + x / 10 + x / 20 + x / 90 + 212 = x ↔ x = 360

theorem Prob09_true : Prob09 := by
  unfold Prob09
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-10** (Problem 10): Weight of the sheatfish caught in the Yeraskh river -/
def Prob10 : Prop :=
  ∀ x : ℚ, x / 4 + x / 6 + 140 = x ↔ x = 240

theorem Prob10_true : Prob10 := by
  unfold Prob10
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-11** (Problem 11): A merchant paying customs duties in three cities -/
def Prob11 : Prop :=
  ∀ x : ℚ, (1 - 1 / 2 - 1 / 3) ^ 3 * x = 11 ↔ x = 2376

theorem Prob11_true : Prob11 := by
  unfold Prob11
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-12** (Problem 12): Cost of building a boat with contributions from relatives -/
def Prob12 : Prop :=
  ∀ x : ℚ, x / 3 + x / 4 + x / 6 + x / 7 + x / 28 + 3 = x ↔ x = 42

theorem Prob12_true : Prob12 := by
  unfold Prob12
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-13** (Problem 13): A student's apples from Khar taken by three groups of jesters -/
def Prob13 : Prop :=
  ∀ x : ℚ, (1 - 1 / 2 - 1 / 4) ^ 3 * x = 5 ↔ x = 320

theorem Prob13_true : Prob13 := by
  unfold Prob13
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-14** (Problem 14): Rose wine poured into three jars -/
def Prob14 : Prop :=
  ∀ x : ℚ, x / 3 + x / 6 + x / 14 + 54 = x ↔ x = 126

theorem Prob14_true : Prob14 := by
  unfold Prob14
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-15** (Problem 15): Proceeds from selling a thoroughbred horse (stated answer 616 dahekans) (refuted as transmitted). -/
def Prob15 : Prop :=
  (616 : ℚ) / 4 + 616 / 7 + 616 / 10 + 318 = 616

theorem Prob15_false : ¬ Prob15 := by
  unfold Prob15
  norm_num

/-- **anania-prob-16** (Problem 16): Two bricklayers building a church -/
def Prob16 : Prop :=
  ∀ t : ℚ, 218 * t = 140 * (t + 39) ↔ t = 70

theorem Prob16_true : Prob16 := by
  unfold Prob16
  intro t
  constructor <;> intro h <;> linarith

/-- **anania-prob-17** (Problem 17): Grain thrown overboard to a chasing whale -/
def Prob17 : Prop :=
  ∀ x : ℚ, (1 - 1 / 2) * (1 - 1 / 5) * (1 - 1 / 8) * (1 - 1 / 7) * x = 7200 ↔ x = 24000

theorem Prob17_true : Prob17 := by
  unfold Prob17
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-18** (Problem 18): A metal pot recast into cauldrons, cups, trays, and a mug -/
def Prob18 : Prop :=
  ∀ x : ℚ, x / 3 + x / 4 + x / 5 + x / 6 + 210 = x ↔ x = 4200

theorem Prob18_true : Prob18 := by
  unfold Prob18
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-19** (Problem 19): A man doubling his money and donating 25 dahekans at three churches -/
def Prob19 : Prop :=
  ∀ x : ℚ,
    2 * (2 * (2 * x - 25) - 25) - 25 = 0 ↔ x = 21 + 1 / 2 + 1 / 4 + 1 / 8

theorem Prob19_true : Prob19 := by
  unfold Prob19
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-20** (Problem 20): Wild asses hunted by Nerseh Kamsarakan at Mount Artin -/
def Prob20 : Prop :=
  ∀ x : ℚ, x / 2 + x / 4 + x / 12 + 360 = x ↔ x = 2160

theorem Prob20_true : Prob20 := by
  unfold Prob20
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-21** (Problem 21): Nerseh Kamsarakan's prisoners of war from Balkh -/
def Prob21 : Prop :=
  ∀ x : ℚ,
    (1 - 1 / 2) * (1 - 1 / 7) * (1 - 1 / 8) * (1 - 1 / 14) *
    (1 - 1 / 13) * (1 - 1 / 9) * (1 - 1 / 16) * (1 - 1 / 20) * x = 570 ↔
    x = 2240

theorem Prob21_true : Prob21 := by
  unfold Prob21
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-22** (Problem 22): Pharaoh dividing 100 jugs of wine among ten officials in arithmetic progression -/
def Prob22 : Prop :=
  (1 + 1 / 2 + 1 / 5 + 1 / 10 + 1 / 55 : ℚ) = 20 / 11 ∧
    (3 + 1 / 2 + 1 / 10 + 1 / 40 + 1 / 88 : ℚ) = 40 / 11 ∧
    (5 + 1 / 3 + 1 / 15 + 1 / 44 + 1 / 60 + 1 / 66 : ℚ) = 60 / 11 ∧
    (7 + 1 / 5 + 1 / 20 + 1 / 44 : ℚ) = 80 / 11 ∧
    (9 + 1 / 11 : ℚ) = 100 / 11 ∧
    (10 + 1 / 2 + 1 / 5 + 1 / 10 + 1 / 22 + 1 / 30 + 1 / 33 : ℚ) = 120 / 11 ∧
    (12 + 1 / 2 + 1 / 10 + 1 / 22 + 1 / 30 + 1 / 33 + 1 / 55 : ℚ) = 140 / 11 ∧
    (14 + 1 / 3 + 1 / 10 + 1 / 15 + 1 / 22 : ℚ) = 160 / 11 ∧
    (16 + 1 / 5 + 1 / 10 + 1 / 22 + 1 / 55 : ℚ) = 180 / 11 ∧
    (18 + 1 / 12 + 1 / 22 + 1 / 33 + 1 / 44 : ℚ) = 200 / 11

theorem Prob22_true : Prob22 := by
  unfold Prob22
  norm_num

/-- **anania-prob-23** (Problem 23): Mice eating 200 baskets of barley in a granary -/
def Prob23 : Prop :=
  200 * 414720 = (82944000 : ℕ) ∧ 82944000 / 80 = (1036800 : ℕ)

theorem Prob23_true : Prob23 := by
  unfold Prob23
  norm_num

/-- **anania-prob-24** (Problem 24): Three pipes filling a pool in Athens -/
def Prob24 : Prop :=
  ∀ t : ℚ, t * (1 + 1 / 2 + 1 / 3) = 1 ↔ t = 1 / 4 + 1 / 6 + 1 / 12 + 1 / 22

theorem Prob24_true : Prob24 := by
  unfold Prob24
  intro t
  constructor <;> intro h <;> linarith

/-- **anania-prob-25** (Problem 25 (Matevosyan fragment 1)): Three ants eating a sower's seeds in Arats -/
def Prob25 : Prop :=
  ∀ x : ℚ, x / 3 + x / 4 + x / 26 + 1239 = x ↔ x = 3276

theorem Prob25_true : Prob25 := by
  unfold Prob25
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-prob-26** (Problem 26 (Matevosyan fragment 2)): Dividing 500 dahekans among three sons -/
def Prob26 : Prop :=
  (500 : ℚ) / 2 = 250 ∧ (500 : ℚ) / 4 = 125 ∧ (250 + 125 + 125 : ℚ) = 500

theorem Prob26_true : Prob26 := by
  unfold Prob26
  norm_num

/-- **anania-prob-27** (Problem 27 (Matevosyan fragment 3)): A blind man asking the time of day -/
def Prob27 : Prop :=
  ∀ x : ℚ, x + 1 / 2 * (1 / 7 * x) + x / 4 = 12 ↔ x = 336 / 37

theorem Prob27_true : Prob27 := by
  unfold Prob27
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-feast-01** (Khrakhchanakank (Feast Puzzle 1)): Guessing dinner hour and glasses of wine -/
def Feast01 : Prop :=
  ∀ h w : ℕ, w < 100 →
    (((2 * h + 5) * 5 + 10) * 10 + w) - 350 = 100 * h + w ∧
    (100 * h + w) / 100 = h ∧ (100 * h + w) % 100 = w

theorem Feast01_true : Feast01 := by
  unfold Feast01
  intro h w hw
  omega

/-- **anania-feast-02** (Khrakhchanakank (Feast Puzzle 2)): A Persian traveller greeting a group of Greek travellers -/
def Feast02 : Prop :=
  ∀ x : ℚ, x + x + x / 2 + x / 4 + 1 = 100 ↔ x = 36

theorem Feast02_true : Feast02 := by
  unfold Feast02
  intro x
  constructor <;> intro h <;> linarith

/-- **anania-feast-03** (Khrakhchanakank (Feast Puzzle 3)): Guessing how many drams are in a friend's pouch -/
def Feast03 : Prop :=
  ∀ x : ℚ, 2 * (2 * (x + x) + x) / 10 = x

theorem Feast03_true : Feast03 := by
  unfold Feast03
  intro x
  ring

/-- **anania-feast-04** (Khrakhchanakank (Feast Puzzle 4)): Eggs eaten by a Hun over 100 years -/
def Feast04 : Prop :=
  100 * 365 * 100 = (365 * 10000 : ℕ)

theorem Feast04_true : Feast04 := by
  unfold Feast04
  norm_num

/-- **anania-feast-05** (Khrakhchanakank (Feast Puzzle 5)): Selling 60 skins of wine at 2 drams per 5 skins vs. split rates -/
def Feast05 : Prop :=
  (60 : ℚ) * (2 / 5) = 24 ∧ (30 : ℚ) * (1 / 3) + 30 * (1 / 2) = 25

theorem Feast05_true : Feast05 := by
  unfold Feast05
  norm_num

/-- Companion check for Problem 4: exact solution of transmitted equation is `22000 / 7`,
while replacing `200` by `240` (or `1/5, 1/10` by `1/4, 1/16`) yields Anania's answer `3200`. -/
theorem Prob04_exact_and_reconstructed :
    (∀ x : ℚ, x / 5 + x / 10 + 200 + 2000 = x ↔ x = 22000 / 7) ∧
    (3200 : ℚ) / 4 + 3200 / 16 + 200 + 2000 = 3200 := by
  constructor
  · intro x; constructor <;> intro h <;> linarith
  · norm_num

/-- Companion check for Problem 5: exact solution of transmitted equation is `2000 / 9`,
while replacing `1/5` by `1/4` yields Anania's answer `240`. -/
theorem Prob05_exact_and_reconstructed :
    (∀ x : ℚ, x / 5 + x / 8 + 150 = x ↔ x = 2000 / 9) ∧
    (240 : ℚ) / 4 + 240 / 8 + 150 = 240 := by
  constructor
  · intro x; constructor <;> intro h <;> linarith
  · norm_num

/-- Companion check for Problem 15: exact solution of transmitted equation is `44520 / 71`,
while replacing `1/10` by `1/11` yields Anania's answer `616`. -/
theorem Prob15_exact_and_reconstructed :
    (∀ x : ℚ, x / 4 + x / 7 + x / 10 + 318 = x ↔ x = 44520 / 71) ∧
    (616 : ℚ) / 4 + 616 / 7 + 616 / 11 + 318 = 616 := by
  constructor
  · intro x; constructor <;> intro h <;> linarith
  · norm_num

end OldestOpen1277.Anania
