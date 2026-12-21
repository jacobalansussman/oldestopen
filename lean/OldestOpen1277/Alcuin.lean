import Mathlib

/-!
# Alcuin of York (attributed), *Propositiones ad acuendos iuvenes* (c. 790–804 CE)

Formal statements and machine-checked proofs for all 47 quantitative/arithmetic problems
(including the parity impossibility of Prop. XLIII) in Alcuin's *Propositiones ad acuendos iuvenes*
(`catalog/europe-latin/alcuin-propositiones.yaml`).

Source: J.-P. Migne, *Patrologia Latina*, Vol. 101, cols. 1145–1160 (via Latin Wikisource).
The remaining 6 non-quantitative items are Prop. XI (kinship riddle), Prop. XIV (ox footprints),
and Props. XVII–XX (combinatorial river-crossing schedules).
-/

namespace OldestOpen1277.Alcuin

/-- **alcuin-prop-01** (Prop. I): The snail invited to lunch one league away -/
def Prop01 : Prop :=
  1500 * 5 * 12 = (90000 : ℕ) ∧ 246 * 365 + 210 = (90000 : ℕ)

theorem Prop01_true : Prop01 := by
  unfold Prop01
  norm_num

/-- **alcuin-prop-02** (Prop. II): The traveler meeting other men on the road -/
def Prop02 : Prop :=
  ∀ x : ℚ, x + x + x / 2 + x / 4 + 1 = 100 ↔ x = 36

theorem Prop02_true : Prop02 := by
  unfold Prop02
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-03** (Prop. III): Two travelers counting storks -/
def Prop03 : Prop :=
  ∀ x : ℚ, x + x + x + x / 2 + 2 = 100 ↔ x = 28

theorem Prop03_true : Prop03 := by
  unfold Prop03
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-04** (Prop. IV): A man seeing horses grazing in a field -/
def Prop04 : Prop :=
  ∀ x : ℚ, x + x + x / 2 = 100 ↔ x = 40

theorem Prop04_true : Prop04 := by
  unfold Prop04
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-05** (Prop. V): Buying 100 pigs for 100 denarii -/
def Prop05 : Prop :=
  ∀ b s p : ℕ, (0 < b ∧ 0 < s ∧ 0 < p ∧ b + s + p = 100 ∧ 20 * b + 10 * s + p = 200) ↔
    (b = 1 ∧ s = 9 ∧ p = 90)

theorem Prop05_true : Prop05 := by
  unfold Prop05
  intro b s p
  constructor <;> omega

/-- **alcuin-prop-06** (Prop. VI): Two merchants buying and dividing 250 pigs -/
def Prop06 : Prop :=
  (100 : ℚ) * (5 / 2) = 250 ∧ (120 : ℚ) / 3 + 120 / 2 = 100 ∧
    (5 : ℚ) / 3 + 5 / 2 = 4 + 2 / 12

theorem Prop06_true : Prop06 := by
  unfold Prop06
  norm_num

/-- **alcuin-prop-07** (Prop. VII): A thirty-pound alloy platter of gold, silver, bronze, and tin -/
def Prop07 : Prop :=
  ∀ g s b t : ℚ,
    (s = 3 * g ∧ b = 3 * s ∧ t = 3 * b ∧ g + s + b + t = 360) ↔
    (g = 9 ∧ s = 27 ∧ b = 81 ∧ t = 243)

theorem Prop07_true : Prop07 := by
  unfold Prop07
  intro g s b t
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **alcuin-prop-08** (Prop. VIII): A cask of 100 metretae emptied through three pipes -/
def Prop08 : Prop :=
  (1 / 3 + 1 / 6 : ℚ) * (100 * 3 * 24) = 3600 ∧
    (1 / 3 : ℚ) * (100 * 3 * 24) = 2400 ∧
    (1 / 6 : ℚ) * (100 * 3 * 24) = 1200

theorem Prop08_true : Prop08 := by
  unfold Prop08
  norm_num

/-- **alcuin-prop-09** (Prop. IX): Cutting small cloaks from a large cloak -/
def Prop09 : Prop :=
  (100 / 5) * (80 / 4) = (400 : ℕ)

theorem Prop09_true : Prop09 := by
  unfold Prop09
  norm_num

/-- **alcuin-prop-10** (Prop. X): Cutting tunics from a linen cloth -/
def Prop10 : Prop :=
  (60 / 6) * (40 / 4) = (100 : ℕ)

theorem Prop10_true : Prop10 := by
  unfold Prop10
  norm_num

/-- **alcuin-prop-12** (Prop. XII): Dividing 30 glass flasks of oil among three sons -/
def Prop12 : Prop :=
  (0 + 5 + 5 : ℚ) = 10 ∧ (10 + 0 + 0 : ℚ) = 10 ∧ (0 + 5 + 5 : ℚ) = 10 ∧
    (0 + 10 + 0 : ℚ) = 10 ∧ (5 + 0 + 5 : ℚ) = 10 ∧ (5 + 0 + 5 : ℚ) = 10 ∧
    (0 + 10 / 2 : ℚ) = 5 ∧ (5 + 0 / 2 : ℚ) = 5 ∧ (5 + 0 / 2 : ℚ) = 5

theorem Prop12_true : Prop12 := by
  unfold Prop12
  norm_num

/-- **alcuin-prop-13** (Prop. XIII): A king levying an army across 30 villages -/
def Prop13 : Prop :=
  2 ^ 15 = (32768 : ℕ) ∧ 2 ^ 30 = (1073741824 : ℕ)

theorem Prop13_true : Prop13 := by
  unfold Prop13
  norm_num

/-- **alcuin-prop-15** (Prop. XV): How many furrows/turns are plowed in a field? -/
def Prop15 : Prop :=
  3 + 3 = (6 : ℕ) ∧ 3 + 3 + 1 = (7 : ℕ)

theorem Prop15_true : Prop15 := by
  unfold Prop15
  norm_num

/-- **alcuin-prop-16** (Prop. XVI): Two men driving oxen along a road -/
def Prop16 : Prop :=
  (∀ a b : ℚ, (a + 2 = b - 2 ∧ b = 2 * a) ↔ (a = 4 ∧ b = 8)) ∧
    (∀ a b : ℚ, (a + 2 = b - 2 ∧ b + 2 = 2 * (a - 2)) ↔ (a = 10 ∧ b = 14))

theorem Prop16_true : Prop16 := by
  unfold Prop16
  constructor
  · intro a b; constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  · intro a b; constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **alcuin-prop-21** (Prop. XXI): Placing sheep in a rectangular field -/
def Prop21 : Prop :=
  (200 / 5) * (100 / 4) = (1000 : ℕ)

theorem Prop21_true : Prop21 := by
  unfold Prop21
  norm_num

/-- **alcuin-prop-22** (Prop. XXII): Area of a six-sided/ridged field (campus fastigiosus) in aripenni -/
def Prop22 : Prop :=
  160 / 3 = (53 : ℕ) ∧ 53 * 100 = (5300 : ℕ) ∧ 5300 / 12 = (441 : ℕ) ∧
    (441 : ℚ) / 12 = 147 / 4

theorem Prop22_true : Prop22 := by
  unfold Prop22
  norm_num

/-- **alcuin-prop-23** (Prop. XXIII): Area of a quadrilateral field in aripenni -/
def Prop23 : Prop :=
  (30 + 32) / 2 = (31 : ℕ) ∧ (34 + 32) / 2 = (33 : ℕ) ∧ 31 * 33 = (1023 : ℕ) ∧
    1023 / 144 = (7 : ℕ) ∧ 1020 / 12 = (85 : ℕ) ∧ 85 / 12 = (7 : ℕ)

theorem Prop23_true : Prop23 := by
  unfold Prop23
  norm_num

/-- **alcuin-prop-24** (Prop. XXIV): Area of an isosceles triangular field in aripenni -/
def Prop24 : Prop :=
  (30 : ℚ) * (18 / 2) = 270 ∧ (270 : ℚ) / 12 = 22 + 1 / 2 ∧
    (1 : ℚ) * 144 + (10 + 1 / 2) * 12 = 270

theorem Prop24_true : Prop24 := by
  unfold Prop24
  norm_num

/-- **alcuin-prop-25** (Prop. XXV): Area of a circular field in aripenni -/
def Prop25 : Prop :=
  (400 / 4) ^ 2 = (10000 : ℕ) ∧ 10000 / 12 = (833 : ℕ) ∧ 833 / 12 = (69 : ℕ)

theorem Prop25_true : Prop25 := by
  unfold Prop25
  norm_num

/-- **alcuin-prop-26** (Prop. XXVI): The dog pursuing the hare -/
def Prop26 : Prop :=
  ∀ n : ℚ, (9 * n = 7 * n + 150 ↔ n = 75) ∧ 9 * (75 : ℚ) = 675 ∧ 7 * (75 : ℚ) = 525

theorem Prop26_true : Prop26 := by
  unfold Prop26
  intro n
  refine ⟨?_, by norm_num, by norm_num⟩
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-27** (Prop. XXVII): Houses in a quadrilateral city -/
def Prop27 : Prop :=
  (1100 + 1000) / 2 = (1050 : ℕ) ∧ 1050 / 40 = (26 : ℕ) ∧ 600 / 30 = (20 : ℕ) ∧
    26 * 20 = (520 : ℕ)

theorem Prop27_true : Prop27 := by
  unfold Prop27
  norm_num

/-- **alcuin-prop-28** (Prop. XXVIII): Houses in a triangular city -/
def Prop28 : Prop :=
  (100 + 100) / 2 = (100 : ℕ) ∧ 90 / 2 = (45 : ℕ) ∧ 100 / 20 = (5 : ℕ) ∧
    45 / 10 = (4 : ℕ) ∧ 5 * 4 = (20 : ℕ)

theorem Prop28_true : Prop28 := by
  unfold Prop28
  norm_num

/-- **alcuin-prop-29** (Prop. XXVIIII): Houses in a circular city of circumference 8,000 feet -/
def Prop29 : Prop :=
  4800 + 3200 = (8000 : ℕ) ∧ 4800 / 2 = (2400 : ℕ) ∧ 3200 / 2 = (1600 : ℕ) ∧
    2400 / 30 = (80 : ℕ) ∧ 1600 / 20 = (80 : ℕ) ∧ 80 * 80 = (6400 : ℕ)

theorem Prop29_true : Prop29 := by
  unfold Prop29
  norm_num

/-- **alcuin-prop-30** (Prop. XXX): Paving a basilica floor with 23-by-12 inch tiles -/
def Prop30 : Prop :=
  240 * 12 = (2880 : ℕ) ∧ 125 * 23 < (2880 : ℕ) ∧ (2880 : ℕ) < 126 * 23 ∧
    126 * 120 = (15120 : ℕ)

theorem Prop30_true : Prop30 := by
  unfold Prop30
  norm_num

/-- **alcuin-prop-31** (Prop. XXXI): Storing casks in a wine cellar with a central aisle -/
def Prop31 : Prop :=
  100 / 7 = (14 : ℕ) ∧ (64 - 4) / 4 = (15 : ℕ) ∧ 14 * 15 = (210 : ℕ)

theorem Prop31_true : Prop31 := by
  unfold Prop31
  norm_num

/-- **alcuin-prop-32** (Prop. XXXII): Distributing 20 modii of grain to 20 household members -/
def Prop32 : Prop :=
  ∀ m w c : ℕ, (0 < m ∧ 0 < w ∧ 0 < c ∧ m + w + c = 20 ∧ 6 * m + 4 * w + c = 40) ↔
    (m = 1 ∧ w = 5 ∧ c = 14)

theorem Prop32_true : Prop32 := by
  unfold Prop32
  intro m w c
  constructor <;> omega

/-- **alcuin-prop-33** (Prop. XXXIII): Distributing 30 modii of grain to 30 household members -/
def Prop33 : Prop :=
  ∀ m w c : ℕ, (0 < m ∧ 0 < w ∧ 0 < c ∧ m + w + c = 30 ∧ 6 * m + 4 * w + c = 60) ↔
    (m = 3 ∧ w = 5 ∧ c = 22)

theorem Prop33_true : Prop33 := by
  unfold Prop33
  intro m w c
  constructor <;> omega

/-- **alcuin-prop-34** (Prop. XXXIV): Distributing 100 modii of grain to 100 household members -/
def Prop34 : Prop :=
  11 + 15 + 74 = (100 : ℕ) ∧ (3 * 11 + 2 * 15 + 74 / 2 : ℚ) = 100

theorem Prop34_true : Prop34 := by
  unfold Prop34
  norm_num

/-- **alcuin-prop-35** (Prop. XXXV): A dying father's testament when twins (boy and girl) are born -/
def Prop35 : Prop :=
  (9 / 24 : ℚ) * 960 = 360 ∧ (8 / 24 : ℚ) * 960 = 320 ∧ (7 / 24 : ℚ) * 960 = 280 ∧
    360 + 320 + 280 = (960 : ℕ)

theorem Prop35_true : Prop35 := by
  unfold Prop35
  norm_num

/-- **alcuin-prop-36** (Prop. XXXVI): An old man's greeting to a boy -/
def Prop36 : Prop :=
  ∀ x : ℚ, x + x + x + 3 * x + 1 = 100 ↔ x = 33 / 2

theorem Prop36_true : Prop36 := by
  unfold Prop36
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-37** (Prop. XXXVII): Wages of five master builders and one apprentice -/
def Prop37 : Prop :=
  ∀ m a : ℚ, (a = m / 2 ∧ 5 * m + a = 25) ↔ (m = 4 + 6 / 11 ∧ a = 2 + 3 / 11)

theorem Prop37_true : Prop37 := by
  unfold Prop37
  intro m a
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **alcuin-prop-38** (Prop. XXXVIII): Buying 100 animals for 100 solidi (horses, oxen, sheep) -/
def Prop38 : Prop :=
  ∀ h o s : ℕ,
    (0 < h ∧ 0 < o ∧ 0 < s ∧ h + o + s = 100 ∧ 72 * h + 24 * o + s = 2400) ↔
    (h = 23 ∧ o = 29 ∧ s = 48)

theorem Prop38_true : Prop38 := by
  unfold Prop38
  intro h o s
  constructor <;> omega

/-- **alcuin-prop-39** (Prop. XXXVIIII): Buying 100 animals in the East (camels, asses, sheep) -/
def Prop39 : Prop :=
  ∀ c a s : ℕ,
    (0 < c ∧ 0 < a ∧ 0 < s ∧ c + a + s = 100 ∧ 100 * c + 20 * a + s = 2000) ↔
    (c = 19 ∧ a = 1 ∧ s = 80)

theorem Prop39_true : Prop39 := by
  unfold Prop39
  intro c a s
  constructor <;> omega

/-- **alcuin-prop-40** (Prop. XL): A man seeing sheep grazing on a mountainside -/
def Prop40 : Prop :=
  ∀ x : ℚ, x + x + x / 2 + x / 4 + 1 = 100 ↔ x = 36

theorem Prop40_true : Prop40 := by
  unfold Prop40
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-41** (Prop. XLI): A sow and her piglets multiplying in a square sty -/
def Prop41 : Prop :=
  8 ^ 2 = (64 : ℕ) ∧ 8 ^ 3 = (512 : ℕ) ∧ 8 ^ 4 = (4096 : ℕ) ∧
    8 ^ 5 = (32768 : ℕ) ∧ 8 ^ 6 = (262144 : ℕ)

theorem Prop41_true : Prop41 := by
  unfold Prop41
  norm_num

/-- **alcuin-prop-42** (Prop. XLII): Doves sitting on a 100-rung ladder -/
def Prop42 : Prop :=
  (∑ i ∈ Finset.range 101, i) = 5050 ∧ 49 * 100 + 50 + 100 = (5050 : ℕ)

theorem Prop42_true : Prop42 := by
  unfold Prop42
  constructor
  · rw [Finset.sum_range_id]
  · norm_num

/-- **alcuin-prop-43** (Prop. XLIII): Slaughtering 300 (or 30) pigs in three days, an odd number each day (impossible) -/
def Prop43 : Prop :=
  (¬ ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a + b + c = 300) ∧
    (¬ ∃ a b c : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ a + b + c = 30)

theorem Prop43_true : Prop43 := by
  unfold Prop43
  constructor
  · rintro ⟨a, b, c, ⟨ka, rfl⟩, ⟨kb, rfl⟩, ⟨kc, rfl⟩, h⟩; omega
  · rintro ⟨a, b, c, ⟨ka, rfl⟩, ⟨kb, rfl⟩, ⟨kc, rfl⟩, h⟩; omega

/-- **alcuin-prop-44** (Prop. XLIIII): A boy greeting his father -/
def Prop44 : Prop :=
  ∀ x : ℚ, 3 * (2 * x) + 1 = 100 ↔ x = 16 + 6 / 12

theorem Prop44_true : Prop44 := by
  unfold Prop44
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-45** (Prop. XLV): A dove in a tree greeting a flock of doves -/
def Prop45 : Prop :=
  ∀ x : ℚ, x + x + x + 1 = 100 ↔ x = 33

theorem Prop45_true : Prop45 := by
  unfold Prop45
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-46** (Prop. XLVI): A purse of two talents seized by passersby -/
def Prop46 : Prop :=
  75 * 72 = (5400 : ℕ) ∧ 2 * 5400 = (10800 : ℕ) ∧ 10800 / 50 = (216 : ℕ)

theorem Prop46_true : Prop46 := by
  unfold Prop46
  norm_num

/-- **alcuin-prop-47** (Prop. XLVII): A bishop dividing 12 loaves among 12 clergy -/
def Prop47 : Prop :=
  ∀ p d l : ℕ,
    (0 < p ∧ 0 < d ∧ 0 < l ∧ p + d + l = 12 ∧ 8 * p + 2 * d + l = 48) ↔
    (p = 5 ∧ d = 1 ∧ l = 6)

theorem Prop47_true : Prop47 := by
  unfold Prop47
  intro p d l
  constructor <;> omega

/-- **alcuin-prop-48** (Prop. XLVIII): A man asking scholars how many are in their school -/
def Prop48 : Prop :=
  ∀ x : ℚ, (3 * (2 * x)) / 4 + 1 = 100 ↔ x = 66

theorem Prop48_true : Prop48 := by
  unfold Prop48
  intro x
  constructor <;> intro h <;> linarith

/-- **alcuin-prop-49** (Prop. XLVIIII): Seven wheelwrights making seven wheels each -/
def Prop49 : Prop :=
  7 * 7 = (49 : ℕ) ∧ 49 / 4 = (12 : ℕ) ∧ 49 % 4 = (1 : ℕ)

theorem Prop49_true : Prop49 := by
  unfold Prop49
  norm_num

/-- **alcuin-prop-50** (Prop. L): Converting 100 metra of wine into sextarii and meri -/
def Prop50 : Prop :=
  100 * 48 = (4800 : ℕ) ∧ 48 * 6 = (288 : ℕ) ∧ 100 * 288 = (28800 : ℕ) ∧
    100 * 289 = (28900 : ℕ)

theorem Prop50_true : Prop50 := by
  unfold Prop50
  norm_num

/-- **alcuin-prop-51** (Prop. LI): Dividing four casks of wine (40, 30, 20, 10 modii) among four sons -/
def Prop51 : Prop :=
  40 + 30 + 20 + 10 = (100 : ℕ) ∧ 100 / 4 = (25 : ℕ) ∧
    40 + 10 = (50 : ℕ) ∧ 30 + 20 = (50 : ℕ)

theorem Prop51_true : Prop51 := by
  unfold Prop51
  norm_num

/-- **alcuin-prop-52** (Prop. LII): A camel carrying 90 modii of grain across 30 leagues -/
def Prop52 : Prop :=
  3 * (30 - 20) = (30 : ℕ) ∧ 30 - (30 - 20) = (20 : ℕ)

theorem Prop52_true : Prop52 := by
  unfold Prop52
  norm_num

/-- **alcuin-prop-53** (Prop. LIII): An abbot dividing 204 eggs equally among 12 monks -/
def Prop53 : Prop :=
  5 + 4 + 3 = (12 : ℕ) ∧ 85 + 68 + 51 = (204 : ℕ) ∧
    5 * 17 = (85 : ℕ) ∧ 4 * 17 = (68 : ℕ) ∧ 3 * 17 = (51 : ℕ) ∧ 12 * 17 = (204 : ℕ)

theorem Prop53_true : Prop53 := by
  unfold Prop53
  norm_num

end OldestOpen1277.Alcuin
