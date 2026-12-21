import Mathlib

/-!
# Metrodorus, *Greek Anthology* (*Anthologia Palatina*), Book XIV (c. 480–520 CE)

Formal statements and machine-checked algebraic proofs for all 45 arithmetical epigrams
of Book XIV of the *Greek Anthology* (`catalog/greek-byzantine/metrodorus-greek-anthology-xiv.yaml`).

Source: Perseus Digital Library TEI XML (`tlg7000.tlg001.perseus-grc10`, Book XIV),
cross-checked against P. Tannery, *Diophanti Alexandrini opera omnia*, Vol. II (1895), pp. 43–72.
All 45 epigrams reduce to elementary linear equations, linear systems, or direct multiplication.
-/

namespace OldestOpen1277.Metrodorus

/-- **metrodorus-xiv-001** (XIV.1): How many pupils are in Pythagoras's school? -/
def Epigram001 : Prop :=
  ∀ x : ℚ, x / 2 + x / 4 + x / 7 + 3 = x ↔ x = 28

theorem Epigram001_true : Epigram001 := by
  unfold Epigram001
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-002** (XIV.2): How much gold is in the statue of Pallas? -/
def Epigram002 : Prop :=
  ∀ x : ℚ, x / 2 + x / 8 + x / 10 + x / 20 + 9 = x ↔ x = 40

theorem Epigram002_true : Epigram002 := by
  unfold Epigram002
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-003** (XIV.3): How many apples did Eros bring from Helicon? -/
def Epigram003 : Prop :=
  ∀ x : ℚ,
    x / 5 + x / 12 + x / 8 + x / 20 + x / 4 + x / 7 + 30 + 120 + 300 + 50 = x ↔
    x = 3360

theorem Epigram003_true : Epigram003 := by
  unfold Epigram003
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-004** (XIV.4): How many herds of cattle did Augeas own? -/
def Epigram004 : Prop :=
  ∀ x : ℚ, x / 2 + x / 8 + x / 12 + x / 20 + x / 30 + 50 = x ↔ x = 240

theorem Epigram004_true : Epigram004 := by
  unfold Epigram004
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-006** (XIV.6): How much of the 12-hour day has elapsed? -/
def Epigram006 : Prop :=
  ∀ x : ℚ, 12 - x = 2 * (2 / 3 * x) ↔ x = 36 / 7

theorem Epigram006_true : Epigram006 := by
  unfold Epigram006
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-007** (XIV.7): In what time do the bronze lion's four spouts fill the basin together? -/
def Epigram007 : Prop :=
  ∀ t : ℚ, t * (1 / 24 + 1 / 36 + 1 / 48 + 1 / 6) = 1 ↔ t = 144 / 37

theorem Epigram007_true : Epigram007 := by
  unfold Epigram007
  intro t
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-011** (XIV.11): Division of 1,000 staters between two sons -/
def Epigram011 : Prop :=
  ∀ x y : ℚ, (x + y = 1000 ∧ x / 5 = y / 4 + 10) ↔ (x = 5200 / 9 ∧ y = 3800 / 9)

theorem Epigram011_true : Epigram011 := by
  unfold Epigram011
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **metrodorus-xiv-012** (XIV.12): Weights of King Croesus's six bowls -/
def Epigram012 : Prop :=
  ∀ a : ℚ, a + (a + 1) + (a + 2) + (a + 3) + (a + 4) + (a + 5) = 600 ↔ a = 195 / 2

theorem Epigram012_true : Epigram012 := by
  unfold Epigram012
  intro a
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-013** (XIV.13): Weights of Zethus, Amphion, and their mother -/
def Epigram013 : Prop :=
  ∀ z a : ℚ, (z + a = 20 ∧ z / 3 + a / 4 = 6) ↔ (z = 12 ∧ a = 8)

theorem Epigram013_true : Epigram013 := by
  unfold Epigram013
  intro z a
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **metrodorus-xiv-048** (XIV.48): The three Graces and nine Muses sharing apples -/
def Epigram048 : Prop :=
  ∀ x z : ℚ, 3 * x = 12 * z ↔ x = 4 * z

theorem Epigram048_true : Epigram048 := by
  unfold Epigram048
  intro x z
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-049** (XIV.49): Composition of the sixty-mina alloy crown -/
def Epigram049 : Prop :=
  ∀ g b t i : ℚ,
    (g + b + t + i = 60 ∧ g + b = 2 / 3 * 60 ∧ g + t = 3 / 4 * 60 ∧ g + i = 3 / 5 * 60) ↔
    (g = 61 / 2 ∧ b = 19 / 2 ∧ t = 29 / 2 ∧ i = 11 / 2)

theorem Epigram049_true : Epigram049 := by
  unfold Epigram049
  intro g b t i
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **metrodorus-xiv-050** (XIV.50): The silversmith's bowl melted into a one-mina ingot -/
def Epigram050 : Prop :=
  ∀ x : ℚ, x / 3 + x / 4 + x / 12 = 1 ↔ x = 3 / 2

theorem Epigram050_true : Epigram050 := by
  unfold Epigram050
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-051** (XIV.51): Three vessels (or weights) in a cyclic linear system -/
def Epigram051 : Prop :=
  ∀ a b c : ℚ,
    (a = b + c / 3 ∧ b = c + a / 3 ∧ c = 10 + b / 3) ↔
    (a = 45 ∧ b = 75 / 2 ∧ c = 45 / 2)

theorem Epigram051_true : Epigram051 := by
  unfold Epigram051
  intro a b c
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **metrodorus-xiv-116** (XIV.116): How many nuts did the maidens divide? -/
def Epigram116 : Prop :=
  ∀ x : ℚ, 2 / 7 * x + x / 12 + x / 6 + x / 3 + 20 + 12 + 11 + 1 = x ↔ x = 336

theorem Epigram116_true : Epigram116 := by
  unfold Epigram116
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-117** (XIV.117): Where have the child's apples gone? -/
def Epigram117 : Prop :=
  ∀ x : ℚ, 2 / 6 * x + x / 8 + x / 4 + x / 5 + 10 + 1 = x ↔ x = 120

theorem Epigram117_true : Epigram117 := by
  unfold Epigram117
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-118** (XIV.118): How many apples did Myrto pick? -/
def Epigram118 : Prop :=
  ∀ x : ℚ, x / 5 + x / 4 + x / 19 + x / 10 + x / 20 + 12 + 120 = x ↔ x = 380

theorem Epigram118_true : Epigram118 := by
  unfold Epigram118
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-119** (XIV.119): Apples distributed by Ino and Semele to twelve maidens -/
def Epigram119 : Prop :=
  ∀ x y : ℚ,
    (3 / 7 * x + x / 5 + 11 + 2 = x ∧ 2 / 4 * y + y / 6 + 4 + 4 = y) ↔
    (x = 35 ∧ y = 24)

theorem Epigram119_true : Epigram119 := by
  unfold Epigram119
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **metrodorus-xiv-120** (XIV.120): How many nuts grew on the walnut tree? -/
def Epigram120 : Prop :=
  ∀ x : ℚ, x / 5 + x / 8 + x / 4 + x / 7 + x / 6 + 300 + 81 + 7 = x ↔ x = 3360

theorem Epigram120_true : Epigram120 := by
  unfold Epigram120
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-121** (XIV.121): Distance from Gades to seven-hilled Rome -/
def Epigram121 : Prop :=
  ∀ x : ℚ, x / 6 + x / 5 + x / 8 + x / 120 + x / 4 + x / 12 + 2500 = x ↔ x = 15000

theorem Epigram121_true : Epigram121 := by
  unfold Epigram121
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-122** (XIV.122): How much ill-gotten gold was lost? -/
def Epigram122 : Prop :=
  ∀ x : ℚ, x / 2 + x / 3 + x / 8 + 40 = x ↔ x = 960

theorem Epigram122_true : Epigram122 := by
  unfold Epigram122
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-123** (XIV.123): The rich man's testament -/
def Epigram123 : Prop :=
  ∀ x : ℚ, x / 5 + x / 12 + 7 * (x / 11) + (12 + 5 + 2 + 30 + 2 + 2) = x ↔ x = 660

theorem Epigram123_true : Epigram123 := by
  unfold Epigram123
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-124** (XIV.124): The astrological horoscope of a lifespan -/
def Epigram124 : Prop :=
  ∀ x : ℚ, x / 6 + x / 8 + x / 3 + 27 = x ↔ x = 72

theorem Epigram124_true : Epigram124 := by
  unfold Epigram124
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-125** (XIV.125): How many children did Philinna bear? -/
def Epigram125 : Prop :=
  ∀ x : ℚ, x / 5 + x / 3 + 3 + 4 = x ↔ x = 15

theorem Epigram125_true : Epigram125 := by
  unfold Epigram125
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-126** (XIV.126): Diophantus's epitaph: how long did Diophantus live? -/
def Epigram126 : Prop :=
  ∀ x : ℚ, x / 6 + x / 12 + x / 7 + 5 + x / 2 + 4 = x ↔ x = 84

theorem Epigram126_true : Epigram126 := by
  unfold Epigram126
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-127** (XIV.127): How long did Demochares live? -/
def Epigram127 : Prop :=
  ∀ x : ℚ, x / 4 + x / 5 + x / 3 + 13 = x ↔ x = 60

theorem Epigram127_true : Epigram127 := by
  unfold Epigram127
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-128** (XIV.128): The unjust brother's division of five talents -/
def Epigram128 : Prop :=
  ∀ x y : ℚ, (x + y = 5 ∧ x = 1 / 5 * (7 / 11 * y)) ↔ (x = 35 / 62 ∧ y = 275 / 62)

theorem Epigram128_true : Epigram128 := by
  unfold Epigram128
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **metrodorus-xiv-129** (XIV.129): Voyage across the Adriatic from Crete to Sicily -/
def Epigram129 : Prop :=
  ∀ x y : ℚ, (x + y = 6000 ∧ y = 2 * (2 / 5 * x)) ↔ (x = 10000 / 3 ∧ y = 8000 / 3)

theorem Epigram129_true : Epigram129 := by
  unfold Epigram129
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **metrodorus-xiv-130** (XIV.130): Four spouts filling a cistern in 1, 2, 3, and 4 days -/
def Epigram130 : Prop :=
  ∀ t : ℚ, t * (1 + 1 / 2 + 1 / 3 + 1 / 4) = 1 ↔ t = 12 / 25

theorem Epigram130_true : Epigram130 := by
  unfold Epigram130
  intro t
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-131** (XIV.131): Three spouts filling a cistern in 4, 8, and 12 hours -/
def Epigram131 : Prop :=
  ∀ t : ℚ, t * (1 / 4 + 1 / 8 + 1 / 12) = 1 ↔ t = 24 / 11

theorem Epigram131_true : Epigram131 := by
  unfold Epigram131
  intro t
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-132** (XIV.132): Bronze Polyphemus's three spouts -/
def Epigram132 : Prop :=
  ∀ t : ℚ, t * (1 / 3 + 1 + 5 / 2) = 1 ↔ t = 6 / 23

theorem Epigram132_true : Epigram132 := by
  unfold Epigram132
  intro t
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-133** (XIV.133): Nile, Bacchus, and Achelous filling a crater -/
def Epigram133 : Prop :=
  ∀ t : ℚ, t * (1 + 1 / 3 + 1 / 2) = 1 ↔ t = 6 / 11

theorem Epigram133_true : Epigram133 := by
  unfold Epigram133
  intro t
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-134** (XIV.134): A mother and two daughters spinning one mina of wool -/
def Epigram134 : Prop :=
  ∀ t : ℚ, t * (1 + (1 + 1 / 3) + 1 / 2) = 1 ↔ t = 6 / 17

theorem Epigram134_true : Epigram134 := by
  unfold Epigram134
  intro t
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-135** (XIV.135): Three Erotes pouring water into a bath -/
def Epigram135 : Prop :=
  ∀ t : ℚ, t * (1 / 2 + 1 / 4 + 1 / 6) = 1 ↔ t = 12 / 11

theorem Epigram135_true : Epigram135 := by
  unfold Epigram135
  intro t
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-136** (XIV.136): Three brickmakers making 300 bricks -/
def Epigram136 : Prop :=
  ∀ h : ℚ, h * ((300 + 200 + 250) / 12) = 300 ↔ h = 24 / 5

theorem Epigram136_true : Epigram136 := by
  unfold Epigram136
  intro h
  constructor <;> intro hh <;> linarith

/-- **metrodorus-xiv-137** (XIV.137): The banquet guests slain by the collapse of Antiochus's hall -/
def Epigram137 : Prop :=
  ∀ x : ℚ, x / 2 + 1 / 5 * (1 / 5 * x) + (4 + 12 + 5 + 1 + 1) = x ↔ x = 50

theorem Epigram137_true : Epigram137 := by
  unfold Epigram137
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-138** (XIV.138): How many nuts did Nicarete have? -/
def Epigram138 : Prop :=
  ∀ x : ℚ, x / 3 + x / 4 + x / 5 + x / 20 + x / 12 + x / 24 + 50 = x ↔ x = 1200

theorem Epigram138_true : Epigram138 := by
  unfold Epigram138
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-139** (XIV.139): Diodorus the sundial-maker: what hour of the day is it? -/
def Epigram139 : Prop :=
  ∀ x : ℚ, 12 - x = 4 * (3 / 5 * x) ↔ x = 60 / 17

theorem Epigram139_true : Epigram139 := by
  unfold Epigram139
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-140** (XIV.140): Hour of the lunar eclipse during a 12-hour night -/
def Epigram140 : Prop :=
  ∀ x : ℚ, 12 - x = 2 * (2 / 6 * x + x / 7) ↔ x = 252 / 41

theorem Epigram140_true : Epigram140 := by
  unfold Epigram140
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-141** (XIV.141): What hour of the day was my child born? -/
def Epigram141 : Prop :=
  ∀ x : ℚ, 12 - x = 6 * (2 / 7 * x) ↔ x = 84 / 19

theorem Epigram141_true : Epigram141 := by
  unfold Epigram141
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-142** (XIV.142): Wake up, workers: how much of the day has passed? -/
def Epigram142 : Prop :=
  ∀ x : ℚ, x = 1 / 5 * (3 / 8 * (12 - x)) ↔ x = 36 / 43

theorem Epigram142_true : Epigram142 := by
  unfold Epigram142
  intro x
  constructor <;> intro h <;> linarith

/-- **metrodorus-xiv-143** (XIV.143): The just brother's division of five talents -/
def Epigram143 : Prop :=
  ∀ e y m : ℚ,
    (e + y + m = 5 ∧ y + m = 2 * (2 / 3 * e) ∧ m = 2 / 8 * (y + m)) ↔
    (e = 15 / 7 ∧ y = 15 / 7 ∧ m = 5 / 7)

theorem Epigram143_true : Epigram143 := by
  unfold Epigram143
  intro e y m
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **metrodorus-xiv-144** (XIV.144): Two statues and their pedestals -/
def Epigram144 : Prop :=
  ∀ a b p q : ℚ,
    (a + p = b + q ∧ a = 2 * q ∧ b = 3 * p) ↔
    (a = 4 * p ∧ b = 3 * p ∧ q = 2 * p)

theorem Epigram144_true : Epigram144 := by
  unfold Epigram144
  intro a b p q
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **metrodorus-xiv-145** (XIV.145): Give me ten minae and I become three times you -/
def Epigram145 : Prop :=
  ∀ a b : ℚ,
    (a + 10 = 3 * (b - 10) ∧ b + 10 = 5 * (a - 10)) ↔
    (a = 110 / 7 ∧ b = 130 / 7)

theorem Epigram145_true : Epigram145 := by
  unfold Epigram145
  intro a b
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **metrodorus-xiv-146** (XIV.146): Give me two minae and I become twice you -/
def Epigram146 : Prop :=
  ∀ a b : ℚ,
    (a + 2 = 2 * (b - 2) ∧ b + 2 = 4 * (a - 2)) ↔
    (a = 26 / 7 ∧ b = 34 / 7)

theorem Epigram146_true : Epigram146 := by
  unfold Epigram146
  intro a b
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **metrodorus-xiv-147** (XIV.147): Homer to Hesiod: how many Greeks marched against Troy? -/
def Epigram147 : Prop :=
  7 * 50 * 50 * (3 * 300) = (15750000 : ℕ)

theorem Epigram147_true : Epigram147 := by
  unfold Epigram147
  norm_num

end OldestOpen1277.Metrodorus
