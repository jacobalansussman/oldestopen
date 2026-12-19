import Mathlib

/-!
Blind statements for unit r1u02 (Old Babylonian catalogue problems, no answers on the tablets).
Each answer was worked out independently. Sexagesimal place values are chosen to fit the section.
Circle (GUR₂): area = circumference² / 12; "length" (US₂) in c35-c48 is read as the circumference.
-/

namespace OldestOpen.Listed.r1u02.Blind

open Real

/-- unique positive side of `x² + a·x = b` -/
def AddSide (a b ans : ℝ) : Prop := {x : ℝ | 0 < x ∧ x ^ 2 + a * x = b} = {ans}
/-- unique positive side of `x² - a·x = b` -/
def SubSide (a b ans : ℝ) : Prop := {x : ℝ | 0 < x ∧ x ^ 2 - a * x = b} = {ans}

-- Part 1, x² + a x = b. Place value: 7-series side 0;35 / 4;05, 11-series side 0;55 / 10;05.
/-- L17: area + 2·(1/11 of 1/11) side = 1,41;50,25; side 10;05. -/
def c01 : Prop := AddSide (2 * (1/11 * (1/11))) (101 + 50/60 + 25/3600) (121/12)
/-- L18: area + (1/11 of 1/7) side = 41;15,25; side 6;25. -/
def c02 : Prop := AddSide (1/11 * (1/7)) (41 + 15/60 + 25/3600) (77/12)
/-- L19: area + 2·(1/11 of 1/7) side = 41;20,25; side 6;25. -/
def c03 : Prop := AddSide (2 * (1/11 * (1/7))) (41 + 20/60 + 25/3600) (77/12)
/-- L20: the scribe writes only "⅔ side" (editor supplies <1>, giving side 0;30). Following the
written word: area + ⅔ side = 1;05, whose positive root is (−2+√43)/6. -/
def c04 : Prop := AddSide (2/3) (1 + 5/60) ((-2 + √43) / 6)
/-- L21: area + 1½ sides = 1; side 0;30. -/
def c05 : Prop := AddSide (3/2) 1 (1/2)
/-- L22: area + 1⅓ sides = 0;55; side 0;30. -/
def c06 : Prop := AddSide (4/3) (55/60) (1/2)
/-- L23: area + 1¼ sides = 0;52,30; side 0;30. -/
def c07 : Prop := AddSide (5/4) (52/60 + 30/3600) (1/2)
/-- L24: area + (1 + 1/3 of 1/4) sides = 0;47,30; side 0;30. -/
def c08 : Prop := AddSide (1 + 1/3 * (1/4)) (47/60 + 30/3600) (1/2)
/-- L25: area + 1 1/7 sides = 1;0,25; side 0;35. -/
def c09 : Prop := AddSide (1 + 1/7) (1 + 0/60 + 25/3600) (7/12)
/-- L26: area + 1 2/7 sides = 1;5,25; side 0;35. -/
def c10 : Prop := AddSide (1 + 2/7) (1 + 5/60 + 25/3600) (7/12)
/-- L27: area + (1 + 1/7 of 1/7) sides = 20;50,25; side 4;05. -/
def c11 : Prop := AddSide (1 + 1/7 * (1/7)) (20 + 50/60 + 25/3600) (49/12)
/-- L28: area + (1 + 2·(1/7 of 1/7)) sides = 20;55,25; side 4;05. -/
def c12 : Prop := AddSide (1 + 2 * (1/7 * (1/7))) (20 + 55/60 + 25/3600) (49/12)
/-- L29: area + 1 1/11 sides = 1,52;40,25; side 10;05. -/
def c13 : Prop := AddSide (1 + 1/11) (112 + 40/60 + 25/3600) (121/12)
/-- L30: area + 1 2/11 sides = 1,53;35,25; side 10;05. -/
def c14 : Prop := AddSide (1 + 2/11) (113 + 35/60 + 25/3600) (121/12)

-- Part 2, x² − a x = b. Place value: regular series side 30, 7·7-series 4;05, 11·11-series 10;05.
/-- L10: area − 1 side = 14,30; side 30. -/
def c15 : Prop := SubSide 1 (14 * 60 + 30) 30
/-- L11: the scribe writes "side" with no number (editor supplies <2>, giving side 30).
Following the written word: area − side = 14,0, positive root (1+√3361)/2. -/
def c16 : Prop := SubSide 1 (14 * 60) ((1 + √3361) / 2)
/-- L12: area − 3 sides = 13,30; side 30. -/
def c17 : Prop := SubSide 3 (13 * 60 + 30) 30
/-- L13: area − 4 sides = 13,0; side 30. -/
def c18 : Prop := SubSide 4 (13 * 60) 30
/-- L14: area − ⅔ side = 14,40; side 30. -/
def c19 : Prop := SubSide (2/3) (14 * 60 + 40) 30
/-- L15: area − ½ side = 14,45; side 30. -/
def c20 : Prop := SubSide (1/2) (14 * 60 + 45) 30
/-- L16: area − ⅓ side = 14,50; side 30. -/
def c21 : Prop := SubSide (1/3) (14 * 60 + 50) 30
/-- L17: area − 0;15 side = 14,52;30; side 30. -/
def c22 : Prop := SubSide (15/60) (14 * 60 + 52 + 30/60) 30
/-- L18: area − (1/3 of 1/4) side = 14,57;30; side 30. -/
def c23 : Prop := SubSide (1/3 * (1/4)) (14 * 60 + 57 + 30/60) 30
/-- L21: area − (1/7 of 1/7) side = 16;35,25; side 4;05. -/
def c24 : Prop := SubSide (1/7 * (1/7)) (16 + 35/60 + 25/3600) (49/12)
/-- L22: area − 2·(1/7 of 1/7) side = 16;30,25; side 4;05. -/
def c25 : Prop := SubSide (2 * (1/7 * (1/7))) (16 + 30/60 + 25/3600) (49/12)
/-- L23: area − (1/11 of 1/11) side = 1,41;35,25; side 10;05. -/
def c26 : Prop := SubSide (1/11 * (1/11)) (101 + 35/60 + 25/3600) (121/12)
/-- L24: area − 2·(1/11 of 1/11) side = 1,41;30,25; side 10;05. -/
def c27 : Prop := SubSide (2 * (1/11 * (1/11))) (101 + 30/60 + 25/3600) (121/12)
/-- Rev. L2-3: area − 3⅓ sides = 13,20; side 30. -/
def c28 : Prop := SubSide (10/3) (13 * 60 + 20) 30

/-- The rule used: diagonal² less one side² is the other side², whose root is taken
(any right angle, i.e. any rectangle's sides and diagonal). -/
def c29 : Prop :=
  ∀ A B C : EuclideanSpace ℝ (Fin 2), A ≠ B → C ≠ B →
    EuclideanGeometry.angle A B C = π / 2 →
    dist B C = √(dist A C ^ 2 - dist A B ^ 2)

/-- o3: a square of side 20 (place value taken as 20); its diagonal is 20√2. -/
def c30 : Prop := {d : ℝ | 0 < d ∧ d ^ 2 = 20 ^ 2 + 20 ^ 2} = {20 * √2}

/-- circumference from area -/
def CircleOf (A ans : ℝ) : Prop := {c : ℝ | 0 < c ∧ c ^ 2 / 12 = A} = {ans}
-- o5-o8: place values chosen so the circumferences are 10, 40, 50, 1,0.
/-- area 8;20 → circumference 10 -/
def c31 : Prop := CircleOf (8 + 20/60) 10
/-- area 2,13;20 → circumference 40 -/
def c32 : Prop := CircleOf (2 * 60 + 13 + 20/60) 40
/-- area 3,28;20 → circumference 50 -/
def c33 : Prop := CircleOf (3 * 60 + 28 + 20/60) 50
/-- area 5,0 → circumference 1,0 -/
def c34 : Prop := CircleOf (5 * 60) 60

-- o9-r5: the only fitting place value is area 8,20,0 with circumference 10,0 = 600.
/-- circle area plus/minus a multiple of the circumference -/
def CircAdd (a b ans : ℝ) : Prop := {c : ℝ | 0 < c ∧ c ^ 2 / 12 + a * c = b} = {ans}
def CircSub (a b ans : ℝ) : Prop := {c : ℝ | 0 < c ∧ c ^ 2 / 12 - a * c = b} = {ans}
def c35 : Prop := CircAdd (1/2) (8 * 3600 + 25 * 60) 600
/-- o10: the tablet writes DAH "add" (editor: BA.ZI "take away", giving 600). Following the
written word: area + ½ circumference = 8,15,0, whose positive root is 594. -/
def c36 : Prop := CircAdd (1/2) (8 * 3600 + 15 * 60) 594
def c37 : Prop := CircAdd 1 (8 * 3600 + 30 * 60) 600
def c38 : Prop := CircSub 1 (8 * 3600 + 10 * 60) 600
def c39 : Prop := CircAdd (1 + 1/3) (8 * 3600 + 33 * 60 + 20) 600
def c40 : Prop := CircSub (1 + 1/3) (8 * 3600 + 6 * 60 + 40) 600
def c41 : Prop := CircAdd (1 + 1/2) (8 * 3600 + 35 * 60) 600
def c42 : Prop := CircSub (1 + 1/2) (8 * 3600 + 5 * 60) 600
def c43 : Prop := CircAdd (1 + 2/3) (8 * 3600 + 36 * 60 + 40) 600
def c44 : Prop := CircSub (1 + 2/3) (8 * 3600 + 3 * 60 + 20) 600
def c45 : Prop := CircAdd (1 + 1/4) (8 * 3600 + 32 * 60 + 30) 600
def c46 : Prop := CircSub (1 + 1/4) (8 * 3600 + 7 * 60 + 30) 600
def c47 : Prop := CircAdd (1 + 1/5) (8 * 3600 + 32 * 60) 600
def c48 : Prop := CircSub (1 + 1/5) (8 * 3600 + 8 * 60) 600

/-- r6: two circles, areas summed 41;40, one circumference exceeds the other by 10:
circumferences 20 and 10. -/
def c49 : Prop :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = 41 + 40/60 ∧ p.1 - p.2 = 10}
    = {(20, 10)}
/-- r7: areas summed 3,28;20, excess 10: circumferences 40 and 30. -/
def c50 : Prop :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 / 12 + p.2 ^ 2 / 12 = 3 * 60 + 28 + 20/60 ∧
    p.1 - p.2 = 10} = {(40, 30)}

end OldestOpen.Listed.r1u02.Blind
