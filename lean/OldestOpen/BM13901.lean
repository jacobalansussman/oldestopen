import Mathlib

/-!
# BM 13901 (Old Babylonian, c. 1800-1720 BCE)

Formal statements, and their resolutions, for the entries in `problems/` that come from the problem text on squares
BM 13901 (catalog id `bm-13901`). Every definition below is one entry; its docstring starts with the entry's id. Each
entry is resolved by `<Name>_true` (the statement holds) or `<Name>_false` (its negation holds). The second
formalizations and the equivalence proofs (docs/RULES.md §6, check 1) are in `OldestOpen.Fidelity.BM13901`.

Text: E. Robson, edition of BM 13901 (P254406), Digital Corpus of Cuneiform Mathematical Texts (ORACC DCCMT),
http://oracc.org/dccmt/P254406. The problems follow the conventional numbering 1-24 (the edition does not number
them). Problems 20 and 21 are lost, and problem 22 survives only as five broken lines that state nothing checkable,
so none of the three is an entry.

Numbers are sexagesimal; place values follow Robson's translation (a,b;c d = 60a + b + c/60 + d/3600, and so on for
further places), and every number is a rational. The tablet itself gives no absolute place value. The edition notes
that "throughout this tablet the suffix -E serves only to separate consecutive numbers".

Conventions: a *problem* entry states the set of positive rational solutions; an *answer* entry states that the
text's answer satisfies the problem; a *steps* entry is the conjunction of the procedure's stated equalities, each
as stated, with "a squares b" (a IB₂.SI₈ b, b is the square-side of a) read as `b ^ 2 = a ∧ 0 ≤ b`. A computation
that is wrong as the text reads is its own entry (`PnnErrork`), formalized as the text reads and refuted, and is
left out of the steps entry. Square brackets in the quoted transliterations mark the editor's restorations of lost
signs, half brackets ⸢ ⸣ damaged signs read by the editor.

Typing slips of the digital transliteration. In three places the ORACC transliteration prints a number, unbracketed
and unmarked, that Robson's own translation of the same line does not have, and an independent transliteration
shows that the tablet has the translation's number: 28.30 for 29.30 in problem 2 (obv. i 7-8; J. Høyrup, *Algebra
in Cuneiform*, 2017, App. B), 1.06 for 1.04 in problem 11 (obv. ii 22) and 30 for 20 in problem 16 (rev. i 22')
(H. Brunke, "On Systems of the Second Degree - Some Thoughts (and a Lot of Pictures)", Cuneiform Digital Library
Preprints 21.0, 2021, transliterating after Neugebauer 1937). These are not claims of the tablet: the tablet's
number is formalized, in the steps entry of the problem, and the slip is not an entry. Where no second reading of
the line was available, the transliteration's number is formalized and the docstring gives both readings (problem
15, rev. i 15'; problem 19, rev. i 50'-51'; problem 24, rev. ii 19'-20' and l.e. 1).
-/

namespace OldestOpen.BM13901

/-!
## Problems 1 and 2 (obv. i 1-8)

Compared with J. Høyrup, *Algebra in Cuneiform* (2017), App. B. Numbers are written here as sexagesimal sums
(`14 * 60 + 30 + 15 / 60` for 14,30;15) so that each digit of the tablet is visible in the Lean term.
-/

/-! ### Problem 1 (obv. i 1-4): area plus side is 0;45 -/

/-- **bm-13901-01-problem** (problem 1, obv. i 1). "A.ŠA₃[{am}] u₃ mi-it-har-ti ak-⸢mur-ma⸣ 45-E" ("I summed the
area and my square-side and it was 0;45"). Find the square-side: the positive rationals `s` with
`s ^ 2 + s = 0;45` are exactly `0;30`.

Damage: the editor restores the phonetic complement [am] of A.ŠA₃ ("area") and reads the half-damaged ⸢mur-ma⸣ of
akmurma ("I summed"); the number 45 is preserved. Reading: restored. -/
def P01Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 + s = 45 / 60} = {30 / 60}

/-- **bm-13901-01-answer** (problem 1, obv. i 3-4). The text's answer "30 ⸢mi⸣-it-har-tum" ("the square-side is
0;30") satisfies the condition of obv. i 1: `0;30 ^ 2 + 0;30 = 0;45`.

Damage: the half-damaged ⸢E⸣ (obv. i 3) and ⸢mi⸣ of mitḫartum (obv. i 4) are read by the editor; the answer 30 is
preserved. Reading: restored. -/
def P01Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + 30 / 60 = 45 / 60

/-- **bm-13901-01-steps** (problem 1, obv. i 1-4). The stated values of the procedure:
1. "ba-ma-at 1 te-he-pe [30]": half of 1 is 0;30;
2. "[30] ⸢u₃⸣ 30 tu-uš-ta-kal / 15": 0;30 × 0;30 = 0;15;
3. "15 a-na 45 tu-ṣa-ab-ma 1": 0;15 + 0;45 = 1;
4. "1-⸢E⸣ 1 IB₂.SI₈": 1 squares 1, i.e. `1 ^ 2 = 1 ∧ 0 ≤ 1`;
5. "30 ša tu-uš-ta-ki-lu ŠA₃-BA 1 ta-na-sa₃-ah-ma 30": 1 − 0;30 = 0;30.

Damage: the first factor [30] of obv. i 2 (the result of step 1) is restored by the editor (Høyrup reads [3]0); the
half-damaged ⸢u₃⸣ (obv. i 2) and ⸢E⸣ (obv. i 3) are read by the editor. All other numbers are preserved.
Reading: restored. -/
def P01Steps : Prop :=
  (1 / 2 : ℚ) * 1 = 30 / 60 ∧
  (30 / 60 : ℚ) * (30 / 60) = 15 / 60 ∧
  (15 / 60 : ℚ) + 45 / 60 = 1 ∧
  ((1 : ℚ) ^ 2 = 1 ∧ (0 : ℚ) ≤ 1) ∧
  (1 : ℚ) - 30 / 60 = 30 / 60

/-! ### Problem 2 (obv. i 5-8): area minus side is 14,30 -/

/-- **bm-13901-02-problem** (problem 2, obv. i 5). "mi-it-har-ti ŠA₃-BI A.ŠA₃ [as]-⸢su₂⸣-uh-ma 14.30-E" ("I took
away my square-side from inside the area and it was 14,30"). Find the square-side: the positive rationals `s` with
`s ^ 2 - s = 14,30` (= 870) are exactly `30`.

Damage: the editor restores [as] and reads the half-damaged ⸢su₂⸣ of assuḫma ("I took away"); the number 14.30 is
preserved. Reading: restored. -/
def P02Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - s = 14 * 60 + 30} = {30}

/-- **bm-13901-02-answer** (problem 2, obv. i 8). The text's answer "30 mi-it-har-tum" ("the square-side is 30")
satisfies the condition of obv. i 5: `30 ^ 2 - 30 = 14,30` (15,00 − 30 = 14,30).

Damage: only the half-damaged ⸢ma⸣ of tuṣṣabma (obv. i 8) is read by the editor; the answer 30 is preserved.
Reading: restored. -/
def P02Answer : Prop :=
  (30 : ℚ) ^ 2 - 30 = 14 * 60 + 30

/-- **bm-13901-02-steps** (problem 2, obv. i 5-8). The stated values of the procedure:
1. "ba-ma-⸢at⸣ 1 te-he-pe 30": half of 1 is 0;30;
2. "30 u₃ 30 tu-uš-ta-kal / 15": 0;30 × 0;30 = 0;15;
3. "15 a-⸢na 14⸣.[30 tu-ṣa]-ab-ma 14.30.⸢15⸣": 0;15 + 14,30 = 14,30;15;
4. "14,30,15.e 29,30 íb.si₈" (Høyrup, obv. i 7; the ORACC edition prints "14.30.⸢15⸣-E 28.30 IB₂.SI₈", see
   below): 14,30;15 squares 29;30, i.e. `29;30 ^ 2 = 14,30;15 ∧ 0 ≤ 29;30`;
5. "30 ša tu-uš-ta-ki-lu a-na 29,30 tu-ṣa-ab-ma 30" (Høyrup, obv. i 8; the ORACC edition prints
   "a-na 28.30 tu-ṣa-ab-⸢ma⸣ 30"): 0;30 + 29;30 = 30.

The root 29;30. Steps 4 and 5 are quoted from Høyrup's transliteration (J. Høyrup, *Algebra in Cuneiform*, 2017,
App. B, taken from his *Lengths, Widths, Surfaces*, 2002), which reads 29,30 in both lines with no error mark. The
ORACC transliteration prints "28.30" in both lines, unbracketed and without a note, but Robson's own translation of
the same lines reads "14 30;15 squares 29;30" and "You add 0;30 which you combined to 29;30", and the preserved
result 30 is 29;30 + 0;30. So "28.30" is a typing slip of the digital transliteration, not the tablet's reading, and
the tablet's 29;30 is formalized. Thureau-Dangin (1936, 1938) and Neugebauer (MKT III) were not collated; if the
tablet read 28;30, this entry would become two false entries, `28;30 ^ 2 = 14,30;15` and `0;30 + 28;30 = 30`.

Damage: in obv. i 7 the editor restores [30 tu-ṣa] (the "30" of 14,30 in step 3) and reads the half-damaged
⸢na 14⸣ and ⸢15⸣ (the last digit of 14,30;15); ⸢at⸣ (obv. i 6) and ⸢ma⸣ (obv. i 8) are also half-damaged. The
14,30 of step 3 repeats the preserved datum of obv. i 5. Reading: restored. -/
def P02Steps : Prop :=
  (1 / 2 : ℚ) * 1 = 30 / 60 ∧
  (30 / 60 : ℚ) * (30 / 60) = 15 / 60 ∧
  (15 / 60 : ℚ) + (14 * 60 + 30) = 14 * 60 + 30 + 15 / 60 ∧
  ((29 + 30 / 60 : ℚ) ^ 2 = 14 * 60 + 30 + 15 / 60 ∧ (0 : ℚ) ≤ 29 + 30 / 60) ∧
  (30 / 60 : ℚ) + (29 + 30 / 60) = 30

/-! ### Resolutions -/

theorem P01Problem_true : P01Problem := by
  unfold P01Problem
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (s - 30 / 60) * (s + 3 / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exfalso
      linarith
  · rintro rfl
    norm_num

theorem P01Answer_true : P01Answer := by
  unfold P01Answer
  norm_num

theorem P01Steps_true : P01Steps := by
  unfold P01Steps
  norm_num

theorem P02Problem_true : P02Problem := by
  unfold P02Problem
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (s - 30) * (s + 29) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exfalso
      linarith
  · rintro rfl
    norm_num

theorem P02Answer_true : P02Answer := by
  unfold P02Answer
  norm_num

theorem P02Steps_true : P02Steps := by
  unfold P02Steps
  norm_num

/-!
## Problem 3 (obv. i 9-15)

A number `a;b c` is written here as the rational `a + b / 60 + c / 60 ^ 2`, so the Lean statements carry the
tablet's digits (`0;13 20` is `13 / 60 + 20 / 60 ^ 2`, i.e. `2 / 9`).

Problem 3 (obv. i 9–10): "I took away a third of the area. I added a third of the square-side to inside the area
and it was 0;20." With side `s`: `s ^ 2 - s ^ 2 / 3 + s / 3 = 0;20`. The procedure (obv. i 10–15) solves it as
`(2/3) s ^ 2 + (1/3) s = 1/3`, and gives the side `0;30`.
-/

/-! ### Statements -/

/-- **bm-13901-03-problem** (BM 13901, problem 3, obv. i 9–10).
Transliteration: `ša-lu-uš-ti A.ŠA₃ as-su₂-<uh> ša-lu-uš-ti mi-it-har-tim a-na ŠA₃{bi} A.ŠA₃{lim} u₂-ṣi-ib-ma
20`, "I took away a third of the area. I added a third of the square-side to inside the area and it was 0;20."

Find the side: the positive rationals `s` with `s ^ 2 - s ^ 2 / 3 + s / 3 = 0;20` are exactly `1 / 2`
(the other root of `2 s ^ 2 + s - 1 = 0` is `-1`).

The statement of the problem is undamaged: no sign of obv. i 9–10 up to `20` is in brackets (the half-bracketed
`⸢wa⸣` of obv. i 10 belongs to the procedure, "1, the projection"). Robson supplies the sign `<uh>` that the
scribe left out of `as-su₂-<uh>` ("I took away"), a spelling omission with no effect on the mathematics. -/
def P03Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - s ^ 2 / 3 + s / 3 = 20 / 60} = {1 / 2}

/-- **bm-13901-03-answer** (BM 13901, problem 3, obv. i 15).
Transliteration: `IGI 40-GAL₂ [1.30 a-na 20 ta-na-ši-ma 30] mi-it-har-tum`, "The reciprocal of 0;40 [is 1;30.
You multiply by 0;20 and] the square-side is [0;30]."

The text's answer, side `0;30`, satisfies the condition of problem 3: `0;30 ^ 2 - 0;30 ^ 2 / 3 + 0;30 / 3 = 0;20`.

Restored: the answer `30` (0;30) lies inside the editor's restoration `[1.30 a-na 20 ta-na-ši-ma 30]`; only
`mi-it-har-tum` ("the square-side") is preserved. The condition `0;20` (obv. i 10) is preserved. -/
def P03Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 - (30 / 60 : ℚ) ^ 2 / 3 + (30 / 60 : ℚ) / 3 = 20 / 60

/-- **bm-13901-03-steps** (BM 13901, problem 3, obv. i 10–15).
Transliteration:
`1 ⸢wa⸣-ṣi-tam ta-ša-ka-an / ša-lu-uš-ti 1 wa-ṣi-[tim ta-na-sa₃-ah] 40 a-na 20 ta-na-ši / 13.20 ta-la-pa-at
[ba-ma-at ša]-⸢lu⸣-uš-tim ša ta-su₂-hu / te-he-pe 10 ⸢u₃⸣ [10 tu-uš-ta-kal 1.40] a-na 13.20 tu-ṣa-ab /
15-E 30 [IB₂.SI₈ 10 ša tu-uš-ta-ki-lu ŠA₃-BA 30] ta-na-sa₃-ah-ma 20 / IGI 40-GAL₂ [1.30 a-na 20 ta-na-ši-ma 30]
mi-it-har-tum`.

The scribe's intermediate values, each relation as stated:
1. a third of 1 (the projection) taken from 1 leaves 0;40: `1 - 1/3 · 1 = 0;40`;
2. 0;40 times 0;20 is 0;13 20;
3. half of 0;20 (the third, of the projection 1) is 0;10;
4. 0;10 times 0;10 is 0;01 40;
5. 0;01 40 added to 0;13 20 is 0;15;
6. 0;15 squares 0;30 (`0;30 ^ 2 = 0;15` and `0 ≤ 0;30`);
7. 0;10 taken from 0;30 leaves 0;20;
8. the reciprocal of 0;40 is 1;30 (`0;40 · 1;30 = 1`);
9. 1;30 times 0;20 is 0;30.

Restored by the editor: the verb "you take away" of step 1 (obv. i 11); "half of" in step 3 (obv. i 12); the
second factor 10 and the product `1.40` of step 4 (obv. i 13; so the operand `1.40` of step 5 too); the verb
"squares" of step 6, and the operands `10` and `30` of step 7 (obv. i 14); the reciprocal `1.30` of step 8 and
all of step 9 (obv. i 15). Preserved on the tablet: `40`, `20`, `13.20` (twice), `10` (once), `15`, `30`, `20`
(the difference of step 7) and `IGI 40`. -/
def P03Steps : Prop :=
  -- (1) obv. i 11: 1 - (a third of 1) = 0;40
  (1 : ℚ) - 1 / 3 * 1 = 40 / 60 ∧
  -- (2) obv. i 11-12: 0;40 × 0;20 = 0;13 20
  (40 / 60 : ℚ) * (20 / 60) = 13 / 60 + 20 / 60 ^ 2 ∧
  -- (3) obv. i 12-13: half of 0;20 = 0;10
  (1 / 2 : ℚ) * (20 / 60) = 10 / 60 ∧
  -- (4) obv. i 13: 0;10 × 0;10 = 0;01 40
  (10 / 60 : ℚ) * (10 / 60) = 1 / 60 + 40 / 60 ^ 2 ∧
  -- (5) obv. i 13-14: 0;01 40 + 0;13 20 = 0;15
  ((1 / 60 + 40 / 60 ^ 2 : ℚ) + (13 / 60 + 20 / 60 ^ 2)) = 15 / 60 ∧
  -- (6) obv. i 14: 0;15 squares 0;30
  ((30 / 60 : ℚ) ^ 2 = 15 / 60 ∧ (0 : ℚ) ≤ 30 / 60) ∧
  -- (7) obv. i 14: 0;30 - 0;10 = 0;20
  (30 / 60 : ℚ) - 10 / 60 = 20 / 60 ∧
  -- (8) obv. i 15: the reciprocal of 0;40 is 1;30
  (40 / 60 : ℚ) * (1 + 30 / 60) = 1 ∧
  -- (9) obv. i 15: 1;30 × 0;20 = 0;30
  (1 + 30 / 60 : ℚ) * (20 / 60) = 30 / 60

/-! ### Resolutions -/

/-- Problem 3 has exactly one positive solution, `s = 1/2` (0;30): from the condition, `(2 s - 1) (s + 1) = 0`. -/
theorem P03Problem_true : P03Problem := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have hf : (2 * s - 1) * (s + 1) = 0 := by linear_combination 3 * h
    rcases mul_eq_zero.mp hf with h1 | h1
    · linarith
    · linarith
  · rintro rfl
    norm_num

/-- The text's answer `0;30` satisfies the condition: `1/4 - 1/12 + 1/6 = 1/3`. -/
theorem P03Answer_true : P03Answer := by
  unfold P03Answer
  norm_num

/-- Each of the nine stated relations of the procedure holds. -/
theorem P03Steps_true : P03Steps := by
  unfold P03Steps
  norm_num

/-!
## Problem 4 (obv. i 16-23)

Problem 4: "[I took away] a third [of the area]. I summed [the area and] my square-side: it was 4,46;40."
Procedure: 1 - 1/3 = 0;40; 0;40 x 4,46;40 = 3,11;06 40; half of 1 is 0;30; 0;30 x 0;30 = 0;15;
0;15 + 3,11;06 40 = 3,11;21 40 (restored as 3,11;21 30 in the transliteration); its square root 13;50;
13;50 - 0;30 = 13;20 (restored as "from inside 13;40"); 1;30 x 13;20 = 20, the side.

Much of the problem is restored by the editor (square brackets) or damaged (half brackets). Three restored
statements in the transliteration are wrong; they are formalized as they read and disproved below.
-/

/-- **bm-13901-04-problem** (BM 13901 problem 4, obv. i 16-17): find the side `s` of a square such that, when a third
of the area is taken away, the remaining area plus the side is 4,46;40 (= 860/3).

Transliteration: `ša-lu-uš-[ti A.ŠA₃ a-su-uh A.ŠA₃{am} u₃] ⸢mi-it-har⸣-ti ak-mur-ma [4.46.40-E ...`.
Restored by the editor: "[of the area I took away; the area and]" and the number "[4.46.40]" in o i 17; only
"a third", "my square-side" (damaged) and "I summed" are on the tablet in these lines. The number 4.46.40 is partly
preserved in o i 18 ("[4].⸢46⸣.40"). Reading: restored.

Formalized as the set of positive rational sides with `s^2 - (1/3) s^2 + s = 860/3`, stated as equal to `{20}`. -/
def P04Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - 1 / 3 * s ^ 2 + s = 860 / 3} = {20}

/-- **bm-13901-04-answer** (BM 13901 problem 4, obv. i 22-23): the text's answer, side 20, satisfies the problem:
`20^2 - (1/3) 20^2 + 20 = 4,46;40`, i.e. `4,26;40 + 20 = 4,46;40`.

Transliteration: `... 13.20 ta-na-ši-ma ⸢20⸣ [mi-it]-har-tum`. The answer 20 is preserved but damaged (half
brackets); "[mi-it]" is restored. Reading: restored. -/
def P04Answer : Prop :=
  (20 : ℚ) ^ 2 - 1 / 3 * (20 : ℚ) ^ 2 + 20 = 860 / 3

/-- **bm-13901-04-steps** (BM 13901 problem 4, obv. i 17-23): the procedure's correct intermediate values.

1. A third of 1 taken away from 1 leaves 0;40 (o i 17-18: `ša-lu-uš;ti 1 wa-ṣi-⸢tim⸣ [ta-na-sa₃-ah 40`; the 40 and
   the verb are restored).
2. 0;40 x 4,46;40 = 3,11;06 40 (o i 18-19: `[40 a-na 4].⸢46⸣.40 ta-na-ši-ma 3.11.⸢06⸣.[40`; partly restored).
3. Half of 1 is 0;30 (o i 19: `[ba-ma-at 1 wa-ṣi-tam te]-he-pe ⸢30⸣`; "half of 1" restored, 30 damaged).
4. 0;30 x 0;30 = 0;15 (o i 19-20: `⸢30⸣ u₃ 30 tu-[uš-ta-kal 15`; 15 restored).
5. 1;30 x 13;20 = 20 (o i 22-23: `[... 1.30 a-na] 13.20 ta-na-ši-ma ⸢20⸣`; 1.30 restored, 13.20 preserved,
   20 damaged). The reciprocal of 0;40 (= 1;30) is not stated in the text here; Robson's translation supplies it
   in angle brackets as words the scribe omitted, so it is not formalized.

The passage also has three wrong values (0;15 + 3,11;06 40 = 3,11;21 30; 3,11;21 30 squares 13;50; 13;40 - 0;30 =
13;20), but every one of them lies inside the editor's restoration, and Robson's translation has the correct values.
They are slips of the edition, not claims of the tablet, so they are not entries (RULES §2). Reading: restored. -/
def P04Steps : Prop :=
  (1 : ℚ) - 1 / 3 * 1 = 2 / 3 ∧
  (2 / 3 : ℚ) * (860 / 3) = 1720 / 9 ∧
  (1 / 2 : ℚ) * 1 = 1 / 2 ∧
  (1 / 2 : ℚ) * (1 / 2) = 1 / 4 ∧
  (3 / 2 : ℚ) * (40 / 3) = 20

theorem P04Problem_true : P04Problem := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (s - 20) * (2 * s + 43) = 0 := by linear_combination 3 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · rintro rfl
    norm_num

theorem P04Answer_true : P04Answer := by
  unfold P04Answer
  norm_num

theorem P04Steps_true : P04Steps := by
  unfold P04Steps
  norm_num

/-!
## Problems 5 and 6 (obv. i 24-34)

Problem 5: "[I summed the area and my square-side and a third] of my square-side [and it was 0;55]."
Procedure: 1 + a third of 1 = 1;20; its half 0;40; 0;40 x 0;40 = 0;26 40; 0;26 40 + 0;55 = 1;21 40; its square
root 1;10; 1;10 - 0;40 = 0;30, the side.

Problem 6: "[I summed the area and two-thirds] of my square-side [and it was 0;35]."
Procedure: two-thirds of 1 = 0;40; its half 0;20; 0;20 x 0;20 = 0;06 40; 0;06 40 + 0;35 = 0;41 40; its square
root 0;50; 0;50 - 0;20 = 0;30, the side.

The left half of each line in this column is lost. The transliteration marks the lost text only as `[...]`; the
bracketed words of Robson's English translation are her restoration, and that restored text is what is formalized
here (reading: restored). Every stated value checks; there are no errors in these two problems.
-/

/-- **bm-13901-05-problem** (BM 13901 problem 5, obv. i 24): find the side `s` of a square such that the area, the
side and a third of the side, added together, make 0;55 (= 11/12).

Transliteration: `[...]-ti mi-it-har-ti-ia` ("... of my square-side"). Everything else in the statement is lost
and restored by the editor from the procedure: "[I summed the area and my square-side and a third] of my
square-side [and it was 0;55]". The procedure preserves the coefficient "a third" (`ša-lu-uš-ti`, o i 25), its
result 1.20 (o i 26) and the number 55 (`[... a]-na 55 tu-ṣa-ab-ma`, o i 27). Reading: restored.

Formalized as the set of positive rational sides with `s^2 + s + (1/3) s = 11/12`, stated as equal to `{1/2}`. -/
def P05Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 + s + 1 / 3 * s = 11 / 12} = {1 / 2}

/-- **bm-13901-05-answer** (BM 13901 problem 5, obv. i 28-29): the text's answer, side 0;30 (= 1/2), satisfies the
problem: `0;30^2 + 0;30 + (1/3) 0;30 = 0;55`, i.e. `0;15 + 0;30 + 0;10 = 0;55`.

Transliteration: `[... ša tu]-uš-ta-ki-lu-ma ŠA₃ 1.10 / [... mi]-⸢it⸣-har-tum`. The answer number is lost; only
"the square-side" (damaged) survives. Robson restores "[... and the square-side is 0;30]", the value forced by the
preserved 1.10 less 0;40. The data 0;55 of the statement is likewise restored (see `P05Problem`).
Reading: restored. -/
def P05Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + 1 / 2 + 1 / 3 * (1 / 2) = 11 / 12

/-- **bm-13901-05-steps** (BM 13901 problem 5, obv. i 25-29): the procedure's intermediate values.

1. A third of 1 added to 1 is 1;20 (o i 25-26: `[... ta-ša]-⸢ka-an⸣ ša-lu-uš-ti [...] tu-ṣa-ab 1.20`; "a third"
   and 1.20 are preserved, "[1, the projection to 1]" is restored): `1 + (1/3) 1 = 4/3`.
2. Its half is 0;40 (o i 26: `BA-šu 40`, preserved): `(1/2) (4/3) = 2/3`.
3. 0;40 times 0;40 is 0;26 40 (o i 26-27: "[You combine] its half, 0;40, [and 0;40]"; the second factor and the
   product 0;26 40 are in the lost part of o i 27, restored): `(2/3) (2/3) = 4/9`.
4. 0;26 40 added to 0;55 is 1;21 40 (o i 27-28: `[... a]-na 55 tu-ṣa-ab-ma`; 55 is preserved, 0;26 40 and the sum
   1;21 40 are restored): `4/9 + 11/12 = 49/36`.
5. 1;21 40 squares 1;10, i.e. 1;10 is the square root of 1;21 40 (o i 28, entirely in the restored part
   "[1;21 40 squares 1;10 ...]"): `(7/6)^2 = 49/36 ∧ 0 ≤ 7/6`.
6. 0;40 taken away from 1;10 leaves 0;30, the side (o i 28-29: `[... ša tu]-uš-ta-ki-lu-ma ŠA₃ 1.10 /
   [... mi]-⸢it⸣-har-tum`; "combined", "from the middle of 1.10" and "square-side" survive; 0;40 and the result 0;30
   are restored): `7/6 - 2/3 = 1/2`.

Reading: restored. -/
def P05Steps : Prop :=
  (1 : ℚ) + 1 / 3 * 1 = 4 / 3 ∧
  (1 / 2 : ℚ) * (4 / 3) = 2 / 3 ∧
  (2 / 3 : ℚ) * (2 / 3) = 4 / 9 ∧
  (4 / 9 : ℚ) + 11 / 12 = 49 / 36 ∧
  ((7 / 6 : ℚ) ^ 2 = 49 / 36 ∧ 0 ≤ (7 / 6 : ℚ)) ∧
  (7 / 6 : ℚ) - 2 / 3 = 1 / 2

/-- **bm-13901-06-problem** (BM 13901 problem 6, obv. i 30): find the side `s` of a square such that the area and
two-thirds of the side, added together, make 0;35 (= 7/12).

Transliteration: `[... mi]-⸢it⸣-har-ti-ia` ("... of my square-side", damaged). The rest of the statement is lost
and restored by the editor: "[I summed the area and two-thirds] of my square-side [and it was 0;35]". The
coefficient "two-thirds" (`ši-ni-pa-a-at`) is preserved in the procedure (o i 31); the number 0;35 is not
preserved anywhere and is restored from the procedure. Reading: restored.

Formalized as the set of positive rational sides with `s^2 + (2/3) s = 7/12`, stated as equal to `{1/2}`. -/
def P06Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 + 2 / 3 * s = 7 / 12} = {1 / 2}

/-- **bm-13901-06-answer** (BM 13901 problem 6, obv. i 34): the text's answer, side 0;30 (= 1/2), satisfies the
problem: `0;30^2 + (2/3) 0;30 = 0;35`, i.e. `0;15 + 0;20 = 0;35`.

Transliteration: `[... ta-na-sa₃]-ah-ma 30 mi-it-har-tum` ("... you take away and 0;30 is the square-side"). The
answer 30 is preserved; the data 0;35 of the statement is restored (see `P06Problem`). Reading: restored. -/
def P06Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + 2 / 3 * (1 / 2) = 7 / 12

/-- **bm-13901-06-steps** (BM 13901 problem 6, obv. i 31-34): the procedure's intermediate values.

1. Two-thirds of 1 is 0;40 (o i 31-32: `[... ta]-⸢ša⸣-ka-an ši-ni-pa-a-at / [...]`; "two-thirds" is preserved,
   "[1, the projection]" is restored, and 0;40 lies in the lost start of o i 32 although Robson's translation does
   not bracket it): `(2/3) 1 = 2/3`.
2. Its half is 0;20 (o i 32, restored: "[its half, 0;20 and]"): `(1/2) (2/3) = 1/3`.
3. 0;20 times 0;20 is 0;06 40 (o i 32: `[...] 20 tu-uš-ta-kal`; the second factor 20 and "you combine" are
   preserved, the product is restored): `(1/3) (1/3) = 1/9`.
4. 0;06 40 added to 0;35 is 0;41 40 (o i 33: `[...] 1.40-E`; "[You add 0;06 40 to 0;35 and]" is restored, the end
   1.40 of the sum is preserved): `1/9 + 7/12 = 25/36`.
5. 0;41 40 squares 0;50, i.e. 0;50 is the square root of 0;41 40 (o i 33: `1.40-E 50 IB₂.SI₈`, preserved):
   `(5/6)^2 = 25/36 ∧ 0 ≤ 5/6`.
6. 0;20 taken away from 0;50 leaves 0;30, the side (o i 33-34: "[You] take away 0;20 that you combined from the
   middle of 0;50] and the square-side is 0;30"; transliteration `[... ta-na-sa₃]-ah-ma 30 mi-it-har-tum`, so 0;20
   and 0;50 here are restored and 30 is preserved): `5/6 - 1/3 = 1/2`.

Reading: restored. -/
def P06Steps : Prop :=
  (2 / 3 : ℚ) * 1 = 2 / 3 ∧
  (1 / 2 : ℚ) * (2 / 3) = 1 / 3 ∧
  (1 / 3 : ℚ) * (1 / 3) = 1 / 9 ∧
  (1 / 9 : ℚ) + 7 / 12 = 25 / 36 ∧
  ((5 / 6 : ℚ) ^ 2 = 25 / 36 ∧ 0 ≤ (5 / 6 : ℚ)) ∧
  (5 / 6 : ℚ) - 1 / 3 = 1 / 2

theorem P05Problem_true : P05Problem := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (2 * s - 1) * (6 * s + 11) = 0 := by linear_combination 12 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · rintro rfl
    norm_num

theorem P05Answer_true : P05Answer := by
  unfold P05Answer
  norm_num

theorem P05Steps_true : P05Steps := by
  unfold P05Steps
  norm_num

theorem P06Problem_true : P06Problem := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (2 * s - 1) * (6 * s + 7) = 0 := by linear_combination 12 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · rintro rfl
    norm_num

theorem P06Answer_true : P06Answer := by
  unfold P06Answer
  norm_num

theorem P06Steps_true : P06Steps := by
  unfold P06Steps
  norm_num

/-!
## Problems 7 and 8 (obv. i 35 - obv. ii 2)

Problem 7: "[I summed my square-side seven times and the area] eleven times [and it was 6;15]."
Procedure: 11 x 6;15 = 1,08;45; half of 7 is 3;30; 3;30 x 3;30 = 12;15; 12;15 + 1,08;45 = 1,21; its square root 9;
9 - 3;30 = 5;30; the reciprocal of 11 "cannot be solved"; what times 11 gives 5;30? 0;30, the side.

Problem 8: "[I summed the areas of my two square-sides and] (it was) 0;21 40. [And I summed my square-sides and it
was 0;50]."
Procedure: half of 0;21 40 is 0;10 50; half of 0;50 is 0;25; 0;25 x 0;25 = 0;10 25; 0;10 50 - 0;10 25 = 0;00 25;
its square root 0;05; 0;25 + 0;05 = 0;30, the first side; 0;25 - 0;05 = 0;20, the second side.

The left half of each line of obv. i 35-46 is lost. The transliteration marks the lost text only as `[...]`; the
bracketed words of Robson's English translation are her restoration, and that restored text is what is formalized
here (reading: restored). Every stated value checks; there are no errors in these two problems.
-/

/-- **bm-13901-07-problem** (BM 13901 problem 7, obv. i 35-42): find the side `s` of a square such that the side
taken seven times and the area taken eleven times, added together, make 6;15 (= 25/4).

Transliteration: `[...] x iš-te-en-še₂₀-re-et` ("... eleven times", o i 35; `x` is an unread sign). Everything else
in the statement is lost and restored by the editor: "[I summed my square-side seven times and the area] eleven
times [and it was 6;15]". The procedure preserves the data: 11 and 6.15 (`11 a-na 6.15`, o i 36) and 3.30, half
of 7 (o i 37); the coefficient 7 itself is restored (`[... 7 te]-he-pe`). Reading: restored.

Formalized, in the text's order (side first, then area), as the set of positive rational sides with
`7 s + 11 s^2 = 25/4`, stated as equal to `{1/2}`. -/
def P07Problem : Prop :=
  {s : ℚ | 0 < s ∧ 7 * s + 11 * s ^ 2 = 25 / 4} = {1 / 2}

/-- **bm-13901-07-answer** (BM 13901 problem 7, obv. i 41-42): the text's answer, side 0;30 (= 1/2), satisfies the
problem: `7 · 0;30 + 11 · 0;30^2 = 6;15`, i.e. `3;30 + 2;45 = 6;15`.

Transliteration: `[... in]-na-di-nam / [... mi-it-har]-tum` ("... will give me / ... the square-side"). The answer
number is lost; Robson restores "[Its quotient is 0;30. The square side is 0;30.]", the value forced by the
procedure (11 times it must give 5;30). The data of the statement are restored as in `P07Problem`.
Reading: restored. -/
def P07Answer : Prop :=
  7 * (1 / 2 : ℚ) + 11 * (1 / 2 : ℚ) ^ 2 = 25 / 4

/-- **bm-13901-07-steps** (BM 13901 problem 7, obv. i 36-42): the procedure's intermediate values.

1. 11 times 6;15 is 1,08;45 (o i 36: `[... ta-la-pa]-at 11 a-na 6.15`; 11 and 6.15 are preserved, the product
   "[and (it is) 1 08;45]" is restored): `11 · (25/4) = 275/4`.
2. Half of 7 is 3;30 (o i 36-37: "You break off [half of 7]"; `[... 7 te]-he-pe 3.30`, so 7 is restored, "you break
   off" partly and 3.30 fully preserved): `(1/2) · 7 = 7/2`.
3. 3;30 times 3;30 is 12;15 (o i 37: `3.30 u₃ 3.30`, preserved; "[You combine]" and the product 12;15 are
   restored): `(7/2) · (7/2) = 49/4`.
4. 12;15 added to 1,08;45 is 1,21 (o i 38: `[...] ⸢tu⸣-ṣa-ab-ma`, "you add" (damaged); "[12;15 to 1 08;45]" and the
   sum 1,21 are restored): `49/4 + 275/4 = 81`.
5. 1,21 squares 9, i.e. 9 is the square root of 1,21 (o i 39: `ŠA₃-BI 9`; 9 is preserved, "[1 21 squares 9]" is
   restored): `9^2 = 81 ∧ 0 ≤ 9`.
6. 3;30 taken away from 9 leaves 5;30 (o i 39: `[... ša tu-uš-ta]-⸢ki⸣-lu ŠA₃-BI 9`, "... that you combined from the
   middle of 9"; 3;30 and the result "[you write down 5;30]" are restored): `9 - 7/2 = 11/2`.
7. The reciprocal of 11 cannot be solved (o i 40: `[...] ⸢11⸣ u₂-la ip-pa-ṭa₂-ar`, preserved apart from the restored
   "[The reciprocal of]"): 11 has no reciprocal that is a finite sexagesimal fraction, i.e. there are no natural
   numbers `k`, `m` with `11 · (k / 60^m) = 1`.
8. What times 11 gives 5;30? 0;30 (o i 41-42: `[... in]-na-di-nam`, "will give me"; "[What should I put down by 11
   that] will give me [5;30]? [Its quotient is 0;30.]" is restored): `11 · (1/2) = 11/2`.

Reading: restored. -/
def P07Steps : Prop :=
  (11 : ℚ) * (25 / 4) = 275 / 4 ∧
  (1 / 2 : ℚ) * 7 = 7 / 2 ∧
  (7 / 2 : ℚ) * (7 / 2) = 49 / 4 ∧
  (49 / 4 : ℚ) + 275 / 4 = 81 ∧
  ((9 : ℚ) ^ 2 = 81 ∧ 0 ≤ (9 : ℚ)) ∧
  (9 : ℚ) - 7 / 2 = 11 / 2 ∧
  (¬ ∃ k m : ℕ, (11 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ∧
  (11 : ℚ) * (1 / 2) = 11 / 2

/-- **bm-13901-08-problem** (BM 13901 problem 8, obv. i 43 - obv. ii 2): find the sides `c₁`, `c₂` of two squares
such that the two areas added together make 0;21 40 (= 13/36) and the two sides added together make 0;50 (= 5/6).

Transliteration: `[...] ⸢21⸣.40` (o i 43). The rest of the statement is lost and restored by the editor: "[I summed
the areas of my two square-sides and] (it was) 0;21 40. [And I summed my square-sides and it was 0;50]". The sum
of the sides, 0;50, is not preserved anywhere; the preserved 25 of o ii 1-2 (half of 0;50) supports it.
Reading: restored.

The conditions are symmetric in the two squares (the procedure calls the larger side "the first"), so the solution
set of ordered pairs of positive rationals contains both orders of the text's answer `(0;30, 0;20)`. -/
def P08Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 13 / 36 ∧ p.1 + p.2 = 5 / 6} =
    {(1 / 2, 1 / 3), (1 / 3, 1 / 2)}

/-- **bm-13901-08-answer** (BM 13901 problem 8, obv. ii 1-2): the text's answer, first side 0;30 (= 1/2) and
second side 0;20 (= 1/3), satisfies the problem: `0;30^2 + 0;20^2 = 0;21 40` (`0;15 + 0;06 40 = 0;21 40`) and
`0;30 + 0;20 = 0;50`.

Transliteration: `5 a-na 25 iš-te-en tu-ṣa-ab-[ma 30 ...]` and `5 ŠA₃-BI 25 ša-ni-im ta-na-sa₃-ah-⸢ma⸣ [20 ...]`.
Both answer numbers, 30 and 20, are inside the editor's brackets (restored); the sum 0;50 of the statement is
restored as in `P08Problem`. Reading: restored. -/
def P08Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + (1 / 3 : ℚ) ^ 2 = 13 / 36 ∧ (1 / 2 : ℚ) + 1 / 3 = 5 / 6

/-- **bm-13901-08-steps** (BM 13901 problem 8, obv. i 44 - obv. ii 2): the procedure's intermediate values.

1. Half of 0;21 40 is 0;10 50 (o i 44: `[... 21].⸢40⸣ te-he-pe`, "you break off ... 21 40"; "[off half of 0;21]" is
   restored, and the result "[You write down 0;10 50]" is restored): `(1/2) · (13/36) = 13/72`.
2. Half of 0;50 is 0;25 (o i 44-45, entirely restored: "[You break off half of 0;50.]"; the value 25 is preserved
   in o ii 1-2): `(1/2) · (5/6) = 5/12`.
3. 0;25 times 0;25 is 0;10 25 (o i 45: `[... tu]-⸢uš⸣-ta-kal`, "you combine"; "[0;25 and 0;25]" and the product are
   restored): `(5/12) · (5/12) = 25/144`.
4. 0;10 25 taken away from 0;10 50 leaves 0;00 25 (o i 46, restored: "[You take away 0;10 25 from the middle of
   0;10 50 and 0;00 25]"): `13/72 - 25/144 = 1/144`.
5. 0;00 25 squares 0;05, i.e. 0;05 is the square root of 0;00 25 (o i 46: `[...] IB₂.SI₈`, "squares", preserved;
   both numbers restored): `(1/12)^2 = 1/144 ∧ 0 ≤ 1/12`.
6. 0;05 added to the first 0;25 is 0;30, the first side (o ii 1: `5 a-na 25 iš-te-en tu-ṣa-ab-[ma 30 ...]`; 5 and 25
   preserved, the result 30 restored): `1/12 + 5/12 = 1/2`.
7. 0;05 taken away from the second 0;25 leaves 0;20, the second side (o ii 2: `5 ŠA₃-BI 25 ša-ni-im
   ta-na-sa₃-ah-⸢ma⸣ [20 ...]`; 5 and 25 preserved, the result 20 restored): `5/12 - 1/12 = 1/3`.

Reading: restored. -/
def P08Steps : Prop :=
  (1 / 2 : ℚ) * (13 / 36) = 13 / 72 ∧
  (1 / 2 : ℚ) * (5 / 6) = 5 / 12 ∧
  (5 / 12 : ℚ) * (5 / 12) = 25 / 144 ∧
  (13 / 72 : ℚ) - 25 / 144 = 1 / 144 ∧
  ((1 / 12 : ℚ) ^ 2 = 1 / 144 ∧ 0 ≤ (1 / 12 : ℚ)) ∧
  (1 / 12 : ℚ) + 5 / 12 = 1 / 2 ∧
  (5 / 12 : ℚ) - 1 / 12 = 1 / 3

theorem P07Problem_true : P07Problem := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (2 * s - 1) * (22 * s + 25) = 0 := by linear_combination 4 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · rintro rfl
    norm_num

theorem P07Answer_true : P07Answer := by
  unfold P07Answer
  norm_num

/-- 11 is not a regular sexagesimal number: no finite sexagesimal fraction `k / 60^m` is its reciprocal. -/
theorem P07Steps_eleven_not_regular : ¬ ∃ k m : ℕ, (11 : ℚ) * ((k : ℚ) / 60 ^ m) = 1 := by
  rintro ⟨k, m, h⟩
  have h60 : (60 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (11 : ℚ) * k = 60 ^ m := by
    rw [← mul_div_assoc, div_eq_one_iff_eq h60] at h
    exact h
  have h2 : 11 * k = 60 ^ m := by exact_mod_cast h1
  have h3 : 11 ∣ 60 ^ m := ⟨k, h2.symm⟩
  have h4 : 11 ∣ 60 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h3
  norm_num at h4

theorem P07Steps_true : P07Steps := by
  unfold P07Steps
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    P07Steps_eleven_not_regular, by norm_num⟩

theorem P08Problem_true : P08Problem := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h1, h2⟩
    have h3 : (2 * a - 1) * (3 * a - 1) = 0 := by
      linear_combination 3 * h1 + (3 * (a - b) - 5 / 2) * h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem P08Answer_true : P08Answer := by
  unfold P08Answer
  norm_num

theorem P08Steps_true : P08Steps := by
  unfold P08Steps
  norm_num

/-!
## Problems 9 and 10 (obv. ii 3-18)

Problem 9 (o ii 3-10): "I summed the areas of my two square-sides and it was 0;21 40. A square-side exceeds the
(other) square-side by 0;10." Procedure: half of 0;21 40 is 0;10 50; half of 0;10 is 0;05; 0;05 x 0;05 = 0;00 25;
0;10 50 - 0;00 25 = 0;10 25; its square root 0;25; 0;25 + 0;05 = 0;30 and 0;25 - 0;05 = 0;20, the two sides.

Problem 10 (o ii 11-18): "I summed the areas of my two square-sides and (it was) 21;15. A square-side is less than
the (other) square-side by a seventh." Procedure: model sides 7 and 6; 7 x 7 = 49; 6 x 6 = 36; 36 + 49 = 1,25;
the reciprocal of 1,25 cannot be solved; what by 1,25 gives 21;15? 0;15; its square root 0;30;
0;30 x 7 = 3;30 and 0;30 x 6 = 3, the two sides.

Damage: in problem 9 the last number of the statement, `21.⸢40⸣` (o ii 3), and the last sign of the verb
`tu-uš-ta-⸢kal⸣` ("you combine", o ii 6) are half-bracketed (damaged, read by the editor). Problem 10 is fully
preserved. Every stated value checks; there are no errors in these two problems.
-/

/-- **bm-13901-09-problem** (BM 13901 problem 9, obv. ii 3-4): two squares; the areas added together make
0;21 40 (= 13/36), and one side exceeds the other by 0;10 (= 1/6). Find the sides.

Transliteration: `A.ŠA₃ ši-ta mi-it-ha-ra-ti-ia ak-mur-ma 21.⸢40⸣ / mi-it-har-tum UGU mi-it-har-tim 10 i-te-er`.
The final 40 of 0;21 40 in o ii 3 is half-bracketed (damaged, read by the editor); the same number 21.40 is fully
preserved in o ii 5. Reading: restored.

Formalized as the set of pairs `(c₁, c₂)` of positive rationals, `c₁` the larger side, with
`c₁^2 + c₂^2 = 13/36` and `c₁ - c₂ = 1/6`, stated as equal to `{(1/2, 1/3)}`. -/
def P09Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 13 / 36 ∧ p.1 - p.2 = 1 / 6} = {(1 / 2, 1 / 3)}

/-- **bm-13901-09-answer** (BM 13901 problem 9, obv. ii 8-10): the text's answer, sides 0;30 (= 1/2) and 0;20
(= 1/3), satisfies the problem: `0;30^2 + 0;20^2 = 0;21 40` and `0;30 - 0;20 = 0;10`.

Transliteration: `... a-na 25 iš-te-en tu-ṣa-ab-ma 30 mi-it-har-tum / 5 ŠA₃-BI 25 ša-ni-im ta-na-sa₃-ah-ma 20
mi-it-har-tum ša-ni-tum`. Both answers are preserved. The condition 0;21 40 is fully preserved in o ii 5 (in the
statement, o ii 3, its 40 is half-bracketed). Reading: as written. -/
def P09Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + (1 / 3 : ℚ) ^ 2 = 13 / 36 ∧ (1 / 2 : ℚ) - 1 / 3 = 1 / 6

/-- **bm-13901-09-steps** (BM 13901 problem 9, obv. ii 5-10): the procedure's intermediate values.

1. Half of 0;21 40 is 0;10 50 (o ii 5: `ba-ma-at 21.40 te-he-pe-ma 10.50`): `(1/2) (13/36) = 13/72`.
2. Half of 0;10 is 0;05 (o ii 6: `ba-ma-at 10 te-he-pe-ma 5`): `(1/2) (1/6) = 1/12`.
3. 0;05 combined with 0;05 is 0;00 25 (o ii 6-7: `5 u₃ 5 tu-uš-ta-⸢kal⸣ / 25`; the last sign of the verb
   "you combine" is half-bracketed, damaged and read by the editor): `(1/12) (1/12) = 1/144`.
4. 0;00 25 taken away from 0;10 50 leaves 0;10 25 (o ii 7: `25 ŠA₃-BI 10.50 ta-na-sa₃-ah-ma 10.25`):
   `13/72 - 1/144 = 25/144`.
5. 0;10 25 squares 0;25, i.e. 0;25 is the square root of 0;10 25 (o ii 7: `10.25-E 25 IB₂.SI₈`):
   `(5/12)^2 = 25/144 ∧ 0 ≤ 5/12`.
6. 0;05 added to the first 0;25 gives 0;30, the first side (o ii 8-9: `5 ša tu-uš-ta-ki-lu / a-na 25 iš-te-en
   tu-ṣa-ab-ma 30 mi-it-har-tum`): `1/12 + 5/12 = 1/2`.
7. 0;05 taken away from the second 0;25 leaves 0;20, the second side (o ii 10: `5 ŠA₃-BI 25 ša-ni-im
   ta-na-sa₃-ah-ma 20 mi-it-har-tum ša-ni-tum`): `5/12 - 1/12 = 1/3`.

All numbers are preserved; only the verb sign in step 3 is half-bracketed. Reading: restored. -/
def P09Steps : Prop :=
  (1 / 2 : ℚ) * (13 / 36) = 13 / 72 ∧
  (1 / 2 : ℚ) * (1 / 6) = 1 / 12 ∧
  (1 / 12 : ℚ) * (1 / 12) = 1 / 144 ∧
  (13 / 72 : ℚ) - 1 / 144 = 25 / 144 ∧
  ((5 / 12 : ℚ) ^ 2 = 25 / 144 ∧ 0 ≤ (5 / 12 : ℚ)) ∧
  (1 / 12 : ℚ) + 5 / 12 = 1 / 2 ∧
  (5 / 12 : ℚ) - 1 / 12 = 1 / 3

/-- **bm-13901-10-problem** (BM 13901 problem 10, obv. ii 11-12): two squares; the areas added together make
21;15 (= 85/4), and one side is less than the other by a seventh (of the other). Find the sides.

Transliteration: `A.ŠA₃ ši-ta mi-it-ha-ra-ti-ia ak-mur-ma 21.15 / mi-it-har-tum a-na mi-it-har-tim se-be₂-a-tim
im-ṭi`. Fully preserved. The statement does not say of which side the seventh is taken; the procedure's model
sides 7 and 6 (o ii 13) show it is a seventh of the larger side, `c₂ = c₁ - c₁/7`. Reading: as written.

Formalized as the set of pairs `(c₁, c₂)` of positive rationals with `c₁^2 + c₂^2 = 85/4` and
`c₂ = c₁ - c₁/7`, stated as equal to `{(7/2, 3)}`. -/
def P10Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 85 / 4 ∧ p.2 = p.1 - p.1 / 7} = {(7 / 2, 3)}

/-- **bm-13901-10-answer** (BM 13901 problem 10, obv. ii 17-18): the text's answer, sides 3;30 (= 7/2) and 3,
satisfies the problem: `3;30^2 + 3^2 = 21;15` (12;15 + 9 = 21;15) and `3 = 3;30 - 3;30/7` (3;30 - 0;30 = 3).

Transliteration: `30 a-na 7 ta-na-ši-ma 3.30 mi-it-har-tum iš-ti-a-at / 30 a-na 6 ta-na-ši-ma 3 mi-it-har-tum
ša-ni-tum`. Fully preserved. Reading: as written. -/
def P10Answer : Prop :=
  (7 / 2 : ℚ) ^ 2 + (3 : ℚ) ^ 2 = 85 / 4 ∧ (3 : ℚ) = 7 / 2 - 7 / 2 / 7

/-- **bm-13901-10-steps** (BM 13901 problem 10, obv. ii 13-18): the procedure's intermediate values.

1. 7 combined with 7 is 49 (o ii 13: `7 u₃ 7 tu-uš-ta-kal 49`): `7 * 7 = 49`.
2. 6 combined with 6 is 36 (o ii 14: `6 u₃ 6 tu-uš-ta-kal 36`): `6 * 6 = 36`.
3. 36 and 49 summed is 1,25 (o ii 14-15: `36 u₃ 49 ta-ka-mar-ma / 1.25`): `36 + 49 = 85`.
4. The reciprocal of 1,25 cannot be solved (o ii 15: `IGI 1.25 u₂-la ip-pa-ṭa₂-ar`): there is no finite
   sexagesimal fraction `k / 60^m` (`k`, `m` natural numbers) whose product with 85 is 1. (The claim does not
   depend on the place value of 1,25: scaling by a power of 60 does not change it.)
5. What should be put by 1,25 to give 21;15? 0;15 (o ii 15-16: `mi-nam a-na 1.25 / lu-uš-ku-un ša 21.15
   i-na-di-nam 15`): `85 * (1/4) = 85/4`.
6. 0;15 squares 0;30, i.e. 0;30 is the square root of 0;15 (o ii 16: `15-E 30 IB₂.SI₈`):
   `(1/2)^2 = 1/4 ∧ 0 ≤ 1/2`.
7. 0;30 multiplied by 7 is 3;30, the first side (o ii 17: `30 a-na 7 ta-na-ši-ma 3.30`): `(1/2) 7 = 7/2`.
8. 0;30 multiplied by 6 is 3, the second side (o ii 18: `30 a-na 6 ta-na-ši-ma 3`): `(1/2) 6 = 3`.

Fully preserved. Reading: as written. -/
def P10Steps : Prop :=
  (7 : ℚ) * 7 = 49 ∧
  (6 : ℚ) * 6 = 36 ∧
  (36 : ℚ) + 49 = 85 ∧
  (¬ ∃ k m : ℕ, (85 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ∧
  (85 : ℚ) * (1 / 4) = 85 / 4 ∧
  ((1 / 2 : ℚ) ^ 2 = 1 / 4 ∧ 0 ≤ (1 / 2 : ℚ)) ∧
  (1 / 2 : ℚ) * 7 = 7 / 2 ∧
  (1 / 2 : ℚ) * 6 = 3

theorem P09Problem_true : P09Problem := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h1, h2⟩
    have h3 : (3 * b - 1) * (2 * b + 1) = 0 := by
      linear_combination 3 * h1 - 3 * (a + b + 1 / 6) * h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · constructor <;> linarith
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem P09Answer_true : P09Answer := by
  unfold P09Answer
  norm_num

theorem P09Steps_true : P09Steps := by
  unfold P09Steps
  norm_num

theorem P10Problem_true : P10Problem := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h1, h2⟩
    have h3 : (2 * a - 7) * (2 * a + 7) = 0 := by
      linear_combination 196 / 85 * h1 - 196 / 85 * (b + 6 / 7 * a) * h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · constructor <;> linarith
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem P10Answer_true : P10Answer := by
  unfold P10Answer
  norm_num

/-- 1,25 = 85 = 5 * 17 has no finite sexagesimal reciprocal: `85 * k = 60^m` would make 17 divide `60^m`. -/
theorem no_sexagesimal_reciprocal_85 : ¬ ∃ k m : ℕ, (85 : ℚ) * ((k : ℚ) / 60 ^ m) = 1 := by
  rintro ⟨k, m, h⟩
  have hpos : (60 : ℚ) ^ m ≠ 0 := by positivity
  have hq : ((85 * k : ℕ) : ℚ) = ((60 ^ m : ℕ) : ℚ) := by
    push_cast
    field_simp at h
    linarith
  have hn : 85 * k = 60 ^ m := by exact_mod_cast hq
  have h17 : 17 ∣ 60 ^ m := ⟨5 * k, by rw [← hn]; ring⟩
  have := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 17) h17)
  norm_num at this

theorem P10Steps_true : P10Steps := by
  unfold P10Steps
  refine ⟨by norm_num, by norm_num, by norm_num, no_sexagesimal_reciprocal_85, ?_⟩
  norm_num

/-!
## Problem 11 (obv. ii 19-26)

Problem 11: "I summed the areas of my two square-sides and (it was) 28;15. A square-side exceeds the (other)
square-side by a seventh." Procedure: write down 8 and 7; 8 x 8 = 1,04; 7 x 7 = 49; 49 and 1,04 summed is 1,53;
the reciprocal of 1,53 cannot be solved; what to put by 1,53 to give 28;15? 0;15; 0;15 squares 0;30;
0;30 x 8 = 4, the first side; 0;30 x 7 = 3;30, the second side.

The statement (o ii 19-20) and the answer (o ii 25-26) are undamaged. In the procedure the editor marks as damaged
`⸢49 u₃⸣` (o ii 22), `ip-pa-ṭa₂-⸢ar⸣` (o ii 23) and `[i-na]-⸢di⸣-nam` (o ii 24); of these only the number 49 is
a value that is formalized here.

The sum of o ii 22. The ORACC transliteration prints `⸢49 u₃⸣ 1.06 ta-ka-mar 1.53` ("you sum 49 and 1,06: 1,53"),
with 1.06 unbracketed and not marked as an error. That is a typing slip of the digital transliteration, not the
tablet's reading (Robson's own translation and Brunke's transliteration both have 1,04; see `P11Steps`). The tablet
states 49 + 1,04 = 1,53, which is true and is step 3 of `P11Steps`; the slip 1,06 is not a claim of the tablet and
is not an entry.
-/

/-- **bm-13901-11-problem** (BM 13901 problem 11, obv. ii 19-20): find two squares whose areas sum to 28;15
(= 113/4), one side exceeding the other by a seventh of the other.

Transliteration: `A.ŠA₃ ši-ta mi-it-ha-ra-ti-ia ak-mur-ma 28.15 / mi-it-har-tum UGU mi-it-har-tim se-be₂-a-tim
i-te-er` ("I summed the areas of my two square-sides and (it was) 28;15. A square-side exceeds the (other)
square-side by a seventh."). Undamaged. Reading: as-written.

The seventh is of the smaller side: the procedure's model sides are 8 and 7 (8 = 7 + 7/7). Formalized as the set of
pairs `(c₁, c₂)` of positive rationals with `c₁^2 + c₂^2 = 113/4` and `c₁ = c₂ + c₂/7`, stated as equal to
`{(4, 7/2)}`. -/
def P11Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 113 / 4 ∧ p.1 = p.2 + p.2 / 7} = {(4, 7 / 2)}

/-- **bm-13901-11-answer** (BM 13901 problem 11, obv. ii 25-26): the text's answer, first side 4 and second side
3;30 (= 7/2), satisfies the problem: `4^2 + 3;30^2 = 28;15` (16 + 12;15) and `4 = 3;30 + 3;30/7` (3;30 + 0;30).

Transliteration: `30 a-na 8 ta-na-ši-ma 4 mi-it-har-tum iš-ti-a-at / 30 a-na 7 ta-na-ši-ma 3.30 mi-it-har-tum
ša-ni-tum`. Undamaged, as are the data 28;15 and "a seventh" of the statement (o ii 19-20). Reading: as-written. -/
def P11Answer : Prop :=
  (4 : ℚ) ^ 2 + (7 / 2 : ℚ) ^ 2 = 113 / 4 ∧ (4 : ℚ) = 7 / 2 + (7 / 2 : ℚ) / 7

/-- **bm-13901-11-steps** (BM 13901 problem 11, obv. ii 21-26): the procedure's intermediate values, each as stated.

1. 8 and 8 combined is 1,04 (o ii 21: `8 u₃ 8 tu-uš-ta-kal 1.04`, undamaged): `8 * 8 = 64`.
2. 7 and 7 combined is 49 (o ii 22: `7 u₃ 7 tu-uš-ta-kal ⸢49 u₃⸣`; the product 49 is half-bracketed, damaged
   but read by the editor): `7 * 7 = 49`.
3. 49 and 1,04 summed is 1,53 (o ii 22: `⸢49 u₃⸣ 1.06 ta-ka-mar 1.53` in the ORACC transliteration, whose 1.06 is
   a typing slip for the tablet's 1,04, see below; Robson: "You sum 49 and 1 04: 1 53"): `49 + 64 = 113`.
4. The reciprocal of 1,53 cannot be solved (o ii 23: `IGI 1.53 u₂-la ip-pa-ṭa₂-⸢ar⸣`; the last sign of the verb is
   half-bracketed): there are no natural numbers `k`, `m` with `113 * (k / 60^m) = 1`, i.e. 113 has no finite
   sexagesimal reciprocal.
5. What to put by 1,53 to give 28;15 is 0;15 (o ii 23-24: `mi-nam a-na 1.53 lu-uš-ku-un ša 28.15
   [i-na]-⸢di⸣-nam 15-E`; only the verb is restored, the numbers are preserved): `113 * (1/4) = 113/4`.
6. 0;15 squares 0;30, i.e. 0;30 is the square root of 0;15 (o ii 24: `15-E 30 IB₂.SI₈`, undamaged):
   `(1/2)^2 = 1/4 ∧ 0 ≤ 1/2`.
7. 0;30 times 8 is 4 (o ii 25, undamaged): `1/2 * 8 = 4`.
8. 0;30 times 7 is 3;30 (o ii 26, undamaged): `1/2 * 7 = 7/2`.

The second addend of step 3. The ORACC transliteration of o ii 22 prints `⸢49 u₃⸣ 1.06 ta-ka-mar 1.53`, with 1.06
unbracketed and unmarked, which would make the sum false (49 + 1,06 = 1,55). The tablet's reading is 1,04: Robson's
translation of the same line reads "You sum 49 and 1 04: 1 53", without the « » < > marks she uses for the tablet's
errors; H. Brunke, "On Systems of the Second Degree - Some Thoughts (and a Lot of Pictures)", Cuneiform Digital
Library Preprints 21.0 (2021), p. 9, transliterating problem 11 "after Neugebauer (1937, 3)", reads
`49 u3 01 04 ta-ka-mar 01 53`; 1,04 is the product of o ii 21; and 1,53 is its sum with 49, the number the text goes
on with. So 1.06 is a typing slip of the digital transliteration, and the tablet's 1,04 is formalized. This is a
correction of the transliteration back to the tablet's reading, not an emendation of the tablet.

Reading: restored (the 49 of steps 2 and 3 is half-bracketed). -/
def P11Steps : Prop :=
  (8 : ℚ) * 8 = 64 ∧
  (7 : ℚ) * 7 = 49 ∧
  (49 : ℚ) + 64 = 113 ∧
  (¬ ∃ k m : ℕ, (113 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ∧
  (113 : ℚ) * (1 / 4) = 113 / 4 ∧
  ((1 / 2 : ℚ) ^ 2 = 1 / 4 ∧ 0 ≤ (1 / 2 : ℚ)) ∧
  (1 / 2 : ℚ) * 8 = 4 ∧
  (1 / 2 : ℚ) * 7 = 7 / 2

theorem P11Problem_true : P11Problem := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h1, h2⟩
    have h3 : (2 * b - 7) * (2 * b + 7) = 0 := by
      linear_combination (196 / 113 : ℚ) * h1 - (196 / 113 : ℚ) * (a + 8 * b / 7) * h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have hb' : b = 7 / 2 := by linarith
      refine ⟨?_, hb'⟩
      rw [h2, hb']
      norm_num
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem P11Answer_true : P11Answer := by
  unfold P11Answer
  norm_num

/-- 113 has no finite sexagesimal reciprocal: `113 * k = 60 ^ m` would make the prime 113 divide 60. -/
theorem P11Steps_reciprocal_113 : ¬ ∃ k m : ℕ, (113 : ℚ) * ((k : ℚ) / 60 ^ m) = 1 := by
  rintro ⟨k, m, h⟩
  have h60 : (60 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (113 : ℚ) * k = 60 ^ m := by
    field_simp at h
    linarith
  have h2 : 113 * k = 60 ^ m := by exact_mod_cast h1
  have hp : Nat.Prime 113 := by norm_num
  have h3 : 113 ∣ 60 ^ m := ⟨k, h2.symm⟩
  have h4 : 113 ∣ 60 := hp.dvd_of_dvd_pow h3
  norm_num at h4

theorem P11Steps_true : P11Steps := by
  unfold P11Steps
  refine ⟨by norm_num, by norm_num, by norm_num, P11Steps_reciprocal_113, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-!
## Problem 12 (obv. ii 27-35)

Problem 12 (o ii 27-35): "I summed the areas of my two square-sides and (it was) 0;21 40. I combined my two
square-sides and (it was) 0;10." Procedure: half of 0;21 40 is 0;10 50; 0;10 50 x 0;10 50 is 0;01 57 46 40
(sic; correct 0;01 57 21 40); 0;10 x 0;10 = 0;01 40; 0;01 57 46 40 - 0;01 40 = 0;00 17 46 40; its square root is
said to be 0;04 10 (correct only for 0;00 17 21 40); 0;10 50 + 0;04 10 = 0;15, root 0;30, the first side;
0;10 50 - 0;04 10 = 0;06 40, root 0;20, the second side.

The tablet's error: in o ii 30 and o ii 31 the tablet writes 1.57.46.40 where the correct square of 10.50 is
1.57.21.40. Robson transliterates `1.57.21!(46).40` (the tablet has 46, she reads 21) and translates
`0;01 57 «46» <21> 40`. The difference 17.46.40 in o ii 31 is unmarked in her transliteration (it is what the
tablet has) and marked `0;00 17 «46» <21> 40` in her translation. These entries formalize the tablet's 46, not the
emendation (RULES §2).

Damage: only the first sign of `⸢ba⸣-ma-at` ("half", o ii 29) is half-bracketed (damaged, read by the editor).
Every number in the problem is fully preserved. In o ii 27 Robson supplies an omitted syllable,
`mi-it-ha-<ra>-ti-ia` ("my square-sides"); this is spelling only.
-/

/-- **bm-13901-12-problem** (BM 13901 problem 12, obv. ii 27-28): two squares; the areas added together make
0;21 40 (= 13/36), and the two sides "made to hold each other" (multiplied) make 0;10 (= 1/6). Find the sides.

Transliteration: `A.ŠA₃ ši-ta mi-it-ha-<ra>-ti-ia ak-mur-ma 21.40 / mi-it-ha-ra-ti-ia uš-ta-ki-il₅-ma 10`.
Fully preserved; Robson supplies the omitted syllable `<ra>` (spelling only). Reading: as written.

The statement does not order the two sides, so it is formalized as the set of all pairs `(c₁, c₂)` of positive
rationals with `c₁^2 + c₂^2 = 13/36` and `c₁ c₂ = 1/6`, stated as equal to `{(1/2, 1/3), (1/3, 1/2)}`
(the text gives the larger, 0;30, as the first side). -/
def P12Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 13 / 36 ∧ p.1 * p.2 = 1 / 6} =
    {(1 / 2, 1 / 3), (1 / 3, 1 / 2)}

/-- **bm-13901-12-answer** (BM 13901 problem 12, obv. ii 32-35): the text's answer, first side 0;30 (= 1/2) and
second side 0;20 (= 1/3), satisfies the problem: `0;30^2 + 0;20^2 = 0;21 40` and `0;30 x 0;20 = 0;10`.

Transliteration: `... 15-E 30 IB₂.SI₈ / 30 mi-it-har-tum iš-ti-a-at / ... 6.40-E 20 IB₂.SI₈ / 20 mi-it-har-tum
ša-ni-tum`. Both answers are fully preserved. Reading: as written. -/
def P12Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + (1 / 3 : ℚ) ^ 2 = 13 / 36 ∧ (1 / 2 : ℚ) * (1 / 3) = 1 / 6

/-- **bm-13901-12-steps** (BM 13901 problem 12, obv. ii 29-35): the procedure's intermediate values, except the
two wrong ones, which are their own entries (`P12Error1`, `P12Error2`).

1. Half of 0;21 40 is 0;10 50 (o ii 29: `⸢ba⸣-ma-at 21.40 te-he-pe-ma 10.50`): `(1/2) (13/36) = 13/72`.
   The first sign of `⸢ba⸣-ma-at` ("half") is half-bracketed (damaged, read by the editor); both numbers are
   preserved.
2. 0;10 combined with 0;10 is 0;01 40 (o ii 30: `10 u₃ 10 tu-uš-ta-kal 1.40`): `(1/6) (1/6) = 1/36`.
3. 0;01 40 taken away from 0;01 57 46 40 leaves 0;00 17 46 40 (o ii 31: `ŠA₃-BI 1.57.21!(46).40 ta-na-sa₃-ah-ma
   17.46.40`): `53/1620 - 1/36 = 2/405`. This is the subtraction as the tablet writes it, with the tablet's wrong
   minuend 0;01 57 46 40 (46 on the tablet; Robson's emendation 21 is not formalized). The subtraction itself is
   right.
4. 0;04 10 added to the first 0;10 50 gives 0;15 (o ii 32: `4.10 a-na 10.50 iš-te-en tu-ṣa-ab-ma 15`):
   `5/72 + 13/72 = 1/4`.
5. 0;15 squares 0;30, i.e. 0;30 is the square root of 0;15 (o ii 32: `15-E 30 IB₂.SI₈`):
   `(1/2)^2 = 1/4 ∧ 0 ≤ 1/2`.
6. 0;04 10 taken away from the second 0;10 50 leaves 0;06 40 (o ii 34: `4.10 ŠA₃-BI 10.50 ša-ni-im
   ta-na-sa₃-ah-ma 6.40`): `13/72 - 5/72 = 1/9`.
7. 0;06 40 squares 0;20, i.e. 0;20 is the square root of 0;06 40 (o ii 34: `6.40-E 20 IB₂.SI₈`):
   `(1/3)^2 = 1/9 ∧ 0 ≤ 1/3`.

Every number is fully preserved; only the sign `⸢ba⸣` is half-bracketed. Reading: as written (the tablet's 46,
not the editor's 21). Step 1 also uses the editor's restored `⸢ba⸣`; the entry is recorded as-written because it
carries the emendation, and the restoration carries no weight here, since `te-he-pe` ("you break") and
21.40 → 10.50 already give the halving. -/
def P12Steps : Prop :=
  (1 / 2 : ℚ) * (13 / 36) = 13 / 72 ∧
  (1 / 6 : ℚ) * (1 / 6) = 1 / 36 ∧
  (53 / 1620 : ℚ) - 1 / 36 = 2 / 405 ∧
  (5 / 72 : ℚ) + 13 / 72 = 1 / 4 ∧
  ((1 / 2 : ℚ) ^ 2 = 1 / 4 ∧ 0 ≤ (1 / 2 : ℚ)) ∧
  (13 / 72 : ℚ) - 5 / 72 = 1 / 9 ∧
  ((1 / 3 : ℚ) ^ 2 = 1 / 9 ∧ 0 ≤ (1 / 3 : ℚ))

/-- **bm-13901-12-error-1** (BM 13901 problem 12, obv. ii 29-30): as the tablet reads, 0;10 50 combined with
0;10 50 is 0;01 57 46 40, i.e. `(13/72) (13/72) = 53/1620`.

Transliteration: `... 10.50 u₃ 10.50 tu-uš-ta-kal / 1.57.21!(46).40-E`. The tablet has 46 in the third place;
Robson reads 21 (`21!(46)`; translation `0;01 57 «46» <21> 40`). The tablet's 46 is formalized, not the
emendation (RULES §2). The number 1.57.46.40 is fully preserved. Reading: as written.

False: `(13/72)^2 = 169/5184 = 0;01 57 21 40`, while `0;01 57 46 40 = 53/1620`. -/
def P12Error1 : Prop :=
  (13 / 72 : ℚ) * (13 / 72) = 53 / 1620

/-- **bm-13901-12-error-2** (BM 13901 problem 12, obv. ii 31): as the tablet reads, 0;00 17 46 40 squares
0;04 10, i.e. 0;04 10 is the square root of 0;00 17 46 40: `(5/72)^2 = 2/405 ∧ 0 ≤ 5/72`.

Transliteration: `... ta-na-sa₃-ah-ma 17.46.40-E 4.10 IB₂.SI₈`. Fully preserved; the transliteration leaves
17.46.40 unmarked, and Robson's translation marks it `0;00 17 «46» <21> 40`. Reading: as written.

False: `(5/72)^2 = 25/5184 = 0;00 17 21 40`, while `0;00 17 46 40 = 2/405`; and 2/405 has no rational square
root at all (`no_rat_sqrt_2_405`). The 46 comes from error-1; the root 0;04 10 is the right root of the correct
value 0;00 17 21 40. -/
def P12Error2 : Prop :=
  (5 / 72 : ℚ) ^ 2 = 2 / 405 ∧ 0 ≤ (5 / 72 : ℚ)

theorem P12Problem_true : P12Problem := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h1, h2⟩
    have hs : (a + b - 5 / 6) * (a + b + 5 / 6) = 0 := by
      linear_combination h1 + 2 * h2
    have hsum : a + b = 5 / 6 := by
      rcases mul_eq_zero.mp hs with h | h
      · linarith
      · linarith
    have h3 : (2 * a - 1) * (3 * a - 1) = 0 := by
      linear_combination (-6) * h2 + 6 * a * hsum
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

theorem P12Answer_true : P12Answer := by
  unfold P12Answer
  norm_num

theorem P12Steps_true : P12Steps := by
  unfold P12Steps
  norm_num

theorem P12Error1_false : ¬ P12Error1 := by
  unfold P12Error1
  norm_num

theorem P12Error2_false : ¬ P12Error2 := by
  unfold P12Error2
  norm_num

/-- 0;00 17 46 40 (= 2/405), the tablet's value in o ii 31, is not the square of any rational number, so no
sexagesimal (or other rational) root of it exists; the expected value of error-2 is the root 0;04 10 of the
correct 0;00 17 21 40. -/
theorem no_rat_sqrt_2_405 : ¬ ∃ q : ℚ, q ^ 2 = 2 / 405 := by
  rintro ⟨q, hq⟩
  have hirr : Irrational (√(2 / 405 : ℝ)) := by norm_num
  have h3 : (2 / 405 : ℝ) = ((|q| : ℚ) : ℝ) ^ 2 := by
    rw [← Rat.cast_pow, sq_abs, hq]
    norm_num
  have h : √(2 / 405 : ℝ) = ((|q| : ℚ) : ℝ) := by
    rw [h3, Real.sqrt_sq (by positivity)]
  exact hirr.ne_rat |q| h

/-- The correct value: 0;04 10 is the square root of 0;00 17 21 40 (`(5/72)^2 = 25/5184`). -/
theorem P12_correct_root : (5 / 72 : ℚ) ^ 2 = 25 / 5184 ∧ 0 ≤ (5 / 72 : ℚ) := by
  norm_num

/-- The correct value: 0;10 50 squared is 0;01 57 21 40 (`(13/72)^2 = 169/5184`), and 0;01 57 21 40 - 0;01 40 =
0;00 17 21 40 (`169/5184 - 1/36 = 25/5184`). -/
theorem P12_correct_square : (13 / 72 : ℚ) * (13 / 72) = 169 / 5184 ∧ (169 / 5184 : ℚ) - 1 / 36 = 25 / 5184 := by
  norm_num

/-!
## Problem 13 (obv. ii 36-43)

Values used here: 0;28 20 = 17/36, 0;01 40 = 1/36, 0;40 = 2/3, 0;10 = 1/6.

Problem 13: "I summed the areas of my two square-sides and (it was) 0;28 20. A square-side was a quarter of the
(other) square-side." Procedure: write down 4 and 1; 4 x 4 = 16; combine 1 and 1 (no result written); 1 and 16
summed is 16 [sic, see below];
the reciprocal of 17 cannot be solved; what to put by 17 to give 0;28 20? 0;01 40; 0;01 40 squares 0;10;
0;10 x 4 = 0;40, the first side; 0;10 x 1 = 0;10, the second side.

Damage: the only bracketed sign in these lines is the last syllable of `iš-ti-a-⸢at⸣` ("first", o ii 42),
half-bracketed (damaged, read by the editor). It is part of the word naming the first side, not a number; every
number formalized here is undamaged.

Emendation: o ii 39 ends `ta-ka-mar-ma 17!(16)`: the tablet has 16, which Robson corrects to 17 (translation
"«16» <17>"). The tablet's 16 is what is formalized (`P13Error1`, false: 1 + 16 = 17). The next line uses the correct
17 twice (`IGI 17 u₂-la ip-pa-ṭa₂-ar`, `mi-nam a-na 17`).
-/

/-- **bm-13901-13-problem** (BM 13901 problem 13, obv. ii 36-37): find two squares whose areas sum to 0;28 20
(= 17/36), one side being a quarter of the other.

Transliteration: `A.ŠA₃ ši-ta mi-it-ha-ra-ti-ia ak-mur-ma 28.20 / mi-it-har-tum ra-bi-a-at mi-it-ha-ar-tim`
("I summed the areas of my two square-sides and (it was) 0;28 20. A square-side was a quarter of the (other)
square-side."). Undamaged. Reading: as-written.

The quarter is of the larger side: the procedure's model sides are 4 and 1, and its answer has the first side 0;40
and the second 0;10. Formalized as the set of pairs `(c₁, c₂)` of positive rationals with `c₁^2 + c₂^2 = 17/36` and
`c₂ = c₁/4`, stated as equal to `{(2/3, 1/6)}`. -/
def P13Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 17 / 36 ∧ p.2 = p.1 / 4} = {(2 / 3, 1 / 6)}

/-- **bm-13901-13-answer** (BM 13901 problem 13, obv. ii 42-43): the text's answer, first side 0;40 (= 2/3) and
second side 0;10 (= 1/6), satisfies the problem: `0;40^2 + 0;10^2 = 0;28 20` (0;26 40 + 0;01 40) and
`0;10 = 0;40 / 4`.

Transliteration: `10 a-na 4 ta-na-ši-ma 40 mi-it-har-tum iš-ti-a-⸢at⸣ / 10 a-na 1 ta-na-ši-ma 10 mi-it-har-tum
ša-ni-tum`. The last syllable of `iš-ti-a-⸢at⸣` ("first") is half-bracketed: damaged, restored by the editor. Both
numbers 40 and 10 are preserved, as are the data 0;28 20 and "a quarter" of the statement (o ii 36-37). Reading:
restored (the line naming the first side carries the editor's restored sign). -/
def P13Answer : Prop :=
  (2 / 3 : ℚ) ^ 2 + (1 / 6 : ℚ) ^ 2 = 17 / 36 ∧ (1 / 6 : ℚ) = (2 / 3 : ℚ) / 4

/-- **bm-13901-13-steps** (BM 13901 problem 13, obv. ii 38-43): the procedure's intermediate values that the tablet
writes correctly, each as stated.

1. 4 and 4 combined is 16 (o ii 38: `4 u₃ 4 tu-uš-ta-kal 16`, undamaged): `4 * 4 = 16`.
2. The reciprocal of 17 cannot be solved (o ii 40: `IGI 17 u₂-la ip-pa-ṭa₂-ar`, undamaged): there are no natural
   numbers `k`, `m` with `17 * (k / 60^m) = 1`, i.e. 17 has no finite sexagesimal reciprocal.
3. What to put by 17 to give 0;28 20 is 0;01 40 (o ii 40-41: `mi-nam a-na 17 lu-uš-ku-un ša 28.20 i-na-di-nam
   1.40-E`, undamaged): `17 * (1/36) = 17/36`.
4. 0;01 40 squares 0;10, i.e. 0;10 is the square root of 0;01 40 (o ii 41: `1.40-E 10 IB₂.SI₈`, undamaged):
   `(1/6)^2 = 1/36 ∧ 0 ≤ 1/6`.
5. 0;10 times 4 is 0;40 (o ii 42: `10 a-na 4 ta-na-ši-ma 40`; numbers undamaged, the last syllable of the following
   word `iš-ti-a-⸢at⸣` is half-bracketed): `1/6 * 4 = 2/3`.
6. 0;10 times 1 is 0;10 (o ii 43, undamaged): `1/6 * 1 = 1/6`.

Line o ii 39 gives no equality for this entry. "You combine 1 and 1" (`1 u₃ 1 tu-uš-ta-kal`) writes no result,
unlike "you combine 4 and 4: 16" in o ii 38, so it is not a stated equality and is not formalized (as with the
unwritten reciprocal of 0;40 in problem 4). The 1 that follows is the first number of the sum `1 u₃ 16
ta-ka-mar-ma`. That sum, which the tablet gives as 16 (`17!(16)`, Robson's emendation to 17), is the separate entry
`P13Error1`, so it is not part of this conjunction either. Nor is `1 * 1 = 1`, because the tablet does not write
that value. No restored sign is a number formalized here. Reading:
as-written (the entry carries the emendation of o ii 39, so its formalization is the tablet's own text). -/
def P13Steps : Prop :=
  (4 : ℚ) * 4 = 16 ∧
  (¬ ∃ k m : ℕ, (17 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ∧
  (17 : ℚ) * (1 / 36) = 17 / 36 ∧
  ((1 / 6 : ℚ) ^ 2 = 1 / 36 ∧ 0 ≤ (1 / 6 : ℚ)) ∧
  (1 / 6 : ℚ) * 4 = 2 / 3 ∧
  (1 / 6 : ℚ) * 1 = 1 / 6

/-- **bm-13901-13-error-1** (BM 13901 problem 13, obv. ii 39): the sum as the tablet reads it,
`1 u₃ 16 ta-ka-mar-ma 17!(16)`, "you sum 1 and 16 and (it is) 16", i.e. `1 + 16 = 16`.

Robson transliterates `17!(16)`: the sign on the tablet is 16 and the editor corrects it to 17 (translation
"«16» <17>"). The sign is not in a restoration. The tablet's reading is formalized, so the entry is false
(1 + 16 = 17). Reading: as-written. -/
def P13Error1 : Prop :=
  (1 : ℚ) + 16 = 16

theorem P13Problem_true : P13Problem := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h1, h2⟩
    have h3 : (3 * a - 2) * (3 * a + 2) = 0 := by
      linear_combination (144 / 17 : ℚ) * h1 - (144 / 17 : ℚ) * (b + a / 4) * h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have ha' : a = 2 / 3 := by linarith
      refine ⟨ha', ?_⟩
      rw [h2, ha']
      norm_num
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem P13Answer_true : P13Answer := by
  unfold P13Answer
  norm_num

/-- 17 has no finite sexagesimal reciprocal: `17 * k = 60 ^ m` would make the prime 17 divide 60. -/
theorem P13Steps_reciprocal_17 : ¬ ∃ k m : ℕ, (17 : ℚ) * ((k : ℚ) / 60 ^ m) = 1 := by
  rintro ⟨k, m, h⟩
  have h60 : (60 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (17 : ℚ) * k = 60 ^ m := by
    field_simp at h
    linarith
  have h2 : 17 * k = 60 ^ m := by exact_mod_cast h1
  have hp : Nat.Prime 17 := by norm_num
  have h3 : 17 ∣ 60 ^ m := ⟨k, h2.symm⟩
  have h4 : 17 ∣ 60 := hp.dvd_of_dvd_pow h3
  norm_num at h4

theorem P13Steps_true : P13Steps := by
  unfold P13Steps
  refine ⟨by norm_num, P13Steps_reciprocal_17, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem P13Error1_false : ¬ P13Error1 := by
  unfold P13Error1
  norm_num

/-!
## Problem 14 (obv. ii 44 - rev. i 8')

Problem 14: "I summed the areas of my two square-sides and (it was) 0;25 25. A square-side was two-thirds of the
(other) square-side [and 0;05] rods." Procedure: write down 1 and 0;40, and 0;05 over 0;40; 0;05 x 0;05 = 0;00 25;
0;25 25 - 0;00 25 = 0;25; 1 x 1 = 1; 0;40 x 0;40 = 0;26 40; 0;26 40 + 1 = 1;26 40; 1;26 40 x 0;25 = 0;36 06 40;
0;05 x 0;40 = 0;03 20; 0;03 20 x 0;03 20 = 0;00 11 06 40; 0;00 11 06 40 + 0;36 06 40 = 0;36 17 46 40, which squares
0;46 40; 0;46 40 - 0;03 20 = 0;43 20; the reciprocal of 1;26 40 cannot be solved; what to put by 1;26 40 to give
0;43 20 is 0;30; 0;30 x 1 = 0;30, the first side; 0;30 x 0;40 = 0;20, and 0;20 + 0;05 = 0;25, the second side.

The text is badly damaged. In the statement the total `⸢25.25⸣` (o ii 44) is half-bracketed and `[u₃ 5 NINDA]`
("and 0;05 rods", o ii 45) is restored by the editor. Two or three lines are lost (and one line survives only as
traces) between o ii 47 and r i 1'; the transliteration marks the lost text as `[...]`, and Robson's translation
restores the full procedure in square brackets. Those restorations are formalized here (reading: restored).
-/

/-- **bm-13901-14-problem** (BM 13901 problem 14, obv. ii 44-45): find two squares whose areas sum to 0;25 25
(= 61/144), one side being two-thirds of the other side and 0;05 (= 1/12) rods.

Transliteration: `A.ŠA₃ ši-ta mi-it-ha-ra-ti-ia ak-mur-ma ⸢25.25⸣ / mi-it-har-tum ši-ni-pa-at mi-it-har-tim
[u₃ 5 NINDA]` ("I summed the areas of my two square-sides and (it was) 0;25 25. A square-side was two-thirds of the
(other) square-side [and 0;05] rods."). The total 25.25 is half-bracketed (damaged, read by the editor) and
`[u₃ 5 NINDA]`, "and 0;05 rods", is restored by the editor; the 5 is preserved in the procedure (o ii 46, o ii 47,
r i 7'). Reading: restored.

The procedure's coefficients 1 and 0;40 (o ii 46) fix which side is which: the first side `c₁` has coefficient 1 and
the second is `c₂ = (2/3) c₁ + 1/12` (r i 6'-8'). Formalized as the set of pairs `(c₁, c₂)` of positive rationals
with `c₁^2 + c₂^2 = 61/144` and `c₂ = 2/3 * c₁ + 1/12`, stated as equal to `{(1/2, 5/12)}`. -/
def P14Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 61 / 144 ∧ p.2 = 2 / 3 * p.1 + 1 / 12} =
    {(1 / 2, 5 / 12)}

/-- **bm-13901-14-answer** (BM 13901 problem 14, rev. i 5'-8'): the text's answer, first side 0;30 (= 1/2) and second
side 0;25 (= 5/12), satisfies the problem: `0;30^2 + 0;25^2 = 0;25 25` (0;15 + 0;10 25) and
`0;25 = 0;40 * 0;30 + 0;05` (0;20 + 0;05).

Transliteration: `... 30 ba-an-da-šu / [...] mi-it-har-tum iš-ti-a-at / [...] ⸢u₃⸣ 5 tu-ṣa-ab-ma /
[... mi-it-har]-⸢tum⸣ ša-ni-tum`. The factor 30 is preserved, as are "the first square-side", "and 5 you add" and
"the second square-side"; the side values themselves are lost and are Robson's restorations in her translation
("[You multiply 0;30 by 1 and] the first square-side is [0;30. You multiply 0;30 by 0;40 and] you sum [0;20] and
[0;05] and the second square-side [is 0;25]"). The conditions are those of the statement (o ii 44-45), whose 0;05
is restored. Reading: restored. -/
def P14Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + (5 / 12 : ℚ) ^ 2 = 61 / 144 ∧ (5 / 12 : ℚ) = 2 / 3 * (1 / 2) + 1 / 12

/-- **bm-13901-14-steps** (BM 13901 problem 14, obv. ii 46 - rev. i 8'): the procedure's intermediate values, each as
stated. Preserved signs are noted; everything else is Robson's restoration in her translation (the transliteration
marks the lost text only as `[...]`).

1. 0;05 and 0;05 combined is 0;00 25 (o ii 47: `5 u₃ ⸢5⸣ [tu-uš-ta-kal]`; the product is restored):
   `1/12 * 1/12 = 1/144`.
2. 0;00 25 taken from 0;25 25 leaves 0;25 (lost, restored): `61/144 - 1/144 = 5/12`.
3. 1 and 1 combined is 1 (lost, restored): `1 * 1 = 1`.
4. 0;40 and 0;40 combined is 0;26 40 (lost, restored): `2/3 * 2/3 = 4/9`.
5. 0;26 40 and 1 summed is 1;26 40 (lost, restored): `4/9 + 1 = 13/9`.
6. 1;26 40 times 0;25 is 0;36 06 40 (restored; `⸢36⸣.06.⸢40⸣` is preserved in r i 1'): `13/9 * 5/12 = 65/108`.
7. 0;05 times 0;40 is 0;03 20 (restored; the 20 of r i 2' is preserved): `1/12 * 2/3 = 1/18`.
8. 0;03 20 and 0;03 20 combined is 0;00 11 06 40 (restored): `1/18 * 1/18 = 1/324`.
9. 0;00 11 06 40 added to 0;36 06 40 is 0;36 17 46 40 (r i 1': `[...] a-na ⸢36⸣.06.⸢40⸣ [...]`; the sum is
   restored): `1/324 + 65/108 = 49/81`.
10. 0;36 17 46 40 squares 0;46 40, i.e. 0;46 40 is its square root (restored): `(7/9)^2 = 49/81 ∧ 0 ≤ 7/9`.
11. 0;03 20 taken from 0;46 40 leaves 0;43 20 (r i 2'-3': `[...] 20 ša tu-uš-ta-⸢ki⸣-[lu] / [...]-ma 43.20
    ta-la-pa-⸢at⸣`; 20 and 43.20 preserved, 0;46 40 restored): `7/9 - 1/18 = 13/18`.
12. The reciprocal of 1;26 40 cannot be solved (r i 4': `[IGI 1.26.40 u₂-la ip-pa]-⸢ṭa₂⸣-ar`; only the end of the
    verb survives, half-bracketed; "the reciprocal of 1;26 40" and the negation `u₂-la` are restored, and the
    number 1.⸢26.40⸣ survives later in the line): there are no natural numbers `k`, `m` with
    `13/9 * (k / 60^m) = 1`, i.e. 13/9 has no finite sexagesimal reciprocal.
13. What to put by 1;26 40 to give 0;43 20 is 0;30 (r i 4'-5': `mi-⸢nam⸣ a-na 1.⸢26.40⸣ [lu-uš-ku-un ša 43.20
    i]-⸢na⸣-di-nam 30 ba-an-da-šu`; 1.⸢26.40⸣ (partly half-bracketed) and 30 preserved, the 43.20 of this line
    restored, the same value preserved in r i 3'): `13/9 * 1/2 = 13/18`.
14. 0;30 times 1 is 0;30, the first side (r i 6'; lost, restored): `1/2 * 1 = 1/2`.
15. 0;30 times 0;40 is 0;20 (lost, restored): `1/2 * 2/3 = 1/3`.
16. 0;20 and 0;05 summed is 0;25, the second side (r i 7'-8': `[...] ⸢u₃⸣ 5 tu-ṣa-ab-ma / [... mi-it-har]-⸢tum⸣
    ša-ni-tum`; the 5 is preserved, 0;20 and 0;25 restored): `1/3 + 1/12 = 5/12`.

Reading: restored. -/
def P14Steps : Prop :=
  (1 / 12 : ℚ) * (1 / 12) = 1 / 144 ∧
  (61 / 144 : ℚ) - 1 / 144 = 5 / 12 ∧
  (1 : ℚ) * 1 = 1 ∧
  (2 / 3 : ℚ) * (2 / 3) = 4 / 9 ∧
  (4 / 9 : ℚ) + 1 = 13 / 9 ∧
  (13 / 9 : ℚ) * (5 / 12) = 65 / 108 ∧
  (1 / 12 : ℚ) * (2 / 3) = 1 / 18 ∧
  (1 / 18 : ℚ) * (1 / 18) = 1 / 324 ∧
  (1 / 324 : ℚ) + 65 / 108 = 49 / 81 ∧
  ((7 / 9 : ℚ) ^ 2 = 49 / 81 ∧ 0 ≤ (7 / 9 : ℚ)) ∧
  (7 / 9 : ℚ) - 1 / 18 = 13 / 18 ∧
  (¬ ∃ k m : ℕ, (13 / 9 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ∧
  (13 / 9 : ℚ) * (1 / 2) = 13 / 18 ∧
  (1 / 2 : ℚ) * 1 = 1 / 2 ∧
  (1 / 2 : ℚ) * (2 / 3) = 1 / 3 ∧
  (1 / 3 : ℚ) + 1 / 12 = 5 / 12

theorem P14Problem_true : P14Problem := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, h1, h2⟩
    have h3 : (2 * a - 1) * (26 * a + 15) = 0 := by
      linear_combination 36 * h1 - 36 * (b + 2 / 3 * a + 1 / 12) * h2
    rcases mul_eq_zero.mp h3 with h4 | h4
    · have ha' : a = 1 / 2 := by linarith
      refine ⟨ha', ?_⟩
      rw [h2, ha']
      norm_num
    · linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem P14Answer_true : P14Answer := by
  unfold P14Answer
  norm_num

/-- 1;26 40 = 13/9 has no finite sexagesimal reciprocal: `13/9 * (k / 60^m) = 1` gives `13 * k = 9 * 60^m`, so the
prime 13 would divide 9 or 60. -/
theorem P14Steps_reciprocal : ¬ ∃ k m : ℕ, (13 / 9 : ℚ) * ((k : ℚ) / 60 ^ m) = 1 := by
  rintro ⟨k, m, h⟩
  have h60 : (60 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (13 : ℚ) * k = 9 * 60 ^ m := by
    field_simp at h
    linarith
  have h2 : 13 * k = 9 * 60 ^ m := by exact_mod_cast h1
  have hp : Nat.Prime 13 := by norm_num
  have h3 : 13 ∣ 9 * 60 ^ m := ⟨k, h2.symm⟩
  rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
  · norm_num at h4
  · have h5 : 13 ∣ 60 := hp.dvd_of_dvd_pow h4
    norm_num at h5

theorem P14Steps_true : P14Steps := by
  unfold P14Steps
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, P14Steps_reciprocal, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-!
## Problem 15 (rev. i 9'-19')

Values used here: 0;28 05 = 337/720, 0;27 05 = 65/144, 1;48 20 = 65/36, 0;40 = 2/3, 0;30 = 1/2, 0;20 = 1/3,
0;26 40 = 4/9, 0;15 = 1/4, 0;06 40 = 1/9, 0;10 = 1/6.

Problem 15: "I summed [the areas of my four] square-sides and (it was) 0;28 05. [A square-side was two-thirds], a
half, a third of the (other) square-side(s)." Procedure: write down 1, 0;40, 0;30, 0;20; square them (1, 0;26 40,
0;15, 0;06 40); their sum is 1;48 20; the reciprocal of 1;48 20 cannot be solved; what to put by 1;48 20 to give
0;28 05? 0;15; 0;15 squares 0;30; the sides are 0;30 x 1 = 0;30, 0;30 x 0;40 = 0;20, 0;30 x 0;30 = 0;15 and
0;30 x 0;20 (the fourth side's value is not written).

The datum 0;28 05 (`28.05`) is preserved in the statement (rev. i 9'), unbracketed and without an error mark, in
both the transliteration and Robson's translation. The transliteration has `28.05` again in rev. i 15', where
Robson's translation writes 0;27 05 without comment (two readings of that line; see `P15Error2`). The text's answer
fits 0;27 05: 1;48 20 x 0;15 = 0;27 05. As stated, the problem's exact answer is c₁ = √(337/1300), which is
irrational, so there is no rational answer (`P15Problem`, and `P15ProblemReal` for the real solution).

The square of rev. i 13' is not an entry. The transliteration restores it as `[20 u₃ 30 tu-uš-ta-kal 6].⸢40`
(0;20 x 0;30 = 0;06 40, false), but everything before the half-preserved 40 is the editor's restoration, and her own
translation of the line restores "[You combine 0;20 and 0;20" (0;20 x 0;20 = 0;06 40, true). The wrong factor exists
only in the modern restoration, so it is no claim of the tablet.

Damage: much of every line is inside the editor's brackets; each docstring below says which formalized numbers are
restored. The edition's only footnote says that the suffix -E only separates consecutive numbers.

Emendation: rev. i 11' reads `1 ⸢u₃⸣ <<1.40>> 1 tu-uš-ta-kal 1`. Robson deletes the superfluous `1.40` (`<< >>`).
It makes no mathematical claim and is not formalized.
-/

/-- **bm-13901-15-problem** (BM 13901 problem 15, rev. i 9'-10'): find four squares whose areas sum to 0;28 05
(= 337/720), the other sides being two-thirds, a half and a third of the first side.

Transliteration: `[A.ŠA₃ er-be mi-it-ha]-ra-ti-ia ak-mur-ma 28.05 / [ši-ni-pa-a-at mi-ši]-il₅ ša-lu-uš-ti
mi-it-har;tim` ("I summed [the areas of my four] square-sides and (it was) 0;28 05. [A square-side was two-thirds],
a half, a third of the (other) square-side(s)."). Restored by the editor: "areas", "four" and "two-thirds"
(`[A.ŠA₃ er-be mi-it-ha]`, `[ši-ni-pa-a-at mi-ši]`). The datum `28.05` and "a half" and "a third" are preserved. The
coefficients 1, 0;40, 0;30, 0;20 are confirmed by the procedure (rev. i 11'). Reading: restored.

Formalized as the set of quadruples `(c₁, c₂, c₃, c₄)` of positive rationals with
`c₁^2 + c₂^2 + c₃^2 + c₄^2 = 337/720`, `c₂ = (2/3) c₁`, `c₃ = (1/2) c₁`, `c₄ = (1/3) c₁`. The conditions force
`c₁^2 = 337/1300`, and 337/1300 is not the square of a rational, so the set is empty: as stated, the problem
has no rational answer. Its unique real answer is `c₁ = √(337/1300)` (`P15ProblemReal`). -/
def P15Problem : Prop :=
  {p : ℚ × ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 337 / 720 ∧
    p.2.1 = 2 / 3 * p.1 ∧ p.2.2.1 = 1 / 2 * p.1 ∧ p.2.2.2 = 1 / 3 * p.1} = ∅

/-- Companion to `P15Problem` (not a separate entry): over the positive reals the same conditions have exactly one
solution, `c₁ = √(337/1300)`, `c₂ = (2/3) c₁`, `c₃ = (1/2) c₁`, `c₄ = (1/3) c₁`. -/
def P15ProblemReal : Prop :=
  {p : ℝ × ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 337 / 720 ∧
    p.2.1 = 2 / 3 * p.1 ∧ p.2.2.1 = 1 / 2 * p.1 ∧ p.2.2.2 = 1 / 3 * p.1} =
  {(√(337 / 1300), 2 / 3 * √(337 / 1300), 1 / 2 * √(337 / 1300), 1 / 3 * √(337 / 1300))}

/-- **bm-13901-15-answer** (BM 13901 problem 15, rev. i 16'-19'): the text's answer, first side 0;30 (= 1/2),
second 0;20 (= 1/3), third 0;15 (= 1/4) and fourth 0;30 x 0;20 (= 1/6), satisfies the problem:
`c₁^2 + c₂^2 + c₃^2 + c₄^2 = 0;28 05`, `c₂ = (2/3) c₁`, `c₃ = (1/2) c₁`, `c₄ = (1/3) c₁`.

Transliteration: `[15-E 30 IB₂.SI₈] 30 a-na 1 ta-na-ši-ma 30 mi-it-har-⸢tum⸣ iš-ti-a-at / [30 a-na 40
ta-na-ši-ma] 20 mi-it-har-tum ša-ni-tum / [30 a-na 30 ta-na-ši-ma] 15 mi-it-har-tum ša-lu-uš-tum / [30 a-na 20
ta-na-ši-ma] mi-it-har-tum re-bu-⸢tum⸣`. The sides 30, 20, 15 are preserved; the factors of the second to fourth
products are restored by the editor. No value is written for the fourth side: the text prescribes the product
0;30 x 0;20, which is formalized as that product, `(1/2) * (1/3)` (Robson's translation: 0;10). The datum
0;28 05 is preserved (rev. i 9'). Reading: restored.

False as the text reads: the ratios hold, but `1/4 + 1/9 + 1/16 + 1/36 = 65/144` (0;27 05), not `337/720`
(0;28 05); see `P15Answer_sum`. -/
def P15Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + (1 / 3 : ℚ) ^ 2 + (1 / 4 : ℚ) ^ 2 + ((1 / 2 : ℚ) * (1 / 3)) ^ 2 = 337 / 720 ∧
  (1 / 3 : ℚ) = 2 / 3 * (1 / 2) ∧
  (1 / 4 : ℚ) = 1 / 2 * (1 / 2) ∧
  (1 / 2 : ℚ) * (1 / 3) = 1 / 3 * (1 / 2)

/-- **bm-13901-15-steps** (BM 13901 problem 15, rev. i 11'-19'): the procedure's intermediate values, each as
stated.

1. 1 and 1 combined is 1 (rev. i 11': `1 ⸢u₃⸣ <<1.40>> 1 tu-uš-ta-kal 1`, preserved; the `<<1.40>>` is deleted by
   the editor and makes no claim): `1 * 1 = 1`.
2. 0;40 and 0;40 combined is 0;26 40 (rev. i 12': `[40 u₃ 40 tu-uš-ta-kal 26].40`; factors and 26 restored):
   `2/3 * 2/3 = 4/9`.
3. 0;30 and 0;30 combined is 0;15 (rev. i 12': `⸢30⸣ u₃ 30 tu-uš-ta-kal 15`; the first 30 half-bracketed):
   `1/2 * 1/2 = 1/4`.
4. 0;06 40 and 0;15 and 0;26 40 and 1 summed is 1;48 20 (rev. i 13'-14': `6].⸢40 u₃⸣ 15 u₃ 26.40 u₃ 1
   [ta-ka-mar-ma IGI 1.48].20`; the 6 and the 1.48 restored): `1/9 + 1/4 + 4/9 + 1 = 65/36`.
5. The reciprocal of 1;48 20 cannot be solved (rev. i 14': `[IGI 1.48].20-E u₂-la ip-pa-ṭa₂-ar`): there are no
   natural numbers `k`, `m` with `65/36 * (k / 60^m) = 1`, i.e. 1;48 20 has no finite sexagesimal reciprocal.
6. 0;15 squares 0;30, i.e. 0;30 is the square root of 0;15 (rev. i 16': `[15-E 30 IB₂.SI₈]`, wholly restored by
   the editor, required by the preserved side 30 that follows): `(1/2)^2 = 1/4 ∧ 0 ≤ 1/2`.
7. 0;30 times 1 is 0;30 (rev. i 16': `30 a-na 1 ta-na-ši-ma 30`, preserved): `1/2 * 1 = 1/2`.
8. 0;30 times 0;40 is 0;20 (rev. i 17': `[30 a-na 40 ta-na-ši-ma] 20`; factors restored): `1/2 * 2/3 = 1/3`.
9. 0;30 times 0;30 is 0;15 (rev. i 18': `[30 a-na 30 ta-na-ši-ma] 15`; factors restored): `1/2 * 1/2 = 1/4`.

Left out: the square of rev. i 13', the quotient "1;48 20 x 0;15 = 0;28 05" (rev. i 15'-16', entry error-2,
`P15Error2`), and the fourth product 0;30 x 0;20 (rev. i 19'), whose result is not written. The square of rev. i 13'
survives only as the half-preserved `40` of its product 0;06 40; the transliteration restores the rest as
`[20 u₃ 30 tu-uš-ta-kal 6].⸢40` (0;20 x 0;30 = 0;06 40, false), while the same edition's translation restores
"[You combine 0;20 and 0;20" (true), as the pattern of the procedure requires. The wrong factor 30 exists only inside
the editor's restoration, so it is no claim of the tablet and not an entry; the restored square itself is not
formalized here either, because its factors are wholly restored.

Reading: as-written, the label SCHEMA requires for an entry with an emendation. The emendation is Robson's deletion of
the stray `<<1.40>>` in rev. i 11'; step 1 reads past that number, which makes no claim, so the deletion changes no
formalized value. The label does not show that steps 2, 4, 6, 8 and 9 rest partly or wholly on the editor's
restorations (SCHEMA has no value for an entry that is both emended and restored). -/
def P15Steps : Prop :=
  (1 : ℚ) * 1 = 1 ∧
  (2 / 3 : ℚ) * (2 / 3) = 4 / 9 ∧
  (1 / 2 : ℚ) * (1 / 2) = 1 / 4 ∧
  (1 / 9 : ℚ) + 1 / 4 + 4 / 9 + 1 = 65 / 36 ∧
  (¬ ∃ k m : ℕ, (65 / 36 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ∧
  ((1 / 2 : ℚ) ^ 2 = 1 / 4 ∧ 0 ≤ (1 / 2 : ℚ)) ∧
  (1 / 2 : ℚ) * 1 = 1 / 2 ∧
  (1 / 2 : ℚ) * (2 / 3) = 1 / 3 ∧
  (1 / 2 : ℚ) * (1 / 2) = 1 / 4

/-- **bm-13901-15-error-2** (BM 13901 problem 15, rev. i 14'-16'): "What should I put by 1;48 20 that will give me
0;28 05? 0;15", i.e. `1;48 20 x 0;15 = 0;28 05`, `65/36 * 1/4 = 337/720`.

Transliteration: `[ta-ka-mar-ma IGI 1.48].20-E u₂-la ip-pa-ṭa₂-ar / [mi-nam a-na 1.48.20] lu-uš-⸢ku⸣-un ša 28.05
i-⸢na-di⸣-nam / [15-E 30 IB₂.SI₈] ...`. The `28.05` is preserved (as in the statement, rev. i 9'). The
multiplicand 1.48.20 of rev. i 15' and the quotient 15 of rev. i 16' are restored by the editor; 1;48 20 is the
sum of rev. i 13'-14' (its `.20` preserved), and 0;15 is required by the preserved side 0;30. Reading: restored.

False: `65/36 * 1/4 = 65/144` (0;27 05), not `337/720` (0;28 05).

Two readings of rev. i 15'. (a) The transliteration has `28.05`, unbracketed and unmarked, the same number as the
statement (rev. i 9'): the scribe asks for 0;28 05 and answers 0;15, which is false, and this entry formalizes that
reading. (b) Robson's translation of the same line has "that will give me 0;27 05", without marking a correction
(elsewhere on this tablet she marks the tablet's errors with « » < >): on that reading the line states the true
1;48 20 x 0;15 = 0;27 05, and the 28.05 of rev. i 15' is a typing slip of the transliteration, carried over from
rev. i 9'. The statement's 0;28 05 is the same in both renderings, which makes a scribal repeat plausible but does
not settle rev. i 15'. No other edition of the line was consulted, so where the error arose is unknown. -/
def P15Error2 : Prop :=
  (65 / 36 : ℚ) * (1 / 4) = 337 / 720

theorem P15Problem_true : P15Problem := by
  unfold P15Problem
  ext ⟨a, b, c, d⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, -, -, hs, rfl, rfl, rfl⟩
  have h1 : (337 / 1300 : ℚ) = a * a := by linear_combination (-36 / 65 : ℚ) * hs
  have hns : ¬ IsSquare (337 / 1300 : ℚ) := by norm_num
  exact hns ⟨a, h1⟩

/-- The first side of the problem as stated, `√(337/1300)`, is irrational. -/
theorem P15Problem_side_irrational : Irrational (√(337 / 1300 : ℝ)) := by
  have h : ((337 / 1300 : ℚ) : ℝ) = 337 / 1300 := by norm_num
  rw [← h, irrational_sqrt_ratCast_iff]
  norm_num

theorem P15ProblemReal_true : P15ProblemReal := by
  unfold P15ProblemReal
  have hs : (0 : ℝ) ≤ 337 / 1300 := by norm_num
  have hpos : (0 : ℝ) < √(337 / 1300) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √(337 / 1300 : ℝ) ^ 2 = 337 / 1300 := Real.sq_sqrt hs
  ext ⟨a, b, c, d⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, -, -, -, hsum, rfl, rfl, rfl⟩
    have h1 : a ^ 2 = 337 / 1300 := by linear_combination (36 / 65 : ℝ) * hsum
    have h2 : a = √(337 / 1300) := by
      rw [← h1, Real.sqrt_sq ha.le]
    subst h2
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨hpos, by positivity, by positivity, by positivity, ?_, rfl, rfl, rfl⟩
    linear_combination (65 / 36 : ℝ) * hsq

/-- The text's answer gives the sum of areas 0;27 05 (= 65/144), not the stated 0;28 05. -/
theorem P15Answer_sum :
    (1 / 2 : ℚ) ^ 2 + (1 / 3 : ℚ) ^ 2 + (1 / 4 : ℚ) ^ 2 + ((1 / 2 : ℚ) * (1 / 3)) ^ 2 = 65 / 144 := by
  norm_num

theorem P15Answer_false : ¬ P15Answer := by
  unfold P15Answer
  rintro ⟨h, -⟩
  norm_num at h

/-- 1;48 20 = 65/36 has no finite sexagesimal reciprocal: `65 * k = 36 * 60 ^ m` would make the prime 13 divide
`36 * 60 ^ m`, hence 36 or 60. -/
theorem P15Steps_reciprocal : ¬ ∃ k m : ℕ, (65 / 36 : ℚ) * ((k : ℚ) / 60 ^ m) = 1 := by
  rintro ⟨k, m, h⟩
  have h60 : (60 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (65 : ℚ) * k = 36 * 60 ^ m := by
    field_simp at h
    linarith
  have h2 : 65 * k = 36 * 60 ^ m := by exact_mod_cast h1
  have hp : Nat.Prime 13 := by norm_num
  have h3 : 13 ∣ 36 * 60 ^ m := ⟨5 * k, by rw [← h2]; ring⟩
  rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
  · norm_num at h4
  · have h5 : 13 ∣ 60 := hp.dvd_of_dvd_pow h4
    norm_num at h5

theorem P15Steps_true : P15Steps := by
  unfold P15Steps
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, P15Steps_reciprocal, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- The correct product: 1;48 20 x 0;15 = 0;27 05. -/
theorem P15Error2_correct : (65 / 36 : ℚ) * (1 / 4) = 65 / 144 := by
  norm_num

theorem P15Error2_false : ¬ P15Error2 := by
  unfold P15Error2
  norm_num

/-!
## Problem 16 (rev. i 20'-25')

Problem 16 (rev. i 20'-25' in the ORACC numbering; Brunke, after Neugebauer, numbers these lines rev. i 23-28),
transliteration as the ORACC edition prints it:

    r i 20'. [ša-lu-uš-ti mi-it-har]-tim ŠA₃-BA A.ŠA₃ as-su₂-⸢uh⸣-ma 5
    r i 21'. [1 wa-ṣi-tim ta-la-pa-at] ša-lu-uš-ti 1 wa-ṣi-tim 20
    r i 22'. [ba-ma-at 1] ⸢te⸣-he-pe 30 a-na 30 ta-na-ši-ma 10
    r i 23'. [10 u₃ 10 tu-uš]-⸢ta⸣-kal 1.40 a-na 5 tu-ṣa-ab-ma
    r i 24'. [6.40-E 20 IB₂.SI₈] 10 ša tu-uš-ta-ki-lu a-na 20 tu-ṣa-ab-ma
    r i 25'. [30] mi-it-har-tum

Robson's translation: "I took away [a third of the square-side] from inside the area and (it was) 0;05. [You put
down 1, the projection.] A third of 1, the projection is 0;20. You break off [half of 1, the projection]. You
multiply 0;30 by 0;20 and (it is) 0;10. [You] combine [0;10 and 0;10]. You add 0;01 40 to 0;05 and [0;06 40 squares
0;20]. You add 0;10 that you combined to 0;20 and the square-side is 0;30."

Square brackets mark the editor's restorations of lost signs, half brackets ⸢ ⸣ damaged signs read by the editor.
Restored here: "a third of the square-side" in the statement, "you put down 1, the projection", the halving of 1,
the factors 0;10 and 0;10, the sum 0;06 40 and its root 0;20, and the final 0;30. Those restorations are formalized
(reading: restored).

The product of rev. i 22'. The ORACC transliteration prints `30 a-na 30 ta-na-ši-ma 10` ("you raise 0;30 to 0;30:
0;10"), with the second 30 unbracketed and unmarked. That is a typing slip of the digital transliteration, not the
tablet's reading (Robson's own translation and Brunke's transliteration both have 0;30 by 0;20; see `P16Steps`). The
tablet states 0;30 x 0;20 = 0;10, which is true and is step 3 of `P16Steps`; the slip 0;30 x 0;30 = 0;10 is not a
claim of the tablet and is not an entry.
-/

/-- **bm-13901-16-problem** (BM 13901 problem 16, rev. i 20'): find the side of a square whose area, less a third of
its side, is 0;05 (= 1/12).

Transliteration: `[ša-lu-uš-ti mi-it-har]-tim ŠA₃-BA A.ŠA₃ as-su₂-⸢uh⸣-ma 5` ("I took away [a third of the
square-side] from inside the area and (it was) 0;05"). "A third of the square-side" (`[ša-lu-uš-ti mi-it-har]-tim`)
is restored by the editor except for the final `-tim`, and the verb `as-su₂-⸢uh⸣` is partly damaged; the third is
confirmed by the preserved procedure (rev. i 21', `ša-lu-uš-ti 1 wa-ṣi-tim 20`, a third of 1 is 0;20). The number
5 (0;05) is preserved. Reading: restored.

Formalized as the set of positive rationals `s` with `s^2 - s/3 = 1/12`, stated as equal to `{1/2}` (the text's
answer 0;30; the other root, -1/6, is not positive). -/
def P16Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - s / 3 = 1 / 12} = {1 / 2}

/-- **bm-13901-16-answer** (BM 13901 problem 16, rev. i 24'-25'): the text's answer, side 0;30 (= 1/2), satisfies
the problem: `0;30^2 - 0;30/3 = 0;05` (0;15 - 0;10 = 0;05).

Transliteration: `[6.40-E 20 IB₂.SI₈] 10 ša tu-uš-ta-ki-lu a-na 20 tu-ṣa-ab-ma / [30] mi-it-har-tum` ("You add 0;10
that you combined to 0;20 and the square-side is 0;30"). The answer number `[30]` is restored by the editor; "the
square-side" is preserved. The condition is the statement's (rev. i 20'), whose "a third of the square-side" is also
restored. Reading: restored. -/
def P16Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 - (1 / 2 : ℚ) / 3 = 1 / 12

/-- **bm-13901-16-steps** (BM 13901 problem 16, rev. i 21'-25'): the procedure's intermediate values, each as
stated.

1. A third of 1, the projection, is 0;20 (rev. i 21': `ša-lu-uš-ti 1 wa-ṣi-tim 20`, preserved; "you put down 1, the
   projection" before it is restored): `1/3 * 1 = 1/3`.
2. Half of 1 is 0;30 (rev. i 22': `[ba-ma-at 1] ⸢te⸣-he-pe 30`; "half of 1" restored, the first sign of the verb
   half-bracketed, 30 preserved): `1/2 * 1 = 1/2`.
3. 0;30 times 0;20 is 0;10 (rev. i 22': `30 a-na 20 ta-na-ši-ma 10` in Brunke's transliteration; the ORACC
   transliteration prints `30 a-na 30`, a typing slip for the tablet's 20, see below; Robson: "You multiply 0;30 by
   0;20 and (it is) 0;10"; all three numbers unbracketed): `1/2 * 1/3 = 1/6`.
4. 0;10 and 0;10 combined is 0;01 40 (rev. i 23': `[10 u₃ 10 tu-uš]-⸢ta⸣-kal 1.40`; the factors are restored, the
   product 1.40 preserved): `1/6 * 1/6 = 1/36`.
5. 0;01 40 added to 0;05 is 0;06 40 (rev. i 23'-24': `1.40 a-na 5 tu-ṣa-ab-ma / [6.40-E ...]`; the addends are
   preserved, the sum 6.40 restored): `1/36 + 1/12 = 1/9`.
6. 0;06 40 squares 0;20, i.e. 0;20 is its square root (rev. i 24': `[6.40-E 20 IB₂.SI₈]`, all restored; the 20 is
   preserved later in the line): `(1/3)^2 = 1/9 ∧ 0 ≤ 1/3`.
7. 0;10 added to 0;20 is 0;30, the side (rev. i 24'-25': `10 ša tu-uš-ta-ki-lu a-na 20 tu-ṣa-ab-ma / [30]
   mi-it-har-tum`; 10 and 20 preserved, the result 30 restored): `1/6 + 1/3 = 1/2`.

The second factor of step 3. The ORACC transliteration of rev. i 22' prints `30 a-na 30 ta-na-ši-ma 10`, with the
second 30 unbracketed and unmarked, which would make the product false (0;30 x 0;30 = 0;15). The tablet's reading is
20: Robson's translation of the same line reads "You multiply 0;30 by 0;20 and (it is) 0;10", without the « » < >
marks she uses for the tablet's errors; H. Brunke, "On Systems of the Second Degree - Some Thoughts (and a Lot of
Pictures)", Cuneiform Digital Library Preprints 21.0 (2021), App. B.2.2, p. 97, transliterating problem 16 "after
Neugebauer (1937, 4)", reads `30 a-na 20 ta-na-ši-ma 10` in this line (his line 25), and every other number of the
problem in his copy matches the ORACC edition; 0;20 is the "third of 1" of step 1; and the procedure needs half the
coefficient of the side, 0;30 x 0;20 = 0;10, the stated result that the later steps use. So the second 30 is a typing
slip of the digital transliteration, and the tablet's 20 is formalized. This is a correction of the transliteration
back to the tablet's reading, not an emendation of the tablet.

Reading: restored. -/
def P16Steps : Prop :=
  (1 / 3 : ℚ) * 1 = 1 / 3 ∧
  (1 / 2 : ℚ) * 1 = 1 / 2 ∧
  (1 / 2 : ℚ) * (1 / 3) = 1 / 6 ∧
  (1 / 6 : ℚ) * (1 / 6) = 1 / 36 ∧
  (1 / 36 : ℚ) + 1 / 12 = 1 / 9 ∧
  ((1 / 3 : ℚ) ^ 2 = 1 / 9 ∧ 0 ≤ (1 / 3 : ℚ)) ∧
  (1 / 6 : ℚ) + 1 / 3 = 1 / 2

theorem P16Problem_true : P16Problem := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (2 * s - 1) * (6 * s + 1) = 0 := by linear_combination 12 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · rintro rfl
    norm_num

theorem P16Answer_true : P16Answer := by
  unfold P16Answer
  norm_num

theorem P16Steps_true : P16Steps := by
  unfold P16Steps
  norm_num

/-!
## Problems 17 and 18 (rev. i 26'-46')

Problem 17 (rev. i 26'-35'), transliteration:

    r i 26'. [A.ŠA₃ ša]-la-aš ⸢mi-it-ha-ra⸣-ti-ia ak-mur-ma 10.⸢12.45⸣
    r i 27'. ⸢mi-it-har-tum⸣ [...]-a-at mi-it-har-⸢tim⸣
    r i 28'. ⸢49⸣ u₃ 7 ⸢u₃⸣ 1 ta-la-pa-at 49 u₃ ⸢49⸣ [tu-uš]-ta-kal 40.01
    r i 29'. 7 u₃ 7 tu-uš-ta-kal 49-E 1 u₃ 1 ⸢tu-uš⸣-ta-kal 1
    r i 30'. 40.01 u₃ 49 u₃ 1 ta-ka-mar-ma 40.⸢51⸣ IGI 40.51
    r i 31'. u₂-la ip-pa-ṭa₂-ar mi-nam a-⸢na⸣ 40.[51] lu-uš-ku-un
    r i 32'. ša 10.12.45 i-na-di-nam ba-an-da-šu 15-E 30 IB₂.SI₈
    r i 33'. 30 a-na 49 ta-na-ši-ma 24.30 mi-it-har-tum iš-ti-a-at
    r i 34'. 30 a-na 7 ta-na-ši-ma 3.30 mi-it-har-tum ša-ni-tum
    r i 35'. 30 a-na 1 ta-na-ši-ma 30 mi-it-har-tum ša-lu-uš-tum

Problem 18 (rev. i 36'-46'), transliteration:

    r i 36'. A.ŠA₃ ⸢ša-la⸣-aš mi-it-ha-ra-ti-ia ak-mur-ma 23.20
    r i 37'. mi-it-har-tum UGU mi-it-har-tim 10 i-te-er
    r i 38'. 10 ša i-te-ru a-na 1 ta-na-ši 10 a-na 2 ta-na-ši 20 u₃ 20 <tu-uš-ta-kal>
    r i 39'. 6.40-E 10 u₃ 10 tu-uš-ta-kal 1.40 a-na 6.40 tu-ṣa-ab 8.20
    r i 40'. ŠA₃-BA 23.20 ta-na-sa₃-ah-ma 15 a-na 3 mi-it-ha-ra-[ti-im]
    r i 41'. ta-na-ši 45 ta-la-pa-at 10 u₃ 20 ta-ka-mar-ma
    r i 42'. 30 u₃ 30 tu-uš-ta-kal 15 a-na 45 tu-ṣa-ab-ma
    r i 43'. 1-E 1 IB₂.SI₈ 30 ša tu-uš-ta-ki-lu ta-na-sa-ah-ma 30 ta-la-pa-at
    r i 44'. IGI 3 mi-it-ha-ra-ti 20 a-na 30 ta-na-ši 10 mi-it-har-tum
    r i 45'. 10 a-na 10 tu-ṣa-ab-ma 20 mi-it-har-tum KI.2 10 a-na 20
    r i 46'. tu-ṣa-ab-ma 30 mi-it-har-tum KI.3

Square brackets mark the editor's restorations of lost signs, half brackets ⸢ ⸣ damaged signs read by the editor, and
angle brackets < > a word the scribe omitted that the editor supplies. Restorations are formalized (reading:
restored); the supplied verb in rev. i 38' is an emendation and is recorded, not formalized (that entry's reading is
as-written).

Every value the text states in these two problems is correct; there is no scribal error here. (Robson's translation
of rev. i 30' says "You sum 10 01 and 49 and 1"; the transliteration and the edition's web page read 40.01, so the
"10 01" is a slip of the translation only.)
-/

/-- **bm-13901-17-problem** (BM 13901 problem 17, rev. i 26'-27'): find three squares whose areas sum to 10,12;45
(= 2451/4), each side a seventh of the one before.

Transliteration: `[A.ŠA₃ ša]-la-aš ⸢mi-it-ha-ra⸣-ti-ia ak-mur-ma 10.⸢12.45⸣ / ⸢mi-it-har-tum⸣ [...]-a-at
mi-it-har-⸢tim⸣` ("I summed [the areas of] my three square-sides and (it was) 10 12;45. A square-side was a seventh
of the (other) square-side."). Restored by the editor: `[A.ŠA₃ ša]` ("the areas of", the first part of "three"); the
ratio word, of which only `-a-at` survives (`[...]-a-at`), which Robson translates "a seventh". Half-bracketed
(damaged, read by the editor): `mi-it-ha-ra`, `12.45`, `mi-it-har-tum`, `-tim`. The total 10.12.45 is preserved in
full in the procedure (rev. i 32'), and the ratio is confirmed by the procedure's preserved model sides 49, 7, 1 (rev.
i 28') and its answers 24;30, 3;30, 0;30 (rev. i 33'-35'), which fix the chain `c₂ = c₁/7`, `c₃ = c₂/7`. Reading:
restored.

Formalized as the set of triples `(c₁, c₂, c₃)` of positive rationals with `c₁^2 + c₂^2 + c₃^2 = 2451/4`,
`c₂ = c₁/7` and `c₃ = c₂/7`, stated as equal to `{(49/2, 7/2, 1/2)}` (the text's answer 24;30, 3;30, 0;30; the only
other solution of the equations, the negated triple, is not positive). -/
def P17Problem : Prop :=
  {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2451 / 4 ∧ p.2.1 = p.1 / 7 ∧ p.2.2 = p.2.1 / 7} =
    {(49 / 2, 7 / 2, 1 / 2)}

/-- **bm-13901-17-answer** (BM 13901 problem 17, rev. i 33'-35'): the text's answer, sides 24;30 (= 49/2), 3;30
(= 7/2) and 0;30 (= 1/2), satisfies the problem: `24;30^2 + 3;30^2 + 0;30^2 = 10,12;45` (10,00;15 + 12;15 + 0;15)
and each side is a seventh of the one before.

Transliteration: `30 a-na 49 ta-na-ši-ma 24.30 mi-it-har-tum iš-ti-a-at / 30 a-na 7 ta-na-ši-ma 3.30 mi-it-har-tum
ša-ni-tum / 30 a-na 1 ta-na-ši-ma 30 mi-it-har-tum ša-lu-uš-tum` ("You multiply 0;30 by 49 and the first square-side
is 24;30. You multiply 0;30 by 7 and the second square-side is 3;30. You multiply 0;30 by 1 and the third square-side
is 0;30."). The answer lines are fully preserved. The conditions checked are the statement's (rev. i 26'-27'), whose
ratio word "a seventh" (`[...]-a-at`) is restored by the editor and whose total is partly half-bracketed (preserved in
full in rev. i 32'). Reading: restored. -/
def P17Answer : Prop :=
  (49 / 2 : ℚ) ^ 2 + (7 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 2 = 2451 / 4 ∧
  (7 / 2 : ℚ) = (49 / 2) / 7 ∧ (1 / 2 : ℚ) = (7 / 2) / 7

/-- **bm-13901-17-steps** (BM 13901 problem 17, rev. i 28'-35'): the procedure's intermediate values, each as stated.

1. 49 and 49 combined is 40,01 (rev. i 28': `49 u₃ ⸢49⸣ [tu-uš]-ta-kal 40.01`; the second 49 half-bracketed, the
   start of the verb restored, the product preserved): `49 * 49 = 2401`.
2. 7 and 7 combined is 49 (rev. i 29': `7 u₃ 7 tu-uš-ta-kal 49`, preserved): `7 * 7 = 49`.
3. 1 and 1 combined is 1 (rev. i 29': `1 u₃ 1 ⸢tu-uš⸣-ta-kal 1`; part of the verb half-bracketed): `1 * 1 = 1`.
4. 40,01 and 49 and 1 summed is 40,51 (rev. i 30': `40.01 u₃ 49 u₃ 1 ta-ka-mar-ma 40.⸢51⸣`; the 51 half-bracketed,
   and preserved in the following `IGI 40.51`): `2401 + 49 + 1 = 2451`. (Robson's translation has "10 01" for the
   first addend; the transliteration reads 40.01.)
5. The reciprocal of 40,51 cannot be solved (rev. i 30'-31': `IGI 40.51 / u₂-la ip-pa-ṭa₂-ar`, preserved): there are
   no natural numbers `k`, `m` with `2451 * (k / 60^m) = 1`, i.e. 2451 has no finite sexagesimal reciprocal.
6. What to put by 40,51 to give 10,12;45 is 0;15 (rev. i 31'-32': `mi-nam a-⸢na⸣ 40.[51] lu-uš-ku-un / ša 10.12.45
   i-na-di-nam ba-an-da-šu 15`; the 51 of 40.51 restored here, preserved in rev. i 30'; Robson translates
   `ba-an-da-šu 15` "its half is 0;15", but the stated value is the answer to the question, the factor 0;15):
   `2451 * 1/4 = 2451/4`.
7. 0;15 squares 0;30, i.e. 0;30 is its square root (rev. i 32': `15-E 30 IB₂.SI₈`, preserved):
   `(1/2)^2 = 1/4 ∧ 0 ≤ 1/2`.
8. 0;30 times 49 is 24;30 (rev. i 33', preserved): `1/2 * 49 = 49/2`.
9. 0;30 times 7 is 3;30 (rev. i 34', preserved): `1/2 * 7 = 7/2`.
10. 0;30 times 1 is 0;30 (rev. i 35', preserved): `1/2 * 1 = 1/2`.

"You write down 49 and 7 and 1" (rev. i 28', the first 49 and the second `u₃` half-bracketed) states no relation
and is left out. Reading: restored. -/
def P17Steps : Prop :=
  (49 : ℚ) * 49 = 2401 ∧
  (7 : ℚ) * 7 = 49 ∧
  (1 : ℚ) * 1 = 1 ∧
  (2401 : ℚ) + 49 + 1 = 2451 ∧
  (¬ ∃ k m : ℕ, (2451 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ∧
  (2451 : ℚ) * (1 / 4) = 2451 / 4 ∧
  ((1 / 2 : ℚ) ^ 2 = 1 / 4 ∧ 0 ≤ (1 / 2 : ℚ)) ∧
  (1 / 2 : ℚ) * 49 = 49 / 2 ∧
  (1 / 2 : ℚ) * 7 = 7 / 2 ∧
  (1 / 2 : ℚ) * 1 = 1 / 2

/-- **bm-13901-18-problem** (BM 13901 problem 18, rev. i 36'-37'): find three squares whose areas sum to 0;23 20
(= 7/18), each side exceeding the one before by 0;10 (= 1/6).

Transliteration: `A.ŠA₃ ⸢ša-la⸣-aš mi-it-ha-ra-ti-ia ak-mur-ma 23.20 / mi-it-har-tum UGU mi-it-har-tim 10 i-te-er`
("I summed the areas of my three square-sides and (it was) 0;23 20. A square-side exceeds the (other) square-side by
0;10."). The `ša-la` of `ša-la-aš` ("three") is half-bracketed (damaged, read by the editor); the three is confirmed
by the preserved procedure (`3 mi-it-ha-ra-[ti-im]` rev. i 40', `IGI 3 mi-it-ha-ra-ti` rev. i 44', `KI.3` rev. i
46'). The numbers 23.20 and 10 are preserved. Reading: restored.

The procedure (0;10 times 1 and times 2, rev. i 38'; second side = first + 0;10, third = second + 0;10, rev. i
45'-46') fixes the sides as a chain with common excess 0;10. Formalized as the set of triples `(c₁, c₂, c₃)` of
positive rationals with `c₁^2 + c₂^2 + c₃^2 = 7/18`, `c₂ = c₁ + 1/6` and `c₃ = c₂ + 1/6`, stated as equal to
`{(1/6, 1/3, 1/2)}` (the text's answer 0;10, 0;20, 0;30; the other root, `c₁ = -1/2`, is not positive). -/
def P18Problem : Prop :=
  {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 7 / 18 ∧ p.2.1 = p.1 + 1 / 6 ∧ p.2.2 = p.2.1 + 1 / 6} =
    {(1 / 6, 1 / 3, 1 / 2)}

/-- **bm-13901-18-answer** (BM 13901 problem 18, rev. i 44'-46'): the text's answer, sides 0;10 (= 1/6), 0;20
(= 1/3) and 0;30 (= 1/2), satisfies the problem: `0;10^2 + 0;20^2 + 0;30^2 = 0;23 20` (0;01 40 + 0;06 40 + 0;15)
and each side exceeds the one before by 0;10.

Transliteration: `IGI 3 mi-it-ha-ra-ti 20 a-na 30 ta-na-ši 10 mi-it-har-tum / 10 a-na 10 tu-ṣa-ab-ma 20
mi-it-har-tum KI.2 10 a-na 20 / tu-ṣa-ab-ma 30 mi-it-har-tum KI.3` ("... The square-side is 0;10. You add 0;10 to 0;10
and the second square-side is 0;20. You add 0;10 to 0;20, then the third square-side is 0;30."). The answer lines are
fully preserved. The conditions checked are the statement's (rev. i 36'-37'), whose "three" (`⸢ša-la⸣-aš`) is
half-bracketed. Reading: restored. -/
def P18Answer : Prop :=
  (1 / 6 : ℚ) ^ 2 + (1 / 3 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 2 = 7 / 18 ∧
  (1 / 3 : ℚ) = 1 / 6 + 1 / 6 ∧ (1 / 2 : ℚ) = 1 / 3 + 1 / 6

/-- **bm-13901-18-steps** (BM 13901 problem 18, rev. i 38'-46'): the procedure's intermediate values, each as stated.

1. The 0;10 which exceeds, times 1, is 0;10 (rev. i 38': `10 ša i-te-ru a-na 1 ta-na-ši 10`): `1/6 * 1 = 1/6`.
   The 10 after `ta-na-ši` stands where the text writes a result, as the 20 of the next clause does (step 2) and the
   10 of `20 a-na 30 ta-na-ši 10` (step 14); each is also the next clause's operand. This 0;10, the excess of the
   second side over the first, is squared in step 4 and summed with step 2's 0;20 in step 8.
2. 0;10 times 2 is 0;20 (rev. i 38': `10 a-na 2 ta-na-ši 20`): `1/6 * 2 = 1/3`.
3. 0;20 and 0;20: 0;06 40 (rev. i 38'-39': `20 u₃ 20 <tu-uš-ta-kal> / 6.40`). The scribe omits the verb; Robson
   supplies `<tu-uš-ta-kal>` ("you combine"), an emendation that is not formalized. As written, the text pairs 0;20
   and 0;20 with the result 0;06 40 and names no operation; the pairing `X u₃ Y` alone does not fix one, since the
   text also uses it for sums (`40.01 u₃ 49 u₃ 1 ta-ka-mar-ma`, rev. i 30'; `10 u₃ 20 ta-ka-mar-ma`, rev. i 41').
   The written result fixes it: 0;20 × 0;20 = 0;06 40, while 0;20 + 0;20 would be 0;40; and the next clause,
   `10 u₃ 10 tu-uš-ta-kal 1.40`, squares the other excess in the same way. The stated relation is the product:
   `1/3 * 1/3 = 1/9`.
4. 0;10 and 0;10 combined is 0;01 40 (rev. i 39'): `1/6 * 1/6 = 1/36`.
5. 0;01 40 added to 0;06 40 is 0;08 20 (rev. i 39'): `1/36 + 1/9 = 5/36`.
6. 0;08 20 taken away from 0;23 20 leaves 0;15 (rev. i 40': `ŠA₃-BA 23.20 ta-na-sa₃-ah-ma 15`):
   `7/18 - 5/36 = 1/4`.
7. 0;15 times 3, the square-sides, is 0;45 (rev. i 40'-41': `15 a-na 3 mi-it-ha-ra-[ti-im] / ta-na-ši 45
   ta-la-pa-at`; only the ending of the word "square-sides" is restored, the numbers are preserved): `1/4 * 3 = 3/4`.
8. 0;10 and 0;20 summed is 0;30 (rev. i 41'-42': `10 u₃ 20 ta-ka-mar-ma / 30`): `1/6 + 1/3 = 1/2`.
9. 0;30 and 0;30 combined is 0;15 (rev. i 42': `30 u₃ 30 tu-uš-ta-kal 15`): `1/2 * 1/2 = 1/4`.
10. 0;15 added to 0;45 is 1 (rev. i 42'-43': `15 a-na 45 tu-ṣa-ab-ma / 1`): `1/4 + 3/4 = 1`.
11. 1 squares 1, i.e. 1 is its square root (rev. i 43': `1-E 1 IB₂.SI₈`): `1^2 = 1 ∧ 0 ≤ 1`.
12. Taking away the 0;30 that you combined (from 1) leaves 0;30 (rev. i 43': `30 ša tu-uš-ta-ki-lu ta-na-sa-ah-ma 30
    ta-la-pa-at`): `1 - 1/2 = 1/2`.
13. The reciprocal of 3 is 0;20 (rev. i 44': `IGI 3 mi-it-ha-ra-ti 20`): `3 * 1/3 = 1`.
14. 0;20 times 0;30 is 0;10, the (first) side (rev. i 44': `20 a-na 30 ta-na-ši 10 mi-it-har-tum`):
    `1/3 * 1/2 = 1/6`.
15. 0;10 added to 0;10 is 0;20, the second side (rev. i 45'): `1/6 + 1/6 = 1/3`.
16. 0;10 added to 0;20 is 0;30, the third side (rev. i 45'-46'): `1/6 + 1/3 = 1/2`.

Robson's translation renders the 10 of `a-na 1 ta-na-ši 10` and the 20 of `a-na 2 ta-na-ši 20` only as the next
operands ("You multiply the 0;10 which exceeds by 1. You multiply 0;10 by 2."); the transliteration writes each in a
result's place, so both multiplications are recorded with their results (steps 1 and 2). All numbers in these lines
are preserved; the only marks are the restored ending `[ti-im]` (rev. i 40') and the supplied verb (rev. i 38').
Reading: as-written. -/
def P18Steps : Prop :=
  (1 / 6 : ℚ) * 1 = 1 / 6 ∧
  (1 / 6 : ℚ) * 2 = 1 / 3 ∧
  (1 / 3 : ℚ) * (1 / 3) = 1 / 9 ∧
  (1 / 6 : ℚ) * (1 / 6) = 1 / 36 ∧
  (1 / 36 : ℚ) + 1 / 9 = 5 / 36 ∧
  (7 / 18 : ℚ) - 5 / 36 = 1 / 4 ∧
  (1 / 4 : ℚ) * 3 = 3 / 4 ∧
  (1 / 6 : ℚ) + 1 / 3 = 1 / 2 ∧
  (1 / 2 : ℚ) * (1 / 2) = 1 / 4 ∧
  (1 / 4 : ℚ) + 3 / 4 = 1 ∧
  ((1 : ℚ) ^ 2 = 1 ∧ 0 ≤ (1 : ℚ)) ∧
  (1 : ℚ) - 1 / 2 = 1 / 2 ∧
  (3 : ℚ) * (1 / 3) = 1 ∧
  (1 / 3 : ℚ) * (1 / 2) = 1 / 6 ∧
  (1 / 6 : ℚ) + 1 / 6 = 1 / 3 ∧
  (1 / 6 : ℚ) + 1 / 3 = 1 / 2

theorem P17Problem_true : P17Problem := by
  unfold P17Problem
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, -, -, h, rfl, rfl⟩
    have h2 : (a - 49 / 2) * (a + 49 / 2) = 0 := by linear_combination (2401 / 2451 : ℚ) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have ha' : a = 49 / 2 := by linarith
      subst ha'
      norm_num
    · linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

theorem P17Answer_true : P17Answer := by
  unfold P17Answer
  norm_num

/-- 40,51 = 2451 = 3 · 19 · 43 has no finite sexagesimal reciprocal: `2451 * (k / 60^m) = 1` gives
`2451 * k = 60^m`, so the prime 19 would divide 60. -/
theorem P17Steps_reciprocal : ¬ ∃ k m : ℕ, (2451 : ℚ) * ((k : ℚ) / 60 ^ m) = 1 := by
  rintro ⟨k, m, h⟩
  have h60 : (60 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : (2451 : ℚ) * k = 60 ^ m := by
    field_simp at h
    linarith
  have h2 : 2451 * k = 60 ^ m := by exact_mod_cast h1
  have hp : Nat.Prime 19 := by norm_num
  have h3 : 19 ∣ 60 ^ m := ⟨129 * k, by rw [← h2]; ring⟩
  have h4 : 19 ∣ 60 := hp.dvd_of_dvd_pow h3
  norm_num at h4

theorem P17Steps_true : P17Steps := by
  unfold P17Steps
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, P17Steps_reciprocal, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

theorem P18Problem_true : P18Problem := by
  unfold P18Problem
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, -, -, h, rfl, rfl⟩
    have h2 : (6 * a - 1) * (2 * a + 1) = 0 := by linear_combination 4 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have ha' : a = 1 / 6 := by linarith
      subst ha'
      norm_num
    · linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

theorem P18Answer_true : P18Answer := by
  unfold P18Answer
  norm_num

theorem P18Steps_true : P18Steps := by
  unfold P18Steps
  norm_num

/-!
## Problems 19, 22 and 23 (rev. i 47'-51', rev. ii 1'-11')

Problem 23 was also checked against J. Høyrup, *Algebra in Cuneiform* (2017), pp. 75-77 and App. B (his
rev. ii 11-16). Values used here:
0;23 30 = 47/120, 0;23 20 = 7/18, 0;45 40 = 137/180, 0;46 40 = 7/9, 0;50 = 5/6, 0;41 40 = 25/36, 0;15 = 1/4,
0;10 25 = 25/144, 1;10 25 = 169/144, 1;05 = 13/12, 0;05 = 1/12, 0;10 = 1/6.

Square brackets mark the editor's restorations of lost signs, half brackets ⸢ ⸣ damaged signs read by the editor.

### Problem 19 (rev. i 47'-51')

    r i 47'. mi-it-ha-ra-ti-ia uš-ta-ki-il₅-ma A.ŠA₃{lam} ⸢ak-mur⸣-[ma]
    r i 48'. ma-la mi-it-har-tum UGU mi-it-har-tim ⸢i-te⸣-[ru]
    r i 49'. it-ti ra-ma-ni-ša-a-ma uš-ta-ki-il₅ a-⸢na⸣ [...]
    r i 50'. u₂-ṣi-ib-ma 23.30 mi-it-ha-ra-ti-ia [ak-mur-ma 50]
    r i 51'. 23.20 a-na ši-na te-ṣi-ip 45.40 ta-la-pa-⸢at⸣

The statement's total is 23.30 (0;23 30) in the transliteration and on the edition's web page, while the procedure's
first line uses 23.20 and Robson's translation has 0;23 20 in both places. The doubling of rev. i 51' reads 45.40
(the transliteration and the web page), while 2 x 0;23 20 = 0;46 40 (Robson's translation). Both are formalized as
the transliteration reads. The rest of problem 19, problems 20 and 21, and most of problem 22 are lost in the about
25 missing lines at the top of rev. ii.

### Problem 22 (rev. ii 1'-5'): not an entry

    r ii 1'. te-he-[pe ...]
    r ii 2'. [...]-ta-[...]
    r ii 3'. ⸢IGI 4⸣ [...]
    r ii 4'. te-he-pe [...]
    r ii 5'. 12 a-na 40 [... im-ta]-ha-ar

Only the end of a procedure survives: "you break [...]", "the reciprocal of 4 [...]", "you break [...]", "12 to 40
[... con]fronts itself". The conditions, the data and the answer are lost; no surviving phrase states a value that
could be checked ("IGI 4" has lost its value, "12 a-na 40" its operation and result). Robson's translation does not
translate these lines and Høyrup's (2017) App. B does not include them. RULES §2 makes an entry only of a claim or
problem the text states, and nothing that states one survives here, so problem 22 is not an entry. Like problems 20
and 21, it belongs in the text's `not_entries`. No Lean definition is given: any Prop would be invented, not read,
and a placeholder such as `True` would make a lost problem look settled.

### Problem 23 (rev. ii 6'-11')

    r ii 6'.  A.ŠA₃{lam} ⸢pa-a⸣-[at er-be₂-et-tam u₃ A.ŠA₃]{lam} ak-mur-ma 41.40
    r ii 7'.  4 pa-a-at er-[be₂]-⸢et⸣-tam ta-[la]-⸢pa⸣-at IGI 4-GAL₂-BI 15
    r ii 8'.  15 a-na 41.40 [ta]-⸢na⸣-ši-ma 10.25 ta-la-pa-at
    r ii 9'.  1 wa-ṣi-tam tu-ṣa-ab-ma 1.10.25-E 1.05 IB₂.SI₈
    r ii 10'. 1 wa-ṣi-tam ša ⸢tu⸣-ṣi₂-bu ta-na-sa₃-ah-ma 5 a-na ši-na
    r ii 11'. te-ṣi-ip-ma 10 NINDA im-ta-ha-ar

Every number of problem 23 is preserved (Høyrup's transliteration has the same numbers).
-/

/-- **bm-13901-19-problem** (BM 13901 problem 19, rev. i 47'-50'): two squares with sides `c1 > c2`; the two areas,
together with the square of the amount by which one side exceeds the other, make 0;23 30 (= 47/120), as the
transliteration reads; the sides together make 0;50 (= 5/6). Find the sides.

Transliteration: `mi-it-ha-ra-ti-ia uš-ta-ki-il₅-ma A.ŠA₃{lam} ⸢ak-mur⸣-[ma] / ma-la mi-it-har-tum UGU
mi-it-har-tim ⸢i-te⸣-[ru] / it-ti ra-ma-ni-ša-a-ma uš-ta-ki-il₅ a-⸢na⸣ [...] / u₂-ṣi-ib-ma 23.30
mi-it-ha-ra-ti-ia [ak-mur-ma 50]` ("I made my square-sides hold and heaped the area. As much as a square-side exceeds
the (other) square-side I made hold with itself; to [...] I added: 0;23 30. My square-sides [I heaped: 0;50]").

Restored by the editor: the whole of the second condition "[ak-mur-ma 50]" (the sides heaped make 0;50), the ends of
the verbs `⸢ak-mur⸣-[ma]` and `⸢i-te⸣-[ru]`, and the object of "added to" (`a-⸢na⸣ [...]`; Robson restores "[the
middle of the area]"). The total 23.30 is unbracketed. Reading: restored.

The sum `c1^2 + c2^2 + (c1 - c2)^2` follows the procedure, which doubles the total (rev. i 51') and, in Robson's
reconstruction of the lost lines, takes away `(c1 + c2)^2 = 0;41 40`, leaving `3 (c1 - c2)^2`; `u₂-ṣi-ib-ma` is "I
added" (Robson's translation "took it away" is a slip). The "exceeds" fixes the order `c2 < c1`.

Formalized over the positive rationals. With the transliteration's 0;23 30 the difference would satisfy
`(c1 - c2)^2 = 4/135`, which is not the square of a rational, so the solution set is empty (`P19Problem_true`). The
real solution is irrational (`P19_real_solution`); with the procedure's 0;23 20 the answer is 0;30 and 0;20
(`P19_with_23_20`). -/
def P19Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 47 / 120 ∧ p.1 + p.2 = 5 / 6} = ∅

/-- **bm-13901-19-error-1** (BM 13901 problem 19, rev. i 51'): as the text reads, 0;23 20 repeated to two is
0;45 40, i.e. `7/18 * 2 = 137/180`.

Transliteration (and the edition's web page): `23.20 a-na ši-na te-ṣi-ip 45.40 ta-la-pa-⸢at⸣` ("You repeat 0;23 20
to two: you write down 0;45 40"). All three numbers are unbracketed; only the last sign of the verb "you write
down" is half-bracketed. Reading: as written. Robson's translation reads "You copy 0;23 20 twice. You write down
0;46 40", without marking an error. False: `2 x 0;23 20 = 0;46 40 = 7/9`. -/
def P19Error1 : Prop :=
  (7 / 18 : ℚ) * 2 = 137 / 180

/-- **bm-13901-23-problem** (BM 13901 problem 23, rev. ii 6'): a square ("a surface"); its four sides ("the four
widths") and its area, heaped, make 0;41 40 (= 25/36). Find the side.

Transliteration: `A.ŠA₃{lam} ⸢pa-a⸣-[at er-be₂-et-tam u₃ A.ŠA₃]{lam} ak-mur-ma 41.40` ("An area. I added four widths
and the area and (it was) 0;41 40"). The words "[the four widths and the area]" are restored by the editor from
`⸢pa-a⸣-` on (Høyrup restores the same: `p[a]-a[-at er-bé-et-tam ù a.š]à lam`); "4 pa-a-at er-[be₂]-⸢et⸣-tam",
"4, the four widths", is preserved in rev. ii 7', and 41.40 is preserved. Reading: restored.

Formalized as the set of positive rationals `s` with `4 s + s^2 = 25/36`, stated as equal to `{1/6}` (the text's
answer 0;10; the other root, -25/6, is not positive). -/
def P23Problem : Prop :=
  {s : ℚ | 0 < s ∧ 4 * s + s ^ 2 = 25 / 36} = {1 / 6}

/-- **bm-13901-23-answer** (BM 13901 problem 23, rev. ii 10'-11'): the text's answer, side 0;10 rods (= 1/6),
satisfies the problem: `4 x 0;10 + 0;10^2 = 0;41 40` (0;40 + 0;01 40).

Transliteration: `... 5 a-na ši-na / te-ṣi-ip-ma 10 NINDA im-ta-ha-ar` ("you copy 0;05 twice and 0;10 rods confronts
itself", i.e. is the side). The answer is preserved; the condition is the statement's (rev. ii 6'), whose "four
widths and the area" is restored. Reading: restored. -/
def P23Answer : Prop :=
  4 * (1 / 6 : ℚ) + (1 / 6 : ℚ) ^ 2 = 25 / 36

/-- **bm-13901-23-steps** (BM 13901 problem 23, rev. ii 7'-11'): the procedure's intermediate values, each as
stated.

1. The reciprocal of 4 is 0;15 (rev. ii 7': `IGI 4-GAL₂-BI 15`): `4 * (1/4) = 1`.
2. 0;15 raised to 0;41 40 is 0;10 25 (rev. ii 8': `15 a-na 41.40 [ta]-⸢na⸣-ši-ma 10.25`; the verb "you raise" is
   partly restored): `1/4 * 25/36 = 25/144`.
3. 1, the projection, added gives 1;10 25 (rev. ii 9': `1 wa-ṣi-tam tu-ṣa-ab-ma 1.10.25`): `1 + 25/144 = 169/144`.
4. 1;10 25: 1;05 is its square root (rev. ii 9': `1.10.25-E 1.05 IB₂.SI₈`): `(13/12)^2 = 169/144 ∧ 0 ≤ 13/12`.
5. 1, the projection, taken away gives 0;05 (rev. ii 10': `1 wa-ṣi-tam ša ⸢tu⸣-ṣi₂-bu ta-na-sa₃-ah-ma 5`):
   `13/12 - 1 = 1/12`.
6. 0;05 repeated to two is 0;10 (rev. ii 10'-11': `5 a-na ši-na / te-ṣi-ip-ma 10 NINDA im-ta-ha-ar`):
   `1/12 * 2 = 1/6`.

All numbers are preserved; some verb signs are restored or half-bracketed (`ta-[la]-⸢pa⸣-at`, `[ta]-⸢na⸣-ši-ma`,
`⸢tu⸣-ṣi₂-bu`). Reading: restored. -/
def P23Steps : Prop :=
  (4 : ℚ) * (1 / 4) = 1 ∧
  (1 / 4 : ℚ) * (25 / 36) = 25 / 144 ∧
  (1 : ℚ) + 25 / 144 = 169 / 144 ∧
  ((13 / 12 : ℚ) ^ 2 = 169 / 144 ∧ 0 ≤ (13 / 12 : ℚ)) ∧
  (13 / 12 : ℚ) - 1 = 1 / 12 ∧
  (1 / 12 : ℚ) * 2 = 1 / 6

/-- 4/135, the square of the difference of the sides that problem 19's transliterated total 0;23 30 forces, is not
the square of any rational number. -/
theorem no_rat_sqrt_4_135 : ¬ ∃ q : ℚ, q ^ 2 = 4 / 135 := by
  rintro ⟨q, hq⟩
  have hirr : Irrational (√(4 / 135 : ℝ)) := by norm_num
  have h3 : (4 / 135 : ℝ) = ((|q| : ℚ) : ℝ) ^ 2 := by
    rw [← Rat.cast_pow, sq_abs, hq]
    norm_num
  have h : √(4 / 135 : ℝ) = ((|q| : ℚ) : ℝ) := by
    rw [h3, Real.sqrt_sq (by positivity)]
  exact hirr.ne_rat |q| h

theorem P19Problem_true : P19Problem := by
  unfold P19Problem
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, h1, h2⟩
  apply no_rat_sqrt_4_135
  refine ⟨a - b, ?_⟩
  have hb : b = 5 / 6 - a := by linarith
  subst hb
  linear_combination (2 / 3 : ℚ) * h1

/-- Problem 19 as transliterated, over the reals: exactly one pair of positive sides with `c2 < c1`, namely
`5/12 ± √(1/135)`, which is irrational. So the problem as written has an answer, but no sexagesimal one. -/
theorem P19_real_solution :
    {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 47 / 120 ∧ p.1 + p.2 = 5 / 6} =
      {(5 / 12 + √(1 / 135), 5 / 12 - √(1 / 135))} := by
  have hs : √(1 / 135 : ℝ) ^ 2 = 1 / 135 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < √(1 / 135 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hlt : √(1 / 135 : ℝ) < 1 / 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hab, h1, h2⟩
    have hb : b = 5 / 6 - a := by linarith
    subst hb
    have hd : ((a - 5 / 12) - √(1 / 135)) * ((a - 5 / 12) + √(1 / 135)) = 0 := by
      linear_combination (1 / 6 : ℝ) * h1 - hs
    rcases mul_eq_zero.mp hd with h | h
    · constructor <;> linarith
    · exfalso
      linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by linarith, by linarith, ?_, by ring⟩
    linear_combination 6 * hs

/-- Problem 19 with the procedure's total 0;23 20 (= 7/18; rev. i 51' and Robson's translation) instead of the
transliterated 0;23 30: the sides are 0;30 and 0;20, as in Robson's reconstruction of the lost lines. -/
theorem P19_with_23_20 :
    {p : ℚ × ℚ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 7 / 18 ∧ p.1 + p.2 = 5 / 6} =
      {(1 / 2, 1 / 3)} := by
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hab, h1, h2⟩
    have hb : b = 5 / 6 - a := by linarith
    subst hb
    have h3 : (6 * a - 3) * (6 * a - 2) = 0 := by linear_combination 6 * h1
    rcases mul_eq_zero.mp h3 with h | h
    · constructor <;> linarith
    · exfalso
      linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem P19Error1_false : ¬ P19Error1 := by
  unfold P19Error1
  norm_num

/-- The correct doubling at rev. i 51': `2 x 0;23 20 = 0;46 40` (`7/18 * 2 = 7/9`). -/
theorem P19_correct_double : (7 / 18 : ℚ) * 2 = 7 / 9 := by
  norm_num

theorem P23Problem_true : P23Problem := by
  unfold P23Problem
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, h⟩
    have h2 : (6 * s - 1) * (6 * s + 25) = 0 := by linear_combination 36 * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith
  · rintro rfl
    norm_num

theorem P23Answer_true : P23Answer := by
  unfold P23Answer
  norm_num

theorem P23Steps_true : P23Steps := by
  unfold P23Steps
  norm_num

/-!
## Problem 24 (rev. ii 12' - left edge 6)

The values used below, as fractions:
0;29 10 = 35/72, 0;05 = 1/12, 0;02 30 = 1/24, 0;40 = 2/3, 0;20 = 1/3, 0;00 25 = 1/144, 0;25 25 = 61/144,
0;03 45 = 1/16, 0;06 40 = 1/9, 0;26 40 = 4/9, 1;33 20 = 14/9, 0;05 50 = 7/72, 0;03 20 = 1/18, 0;00 50 = 1/72,
0;04 10 = 5/72, 0;04 20 = 13/180, 0;00 17 21 40 = 25/5184, 0;06 07 21 40 = 529/5184, 0;19 10 = 23/72,
0;15 = 1/4, 0;30 = 1/2, 0;25 = 5/12, 0;12 30 = 5/24, 0;10 = 1/6. `P24_sexagesimal` checks every one of them.

Problem 24, transliteration (ORACC; the edition's web page agrees):

    r ii 12'. A.ŠA₃ ša-la-aš mi-it-⸢ha-ra⸣-ti-⸢ia⸣ ak-mur-ma 29.10
    r ii 13'. ⸢mi-it⸣-har-tum ši-ni-pa-a-at [mi-it]-har-⸢tim⸣ u₃ 5 NINDA
    r ii 14'. [mi]-⸢ši-il₅ mi⸣-it-har-tim u₃ 2.[30 NINDA 1] u₃ [40] u₃ 20
    r ii 15'. 5 e-le-⸢nu⸣ [40] ta-la-pa-at 2.30 e-le-nu 20 ta-la-pa-at
    r ii 16'. ba-ma-at 5 ⸢te⸣-[he]-⸢pe⸣ 2.30 a-na 2.30 tu-ṣa-ab 5 u₃ 5
    r ii 17'. tu-uš-ta-kal ⸢25 ta⸣-la-pa-at 5 u₃ 5 tu-uš-ta-kal
    r ii 18'. 25 a-na 25 tu-ṣa-ab-ma 25.25 ŠA₃-BA 29.10 ta-na-sa₃-ah
    r ii 19'. 3.45 ta-la-pa-at 1 ⸢u₃⸣ 1 tu-uš-ta-kal 1.10 u₃ 40 tu-uš-ta-kal
    r ii 20'. 26.40.20 u₃ 20 tu-⸢uš⸣-ta-kal 6.40 u₃ 26.40 u₃ 1
    r ii 21'. ta-ka-mar-ma 1.33.20 a-[na] ⸢3⸣.45 ta-na-ši-ma 5.50
    r ii 22'. ⸢40⸣ a-⸢na⸣ 5 ⸢ta-na⸣-ši 3.20-[E 20] a-na 2.30 ta-na-ši 50
    l.e. 1. 3.20 u₃ 50 ta-ka-mar-⸢ma 4⸣.10 u₃ 4.20 tu-uš-ta-kal
    l.e. 2. 17.21.40 a-na 5.50 ⸢tu⸣-[ṣa]-ab-ma 6.07.21.40-E 19.10 IB₂.SI₈
    l.e. 3. 4.10 ša tu-uš-ta-ki-lu ŠA₃-[BA] 19.10 ta-na-sa₃-ah-ma 15 a-na ši-na e-ṣi-ip 30
    l.e. 4. a-na 1 ta-na-ši-ma 30 mi-⸢it-har⸣-tum iš-ti-a-at 30 a-na 40 ta-na-ši-ma 20 u₃ 5 tu-ṣa-ab-ma
    l.e. 5. ⸢25 mi-it⸣-har-tum ša-ni-⸢tum⸣ ba-ma-⸢at⸣ 25 te-he-pe 12.30 u₃ 2!(12).30 tu-ṣa-ab-ma
    l.e. 6. 15 mi-[it-har-tum ša-lu]-uš-tum

The edition notes that the suffix -E only separates consecutive numbers. Where the procedure writes a result and the
next factor side by side, the edition joins them with dots: `26.40.20` is the product 26.40 followed by the factor
20, and `1.10` is the product 1 followed by the factor 10.

Square brackets mark the editor's restorations of lost signs, half brackets ⸢ ⸣ damaged signs read by the editor.
The restored text is formalized (reading: restored). `2!(12)` (l.e. 5) is the editor's correction: the tablet has 12,
the editor reads 2. The tablet's 12 is what is formalized (`P24Error4`).

Four computations are wrong as the transliteration reads and are separate entries (`P24Error2` and `P24Error3` may
be typing slips in the digital transliteration rather than the scribe's): `25 a-na 25 tu-ṣa-ab-ma 25.25`
(`P24Error1`), `1.10 u₃ 40 tu-uš-ta-kal 26.40` (`P24Error2`), `4.10 u₃ 4.20 tu-uš-ta-kal 17.21.40` (`P24Error3`) and
`12.30 u₃ 2!(12).30 tu-ṣa-ab-ma 15` (`P24Error4`, the tablet's 12.30 + 12.30 = 15).
-/

/-- **bm-13901-24-problem** (BM 13901 problem 24, rev. ii 12'-14'): three squares; the sum of their areas is 0;29 10
(= 35/72); the second side is two-thirds of the first and 0;05 (= 1/12) rods; the third side is half of the second
and 0;02 30 (= 1/24) rods. Find the sides.

Transliteration: `A.ŠA₃ ša-la-aš mi-it-⸢ha-ra⸣-ti-⸢ia⸣ ak-mur-ma 29.10 / ⸢mi-it⸣-har-tum ši-ni-pa-a-at
[mi-it]-har-⸢tim⸣ u₃ 5 NINDA / [mi]-⸢ši-il₅ mi⸣-it-har-tim u₃ 2.[30 NINDA` ("I summed the areas of my three
square-sides and (it was) 0;29 10. A square-side is two-thirds of the square-side and 0;05 rods, half of the
square-side and 0;02 30 rods").

Restored by the editor: `[mi-it]` of the second "square-side" (r ii 13'), `[mi]` of "half" (r ii 14'), and the `30`
of 0;02 30 (`2.[30`); several further signs are damaged but read (half brackets). The 2.30 is preserved in the
procedure (r ii 15', 16', 22'). Reading: restored.

Which side each relation links is fixed by the procedure: the second side is 0;40 times the first plus 0;05 (l.e. 4,
`30 a-na 40 ta-na-ši-ma 20 u₃ 5 tu-ṣa-ab-ma 25`), the third is half the second plus 0;02 30 (l.e. 5, half of 0;25 is
0;12 30, and with 0;02 30 it gives 0;15). Robson's translation "(which is equal to) half the (third) square-side
and 0;02 30 rods" would make the second side half the third plus 0;02 30, which the text's own answer does not satisfy.

Formalized as the set of triples `(c₁, c₂, c₃)` of positive rationals with `c₁^2 + c₂^2 + c₃^2 = 35/72`,
`c₂ = 2/3 * c₁ + 1/12` and `c₃ = 1/2 * c₂ + 1/24`, stated as equal to `{(1/2, 5/12, 1/4)}` (the text's answer
0;30, 0;25, 0;15; the only other solution has `c₁ = -17/28`, not positive). -/
def P24Problem : Prop :=
  {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 35 / 72 ∧
      p.2.1 = 2 / 3 * p.1 + 1 / 12 ∧
      p.2.2 = 1 / 2 * p.2.1 + 1 / 24} = {(1 / 2, 5 / 12, 1 / 4)}

/-- **bm-13901-24-answer** (BM 13901 problem 24, l.e. 4-6): the text's answer, sides 0;30, 0;25 and 0;15
(= 1/2, 5/12, 1/4), satisfies the problem: `0;15 + 0;10 25 + 0;03 45 = 0;29 10`, `0;25 = 0;40 x 0;30 + 0;05` and
`0;15 = half of 0;25 + 0;02 30`.

Transliteration: `a-na 1 ta-na-ši-ma 30 mi-⸢it-har⸣-tum iš-ti-a-at ... ⸢25 mi-it⸣-har-tum ša-ni-⸢tum⸣ ... / 15
mi-[it-har-tum ša-lu]-uš-tum` ("the first square-side is 0;30 ... the second square-side is 0;25 ... the third
[square-side] is 0;15"). The three numbers 30, 25 and 15 are preserved (25 half-bracketed, i.e. damaged but read);
"square-side, third" after 15 is restored by the editor (`mi-[it-har-tum ša-lu]-uš-tum`). The conditions are the
statement's (r ii 12'-14'), whose 0;02 30 is partly restored. Reading: restored. -/
def P24Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + (5 / 12 : ℚ) ^ 2 + (1 / 4 : ℚ) ^ 2 = 35 / 72 ∧
    (5 / 12 : ℚ) = 2 / 3 * (1 / 2) + 1 / 12 ∧
    (1 / 4 : ℚ) = 1 / 2 * (5 / 12) + 1 / 24

/-- **bm-13901-24-steps** (BM 13901 problem 24, rev. ii 14' - l.e. 6): the procedure's intermediate values, each as
stated. The four wrong computations of the procedure are separate entries (`P24Error1` to `P24Error4`) and are not
included here.

1. Half of 0;05 is 0;02 30 (r ii 16': `ba-ma-at 5 ⸢te⸣-[he]-⸢pe⸣ 2.30`; part of the verb restored): `1/2 * 1/12 = 1/24`.
2. 0;02 30 added to 0;02 30 is 0;05 (r ii 16': `2.30 a-na 2.30 tu-ṣa-ab 5`; the sum 5 is written once, as the first
   factor of the next squaring): `1/24 + 1/24 = 1/12`.
3. 0;05 and 0;05 combined: 0;00 25 (r ii 16'-17': `5 u₃ 5 tu-uš-ta-kal ⸢25 ta⸣-la-pa-at`): `1/12 * 1/12 = 1/144`.
4. 0;05 and 0;05 combined: 0;00 25 (r ii 17'-18': `5 u₃ 5 tu-uš-ta-kal 25 a-na 25`): `1/12 * 1/12 = 1/144`.
5. 0;25 25 taken from 0;29 10 leaves 0;03 45 (r ii 18'-19': `25.25 ŠA₃-BA 29.10 ta-na-sa₃-ah 3.45 ta-la-pa-at`; the
   0;25 25 is the tablet's wrong sum, `P24Error1`, and the subtraction itself is right): `35/72 - 61/144 = 1/16`.
6. 1 and 1 combined: 1 (r ii 19': `1 ⸢u₃⸣ 1 tu-uš-ta-kal 1`): `1 * 1 = 1`.
7. 0;20 and 0;20 combined: 0;06 40 (r ii 20': `20 u₃ 20 tu-⸢uš⸣-ta-kal 6.40`): `1/3 * 1/3 = 1/9`.
8. 0;06 40, 0;26 40 and 1 summed: 1;33 20 (r ii 20'-21': `6.40 u₃ 26.40 u₃ 1 ta-ka-mar-ma 1.33.20`):
   `1/9 + 4/9 + 1 = 14/9`.
9. 1;33 20 times 0;03 45 is 0;05 50 (r ii 21': `1.33.20 a-[na] ⸢3⸣.45 ta-na-ši-ma 5.50`; Robson's translation writes
   1;22 30 here, a slip of the translation): `14/9 * 1/16 = 7/72`.
10. 0;40 times 0;05 is 0;03 20 (r ii 22': `⸢40⸣ a-⸢na⸣ 5 ⸢ta-na⸣-ši 3.20`): `2/3 * 1/12 = 1/18`.
11. 0;20 times 0;02 30 is 0;00 50 (r ii 22': `3.20-[E 20] a-na 2.30 ta-na-ši 50`; the factor 20 is restored by the
    editor): `1/3 * 1/24 = 1/72`.
12. 0;03 20 and 0;00 50 summed: 0;04 10 (l.e. 1: `3.20 u₃ 50 ta-ka-mar-⸢ma 4⸣.10`): `1/18 + 1/72 = 5/72`.
13. 0;00 17 21 40 added to 0;05 50 is 0;06 07 21 40 (l.e. 2: `17.21.40 a-na 5.50 ⸢tu⸣-[ṣa]-ab-ma 6.07.21.40`):
    `25/5184 + 7/72 = 529/5184`.
14. 0;06 07 21 40 squares 0;19 10, i.e. 0;19 10 is its square root (l.e. 2: `6.07.21.40-E 19.10 IB₂.SI₈`):
    `(23/72)^2 = 529/5184 ∧ 0 ≤ 23/72`.
15. 0;04 10 taken from 0;19 10 leaves 0;15 (l.e. 3: `4.10 ša tu-uš-ta-ki-lu ŠA₃-[BA] 19.10 ta-na-sa₃-ah-ma 15`):
    `23/72 - 5/72 = 1/4`.
16. 0;15 repeated twice is 0;30 (l.e. 3: `15 a-na ši-na e-ṣi-ip 30`): `1/4 * 2 = 1/2`.
17. 0;30 times 1 is 0;30, the first side (l.e. 3-4: `30 a-na 1 ta-na-ši-ma 30`): `1/2 * 1 = 1/2`.
18. 0;30 times 0;40 is 0;20 (l.e. 4: `30 a-na 40 ta-na-ši-ma 20`): `1/2 * 2/3 = 1/3`.
19. 0;20 and 0;05 added: 0;25, the second side (l.e. 4-5: `20 u₃ 5 tu-ṣa-ab-ma ⸢25`): `1/3 + 1/12 = 5/12`.
20. Half of 0;25 is 0;12 30 (l.e. 5: `ba-ma-⸢at⸣ 25 te-he-pe 12.30`): `1/2 * 5/12 = 5/24`.

Reading: as-written. The passage carries the editor's emendations, which are recorded and not formalized (SCHEMA:
when `source.emendation` is set, the entry formalizes the tablet's own reading): `2!(12)` in l.e. 5, and in Robson's
translation «0;25 25» <0;00 50> (step 5 subtracts the tablet's 0;25 25), «copy 0;15 twice» <multiply by the
reciprocal of 1;33 40> (step 16 is the tablet's doubling) and the supplied <and>, <added to half of 0;05>. The factor
0;20 of step 11 is inside the editor's brackets (`3.20-[E 20]`), but the preserved 2.30 and 50 fix it
(0;00 50 / 0;02 30 = 0;20); other signs are damaged but read (half brackets).
Every relation holds, but the procedure as a whole is not a valid method: it subtracts the wrong 0;25 25, uses
0;20 x 0;02 30 for the half-coefficient, and doubles 0;15 where it should divide by 1;33 20 (see `P24_valid_chain`). -/
def P24Steps : Prop :=
  (1 / 2 : ℚ) * (1 / 12) = 1 / 24 ∧
  (1 / 24 : ℚ) + 1 / 24 = 1 / 12 ∧
  (1 / 12 : ℚ) * (1 / 12) = 1 / 144 ∧
  (1 / 12 : ℚ) * (1 / 12) = 1 / 144 ∧
  (35 / 72 : ℚ) - 61 / 144 = 1 / 16 ∧
  (1 : ℚ) * 1 = 1 ∧
  (1 / 3 : ℚ) * (1 / 3) = 1 / 9 ∧
  (1 / 9 : ℚ) + 4 / 9 + 1 = 14 / 9 ∧
  (14 / 9 : ℚ) * (1 / 16) = 7 / 72 ∧
  (2 / 3 : ℚ) * (1 / 12) = 1 / 18 ∧
  (1 / 3 : ℚ) * (1 / 24) = 1 / 72 ∧
  (1 / 18 : ℚ) + 1 / 72 = 5 / 72 ∧
  (25 / 5184 : ℚ) + 7 / 72 = 529 / 5184 ∧
  ((23 / 72 : ℚ) ^ 2 = 529 / 5184 ∧ 0 ≤ (23 / 72 : ℚ)) ∧
  (23 / 72 : ℚ) - 5 / 72 = 1 / 4 ∧
  (1 / 4 : ℚ) * 2 = 1 / 2 ∧
  (1 / 2 : ℚ) * 1 = 1 / 2 ∧
  (1 / 2 : ℚ) * (2 / 3) = 1 / 3 ∧
  (1 / 3 : ℚ) + 1 / 12 = 5 / 12 ∧
  (1 / 2 : ℚ) * (5 / 12) = 5 / 24

/-- **bm-13901-24-error-1** (BM 13901 problem 24, r ii 17'-18'): as the text reads, 0;00 25 added to 0;00 25 is
0;25 25, i.e. `1/144 + 1/144 = 61/144`.

Transliteration: `5 u₃ 5 tu-uš-ta-kal 25 a-na 25 tu-ṣa-ab-ma 25.25 ŠA₃-BA 29.10 ta-na-sa₃-ah` ("You combine 0;05 and
0;05: 0;00 25. You add 0;00 25 to 0;00 25 and you take 0;25 25 from 0;29 10"). All numbers are preserved and
unmarked in the transliteration; Robson's translation marks the 0;25 25 as the scribe's error: «0;25 25» <0;00 50>.
The editor's correction (0;00 50) is not formalized. Reading: as-written. False: `1/144 + 1/144 = 1/72`. The wrong
value is used: 0;29 10 - 0;25 25 = 0;03 45 (step 5 of `P24Steps`). 0;25 25 is the sum of the squares of the first
two sides (0;15 + 0;10 25), the total of problem 14. -/
def P24Error1 : Prop :=
  (1 / 144 : ℚ) + 1 / 144 = 61 / 144

/-- **bm-13901-24-error-2** (BM 13901 problem 24, r ii 19'-20'): as the text reads, 0;10 and 0;40 combined is
0;26 40, i.e. `1/6 * 2/3 = 4/9`.

Transliteration: `1 ⸢u₃⸣ 1 tu-uš-ta-kal 1.10 u₃ 40 tu-uš-ta-kal / 26.40.20 u₃ 20 ...`: the product 1 of 1 and 1 is
followed by the factor 10 (grouped by the edition as `1.10`, as `26.40.20` is the product 26.40 followed by the factor
20), then `u₃ 40 tu-uš-ta-kal 26.40` ("10 and 40 you combine: 26.40"). The edition's web page has the same reading,
with no error mark. Robson's translation reads "You combine 0;40 and 0;40: 0;26 40", without marking an error. (Problem 14's
squaring of 0;40 falls in lost lines, where the editor restores `[40 u₃ 40]`, so it is no evidence either way.) So the
one edition gives the line two ways, and whether the tablet has
10 (a scribe's slip) or 40 (a typing slip of the transliteration, and no claim) is not known: the attribution is
contested and the error's origin unknown. Formalized as the transliteration reads. Reading: as-written. False:
`0;10 x 0;40 = 0;06 40 (1/9)`; the stated product 0;26 40 is `0;40 x 0;40`, and it is used correctly afterwards
(step 8 of `P24Steps`). -/
def P24Error2 : Prop :=
  (1 / 6 : ℚ) * (2 / 3) = 4 / 9

/-- **bm-13901-24-error-3** (BM 13901 problem 24, l.e. 1-2): as the text reads, 0;04 10 and 0;04 20 combined is
0;00 17 21 40, i.e. `5/72 * 13/180 = 25/5184`.

Transliteration: `3.20 u₃ 50 ta-ka-mar-⸢ma 4⸣.10 u₃ 4.20 tu-uš-ta-kal / 17.21.40 a-na 5.50 ...` ("You sum 0;03 20 and
0;00 50: 0;04 10. You combine 0;04 10 and 0;04 20: 0;00 17 21 40"). The second factor 4.20 is preserved and unmarked,
also on the edition's web page; the 4 of the first factor is damaged and read by the editor (half brackets, `⸢4⸣.10`;
the same 4.10 is preserved in l.e. 3). Robson's translation reads "you combine 0;04 10 and 0;04 10", without marking
an error. So the one edition gives the line two ways, and whether the tablet has 4.20 (a scribe's slip) or 4.10 (a
typing slip of the transliteration, and no claim) is not known: the attribution is contested and the error's origin
unknown. Formalized as the transliteration reads. Reading: restored. False: `0;04 10 x 0;04 20 = 0;00 18 03 20 (13/2592)`;
the stated product 0;00 17 21 40 is `0;04 10` squared, and it is used correctly afterwards (step 13). -/
def P24Error3 : Prop :=
  (5 / 72 : ℚ) * (13 / 180) = 25 / 5184

/-- **bm-13901-24-error-4** (BM 13901 problem 24, l.e. 5-6): as the tablet reads, 0;12 30 added to 0;12 30 is 0;15,
i.e. `5/24 + 5/24 = 1/4`.

Transliteration: `ba-ma-⸢at⸣ 25 te-he-pe 12.30 u₃ 2!(12).30 tu-ṣa-ab-ma / 15 mi-[it-har-tum ša-lu]-uš-tum`. The
notation `2!(12)` means the tablet has 12 and the editor reads 2: the tablet adds 12.30 and 12.30 and gives 15. The
editor's correction (0;02 30, the 0;02 30 rods of the statement; Robson's translation "you add 0;12 30 to 0;02 30") is
recorded, not formalized. The numbers 12.30, 12.30 and 15 are on the tablet; only "square-side, third" after the 15
is restored. Reading: as-written. False: `0;12 30 + 0;12 30 = 0;25 (5/12)`; the result 0;15 is the correct third
side (0;12 30 + 0;02 30). -/
def P24Error4 : Prop :=
  (5 / 24 : ℚ) + 5 / 24 = 1 / 4

theorem P24Problem_true : P24Problem := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hb, hc, hsum, h2, h3⟩
    subst h2
    subst h3
    have key : (2 * a - 1) * (28 * a + 17) = 0 := by linear_combination 36 * hsum
    rcases mul_eq_zero.mp key with h | h
    · have ha' : a = 1 / 2 := by linarith
      subst ha'
      norm_num
    · linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

theorem P24Answer_true : P24Answer := by
  unfold P24Answer
  norm_num

theorem P24Steps_true : P24Steps := by
  unfold P24Steps
  norm_num

theorem P24Error1_false : ¬ P24Error1 := by
  unfold P24Error1
  norm_num

theorem P24Error2_false : ¬ P24Error2 := by
  unfold P24Error2
  norm_num

theorem P24Error3_false : ¬ P24Error3 := by
  unfold P24Error3
  norm_num

theorem P24Error4_false : ¬ P24Error4 := by
  unfold P24Error4
  norm_num

/-- The sexagesimal values of problem 24, with Robson's place values, equal the fractions used above. -/
theorem P24_sexagesimal :
    (29 / 60 + 10 / 60 ^ 2 : ℚ) = 35 / 72 ∧
    (5 / 60 : ℚ) = 1 / 12 ∧
    (2 / 60 + 30 / 60 ^ 2 : ℚ) = 1 / 24 ∧
    (40 / 60 : ℚ) = 2 / 3 ∧
    (20 / 60 : ℚ) = 1 / 3 ∧
    (10 / 60 : ℚ) = 1 / 6 ∧
    (25 / 60 ^ 2 : ℚ) = 1 / 144 ∧
    (25 / 60 + 25 / 60 ^ 2 : ℚ) = 61 / 144 ∧
    (3 / 60 + 45 / 60 ^ 2 : ℚ) = 1 / 16 ∧
    (6 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 9 ∧
    (26 / 60 + 40 / 60 ^ 2 : ℚ) = 4 / 9 ∧
    (1 + 33 / 60 + 20 / 60 ^ 2 : ℚ) = 14 / 9 ∧
    (5 / 60 + 50 / 60 ^ 2 : ℚ) = 7 / 72 ∧
    (3 / 60 + 20 / 60 ^ 2 : ℚ) = 1 / 18 ∧
    (50 / 60 ^ 2 : ℚ) = 1 / 72 ∧
    (4 / 60 + 10 / 60 ^ 2 : ℚ) = 5 / 72 ∧
    (4 / 60 + 20 / 60 ^ 2 : ℚ) = 13 / 180 ∧
    (17 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 25 / 5184 ∧
    (6 / 60 + 7 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 529 / 5184 ∧
    (19 / 60 + 10 / 60 ^ 2 : ℚ) = 23 / 72 ∧
    (15 / 60 : ℚ) = 1 / 4 ∧
    (30 / 60 : ℚ) = 1 / 2 ∧
    (25 / 60 : ℚ) = 5 / 12 ∧
    (12 / 60 + 30 / 60 ^ 2 : ℚ) = 5 / 24 := by
  norm_num

/-- The correct values where the text is wrong: 0;00 25 + 0;00 25 = 0;00 50 (error-1), 0;40 x 0;40 = 0;26 40 and
0;10 x 0;40 = 0;06 40 (error-2), 0;04 10 x 0;04 10 = 0;00 17 21 40 and 0;04 10 x 0;04 20 = 0;00 18 03 20 (error-3),
0;12 30 + 0;02 30 = 0;15 and 0;12 30 + 0;12 30 = 0;25 (error-4). -/
theorem P24_correct_values :
    (1 / 144 : ℚ) + 1 / 144 = 1 / 72 ∧
    (2 / 3 : ℚ) * (2 / 3) = 4 / 9 ∧ (1 / 6 : ℚ) * (2 / 3) = 1 / 9 ∧
    (5 / 72 : ℚ) * (5 / 72) = 25 / 5184 ∧ (5 / 72 : ℚ) * (13 / 180) = 13 / 2592 ∧
    (13 / 2592 : ℚ) = 18 / 60 ^ 2 + 3 / 60 ^ 3 + 20 / 60 ^ 4 ∧
    (5 / 24 : ℚ) + 1 / 24 = 1 / 4 ∧ (5 / 24 : ℚ) + 5 / 24 = 5 / 12 := by
  norm_num

/-- The valid chain of the method of problem 14 for these data (not what the text does): remove 0;00 50 from 0;29 10
(0;28 20), multiply by 1;33 20 (0;44 04 26 40), add the square of the half-coefficient 0;05 (0;44 29 26 40), take
the root (0;51 40), subtract 0;05 (0;46 40) and divide by 1;33 20: 0;30. And the text's own chain: its numbers satisfy
`X^2 + 2 * 0;04 10 * X = 1;33 20 * 0;03 45` with `X = 0;15`, which it then doubles. -/
theorem P24_valid_chain :
    (35 / 72 : ℚ) - 1 / 72 = 17 / 36 ∧
    (14 / 9 : ℚ) * (17 / 36) = 119 / 162 ∧
    (119 / 162 : ℚ) + (1 / 12) ^ 2 = 961 / 1296 ∧
    (31 / 36 : ℚ) ^ 2 = 961 / 1296 ∧
    (31 / 36 : ℚ) - 1 / 12 = 7 / 9 ∧
    (7 / 9 : ℚ) / (14 / 9) = 1 / 2 ∧
    (1 / 4 : ℚ) ^ 2 + 2 * (5 / 72) * (1 / 4) = 14 / 9 * (1 / 16) := by
  norm_num

end OldestOpen.BM13901
