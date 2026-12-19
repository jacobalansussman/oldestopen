import OldestOpen.BM13901

/-!
# BM 13901: second formalizations and their equivalence with the main ones

docs/RULES.md §6, check 1: every entry of BM 13901 (catalog id `bm-13901`) is formalized twice, separately from the
text, and the two formalizations are proved equivalent in Lean. The main formalizations and their resolutions are in
`OldestOpen.BM13901`; this file holds the second formalizations (namespace `OldestOpen.BM13901.Alt`, the same name
for each entry) and, for every entry `<Name>`, the theorem
`<Name>_equiv : OldestOpen.BM13901.<Name> ↔ OldestOpen.BM13901.Alt.<Name>`.

The second formalizations write the tablet's numbers mostly digit by digit (`0;21 40` as `21 / 60 + 40 / 60 ^ 2`),
the main ones mostly as reduced fractions (`13 / 36`). Each equivalence proof rewrites one statement into the other:
numeral identities (`0;21 40 = 13/36`, one lemma per number, in the namespace `OldestOpen.BM13901.Fidelity.<Pnn>` of
the problem), the order of a sum or product, and, for problem entries, condition sets shown to agree at every point.
No equivalence proof uses the truth or falsity of either statement.

Independence: the second formalizations of the steps entries of problems 2, 4, 11, 12, 13, 15, 16 and 24 were
edited after the main ones had been seen. Wrong steps that are their own error entries were dropped from the steps
conjunction (problems 4, 11, 12, 13, 15, 16 and 24), and typing slips of the ORACC transliteration were replaced by
the tablet's reading (problem 2, the root 29;30; problem 11, the sum 49 + 1,04 = 1,53; problem 16, the product
0;30 x 0;20 = 0;10; see `OldestOpen.BM13901`). The other conjuncts of those entries are as the second formalizer
wrote them.
-/

namespace OldestOpen.BM13901.Alt

/-!
## Problems 1 and 2 (obv. i 1-8)

Reading: the tablet's own text, errors included; signs the editor restores ([ ], ⸢ ⸣) are formalized and marked
"restored".

Sexagesimal numbers are rationals with the edition's place values:
0;45 = 3/4, 0;30 = 1/2, 0;15 = 1/4, 14 30 = 870, 14 30;15 = 3481/4, 29;30 = 59/2.

Note on problem 2: the ORACC transliteration prints 28.30 in obv. i 7 and obv. i 8, but that is not the tablet's
reading. Høyrup's transliteration (Algebra in Cuneiform 2017, App. B, from Lengths, Widths, Surfaces 2002) reads
29,30 in both lines with no error mark; Robson's own translation of both lines gives 29;30; and the preserved result
30 is 29;30 + 0;30. "28.30" is a typing slip of the digital transliteration, so the tablet's 29;30 is formalized.
-/

/-- Problem 1 (obv. i 1): "I summed the area and my square-side and it was 0;45."
The square-side `s` satisfies `s ^ 2 + s = 0;45`. Over the positive rationals the only solution is `0;30`.
Reading: restored (A.ŠA₃[{am}], ak-⸢mur-ma⸣). -/
def P01Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 + s = 3 / 4} = {1 / 2}

/-- Problem 1, the stated answer (obv. i 3-4): "the square-side is 0;30" satisfies the condition
`area + side = 0;45`. -/
def P01Answer : Prop :=
  (1 / 2 : ℚ) ^ 2 + 1 / 2 = 3 / 4

/-- Problem 1, the computation (obv. i 1-4), each stated equality as written:
* "1 te-he-pe [30]": half of 1 is 0;30 (the 30 is restored);
* "30 u₃ 30 tu-uš-ta-kal", whose result 15 is the 0;15 added next: 0;30 times 0;30 is 0;15;
* "15 a-na 45 tu-ṣa-ab-ma 1": 0;15 added to 0;45 is 1;
* "1-E 1 IB₂.SI₈": 1 squares 1 (1 is the square root of 1);
* "30 ... ŠA₃-BA 1 ta-na-sa₃-ah-ma 30": 0;30 taken from 1 leaves 0;30, the square-side. -/
def P01Steps : Prop :=
  (1 : ℚ) / 2 = 1 / 2 ∧
  (1 / 2 : ℚ) * (1 / 2) = 1 / 4 ∧
  (3 / 4 : ℚ) + 1 / 4 = 1 ∧
  ((1 : ℚ) ^ 2 = 1 ∧ 0 ≤ (1 : ℚ)) ∧
  (1 : ℚ) - 1 / 2 = 1 / 2

/-- Problem 2 (obv. i 5): "I took away my square-side from inside the area and it was 14 30."
The square-side `s` satisfies `s ^ 2 - s = 14 30 = 870`. Over the positive rationals the only solution is `30`
(the other root of `s ^ 2 - s - 870 = 0` is `-29`). Reading: restored ([as]-⸢su₂⸣-uh-ma). -/
def P02Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - s = 870} = {30}

/-- Problem 2, the stated answer (obv. i 8): "the square-side is 30" satisfies the condition
`area - side = 14 30`. -/
def P02Answer : Prop :=
  (30 : ℚ) ^ 2 - 30 = 870

/-- Problem 2, the computation (obv. i 5-8), each stated equality as written:
* "1 te-he-pe 30": half of 1 is 0;30;
* "30 u₃ 30 tu-uš-ta-kal", whose result 15 is the 0;15 added next: 0;30 times 0;30 is 0;15;
* "15 a-⸢na 14⸣.[30 tu-ṣa]-ab-ma 14.30.⸢15⸣": 0;15 added to 14 30 is 14 30;15 (restored);
* "14,30,15.e 29,30 íb.si₈" (Høyrup's transliteration; ORACC prints 28.30): 14 30;15 squares 29;30;
* "30 ša tu-uš-ta-ki-lu a-na 29,30 tu-ṣa-ab-ma 30" (Høyrup; ORACC prints 28.30): 0;30 added to 29;30 is 30. -/
def P02Steps : Prop :=
  (1 : ℚ) / 2 = 1 / 2 ∧
  (1 / 2 : ℚ) * (1 / 2) = 1 / 4 ∧
  (870 : ℚ) + 1 / 4 = 3481 / 4 ∧
  ((59 / 2 : ℚ) ^ 2 = 3481 / 4 ∧ 0 ≤ (59 / 2 : ℚ)) ∧
  (59 / 2 : ℚ) + 1 / 2 = 30

/-!
## Problem 3 (obv. i 9-15)

Numbers are rationals with the edition's sexagesimal place values, e.g. 0;20 = 20 / 60,
0;13 20 = 13 / 60 + 20 / 60 ^ 2, 1;30 = 1 + 30 / 60.

Problem 3: "I took away a third of the area. I added a third of the square-side to inside the
area and it was 0;20." With s the square-side and s ^ 2 the area:
s ^ 2 - s ^ 2 / 3 + s / 3 = 0;20. Since 2 s ^ 2 + s - 1 = (2 s - 1) (s + 1), the only positive
solution is s = 1 / 2 (= 0;30).
-/

/-- Problem 3 (obv. i 9-10): a third of the area taken away, a third of the square-side added,
the result is 0;20. Find the square-side: the positive solutions are exactly 1/2.
(`as-su₂-<uh>`: the editor supplies the omitted final sign of the verb "I took away".) -/
def P03Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - s ^ 2 / 3 + s / 3 = 20 / 60} = {1 / 2}

/-- Problem 3, stated answer (obv. i 15): the square-side [0;30] (restored) satisfies the
problem's condition. -/
def P03Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 - (30 / 60 : ℚ) ^ 2 / 3 + (30 / 60 : ℚ) / 3 = 20 / 60

/-- Problem 3, the computation (obv. i 10-15), each stated equality as the text has it
(bracketed parts restored by the editor):
- i 11: a third of 1, the projection, [taken away] leaves 0;40;
- i 11-12: 0;40 times 0;20 is 0;13 20;
- i 12-13: [half of the] third, 0;20, is 0;10;
- i 13: 0;10 and [0;10 combined is 0;01 40] (restored);
- i 13-14: [0;01 40] added to 0;13 20 is 0;15;
- i 14: 0;15 [squares] 0;30;
- i 14: [0;10 from inside 0;30] taken away is 0;20;
- i 15: the reciprocal of 0;40 [is 1;30];
- i 15: [1;30 times 0;20 is 0;30], the square-side. -/
def P03Steps : Prop :=
  (1 : ℚ) - 1 / 3 = 40 / 60 ∧
  (40 / 60 : ℚ) * (20 / 60) = 13 / 60 + 20 / 60 ^ 2 ∧
  (20 / 60 : ℚ) / 2 = 10 / 60 ∧
  (10 / 60 : ℚ) * (10 / 60) = 1 / 60 + 40 / 60 ^ 2 ∧
  (13 / 60 + 20 / 60 ^ 2 : ℚ) + (1 / 60 + 40 / 60 ^ 2) = 15 / 60 ∧
  ((30 / 60 : ℚ) ^ 2 = 15 / 60 ∧ (0 : ℚ) ≤ 30 / 60) ∧
  (30 / 60 : ℚ) - 10 / 60 = 20 / 60 ∧
  (40 / 60 : ℚ) * (1 + 30 / 60) = 1 ∧
  (1 + 30 / 60 : ℚ) * (20 / 60) = 30 / 60

/-!
## Problem 4 (obv. i 16-23)

Numbers are rationals with the place values of Robson's ORACC DCCMT edition (P254406):
`4.46.40` = 4 46;40 = `4 * 60 + 46 + 40 / 60`, `3.11.06.40` = 3 11;06 40, `13.50` = 13;50, and so on.
The reading is the tablet's text as the edition gives it, errors included. Much of the passage is restored by the
editor (square brackets); the restored readings are formalized as given (reading: restored). In particular the
transliteration restores `3.11.[21.30]` in obv. i 21 (the correct sum is 3 11;21 40) and `[ŠA₃-BA 13.40]` in
obv. i 22 (the square root found was 13;50).

The problem: a third of the area (the square of the side `s`) is taken away, then the area (what is left) and the
side are summed, giving 4 46;40. So `s ^ 2 - s ^ 2 / 3 + s = 4 46;40`, whose only positive solution is `s = 20`
(`2 s ^ 2 + 3 s - 860 = 0`, i.e. `(s - 20) (2 s + 43) = 0`).
-/

/-- Problem 4 (obv. i 16-17): "I took away a third of the area. I summed the area and my square-side: it was
4 46;40." Solution set over the positive rationals: the side is 20. -/
def P04Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - s ^ 2 / 3 + s = 4 * 60 + 46 + 40 / 60} = {20}

/-- Problem 4, the text's answer (obv. i 22-23): "20 is the square-side". The stated side satisfies the
problem's condition. -/
def P04Answer : Prop :=
  (20 : ℚ) ^ 2 - (20 : ℚ) ^ 2 / 3 + 20 = 4 * 60 + 46 + 40 / 60

/-- Problem 4, the solution procedure (obv. i 17-23): the five correct values it states, each as written, in
order:
* take away a third of 1, the projection: 0;40 is left (o i 17-18; the 40 restored);
* 0;40 times 4 46;40 is 3 11;06 40 (o i 18-19; partly restored);
* half of 1, the projection, is 0;30 (o i 19; "half of 1" restored, 30 damaged);
* 0;30 times 0;30 ("combine") is 0;15 (o i 19-20; 15 restored);
* 1;30 times 13;20 is 20, the square-side (o i 22-23; 1.30 restored, 13.20 preserved, 20 damaged).
Between the fourth and fifth steps the passage states three wrong values, all inside the editor's restoration:
0;15 added to 3 11;06 40 gives 3 11;21 30; 3 11;21 30 squares 13;50; 0;30 taken away from 13;40 leaves 13;20.
They are slips of the edition, not claims of the tablet, so they are not entries and are not repeated here.
The reciprocal of 0;40 (1;30) is not written on the tablet (the edition supplies it in angle brackets), so it is
not one of the stated equalities. -/
def P04Steps : Prop :=
  (1 : ℚ) - 1 / 3 = 40 / 60 ∧
  (40 / 60 : ℚ) * (4 * 60 + 46 + 40 / 60) = 3 * 60 + 11 + 6 / 60 + 40 / 60 ^ 2 ∧
  (1 : ℚ) / 2 = 30 / 60 ∧
  (30 / 60 : ℚ) * (30 / 60) = 15 / 60 ∧
  (1 + 30 / 60 : ℚ) * (13 + 20 / 60) = 20

/-!
## Problems 5 and 6 (obv. i 24-34)

Numbers are rationals with the edition's sexagesimal place values
(e.g. 0;26 40 = 26/60 + 40/60^2). Most of both problems lies in the break; the
statements below formalize the editor's restorations (reading: restored).
-/

/-- Problem 5 (obv. i 24-29, reading: restored). "I summed the area and my square-side
and a third of my square-side and it was 0;55." Over the positive rationals the only
square-side is 0;30 (the other root of the quadratic is -11/6). -/
def P05Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 + s + 1 / 3 * s = 55 / 60} = {30 / 60}

/-- Problem 5, the text's answer (obv. i 28-29, reading: restored): the square-side
0;30 satisfies "area + square-side + a third of the square-side = 0;55". -/
def P05Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + 30 / 60 + 1 / 3 * (30 / 60) = 55 / 60

/-- Problem 5, the stated computation (obv. i 25-29, reading: restored):
1 + a third of 1 = 1;20; its half is 0;40; 0;40 times 0;40 is 0;26 40;
0;26 40 + 0;55 = 1;21 40; 1;21 40 squares 1;10; 1;10 - 0;40 = 0;30. -/
def P05Steps : Prop :=
  (1 : ℚ) + 1 / 3 * 1 = 1 + 20 / 60 ∧
  (1 + 20 / 60 : ℚ) / 2 = 40 / 60 ∧
  (40 / 60 : ℚ) * (40 / 60) = 26 / 60 + 40 / 60 ^ 2 ∧
  (26 / 60 + 40 / 60 ^ 2 : ℚ) + 55 / 60 = 1 + 21 / 60 + 40 / 60 ^ 2 ∧
  ((1 + 10 / 60 : ℚ) ^ 2 = 1 + 21 / 60 + 40 / 60 ^ 2 ∧ (0 : ℚ) ≤ 1 + 10 / 60) ∧
  (1 + 10 / 60 : ℚ) - 40 / 60 = 30 / 60

/-- Problem 6 (obv. i 30-34, reading: restored). "I summed the area and two-thirds of my
square-side and it was 0;35." Over the positive rationals the only square-side is 0;30
(the other root is -7/6). -/
def P06Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 + 2 / 3 * s = 35 / 60} = {30 / 60}

/-- Problem 6, the text's answer (obv. i 34): the square-side 0;30 satisfies
"area + two-thirds of the square-side = 0;35". -/
def P06Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + 2 / 3 * (30 / 60) = 35 / 60

/-- Problem 6, the stated computation (obv. i 31-34, reading: restored):
two-thirds of 1 is 0;40; its half is 0;20; 0;20 times 0;20 is 0;06 40;
0;06 40 + 0;35 = 0;41 40; 0;41 40 squares 0;50; 0;50 - 0;20 = 0;30. -/
def P06Steps : Prop :=
  (2 / 3 : ℚ) * 1 = 40 / 60 ∧
  (40 / 60 : ℚ) / 2 = 20 / 60 ∧
  (20 / 60 : ℚ) * (20 / 60) = 6 / 60 + 40 / 60 ^ 2 ∧
  (6 / 60 + 40 / 60 ^ 2 : ℚ) + 35 / 60 = 41 / 60 + 40 / 60 ^ 2 ∧
  ((50 / 60 : ℚ) ^ 2 = 41 / 60 + 40 / 60 ^ 2 ∧ (0 : ℚ) ≤ 50 / 60) ∧
  (50 / 60 : ℚ) - 20 / 60 = 30 / 60

/-!
## Problems 7 and 8 (obv. i 35 - obv. ii 2)

Written from the passages only. Numbers are rationals with the
edition's sexagesimal place values, written out digit by digit
(e.g. `0;21 40` is `21 / 60 + 40 / 3600`, `1 08;45` is `60 + 8 + 45 / 60`).

Almost all of both problems is restored by the editor (square brackets); the restored
text is formalized and marked `reading: restored` in the comments.
-/

/-- Problem 7 (obv. i 35-42), reading: restored.
"[I summed my square-side seven times and the area] eleven times [and it was 6;15]."
7 s + 11 s² = 6;15. Over the positive rationals the only square-side is 0;30
(`44 s² + 28 s - 25 = (2 s - 1)(22 s + 25)`). -/
def P07Problem : Prop :=
  {s : ℚ | 0 < s ∧ 7 * s + 11 * s ^ 2 = 6 + 15 / 60} = {30 / 60}

/-- Problem 7, the text's answer (obv. i 41-42), reading: restored.
"[The square side is 0;30.]" The stated square-side satisfies the condition. -/
def P07Answer : Prop :=
  7 * (30 / 60 : ℚ) + 11 * (30 / 60 : ℚ) ^ 2 = 6 + 15 / 60

/-- Problem 7, the worked steps (obv. i 36-42), reading: restored.
- "You multiply 11 by 6;15 [and (it is) 1 08;45]"
- "You break off [half of 7]" ... 3;30
- "[You combine] 3;30 and 3;30" ... 12;15
- "You add [12;15 to 1 08;45] and [1 21]"
- "[1 21 squares 9]"
- "[You take away 3;30 ... from the middle of 9 and you write down 5;30]"
- "[The reciprocal of] 11 cannot be solved": 11 has no reciprocal that is a finite
  sexagesimal number
- "[What should I put down by 11 that] will give me [5;30]? [Its quotient is 0;30.]" -/
def P07Steps : Prop :=
  (11 : ℚ) * (6 + 15 / 60) = 60 + 8 + 45 / 60 ∧
  (7 : ℚ) / 2 = 3 + 30 / 60 ∧
  (3 + 30 / 60 : ℚ) * (3 + 30 / 60) = 12 + 15 / 60 ∧
  (12 + 15 / 60 : ℚ) + (60 + 8 + 45 / 60) = 60 + 21 ∧
  ((9 : ℚ) ^ 2 = 60 + 21 ∧ (0 : ℚ) ≤ 9) ∧
  (9 : ℚ) - (3 + 30 / 60) = 5 + 30 / 60 ∧
  (¬ ∃ n m : ℕ, (11 : ℚ) * ((m : ℚ) / 60 ^ n) = 1) ∧
  (11 : ℚ) * (30 / 60) = 5 + 30 / 60

/-- Problem 8 (obv. i 43 - ii 2), reading: restored.
"[I summed the areas of my two square-sides and] (it was) 0;21 40.
[And I summed my square-sides and it was 0;50]."
x² + y² = 0;21 40, x + y = 0;50. The statement does not say which square-side is the
larger, so as ordered pairs of positive rationals both orders of 0;30 and 0;20 solve it. -/
def P08Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 21 / 60 + 40 / 3600 ∧ p.1 + p.2 = 50 / 60} =
    {(30 / 60, 20 / 60), (20 / 60, 30 / 60)}

/-- Problem 8, the text's answer (obv. ii 1-2), reading: restored.
"[the first square-side is 0;30]" ... "[the second square-side is 0;20]".
The stated square-sides satisfy both conditions. -/
def P08Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + (20 / 60 : ℚ) ^ 2 = 21 / 60 + 40 / 3600 ∧
  (30 / 60 : ℚ) + 20 / 60 = 50 / 60

/-- Problem 8, the worked steps (obv. i 44 - ii 2), reading: restored.
- "You break [off half of 0;21] 40. [You write down 0;10 50.]"
- "[You break off half of 0;50.]" ... 0;25
- "You combine [0;25 and 0;25]" ... 0;10 25
- "[You take away 0;10 25 from the middle of 0;10 50 and 0;00 25]"
- "[0;00 25] squares [0;05]"
- "You add 0;05 to the first 0;25 [and the first square-side is 0;30]"
- "You take away 0;05 from the second 0;25 and [the second square-side is 0;20]" -/
def P08Steps : Prop :=
  (21 / 60 + 40 / 3600 : ℚ) / 2 = 10 / 60 + 50 / 3600 ∧
  (50 / 60 : ℚ) / 2 = 25 / 60 ∧
  (25 / 60 : ℚ) * (25 / 60) = 10 / 60 + 25 / 3600 ∧
  (10 / 60 + 50 / 3600 : ℚ) - (10 / 60 + 25 / 3600) = 25 / 3600 ∧
  ((5 / 60 : ℚ) ^ 2 = 25 / 3600 ∧ (0 : ℚ) ≤ 5 / 60) ∧
  (25 / 60 : ℚ) + 5 / 60 = 30 / 60 ∧
  (25 / 60 : ℚ) - 5 / 60 = 20 / 60

/-!
## Problems 9 and 10 (obv. ii 3-18)

Sexagesimal numbers are written with their place values made explicit, e.g.
`0;21 40` is `21 / 60 + 40 / 60 ^ 2` and `1 25` is `1 * 60 + 25`.
-/

/-- Problem 9 (obv. ii 3-4): the sum of the areas of two squares is 0;21 40 (the 40 is
restored by the editor), and one square-side exceeds the other by 0;10. Pairs are
(the square-side that exceeds, the other square-side). The unique positive solution is
(0;30, 0;20). -/
def P09Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 21 / 60 + 40 / 60 ^ 2 ∧
      p.1 - p.2 = 10 / 60} =
    {((30 / 60 : ℚ), (20 / 60 : ℚ))}

/-- Problem 9 answer (obv. ii 8-10): the stated square-sides 0;30 and 0;20 satisfy the
problem's conditions. -/
def P09Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + (20 / 60 : ℚ) ^ 2 = 21 / 60 + 40 / 60 ^ 2 ∧
    (30 / 60 : ℚ) - 20 / 60 = 10 / 60

/-- Problem 9 procedure (obv. ii 5-10), each stated computation as stated. -/
def P09Steps : Prop :=
  -- half of 0;21 40 is 0;10 50
  (21 / 60 + 40 / 60 ^ 2 : ℚ) / 2 = 10 / 60 + 50 / 60 ^ 2 ∧
  -- half of 0;10 is 0;05
  (10 / 60 : ℚ) / 2 = 5 / 60 ∧
  -- 0;05 combined with 0;05 is 0;00 25
  (5 / 60 : ℚ) * (5 / 60) = 25 / 60 ^ 2 ∧
  -- 0;10 50 minus 0;00 25 is 0;10 25
  (10 / 60 + 50 / 60 ^ 2 : ℚ) - 25 / 60 ^ 2 = 10 / 60 + 25 / 60 ^ 2 ∧
  -- 0;10 25 squares 0;25
  ((25 / 60 : ℚ) ^ 2 = 10 / 60 + 25 / 60 ^ 2 ∧ 0 ≤ (25 / 60 : ℚ)) ∧
  -- 0;25 plus 0;05 is the square-side 0;30
  (25 / 60 : ℚ) + 5 / 60 = 30 / 60 ∧
  -- 0;25 minus 0;05 is the second square-side 0;20
  (25 / 60 : ℚ) - 5 / 60 = 20 / 60

/-- Problem 10 (obv. ii 11-12): the sum of the areas of two squares is 21;15, and one
square-side is less than the other by a seventh (of the other). Pairs are
(the square-side that is less, the other square-side). The unique positive solution is
(3, 3;30). -/
def P10Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 21 + 15 / 60 ∧
      p.2 - p.1 = p.2 / 7} =
    {((3 : ℚ), (3 + 30 / 60 : ℚ))}

/-- Problem 10 answer (obv. ii 17-18): the stated first square-side 3;30 and second
square-side 3 satisfy the problem's conditions (the second is less than the first by a
seventh of the first). -/
def P10Answer : Prop :=
  (3 + 30 / 60 : ℚ) ^ 2 + (3 : ℚ) ^ 2 = 21 + 15 / 60 ∧
    (3 + 30 / 60 : ℚ) - 3 = (3 + 30 / 60 : ℚ) / 7

/-- Problem 10 procedure (obv. ii 13-18), each stated computation as stated. -/
def P10Steps : Prop :=
  -- 7 combined with 7 is 49
  (7 : ℚ) * 7 = 49 ∧
  -- 6 combined with 6 is 36
  (6 : ℚ) * 6 = 36 ∧
  -- 36 and 49 summed is 1 25
  (36 : ℚ) + 49 = 1 * 60 + 25 ∧
  -- the reciprocal of 1 25 cannot be solved: no finite sexagesimal number is its reciprocal
  (¬ ∃ n : ℕ, ∃ m : ℤ, (1 * 60 + 25 : ℚ) * ((m : ℚ) / 60 ^ n) = 1) ∧
  -- what put down by 1 25 gives 21;15? 0;15
  (1 * 60 + 25 : ℚ) * (15 / 60) = 21 + 15 / 60 ∧
  -- 0;15 squares 0;30
  ((30 / 60 : ℚ) ^ 2 = 15 / 60 ∧ 0 ≤ (30 / 60 : ℚ)) ∧
  -- 0;30 times 7 is the first square-side 3;30
  (30 / 60 : ℚ) * 7 = 3 + 30 / 60 ∧
  -- 0;30 times 6 is the second square-side 3
  (30 / 60 : ℚ) * 6 = 3

/-!
## Problem 11 (obv. ii 19-26)

Numbers are rationals with the edition's place values (sexagesimal, written out as
`a * 60 + b` or `a + b / 60`):
* `28.15` = 28;15 = `28 + 15 / 60`
* `1.04` = 1 04 = `1 * 60 + 4` (= 64)
* `1.53` = 1 53 = `1 * 60 + 53` (= 113)
* `15` = 0;15 = `15 / 60`, `30` = 0;30 = `30 / 60`, `3.30` = 3;30 = `3 + 30 / 60`

"A square-side exceeds the (other) square-side by a seventh" (o ii 20): the first side
exceeds the second by a seventh of the second, `x - y = y / 7`; the text's own procedure
(the factors 8 and 7, o ii 21) confirms this reading.
-/

/-- Problem 11 (o ii 19-20): the areas of my two squares summed to 28;15; one square-side
exceeds the other by a seventh (of the other). Find the two sides. Solution set over
positive rationals, as ordered pairs (first side, second side): exactly (4, 3;30). -/
def P11Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 28 + 15 / 60 ∧ p.1 - p.2 = p.2 / 7} =
    {((4 : ℚ), (3 + 30 / 60 : ℚ))}

/-- The text's answer (o ii 25-26): first side 4, second side 3;30. These values satisfy
the problem's conditions: the areas sum to 28;15, and 4 exceeds 3;30 by a seventh of 3;30. -/
def P11Answer : Prop :=
  (4 : ℚ) ^ 2 + (3 + 30 / 60 : ℚ) ^ 2 = 28 + 15 / 60 ∧
    (4 : ℚ) - (3 + 30 / 60) = (3 + 30 / 60 : ℚ) / 7

/-- The stated computations of the solution procedure (o ii 21-26), each as written:
* o ii 21 "8 and 8 you combine: 1.04" — `8 * 8 = 1 04`
* o ii 22 "7 and 7 you combine: 49" — `7 * 7 = 49` (49 restored, ⸢ ⸣; reading: restored)
* o ii 22 "49 and 1.04 you sum: 1.53" — `49 + 1 04 = 1 53`. The ORACC transliteration prints
  1.06 for the second addend, unmarked; that is a typing slip of the digital transliteration
  (Robson's translation "You sum 49 and 1 04: 1 53"; H. Brunke, CDLP 21.0 (2021), p. 9,
  after Neugebauer 1937, reads 01 04), so the tablet's 1 04 is formalized.
* o ii 23 "the reciprocal of 1.53 cannot be solved" — 1 53 has no finite sexagesimal
  reciprocal: no `n / 60 ^ k` times 1 53 gives 1
* o ii 23-24 "what should I put by 1.53 that gives me 28.15? 0;15" — `1 53 * 0;15 = 28;15`
  (the `[i-na]-⸢di⸣-nam` is restored; reading: restored)
* o ii 24 "0;15 squares 0;30" — `0;30 ^ 2 = 0;15 ∧ 0 ≤ 0;30`
* o ii 25 "0;30 by 8: 4" — `0;30 * 8 = 4`
* o ii 26 "0;30 by 7: 3;30" — `0;30 * 7 = 3;30` -/
def P11Steps : Prop :=
  (8 : ℚ) * 8 = 1 * 60 + 4 ∧
  (7 : ℚ) * 7 = 49 ∧
  (49 : ℚ) + (1 * 60 + 4) = 1 * 60 + 53 ∧
  (¬ ∃ n k : ℕ, (1 * 60 + 53 : ℚ) * ((n : ℚ) / 60 ^ k) = 1) ∧
  (1 * 60 + 53 : ℚ) * (15 / 60) = 28 + 15 / 60 ∧
  ((30 / 60 : ℚ) ^ 2 = 15 / 60 ∧ (0 : ℚ) ≤ 30 / 60) ∧
  (30 / 60 : ℚ) * 8 = 4 ∧
  (30 / 60 : ℚ) * 7 = 3 + 30 / 60

/-!
## Problem 12 (obv. ii 27-35)

Numbers are rationals with the place values of Robson's edition (ORACC DCCMT, P254406),
written digit by digit: `0;10 50` is `10 / 60 + 50 / 60 ^ 2`.

Reading: the tablet's own text. In obv. ii 30-31 the tablet has `1.57.46.40` where the editor
corrects to `1.57.21.40` (transliterated `1.57.21!(46).40`); the scribe's 46 is what is formalized,
and the following difference `17.46.40` is carried as written. `⸢ba⸣` (half) in obv. ii 29 is
restored by the editor and formalized as restored.
-/

/-- Problem 12 (obv. ii 27-28): the areas of my two square-sides summed are 0;21 40, my two
square-sides combined (multiplied) are 0;10. Solution set over positive rationals: the two
square-sides are 0;30 and 0;20, in either order (the statement does not order them). -/
def P12Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 21 / 60 + 40 / 60 ^ 2 ∧
      p.1 * p.2 = 10 / 60} =
    {(30 / 60, 20 / 60), (20 / 60, 30 / 60)}

/-- Problem 12, the text's answer (obv. ii 32-35): first square-side 0;30, second 0;20,
satisfy the problem's conditions. -/
def P12Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + (20 / 60 : ℚ) ^ 2 = 21 / 60 + 40 / 60 ^ 2 ∧
    (30 / 60 : ℚ) * (20 / 60 : ℚ) = 10 / 60

/-- Problem 12, the worked steps (obv. ii 29-35), each equality as the tablet states it, except the
two wrong ones, which are their own entries (`P12Error1`: 0;10 50 times 0;10 50 is 0;01 57 46 40;
`P12Error2`: 0;00 17 46 40 squares 0;04 10). The subtraction in ii 31 uses the tablet's wrong
minuend 0;01 57 46 40 as written; the subtraction itself is right. -/
def P12Steps : Prop :=
  -- ii 29: half of 0;21 40 is 0;10 50
  (21 / 60 + 40 / 60 ^ 2 : ℚ) / 2 = 10 / 60 + 50 / 60 ^ 2 ∧
  -- ii 30: 0;10 times 0;10 is 0;01 40
  (10 / 60 : ℚ) * (10 / 60) = 1 / 60 + 40 / 60 ^ 2 ∧
  -- ii 31: 0;01 57 46 40 minus 0;01 40 is 0;00 17 46 40 (tablet's 46)
  (1 / 60 + 57 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) - (1 / 60 + 40 / 60 ^ 2) =
      17 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 ∧
  -- ii 32: 0;04 10 added to 0;10 50 is 0;15
  (10 / 60 + 50 / 60 ^ 2 : ℚ) + (4 / 60 + 10 / 60 ^ 2) = 15 / 60 ∧
  -- ii 32: 0;15 squares 0;30
  ((30 / 60 : ℚ) ^ 2 = 15 / 60 ∧ (0 : ℚ) ≤ 30 / 60) ∧
  -- ii 34: 0;04 10 taken away from 0;10 50 is 0;06 40
  (10 / 60 + 50 / 60 ^ 2 : ℚ) - (4 / 60 + 10 / 60 ^ 2) = 6 / 60 + 40 / 60 ^ 2 ∧
  -- ii 34: 0;06 40 squares 0;20
  ((20 / 60 : ℚ) ^ 2 = 6 / 60 + 40 / 60 ^ 2 ∧ (0 : ℚ) ≤ 20 / 60)

/-- Problem 12, error 1 (obv. ii 29-30): 0;10 50 times 0;10 50 is 0;01 57 46 40, as the tablet
writes it (correct: 0;01 57 21 40). False. -/
def P12Error1 : Prop :=
  (10 / 60 + 50 / 60 ^ 2 : ℚ) * (10 / 60 + 50 / 60 ^ 2) =
    1 / 60 + 57 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4

/-- Problem 12, error 2 (obv. ii 31): 0;00 17 46 40 squares 0;04 10, as the tablet writes it
(0;04 10 squared is 0;00 17 21 40). False. -/
def P12Error2 : Prop :=
  (4 / 60 + 10 / 60 ^ 2 : ℚ) ^ 2 = 17 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 ∧
    (0 : ℚ) ≤ 4 / 60 + 10 / 60 ^ 2

/-!
## Problem 13 (obv. ii 36-43)

Numbers are rationals with the edition's sexagesimal place values:
0;28 20 = 28/60 + 20/60^2, 0;01 40 = 1/60 + 40/60^2, 0;10 = 10/60, 0;40 = 40/60;
4, 1, 16, 17 are integers.

Reading: the tablet's own text, errors included. In obv. ii 39 the tablet writes 16 for the
sum 1 + 16 (the editor emends to 17!(16)); that slip is formalized as written. In obv. ii 42 the
editor restores half-bracketed signs in iš-ti-a-⸢at⸣ ("first"), which carry no number.
-/

/-- Problem 13 (obv. ii 36-37): "I summed the areas of my two square-sides and (it was) 0;28 20.
A square-side was a quarter of the (other) square-side."
Find the two square-sides. Pairs are (first side, second side), the second being a quarter of
the first (the text's answer calls 0;40 the first and 0;10 the second). Over positive rationals
the only solution is (0;40, 0;10). -/
def P13Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 28 / 60 + 20 / 60 ^ 2 ∧ p.2 = p.1 / 4} =
    {((40 / 60 : ℚ), (10 / 60 : ℚ))}

/-- Problem 13, stated answer (obv. ii 42-43): the first square-side is 0;40 and the second is
0;10. These satisfy the problem's conditions: the areas sum to 0;28 20, and the second side is
a quarter of the first. -/
def P13Answer : Prop :=
  (40 / 60 : ℚ) ^ 2 + (10 / 60 : ℚ) ^ 2 = 28 / 60 + 20 / 60 ^ 2 ∧
    (10 / 60 : ℚ) = (40 / 60 : ℚ) / 4

/-- Problem 13, procedure (obv. ii 38-43), each stated result as the tablet writes it, except the
wrong sum of ii 39, which is its own entry (`P13Error1` below):
* ii 38: "You combine 4 and 4: 16."
* ii 39: "You combine 1 and 1" (no result stated, so not formalized). "You sum 1 and 16 and (it
  is) 16" (tablet 16; editor emends to 17): this is `P13Error1`, so it is not repeated here;
  the steps entry holds the correct stated values and the slip is counted once, in the error
  entry, as the entry list splits it.
* ii 40: "The reciprocal of 17 cannot be solved": 17 has no reciprocal that is a finite
  sexagesimal number k / 60^n.
* ii 40-41: "What should I put down by 17 that will give me 0;28 20? 0;01 40":
  17 × 0;01 40 = 0;28 20.
* ii 41: "0;01 40 squares 0;10."
* ii 42: "You multiply 0;10 by 4 and the first square-side is 0;40."
* ii 43: "You multiply 0;10 by 1 and the second square-side is 0;10." -/
def P13Steps : Prop :=
  (4 : ℚ) * 4 = 16 ∧
    (¬ ∃ k n : ℕ, (17 : ℚ) * ((k : ℚ) / 60 ^ n) = 1) ∧
    (17 : ℚ) * (1 / 60 + 40 / 60 ^ 2) = 28 / 60 + 20 / 60 ^ 2 ∧
    ((10 / 60 : ℚ) ^ 2 = 1 / 60 + 40 / 60 ^ 2 ∧ 0 ≤ (10 / 60 : ℚ)) ∧
    (10 / 60 : ℚ) * 4 = 40 / 60 ∧
    (10 / 60 : ℚ) * 1 = 10 / 60

/-- Problem 13, scribal error (obv. ii 39): "You sum 1 and 16 and (it is) 16", as written on the
tablet (the editor's reading is 17!(16)). False as stated. -/
def P13Error1 : Prop :=
  (1 : ℚ) + 16 = 16

/-!
## Problem 14 (obv. ii 44 - rev. i 8')

Numbers are rationals with the edition's sexagesimal place values, e.g.
0;25 25 = 25/60 + 25/60², 1;26 40 = 1 + 26/60 + 40/60².

The two unknowns are the first square-side `x` and the second square-side `y`.
The text's own solution (rev. i 6'-8') makes the second square-side
"two-thirds of the (other) square-side and 0;05 rods": `y = 2/3 · x + 0;05`.
-/

/-- Problem 14, obv. ii 44-45 (reading: restored; `25.25` is half-bracketed and
`[u₃ 5 NINDA]` "[and 0;05] rods" is restored by the editor).

"I summed the areas of my two square-sides and (it was) 0;25 25. A square-side was
two-thirds of the (other) square-side [and 0;05] rods."

Solution set over positive rationals, as pairs (first square-side, second square-side):
x² + y² = 0;25 25 and y = 2/3 · x + 0;05. The only positive solution is (0;30, 0;25). -/
def P14Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 25 / 60 + 25 / 60 ^ 2 ∧
      p.2 = 2 / 3 * p.1 + 5 / 60} =
    {((30 / 60 : ℚ), (25 / 60 : ℚ))}

/-- Problem 14, answer, rev. i 5'-8' (reading: restored; the values of both square-sides
are restored by the editor, only `30` "0;30" and `5` "0;05" survive on these lines).

"Its quotient (?) is 0;30. [You multiply 0;30 by 1 and] the first square-side is [0;30.
You multiply 0;30 by 0;40 and] you sum [0;20] and [0;05] and the second square-side
[is 0;25]."

The stated values, first square-side 0;30 and second square-side 0;25, satisfy the
problem's conditions. -/
def P14Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + (25 / 60 : ℚ) ^ 2 = 25 / 60 + 25 / 60 ^ 2 ∧
    (25 / 60 : ℚ) = 2 / 3 * (30 / 60) + 5 / 60

/-- Problem 14, the procedure, obv. ii 46 - rev. i 8' (reading: restored; most of the
procedure is in the editor's restoration, including the 2-3 missing lines).

The stated equalities in order. Where the text gives an operation and its result is the
operand named in the next step, that result is the stated one:
* [You combine] 0;05 and 0;05 (0;00 25, taken away next).
* [You take away 0;00 25 from the middle of 0;25 25 and you write down 0;25.]
* [You combine 1 and 1: 1.]
* [You combine 0;40 and 0;40] (0;26 40, summed next).
* [You sum 0;26 40 and 1] (1;26 40, multiplied next).
* [You multiply 1;26 40 by 0;25 and you write down 0;36 06 40.]
* You [multiply 0;05 by] 0;40 (0;03 20, combined next).
* [You multiply 0;03 20 by 0;03 20] (0;00 11 06 40, added next).
* [You add 0;00 11 06 40] to 0;36 06 40 [and 0;36 17 46 40.]
* [0;36 17 46 40 squares 0;46 40.]
* [You take away 0;03] 20 that you combined [from the middle of 0;46 40] and you write
  down 0;43 20.
* [The reciprocal of 1;26 40 cannot] be solved: 1;26 40 has no finite sexagesimal
  reciprocal, i.e. no `n / 60 ^ k` times 1;26 40 is 1.
* What [should I put down] by 1;26 40 [that] will give me [0;43 20]? Its quotient (?) is
  0;30: 1;26 40 · 0;30 = 0;43 20.
* [You multiply 0;30 by 1 and] the first square-side is [0;30.]
* [You multiply 0;30 by 0;40] (0;20, summed next).
* you sum [0;20] and [0;05] and the second square-side [is 0;25]. -/
def P14Steps : Prop :=
  -- [You combine] 0;05 and 0;05: 0;00 25
  (5 / 60 : ℚ) * (5 / 60) = 25 / 60 ^ 2 ∧
  -- take away 0;00 25 from 0;25 25: 0;25
  (25 / 60 + 25 / 60 ^ 2 : ℚ) - 25 / 60 ^ 2 = 25 / 60 ∧
  -- combine 1 and 1: 1
  (1 : ℚ) * 1 = 1 ∧
  -- combine 0;40 and 0;40: 0;26 40
  (40 / 60 : ℚ) * (40 / 60) = 26 / 60 + 40 / 60 ^ 2 ∧
  -- sum 0;26 40 and 1: 1;26 40
  (26 / 60 + 40 / 60 ^ 2 : ℚ) + 1 = 1 + 26 / 60 + 40 / 60 ^ 2 ∧
  -- multiply 1;26 40 by 0;25: 0;36 06 40
  (1 + 26 / 60 + 40 / 60 ^ 2 : ℚ) * (25 / 60) = 36 / 60 + 6 / 60 ^ 2 + 40 / 60 ^ 3 ∧
  -- multiply 0;05 by 0;40: 0;03 20
  (5 / 60 : ℚ) * (40 / 60) = 3 / 60 + 20 / 60 ^ 2 ∧
  -- multiply 0;03 20 by 0;03 20: 0;00 11 06 40
  (3 / 60 + 20 / 60 ^ 2 : ℚ) * (3 / 60 + 20 / 60 ^ 2) =
    11 / 60 ^ 2 + 6 / 60 ^ 3 + 40 / 60 ^ 4 ∧
  -- add 0;00 11 06 40 to 0;36 06 40: 0;36 17 46 40
  (36 / 60 + 6 / 60 ^ 2 + 40 / 60 ^ 3 : ℚ) + (11 / 60 ^ 2 + 6 / 60 ^ 3 + 40 / 60 ^ 4) =
    36 / 60 + 17 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 ∧
  -- 0;36 17 46 40 squares 0;46 40
  ((46 / 60 + 40 / 60 ^ 2 : ℚ) ^ 2 = 36 / 60 + 17 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 ∧
    0 ≤ (46 / 60 + 40 / 60 ^ 2 : ℚ)) ∧
  -- take away 0;03 20 from 0;46 40: 0;43 20
  (46 / 60 + 40 / 60 ^ 2 : ℚ) - (3 / 60 + 20 / 60 ^ 2) = 43 / 60 + 20 / 60 ^ 2 ∧
  -- the reciprocal of 1;26 40 cannot be solved (no finite sexagesimal reciprocal)
  (¬ ∃ n k : ℕ, (1 + 26 / 60 + 40 / 60 ^ 2 : ℚ) * ((n : ℚ) / 60 ^ k) = 1) ∧
  -- what by 1;26 40 gives 0;43 20? 0;30
  (1 + 26 / 60 + 40 / 60 ^ 2 : ℚ) * (30 / 60) = 43 / 60 + 20 / 60 ^ 2 ∧
  -- multiply 0;30 by 1: the first square-side is 0;30
  (30 / 60 : ℚ) * 1 = 30 / 60 ∧
  -- multiply 0;30 by 0;40: 0;20
  (30 / 60 : ℚ) * (40 / 60) = 20 / 60 ∧
  -- sum 0;20 and 0;05: the second square-side is 0;25
  (20 / 60 : ℚ) + 5 / 60 = 25 / 60

/-!
## Problem 15 (rev. i 9'-19')

Numbers are rationals with the edition's sexagesimal place values: 0;28 05 is `28 / 60 + 5 / 60 ^ 2`,
1;48 20 is `1 + 48 / 60 + 20 / 60 ^ 2`. "You combine a and b" (tuštakal) and "you multiply a by b"
(tanašši) are `a * b`; "a squares b" is `b ^ 2 = a ∧ 0 ≤ b`.

The tablet's own reading is formalized, errors included, with the editor's restorations of damaged signs.
-/

/-- Problem 15, rev. i 9'-10' (reading: restored). "I summed the areas of my four square-sides: 0;28 05.
(The other square-sides are) two-thirds, a half, a third of the square-side." The second, third and fourth
sides are 2/3, 1/2 and 1/3 of the first (the procedure writes down 1, 0;40, 0;30, 0;20). With the tablet's
total 0;28 05 the first side would satisfy `a ^ 2 = 337 / 1300`, which has no rational solution, so the
solution set over the positive rationals is empty. (With 0;27 05 it would be (0;30, 0;20, 0;15, 0;10).) -/
def P15Problem : Prop :=
  {(a, b, c, d) : ℚ × ℚ × ℚ × ℚ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 28 / 60 + 5 / 60 ^ 2 ∧
      b = 2 / 3 * a ∧ c = 1 / 2 * a ∧ d = 1 / 3 * a} = ∅

/-- Problem 15, rev. i 16'-19' (reading: restored). The stated sides 0;30, 0;20, 0;15 and the fourth side,
which the tablet gives only as the result of "you multiply 0;30 by 0;20" (no number is written), satisfy
the problem's conditions as stated (total 0;28 05). False: their squares sum to 0;27 05. -/
def P15Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + (20 / 60 : ℚ) ^ 2 + (15 / 60 : ℚ) ^ 2 + (30 / 60 * (20 / 60) : ℚ) ^ 2
      = 28 / 60 + 5 / 60 ^ 2 ∧
    (20 / 60 : ℚ) = 2 / 3 * (30 / 60) ∧
    (15 / 60 : ℚ) = 1 / 2 * (30 / 60) ∧
    (30 / 60 * (20 / 60) : ℚ) = 1 / 3 * (30 / 60)

/-- Problem 15, rev. i 11'-19' (reading: restored). The stated computations, as the tablet reads,
except two: the square of rev. i 13', "[you combine 0;20 and 0;30]: 0;06 40" as the transliteration
restores it, whose factors exist only in the editor's restoration (not an entry), and the wrong quotient
`P15Error2`, "what should I put down by 1;48 20 that will give me 0;28 05? 0;15", rev. i 15'-16'.
The others: 1 × 1 = 1 (the editor's excised «1.40» left out); 0;40 × 0;40 = 0;26 40;
0;30 × 0;30 = 0;15; 0;06 40 + 0;15 + 0;26 40 + 1 = 1;48 20; the reciprocal of 1;48 20 "cannot be solved"
(no finite sexagesimal number b with 1;48 20 × b = 1); 0;15 squares 0;30; 0;30 × 1 = 0;30;
0;30 × 0;40 = 0;20; 0;30 × 0;30 = 0;15. The last multiplication, 0;30 × 0;20, has no stated result. -/
def P15Steps : Prop :=
  (1 : ℚ) * 1 = 1 ∧
    (40 / 60 : ℚ) * (40 / 60) = 26 / 60 + 40 / 60 ^ 2 ∧
    (30 / 60 : ℚ) * (30 / 60) = 15 / 60 ∧
    (6 / 60 + 40 / 60 ^ 2 : ℚ) + 15 / 60 + (26 / 60 + 40 / 60 ^ 2) + 1 = 1 + 48 / 60 + 20 / 60 ^ 2 ∧
    (¬ ∃ m n : ℕ, (1 + 48 / 60 + 20 / 60 ^ 2 : ℚ) * (m / 60 ^ n) = 1) ∧
    ((30 / 60 : ℚ) ^ 2 = 15 / 60 ∧ 0 ≤ (30 / 60 : ℚ)) ∧
    (30 / 60 : ℚ) * 1 = 30 / 60 ∧
    (30 / 60 : ℚ) * (40 / 60) = 20 / 60 ∧
    (30 / 60 : ℚ) * (30 / 60) = 15 / 60

/-- Problem 15, rev. i 14'-16' (reading: restored). "What should I put down by 1;48 20 that will give me
0;28 05? [0;15]." As written; false (1;48 20 × 0;15 = 0;27 05). -/
def P15Error2 : Prop :=
  (1 + 48 / 60 + 20 / 60 ^ 2 : ℚ) * (15 / 60) = 28 / 60 + 5 / 60 ^ 2

/-!
## Problem 16 (rev. i 20'-25')

Numbers are rationals with the edition's sexagesimal place values
(e.g. `0;05 = 5 / 60`, `0;01 40 = 1 / 60 + 40 / 60 ^ 2`).
-/

/-- rev. i 20' (reading: restored — "[ša-lu-uš-ti mi-it-har]-tim" is restored by the editor).
"I took away a third of the square-side from inside the area and (it was) 0;05."
Unknown: the square-side `s`; the area is `s ^ 2`. The positive solution is `0;30`. -/
def P16Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 - s / 3 = 5 / 60} = {30 / 60}

/-- rev. i 24'-25' (reading: restored — the final "[30]" is restored by the editor).
The stated square-side `0;30` satisfies the condition of problem 16. -/
def P16Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 - (30 / 60) / 3 = 5 / 60

/-- rev. i 21'-25' (reading: restored). The stated equalities of the procedure, each as written:
* 21' a third of 1 is 0;20
* 22' half of [1] is 0;30
* 22' 0;30 raised to 0;20 is 0;10. The ORACC transliteration prints "30 a-na 30 ta-na-ši-ma 10",
  unmarked; that is a typing slip of the digital transliteration (Robson's translation "You multiply
  0;30 by 0;20 and (it is) 0;10"; H. Brunke, CDLP 21.0 (2021), App. B.2.2, p. 97, after Neugebauer
  1937, reads "30 a-na 20"), so the tablet's 0;20 is formalized.
* 23' [0;10 and 0;10] combined is 0;01 40; 0;01 40 added to 0;05 is [0;06 40]
* 24' [0;06 40 squares 0;20]
* 24'-25' 0;10 added to 0;20 is [0;30], the square-side -/
def P16Steps : Prop :=
  (1 : ℚ) / 3 = 20 / 60 ∧
  (1 : ℚ) / 2 = 30 / 60 ∧
  (30 / 60 : ℚ) * (20 / 60) = 10 / 60 ∧
  (10 / 60 : ℚ) * (10 / 60) = 1 / 60 + 40 / 60 ^ 2 ∧
  (1 / 60 + 40 / 60 ^ 2 : ℚ) + 5 / 60 = 6 / 60 + 40 / 60 ^ 2 ∧
  ((20 / 60 : ℚ) ^ 2 = 6 / 60 + 40 / 60 ^ 2 ∧ (0 : ℚ) ≤ 20 / 60) ∧
  (10 / 60 : ℚ) + 20 / 60 = 30 / 60

/-!
## Problems 17 and 18 (rev. i 26'-46')

Numbers are rationals with the place values of Robson's edition (ORACC DCCMT, P254406):
a sexagesimal number `a b;c d` is written `a * 60 + b + c / 60 + d / 60 ^ 2`.
Square-sides are listed in the order the text names them (first, second, third).
-/

/-- Problem 17 (rev. i 26'-27'). The areas of three squares sum to 10 12;45, and each
square-side is a seventh of the one before it (the word "seventh" is restored by the editor
in a damaged line). The solution set over positive rationals is the single triple
(24;30, 3;30, 0;30). -/
def P17Problem : Prop :=
  {t : ℚ × ℚ × ℚ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 10 * 60 + 12 + 45 / 60 ∧
      t.2.1 = t.1 / 7 ∧ t.2.2 = t.2.1 / 7} =
    {(24 + 30 / 60, 3 + 30 / 60, 30 / 60)}

/-- Problem 17, the text's answer (rev. i 33'-35'): the square-sides 24;30, 3;30, 0;30
satisfy the problem's conditions. -/
def P17Answer : Prop :=
  ((24 + 30 / 60 : ℚ) ^ 2 + (3 + 30 / 60) ^ 2 + (30 / 60) ^ 2 = 10 * 60 + 12 + 45 / 60) ∧
    ((3 + 30 / 60 : ℚ) = (24 + 30 / 60) / 7) ∧
    ((30 / 60 : ℚ) = (3 + 30 / 60) / 7)

/-- Problem 17, the computation (rev. i 28'-35'), each stated value as the tablet gives it
(the tablet has 40 01 in line 30', where the translation prints 10 01). -/
def P17Steps : Prop :=
  -- 49 and 49 combined: 40 01
  ((49 : ℚ) * 49 = 40 * 60 + 1) ∧
  -- 7 and 7 combined: 49
  ((7 : ℚ) * 7 = 49) ∧
  -- 1 and 1 combined: 1
  ((1 : ℚ) * 1 = 1) ∧
  -- 40 01 and 49 and 1 summed: 40 51
  ((40 * 60 + 1 : ℚ) + 49 + 1 = 40 * 60 + 51) ∧
  -- the reciprocal of 40 51 cannot be solved: no finite sexagesimal number times 40 51 is 1
  (¬ ∃ k n : ℕ, (40 * 60 + 51 : ℚ) * ((k : ℚ) / 60 ^ n) = 1) ∧
  -- what to put by 40 51 to give 10 12;45: 0;15
  ((40 * 60 + 51 : ℚ) * (15 / 60) = 10 * 60 + 12 + 45 / 60) ∧
  -- 0;15 squares 0;30
  ((30 / 60 : ℚ) ^ 2 = 15 / 60 ∧ (0 : ℚ) ≤ 30 / 60) ∧
  -- 0;30 times 49: 24;30
  ((30 / 60 : ℚ) * 49 = 24 + 30 / 60) ∧
  -- 0;30 times 7: 3;30
  ((30 / 60 : ℚ) * 7 = 3 + 30 / 60) ∧
  -- 0;30 times 1: 0;30
  ((30 / 60 : ℚ) * 1 = 30 / 60)

/-- Problem 18 (rev. i 36'-37'). The areas of three squares sum to 0;23 20, and each
square-side exceeds the one before it by 0;10. The solution set over positive rationals is
the single triple (0;10, 0;20, 0;30). -/
def P18Problem : Prop :=
  {t : ℚ × ℚ × ℚ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 23 / 60 + 20 / 60 ^ 2 ∧
      t.2.1 = t.1 + 10 / 60 ∧ t.2.2 = t.2.1 + 10 / 60} =
    {(10 / 60, 20 / 60, 30 / 60)}

/-- Problem 18, the text's answer (rev. i 44'-46'): the square-sides 0;10, 0;20, 0;30
satisfy the problem's conditions. -/
def P18Answer : Prop :=
  ((10 / 60 : ℚ) ^ 2 + (20 / 60) ^ 2 + (30 / 60) ^ 2 = 23 / 60 + 20 / 60 ^ 2) ∧
    ((20 / 60 : ℚ) = 10 / 60 + 10 / 60) ∧
    ((30 / 60 : ℚ) = 20 / 60 + 10 / 60)

/-- Problem 18, the computation (rev. i 38'-46'). Each value the tablet writes as the result
of an operation is recorded, including results that the text then names as the next
operand (the 0;10 and 0;20 of line 38', the 0;01 40 of 39', the 0;08 20 of 39'-40', the
0;15 of 40' and 42', the 0;30 of 41'). -/
def P18Steps : Prop :=
  -- the 0;10 which exceeds, times 1: 0;10
  ((10 / 60 : ℚ) * 1 = 10 / 60) ∧
  -- 0;10 times 2: 0;20
  ((10 / 60 : ℚ) * 2 = 20 / 60) ∧
  -- 0;20 and 0;20 (combined): 0;06 40
  ((20 / 60 : ℚ) * (20 / 60) = 6 / 60 + 40 / 60 ^ 2) ∧
  -- 0;10 and 0;10 combined: 0;01 40
  ((10 / 60 : ℚ) * (10 / 60) = 1 / 60 + 40 / 60 ^ 2) ∧
  -- 0;01 40 added to 0;06 40: 0;08 20
  ((6 / 60 + 40 / 60 ^ 2 : ℚ) + (1 / 60 + 40 / 60 ^ 2) = 8 / 60 + 20 / 60 ^ 2) ∧
  -- 0;08 20 taken from 0;23 20: 0;15
  ((23 / 60 + 20 / 60 ^ 2 : ℚ) - (8 / 60 + 20 / 60 ^ 2) = 15 / 60) ∧
  -- 0;15 times 3: 0;45
  ((15 / 60 : ℚ) * 3 = 45 / 60) ∧
  -- 0;10 and 0;20 summed: 0;30
  ((10 / 60 : ℚ) + 20 / 60 = 30 / 60) ∧
  -- 0;30 and 0;30 combined: 0;15
  ((30 / 60 : ℚ) * (30 / 60) = 15 / 60) ∧
  -- 0;15 added to 0;45: 1
  ((45 / 60 : ℚ) + 15 / 60 = 1) ∧
  -- 1 squares 1
  ((1 : ℚ) ^ 2 = 1 ∧ (0 : ℚ) ≤ 1) ∧
  -- 0;30 taken from 1: 0;30
  ((1 : ℚ) - 30 / 60 = 30 / 60) ∧
  -- the reciprocal of 3 is 0;20
  ((3 : ℚ) * (20 / 60) = 1) ∧
  -- 0;20 times 0;30: 0;10, the square-side
  ((20 / 60 : ℚ) * (30 / 60) = 10 / 60) ∧
  -- 0;10 added to 0;10: 0;20, the second square-side
  ((10 / 60 : ℚ) + 10 / 60 = 20 / 60) ∧
  -- 0;10 added to 0;20: 0;30, the third square-side
  ((20 / 60 : ℚ) + 10 / 60 = 30 / 60)

/-!
## Problems 19, 22 and 23 (rev. i 47'-51', rev. ii 1'-11')

Numbers are rationals with the edition's sexagesimal place values, written out as
`a / 60 + b / 60 ^ 2` so each digit of the tablet is visible.
-/

/-- Problem 19, rev. i 47'-50'. Two square-sides `x > y` (one "exceeds the other").
"I made my square-sides hold and heaped the area": `x ^ 2 + y ^ 2`.
"As much as a square-side exceeds the (other) square-side I made hold with itself":
`(x - y) ^ 2`; "to [the area] I added: 23.30": the sum is `0;23 30` (as written; the
target of the addition is in a lacuna and is read as the heaped area).
"My square-sides [I heaped: 50]" (restored): `x + y = 0;50`.
With the tablet's `0;23 30` there is no rational solution (it would need
`3 (x - y) ^ 2 = 4/45`, i.e. `(x - y) ^ 2 = 4/135`), so the solution set is empty. -/
def P19Problem : Prop :=
  {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧
      p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 23 / 60 + 30 / 60 ^ 2 ∧
      p.1 + p.2 = 50 / 60} = ∅

/-- Problem 19, rev. i 51': "You repeat 0;23 20 to two: you write down 0;45 40."
The stated doubling, as written (it is false: twice 0;23 20 is 0;46 40). -/
def P19Error1 : Prop :=
  (23 / 60 + 20 / 60 ^ 2 : ℚ) * 2 = 45 / 60 + 40 / 60 ^ 2

/-! Problem 22, rev. ii 1'-5': not an entry, so no definition. The statement and data
of the problem are lost (25 lines missing, 4 lines of traces). Only fragments of the
procedure survive ("you break [...]", "the reciprocal of 4 [...]", "12 to 40 [... con]fronts
itself"), and none of them states a condition or a value. RULES §2 makes an entry only of
a claim or problem the text states, so problem 22 is listed with problems 20 and 21 in
the text's `not_entries`. No placeholder such as `P22Problem : Prop := True` is given: it would be
trivially true and would make a lost problem look settled. -/

/-- Problem 23, rev. ii 6': a square of side `s`; "the four sides and the area I heaped:
0;41 40" (the words "four" and "and the area" are restored; "4, the four sides" is
legible in line 7'). Answer: the side is 0;10. -/
def P23Problem : Prop :=
  {s : ℚ | 0 < s ∧ s ^ 2 + 4 * s = 41 / 60 + 40 / 60 ^ 2} = {10 / 60}

/-- Problem 23, rev. ii 10'-11': the stated side, 0;10 rods, satisfies the condition
"four sides and the area heaped: 0;41 40". -/
def P23Answer : Prop :=
  (10 / 60 : ℚ) ^ 2 + 4 * (10 / 60) = 41 / 60 + 40 / 60 ^ 2

/-- Problem 23, rev. ii 7'-11': the stated computations, each as written.
* the reciprocal of 4 is 0;15;
* 0;15 raised by 0;41 40 is 0;10 25;
* 1 (the projection) added: 1;10 25;
* 1;10 25 squares (has square-side) 1;05;
* 1 taken away: 0;05;
* 0;05 repeated twice: 0;10. -/
def P23Steps : Prop :=
  (4 : ℚ) * (15 / 60) = 1 ∧
  (15 / 60 : ℚ) * (41 / 60 + 40 / 60 ^ 2) = 10 / 60 + 25 / 60 ^ 2 ∧
  (10 / 60 + 25 / 60 ^ 2 : ℚ) + 1 = 1 + 10 / 60 + 25 / 60 ^ 2 ∧
  ((1 + 5 / 60 : ℚ) ^ 2 = 1 + 10 / 60 + 25 / 60 ^ 2 ∧ 0 ≤ (1 + 5 / 60 : ℚ)) ∧
  (1 + 5 / 60 : ℚ) - 1 = 5 / 60 ∧
  (5 / 60 : ℚ) * 2 = 10 / 60

/-!
## Problem 24 (rev. ii 12' - left edge 6)

Numbers are rationals with the edition's sexagesimal place values, written out digit by digit:
`0;29 10` is `29/60 + 10/60^2`, `1;33 20` is `1 + 33/60 + 20/60^2`, and so on.

The problem: three squares with sides `a` (first), `b` (second), `c` (third). The sum of their areas is
`0;29 10`; the second side is two-thirds of the first and `0;05` rods; the third side is half of the second
and `0;02 30` rods. (The tablet's own procedure fixes which side is which: it finds the second side as
`0;30 · 0;40 + 0;05` and the third as half of `0;25` plus `0;02 30`.)

Reading: as written, with the editor's restorations of damaged signs (reading: restored). Scribal slips are
formalized as the tablet has them, never as the editor corrects them.
-/

/-- Problem 24 (rev. ii 12'–14'): "I summed the areas of my three square-sides: 0;29 10. A square-side is
two-thirds of the square-side and 0;05 rods; half of the square-side and 0;02 [30] rods."
Solution set over positive rationals, as triples (first, second, third side); the unique answer is
(0;30, 0;25, 0;15). Reading: restored (the `30` of `0;02 30` is restored). -/
def P24Problem : Prop :=
  {t : ℚ × ℚ × ℚ |
      0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 29 / 60 + 10 / 60 ^ 2 ∧
      t.2.1 = 2 / 3 * t.1 + 5 / 60 ∧
      t.2.2 = 1 / 2 * t.2.1 + (2 / 60 + 30 / 60 ^ 2)} =
    {((30 / 60 : ℚ), (25 / 60 : ℚ), (15 / 60 : ℚ))}

/-- Problem 24, stated answer (l.e. 4–6): first side 0;30, second 0;25, third 0;15. The Prop that these values
satisfy the problem's conditions. Reading: restored. -/
def P24Answer : Prop :=
  (30 / 60 : ℚ) ^ 2 + (25 / 60) ^ 2 + (15 / 60) ^ 2 = 29 / 60 + 10 / 60 ^ 2 ∧
  (25 / 60 : ℚ) = 2 / 3 * (30 / 60) + 5 / 60 ∧
  (15 / 60 : ℚ) = 1 / 2 * (25 / 60) + (2 / 60 + 30 / 60 ^ 2)

/-- Problem 24, the worked procedure (rev. ii 14' – l.e. 6): the conjunction of the equalities the text states
(an operation followed by its result) that are its own entry. The procedure states 24 computations; four of them
are wrong as the tablet reads, and each is its own entry (`P24Error1` to `P24Error4` below), so they are not
repeated here:
* `25 a-na 25 tu-ṣa-ab-ma 25.25` — 0;00 25 + 0;00 25 = 0;25 25 (`P24Error1`); the next step, 0;29 10 − 0;25 25
  = 0;03 45, subtracts the tablet's 0;25 25 and is kept;
* `1.10 u₃ 40 tu-uš-ta-kal 26.40` — 0;10 × 0;40 = 0;26 40 (`P24Error2`);
* `4.10 u₃ 4.20 tu-uš-ta-kal 17.21.40` — 0;04 10 × 0;04 20 = 0;00 17 21 40 (`P24Error3`);
* `12.30 u₃ 12(!).30 tu-ṣa-ab-ma 15` — 0;12 30 + 0;12 30 = 0;15 (`P24Error4`; the editor reads 2.30).
`15 a-na ši-na e-ṣi-ip 30` — 0;15 copied twice is 0;30 — is kept as written.
Each slip is stated once, in its own entry, as the entry list splits the passage.
Reading: restored. -/
def P24Steps : Prop :=
  -- you break off half of 0;05: 0;02 30
  (1 / 2 : ℚ) * (5 / 60) = 2 / 60 + 30 / 60 ^ 2 ∧
  -- you add 0;02 30 to 0;02 30 (the result 0;05 is what is squared next)
  (2 / 60 + 30 / 60 ^ 2 : ℚ) + (2 / 60 + 30 / 60 ^ 2) = 5 / 60 ∧
  -- you combine 0;05 and 0;05: you write down 0;00 25
  (5 / 60 : ℚ) * (5 / 60) = 25 / 60 ^ 2 ∧
  -- you combine 0;05 and 0;05: 0;00 25
  (5 / 60 : ℚ) * (5 / 60) = 25 / 60 ^ 2 ∧
  -- you take away 0;25 25 (the tablet's sum, P24Error1) from 0;29 10: you write down 0;03 45
  (29 / 60 + 10 / 60 ^ 2 : ℚ) - (25 / 60 + 25 / 60 ^ 2) = 3 / 60 + 45 / 60 ^ 2 ∧
  -- you combine 1 and 1: 1
  (1 : ℚ) * 1 = 1 ∧
  -- you combine 0;20 and 0;20: 0;06 40
  (20 / 60 : ℚ) * (20 / 60) = 6 / 60 + 40 / 60 ^ 2 ∧
  -- you sum 0;06 40 and 0;26 40 and 1: 1;33 20
  (6 / 60 + 40 / 60 ^ 2 : ℚ) + (26 / 60 + 40 / 60 ^ 2) + 1 = 1 + 33 / 60 + 20 / 60 ^ 2 ∧
  -- you multiply 1;33 20 by 0;03 45: 0;05 50
  (1 + 33 / 60 + 20 / 60 ^ 2 : ℚ) * (3 / 60 + 45 / 60 ^ 2) = 5 / 60 + 50 / 60 ^ 2 ∧
  -- you multiply 0;40 by 0;05: 0;03 20
  (40 / 60 : ℚ) * (5 / 60) = 3 / 60 + 20 / 60 ^ 2 ∧
  -- you multiply [0;20] by 0;02 30: 0;00 50
  (20 / 60 : ℚ) * (2 / 60 + 30 / 60 ^ 2) = 50 / 60 ^ 2 ∧
  -- you sum 0;03 20 and 0;00 50: 0;04 10
  (3 / 60 + 20 / 60 ^ 2 : ℚ) + 50 / 60 ^ 2 = 4 / 60 + 10 / 60 ^ 2 ∧
  -- you add 0;00 17 21 40 to 0;05 50: 0;06 07 21 40
  (17 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) + (5 / 60 + 50 / 60 ^ 2) =
    6 / 60 + 7 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4 ∧
  -- 0;06 07 21 40 squares 0;19 10
  ((19 / 60 + 10 / 60 ^ 2 : ℚ) ^ 2 = 6 / 60 + 7 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4 ∧
    (0 : ℚ) ≤ 19 / 60 + 10 / 60 ^ 2) ∧
  -- you take away 0;04 10 from 0;19 10: 0;15
  (19 / 60 + 10 / 60 ^ 2 : ℚ) - (4 / 60 + 10 / 60 ^ 2) = 15 / 60 ∧
  -- you copy 0;15 twice: 0;30
  (15 / 60 : ℚ) * 2 = 30 / 60 ∧
  -- you multiply 0;30 by 1: the first square-side is 0;30
  (30 / 60 : ℚ) * 1 = 30 / 60 ∧
  -- you multiply 0;30 by 0;40: 0;20
  (30 / 60 : ℚ) * (40 / 60) = 20 / 60 ∧
  -- you add 0;20 and 0;05: the second square-side is 0;25
  (20 / 60 : ℚ) + 5 / 60 = 25 / 60 ∧
  -- you break off half of 0;25: 0;12 30
  (1 / 2 : ℚ) * (25 / 60) = 12 / 60 + 30 / 60 ^ 2

/-- Problem 24, error 1 (rev. ii 18'): "25 a-na 25 tu-ṣa-ab-ma 25.25" — 0;00 25 + 0;00 25 = 0;25 25, as
written (false). Reading: restored. -/
def P24Error1 : Prop :=
  (25 / 60 ^ 2 : ℚ) + 25 / 60 ^ 2 = 25 / 60 + 25 / 60 ^ 2

/-- Problem 24, error 2 (rev. ii 19'–20'): "1.10 u₃ 40 tu-uš-ta-kal 26.40" — 0;10 × 0;40 = 0;26 40, as
written (false; 0;40 × 0;40 = 0;26 40 was meant). Reading: restored. -/
def P24Error2 : Prop :=
  (10 / 60 : ℚ) * (40 / 60) = 26 / 60 + 40 / 60 ^ 2

/-- Problem 24, error 3 (l.e. 1–2): "4.10 u₃ 4.20 tu-uš-ta-kal 17.21.40" — 0;04 10 × 0;04 20 =
0;00 17 21 40, as written (false; 0;04 10 squared was meant). Reading: restored. -/
def P24Error3 : Prop :=
  (4 / 60 + 10 / 60 ^ 2 : ℚ) * (4 / 60 + 20 / 60 ^ 2) = 17 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4

/-- Problem 24, error 4 (l.e. 5–6): "12.30 u₃ 12(!).30 tu-ṣa-ab-ma 15" — 0;12 30 + 0;12 30 = 0;15, as
written (false; the editor reads 2.30 for the second 12.30). Reading: restored. -/
def P24Error4 : Prop :=
  (12 / 60 + 30 / 60 ^ 2 : ℚ) + (12 / 60 + 30 / 60 ^ 2) = 15 / 60

end OldestOpen.BM13901.Alt

/-!
# Equivalences
-/

/-!
## Problems 1 and 2 (obv. i 1-8)

Each pair is proved equivalent by rewriting the main statement into the second one: the sexagesimal sums of the main file are
rewritten to the fractions of the second file (e.g. `30 / 60 = 1 / 2`, `14 * 60 + 30 = 870`), and for the *find*
entries the two condition sets are first shown to agree at every `s`. No proof uses the truth of either side.

Both formalizations read the root of obv. i 7-8 as 29;30 (Høyrup's transliteration and Robson's translation; the
ORACC transliteration's "28.30" is a typing slip), so `P02Steps` too is proved equivalent by rewriting.
-/

namespace OldestOpen.BM13901

/-- bm-13901-01-problem: the condition sets agree at every `s` (0;45 = 3/4), and the stated solution is the same
number (0;30 = 1/2). -/
theorem P01Problem_equiv : OldestOpen.BM13901.P01Problem ↔ OldestOpen.BM13901.Alt.P01Problem := by
  have hcond : ∀ s : ℚ, (0 < s ∧ s ^ 2 + s = 45 / 60) ↔ (0 < s ∧ s ^ 2 + s = 3 / 4) := by
    intro s
    rw [show (45 / 60 : ℚ) = 3 / 4 by norm_num]
  have hset : {s : ℚ | 0 < s ∧ s ^ 2 + s = 45 / 60} = {s : ℚ | 0 < s ∧ s ^ 2 + s = 3 / 4} :=
    Set.ext hcond
  have hval : (30 / 60 : ℚ) = 1 / 2 := by norm_num
  unfold OldestOpen.BM13901.P01Problem OldestOpen.BM13901.Alt.P01Problem
  rw [hset, hval]

/-- bm-13901-01-answer: the same equation with 0;30 = 1/2 and 0;45 = 3/4. -/
theorem P01Answer_equiv : OldestOpen.BM13901.P01Answer ↔ OldestOpen.BM13901.Alt.P01Answer := by
  have h30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
  have h45 : (45 / 60 : ℚ) = 3 / 4 := by norm_num
  unfold OldestOpen.BM13901.P01Answer OldestOpen.BM13901.Alt.P01Answer
  rw [h30, h45]

/-- bm-13901-01-steps: conjunct by conjunct the same equalities. Step 1 is "half of 1" written `1 / 2 * 1` (main)
and `1 / 2` (second); step 3 adds the same two numbers in the opposite order (main 0;15 + 0;45, second 0;45 + 0;15). -/
theorem P01Steps_equiv : OldestOpen.BM13901.P01Steps ↔ OldestOpen.BM13901.Alt.P01Steps := by
  have h30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
  have h15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num
  have h45 : (45 / 60 : ℚ) = 3 / 4 := by norm_num
  unfold OldestOpen.BM13901.P01Steps OldestOpen.BM13901.Alt.P01Steps
  rw [mul_one, h30, h15, h45, add_comm (1 / 4 : ℚ) (3 / 4)]

/-- bm-13901-02-problem: the condition sets agree at every `s` (14,30 = 870), and the stated solution is 30 in
both. -/
theorem P02Problem_equiv : OldestOpen.BM13901.P02Problem ↔ OldestOpen.BM13901.Alt.P02Problem := by
  have hcond : ∀ s : ℚ, (0 < s ∧ s ^ 2 - s = 14 * 60 + 30) ↔ (0 < s ∧ s ^ 2 - s = 870) := by
    intro s
    rw [show (14 * 60 + 30 : ℚ) = 870 by norm_num]
  have hset : {s : ℚ | 0 < s ∧ s ^ 2 - s = 14 * 60 + 30} = {s : ℚ | 0 < s ∧ s ^ 2 - s = 870} :=
    Set.ext hcond
  unfold OldestOpen.BM13901.P02Problem OldestOpen.BM13901.Alt.P02Problem
  rw [hset]

/-- bm-13901-02-answer: the same equation with 14,30 = 870. -/
theorem P02Answer_equiv : OldestOpen.BM13901.P02Answer ↔ OldestOpen.BM13901.Alt.P02Answer := by
  have h1430 : (14 * 60 + 30 : ℚ) = 870 := by norm_num
  unfold OldestOpen.BM13901.P02Answer OldestOpen.BM13901.Alt.P02Answer
  rw [h1430]

/-- bm-13901-02-steps: conjunct by conjunct the same equalities. Step 1 is "half of 1" written `1 / 2 * 1` (main) and
`1 / 2` (second); step 3 adds 0;15 and 14,30 in the opposite order (main 0;15 + 14,30, second 870 + 1/4); step 5
adds 0;30 and 29;30 in the opposite order. 14,30;15 is rewritten before 14,30 and 29;30 before 0;30, since each
contains the other as a subterm. -/
theorem P02Steps_equiv : OldestOpen.BM13901.P02Steps ↔ OldestOpen.BM13901.Alt.P02Steps := by
  have h143015 : (14 * 60 + 30 + 15 / 60 : ℚ) = 3481 / 4 := by norm_num
  have h1430 : (14 * 60 + 30 : ℚ) = 870 := by norm_num
  have h2930 : (29 + 30 / 60 : ℚ) = 59 / 2 := by norm_num
  have h30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
  have h15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num
  unfold OldestOpen.BM13901.P02Steps OldestOpen.BM13901.Alt.P02Steps
  rw [mul_one, h143015, h1430, h2930, h30, h15, add_comm (1 / 4 : ℚ) 870, add_comm (1 / 2 : ℚ) (59 / 2)]

end OldestOpen.BM13901

/-!
## Problem 3 (obv. i 9-15)

Each pair is proved equivalent by rewriting one statement into the other. No proof evaluates any arithmetic or uses the truth of
either statement.

* **P03Problem** and **P03Answer**: the two definitions are the same term (`Iff.rfl`).
* **P03Steps**: the nine conjuncts state the same relations with the same numbers. Three are written
  differently and are matched by a ring identity applied to the left-hand side, not by computing anything:
  - step 1: main `1 - 1 / 3 * 1`, Alt `1 - 1 / 3` (`mul_one`);
  - step 3: main `1 / 2 * (20 / 60)`, Alt `20 / 60 / 2` (`mul_comm`, `div_eq_mul_one_div`);
  - step 5: main adds `0;01 40 + 0;13 20`, Alt adds `0;13 20 + 0;01 40` (`add_comm`).
  The other six conjuncts are syntactically identical (`Iff.rfl`).
-/

namespace OldestOpen.BM13901

/-- Problem 3: the two definitions are the same term. -/
theorem P03Problem_equiv : OldestOpen.BM13901.P03Problem ↔ OldestOpen.BM13901.Alt.P03Problem :=
  Iff.rfl

/-- Problem 3, answer: the two definitions are the same term. -/
theorem P03Answer_equiv : OldestOpen.BM13901.P03Answer ↔ OldestOpen.BM13901.Alt.P03Answer :=
  Iff.rfl

/-- Problem 3, steps: conjunct by conjunct, each main relation is rewritten into the Alt relation
(steps 1, 3, 5 by `mul_one`, `mul_comm` with `div_eq_mul_one_div`, and `add_comm`; the rest are identical). -/
theorem P03Steps_equiv : OldestOpen.BM13901.P03Steps ↔ OldestOpen.BM13901.Alt.P03Steps := by
  unfold OldestOpen.BM13901.P03Steps OldestOpen.BM13901.Alt.P03Steps
  -- (1) `1 - 1/3 * 1` is `1 - 1/3`
  have h1 : ((1 : ℚ) - 1 / 3 * 1 = 40 / 60) ↔ ((1 : ℚ) - 1 / 3 = 40 / 60) := by
    rw [mul_one]
  -- (3) `1/2 * (20/60)` is `20/60 / 2`
  have h3 : ((1 / 2 : ℚ) * (20 / 60) = 10 / 60) ↔ ((20 / 60 : ℚ) / 2 = 10 / 60) := by
    rw [mul_comm (1 / 2 : ℚ) (20 / 60), ← div_eq_mul_one_div]
  -- (5) the two summands in the other order
  have h5 : (((1 / 60 + 40 / 60 ^ 2 : ℚ) + (13 / 60 + 20 / 60 ^ 2)) = 15 / 60) ↔
      ((13 / 60 + 20 / 60 ^ 2 : ℚ) + (1 / 60 + 40 / 60 ^ 2) = 15 / 60) := by
    rw [add_comm (1 / 60 + 40 / 60 ^ 2 : ℚ) (13 / 60 + 20 / 60 ^ 2)]
  exact and_congr h1 (and_congr Iff.rfl (and_congr h3 (and_congr Iff.rfl (and_congr h5
    (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl Iff.rfl)))))))

end OldestOpen.BM13901

/-!
## Problem 4 (obv. i 16-23)

* `P04Problem`: the two condition sets agree at every rational `s` (`P04_condition_iff`: `1/3 * s^2 = s^2/3` and
  `4 * 60 + 46 + 40/60 = 860/3`), so the two sets are equal and the two statements are the same.
* `P04Answer`: the instance `s = 20` of the same pointwise lemma.
* `P04Steps`: the same five stated steps on both sides (the three wrong restored steps are slips of the edition, not entries, and
  are left out of both). Each sexagesimal numeral of the alternative is rewritten to the main file's fraction, and the main
  file's "a third of 1" `1/3 * 1` and "half of 1" `1/2 * 1` become the alternative's `1/3` and `1/2` by `mul_one`.
  After rewriting the two conjunctions are the same term; no conjunct is evaluated.
-/

namespace OldestOpen.BM13901.Fidelity.P04

/-! ### Sexagesimal numerals of the alternative as the main file's fractions

Each lemma identifies one number written two ways (Robson's place values `a,b;c d = 60a + b + c/60 + d/3600`). They
compare numerals only; none of them is one of the entries. -/

/-- 4,46;40 = 860/3. -/
theorem n_4_46_40 : (4 * 60 + 46 + 40 / 60 : ℚ) = 860 / 3 := by norm_num
/-- 3,11;06 40 = 1720/9. -/
theorem n_3_11_06_40 : (3 * 60 + 11 + 6 / 60 + 40 / 60 ^ 2 : ℚ) = 1720 / 9 := by norm_num
/-- 3,11;21 30 = 22963/120. -/
theorem n_3_11_21_30 : (3 * 60 + 11 + 21 / 60 + 30 / 60 ^ 2 : ℚ) = 22963 / 120 := by norm_num
/-- 13;50 = 83/6. -/
theorem n_13_50 : (13 + 50 / 60 : ℚ) = 83 / 6 := by norm_num
/-- 13;40 = 41/3. -/
theorem n_13_40 : (13 + 40 / 60 : ℚ) = 41 / 3 := by norm_num
/-- 13;20 = 40/3. -/
theorem n_13_20 : (13 + 20 / 60 : ℚ) = 40 / 3 := by norm_num
/-- 1;30 = 3/2. -/
theorem n_1_30 : (1 + 30 / 60 : ℚ) = 3 / 2 := by norm_num
/-- 0;40 = 2/3. -/
theorem n_0_40 : (40 / 60 : ℚ) = 2 / 3 := by norm_num
/-- 0;30 = 1/2. -/
theorem n_0_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
/-- 0;15 = 1/4. -/
theorem n_0_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num

/-- The two problem conditions agree at every rational `s`: "a third of the area" is `1/3 * s^2` in the main file
and `s^2 / 3` in the alternative, and 4,46;40 is `860/3` against `4 * 60 + 46 + 40/60`. -/
theorem P04_condition_iff (s : ℚ) :
    s ^ 2 - 1 / 3 * s ^ 2 + s = 860 / 3 ↔ s ^ 2 - s ^ 2 / 3 + s = 4 * 60 + 46 + 40 / 60 := by
  rw [one_div_mul_eq_div, n_4_46_40]

end OldestOpen.BM13901.Fidelity.P04

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P04

theorem P04Problem_equiv : OldestOpen.BM13901.P04Problem ↔ OldestOpen.BM13901.Alt.P04Problem := by
  unfold OldestOpen.BM13901.P04Problem OldestOpen.BM13901.Alt.P04Problem
  have hset : {s : ℚ | 0 < s ∧ s ^ 2 - 1 / 3 * s ^ 2 + s = 860 / 3}
      = {s : ℚ | 0 < s ∧ s ^ 2 - s ^ 2 / 3 + s = 4 * 60 + 46 + 40 / 60} :=
    Set.ext fun s => and_congr Iff.rfl (P04_condition_iff s)
  rw [hset]

theorem P04Answer_equiv : OldestOpen.BM13901.P04Answer ↔ OldestOpen.BM13901.Alt.P04Answer := by
  unfold OldestOpen.BM13901.P04Answer OldestOpen.BM13901.Alt.P04Answer
  exact P04_condition_iff 20

/-- The two procedures state the same five steps. The alternative's numerals are rewritten to the main file's
fractions (0;40 = 2/3, 4,46;40 = 860/3, 3,11;06 40 = 1720/9, 0;30 = 1/2, 0;15 = 1/4, 1;30 = 3/2, 13;20 = 40/3), and
the main file's `1/3 * 1` and `1/2 * 1` lose the factor 1; the two sides are then the same conjunction. -/
theorem P04Steps_equiv : OldestOpen.BM13901.P04Steps ↔ OldestOpen.BM13901.Alt.P04Steps := by
  unfold OldestOpen.BM13901.P04Steps OldestOpen.BM13901.Alt.P04Steps
  rw [n_4_46_40, n_3_11_06_40, n_0_40, n_1_30, n_13_20, n_0_30, n_0_15, mul_one, mul_one]

end OldestOpen.BM13901

/-!
## Problems 5 and 6 (obv. i 24-34)

Each pair is proved equivalent by rewriting the Alt statement into the main one. No proof uses the truth of either statement.

The two files state the same relations with the same numbers, but write the numbers differently: the main file
reduces each sexagesimal value to a fraction (`0;55 = 11/12`, `1;21 40 = 49/36`), the Alt file keeps the place
values (`55/60`, `1 + 21/60 + 40/60^2`). The lemmas `n_*` below identify each Alt numeral with the main one (one
lemma per number, e.g. `55/60 = 11/12`); they are facts about which rational a numeral denotes, not about the
problems. One operation is also written differently: "its half" is `1/2 * x` in the main file and `x / 2` in the
Alt file (`half_eq`, from `div_eq_mul_one_div` and `mul_comm`).

* **P05Problem**, **P06Problem**: the two conditions agree at every rational `s` (`0;55` is `11/12`, `0;35` is
  `7/12`), so the two solution sets are equal, and the stated solution `30/60` is `1/2`.
* **P05Answer**, **P06Answer**: the same expression in the same order, with `30/60` for `1/2` and `55/60`, `35/60`
  for `11/12`, `7/12`.
* **P05Steps**, **P06Steps**: the six conjuncts match one for one, in the same order and with the same operands.
  After the numerals are identified and the halving step is rewritten (`x / 2` to `1/2 * x`), the Alt statement is
  syntactically the main one; `rw` closes the goal with `rfl` at reducible transparency, so no arithmetic is
  evaluated.
-/

namespace OldestOpen.BM13901.Fidelity.P05P06

theorem n_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
theorem n_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
theorem n_40 : (40 / 60 : ℚ) = 2 / 3 := by norm_num
theorem n_50 : (50 / 60 : ℚ) = 5 / 6 := by norm_num
theorem n_55 : (55 / 60 : ℚ) = 11 / 12 := by norm_num
theorem n_35 : (35 / 60 : ℚ) = 7 / 12 := by norm_num
theorem n_1_20 : (1 + 20 / 60 : ℚ) = 4 / 3 := by norm_num
theorem n_1_10 : (1 + 10 / 60 : ℚ) = 7 / 6 := by norm_num
theorem n_26_40 : (26 / 60 + 40 / 60 ^ 2 : ℚ) = 4 / 9 := by norm_num
theorem n_1_21_40 : (1 + 21 / 60 + 40 / 60 ^ 2 : ℚ) = 49 / 36 := by norm_num
theorem n_6_40 : (6 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 9 := by norm_num
theorem n_41_40 : (41 / 60 + 40 / 60 ^ 2 : ℚ) = 25 / 36 := by norm_num

/-- "Its half": the Alt file writes `x / 2`, the main file `1/2 * x`. -/
theorem half_eq (x : ℚ) : x / 2 = 1 / 2 * x :=
  (div_eq_mul_one_div x 2).trans (mul_comm x (1 / 2))

end OldestOpen.BM13901.Fidelity.P05P06

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P05P06

/-- Problem 5: the two conditions agree at every rational `s` (`55/60` is `11/12`), so the solution sets are
equal; the stated solution `30/60` is `1/2`. -/
theorem P05Problem_equiv : OldestOpen.BM13901.P05Problem ↔ OldestOpen.BM13901.Alt.P05Problem := by
  have hcond : ∀ s : ℚ, (0 < s ∧ s ^ 2 + s + 1 / 3 * s = 11 / 12) ↔
      (0 < s ∧ s ^ 2 + s + 1 / 3 * s = 55 / 60) := by
    intro s
    rw [n_55]
  have hset : {s : ℚ | 0 < s ∧ s ^ 2 + s + 1 / 3 * s = 11 / 12} =
      {s : ℚ | 0 < s ∧ s ^ 2 + s + 1 / 3 * s = 55 / 60} := Set.ext hcond
  unfold OldestOpen.BM13901.P05Problem OldestOpen.BM13901.Alt.P05Problem
  rw [hset, n_30]

/-- Problem 5, answer: the same expression, with `30/60` for `1/2` and `55/60` for `11/12`. -/
theorem P05Answer_equiv : OldestOpen.BM13901.P05Answer ↔ OldestOpen.BM13901.Alt.P05Answer := by
  unfold OldestOpen.BM13901.P05Answer OldestOpen.BM13901.Alt.P05Answer
  rw [n_30, n_55]

/-- Problem 5, steps: the six conjuncts match one for one once the sexagesimal numerals are identified with the
main file's fractions and the halving `4/3 / 2` is written `1/2 * (4/3)`. -/
theorem P05Steps_equiv : OldestOpen.BM13901.P05Steps ↔ OldestOpen.BM13901.Alt.P05Steps := by
  unfold OldestOpen.BM13901.P05Steps OldestOpen.BM13901.Alt.P05Steps
  rw [n_1_21_40, n_26_40, n_1_20, n_1_10, n_55, n_40, n_30, half_eq (4 / 3 : ℚ)]

/-- Problem 6: the two conditions agree at every rational `s` (`35/60` is `7/12`), so the solution sets are
equal; the stated solution `30/60` is `1/2`. -/
theorem P06Problem_equiv : OldestOpen.BM13901.P06Problem ↔ OldestOpen.BM13901.Alt.P06Problem := by
  have hcond : ∀ s : ℚ, (0 < s ∧ s ^ 2 + 2 / 3 * s = 7 / 12) ↔
      (0 < s ∧ s ^ 2 + 2 / 3 * s = 35 / 60) := by
    intro s
    rw [n_35]
  have hset : {s : ℚ | 0 < s ∧ s ^ 2 + 2 / 3 * s = 7 / 12} =
      {s : ℚ | 0 < s ∧ s ^ 2 + 2 / 3 * s = 35 / 60} := Set.ext hcond
  unfold OldestOpen.BM13901.P06Problem OldestOpen.BM13901.Alt.P06Problem
  rw [hset, n_30]

/-- Problem 6, answer: the same expression, with `30/60` for `1/2` and `35/60` for `7/12`. -/
theorem P06Answer_equiv : OldestOpen.BM13901.P06Answer ↔ OldestOpen.BM13901.Alt.P06Answer := by
  unfold OldestOpen.BM13901.P06Answer OldestOpen.BM13901.Alt.P06Answer
  rw [n_30, n_35]

/-- Problem 6, steps: the six conjuncts match one for one once the sexagesimal numerals are identified with the
main file's fractions and the halving `2/3 / 2` is written `1/2 * (2/3)`. -/
theorem P06Steps_equiv : OldestOpen.BM13901.P06Steps ↔ OldestOpen.BM13901.Alt.P06Steps := by
  unfold OldestOpen.BM13901.P06Steps OldestOpen.BM13901.Alt.P06Steps
  rw [n_6_40, n_41_40, n_40, n_20, n_50, n_35, n_30, half_eq (2 / 3 : ℚ)]

end OldestOpen.BM13901

/-!
## Problems 7 and 8 (obv. i 35 - obv. ii 2)

The two files write the same numbers differently: the main file as reduced fractions (`25 / 4`), the alternative
digit by digit in sexagesimal (`6 + 15 / 60`). Each `_equiv` theorem first rewrites the alternative's numerals into
the main file's fractions (the `n_…` lemmas, which compare numerals only), then matches what is left by rewriting:
`1 / 2 * x` against `x / 2` ("half of"), the order of an addition, and the order of two `∃`. No entry is evaluated
or proved true on either side.
-/

namespace OldestOpen.BM13901.Fidelity.P07P08

/-! ### Sexagesimal numerals of the alternative as the main file's fractions

Each lemma identifies one number written two ways (Robson's place values `a,b;c d = 60a + b + c/60 + d/3600`). They
compare numerals only; none of them is one of the entries. -/

/-- 6;15 = 25/4. -/
theorem n_6_15 : (6 + 15 / 60 : ℚ) = 25 / 4 := by norm_num
/-- 1,08;45 = 275/4. -/
theorem n_1_08_45 : (60 + 8 + 45 / 60 : ℚ) = 275 / 4 := by norm_num
/-- 12;15 = 49/4. -/
theorem n_12_15 : (12 + 15 / 60 : ℚ) = 49 / 4 := by norm_num
/-- 1,21 = 81. -/
theorem n_1_21 : (60 + 21 : ℚ) = 81 := by norm_num
/-- 3;30 = 7/2. -/
theorem n_3_30 : (3 + 30 / 60 : ℚ) = 7 / 2 := by norm_num
/-- 5;30 = 11/2. -/
theorem n_5_30 : (5 + 30 / 60 : ℚ) = 11 / 2 := by norm_num
/-- 0;30 = 1/2. -/
theorem n_0_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
/-- 0;21 40 = 13/36. -/
theorem n_0_21_40 : (21 / 60 + 40 / 3600 : ℚ) = 13 / 36 := by norm_num
/-- 0;50 = 5/6. -/
theorem n_0_50 : (50 / 60 : ℚ) = 5 / 6 := by norm_num
/-- 0;20 = 1/3. -/
theorem n_0_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
/-- 0;10 50 = 13/72. -/
theorem n_0_10_50 : (10 / 60 + 50 / 3600 : ℚ) = 13 / 72 := by norm_num
/-- 0;25 = 5/12. -/
theorem n_0_25 : (25 / 60 : ℚ) = 5 / 12 := by norm_num
/-- 0;10 25 = 25/144. -/
theorem n_0_10_25 : (10 / 60 + 25 / 3600 : ℚ) = 25 / 144 := by norm_num
/-- 0;00 25 = 1/144. -/
theorem n_0_00_25 : (25 / 3600 : ℚ) = 1 / 144 := by norm_num
/-- 0;05 = 1/12. -/
theorem n_0_05 : (5 / 60 : ℚ) = 1 / 12 := by norm_num

/-- Problem 7's condition agrees at every rational `s`: same side and area coefficients, 6;15 written `25 / 4`
against `6 + 15 / 60`. -/
theorem P07_condition_iff (s : ℚ) :
    7 * s + 11 * s ^ 2 = 25 / 4 ↔ 7 * s + 11 * s ^ 2 = 6 + 15 / 60 := by
  rw [n_6_15]

/-- Problem 8's conditions agree at every ordered pair: same sum of areas and sum of sides, 0;21 40 and 0;50
written as fractions against sexagesimal digits. -/
theorem P08_condition_iff (p : ℚ × ℚ) :
    (p.1 ^ 2 + p.2 ^ 2 = 13 / 36 ∧ p.1 + p.2 = 5 / 6) ↔
      (p.1 ^ 2 + p.2 ^ 2 = 21 / 60 + 40 / 3600 ∧ p.1 + p.2 = 50 / 60) := by
  rw [n_0_21_40, n_0_50]

/-- "The reciprocal of 11 cannot be solved": the two files bind the numerator and the exponent in opposite order
(main `∃ k m, 11 · (k / 60^m) = 1`, alternative `∃ n m, 11 · (m / 60^n) = 1`, exponent first). Same claim. -/
theorem P07_not_regular_iff :
    (¬ ∃ k m : ℕ, (11 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ↔
      (¬ ∃ n m : ℕ, (11 : ℚ) * ((m : ℚ) / 60 ^ n) = 1) :=
  not_congr exists_comm

end OldestOpen.BM13901.Fidelity.P07P08

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P07P08

/-- Same set of positive rational sides (the conditions agree at every `s`), and the same answer set `{0;30}`. -/
theorem P07Problem_equiv : OldestOpen.BM13901.P07Problem ↔ OldestOpen.BM13901.Alt.P07Problem := by
  unfold OldestOpen.BM13901.P07Problem OldestOpen.BM13901.Alt.P07Problem
  have hset : {s : ℚ | 0 < s ∧ 7 * s + 11 * s ^ 2 = 25 / 4}
      = {s : ℚ | 0 < s ∧ 7 * s + 11 * s ^ 2 = 6 + 15 / 60} :=
    Set.ext fun s => and_congr Iff.rfl (P07_condition_iff s)
  rw [hset, n_0_30]

/-- The condition of problem 7 at the side 0;30, in both files. -/
theorem P07Answer_equiv : OldestOpen.BM13901.P07Answer ↔ OldestOpen.BM13901.Alt.P07Answer := by
  unfold OldestOpen.BM13901.P07Answer OldestOpen.BM13901.Alt.P07Answer
  rw [n_0_30]
  exact P07_condition_iff (1 / 2)

/-- Eight steps, the same numbers and operations in the same order. After the numerals are rewritten, step 2
differs only in writing "half of 7" as `1 / 2 * 7` (main) or `7 / 2` (alternative), and step 7 only in the order
of the two `∃`. -/
theorem P07Steps_equiv : OldestOpen.BM13901.P07Steps ↔ OldestOpen.BM13901.Alt.P07Steps := by
  unfold OldestOpen.BM13901.P07Steps OldestOpen.BM13901.Alt.P07Steps
  rw [n_6_15, n_1_08_45, n_12_15, n_1_21, n_3_30, n_5_30, n_0_30, one_div_mul_eq_div (2 : ℚ) 7]
  exact and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr P07_not_regular_iff Iff.rfl

/-- Same set of ordered pairs of positive rationals (the conditions agree at every pair), and the same two pairs,
(0;30, 0;20) and (0;20, 0;30), in the same order. -/
theorem P08Problem_equiv : OldestOpen.BM13901.P08Problem ↔ OldestOpen.BM13901.Alt.P08Problem := by
  unfold OldestOpen.BM13901.P08Problem OldestOpen.BM13901.Alt.P08Problem
  have hset : {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 13 / 36 ∧ p.1 + p.2 = 5 / 6}
      = {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
          p.1 ^ 2 + p.2 ^ 2 = 21 / 60 + 40 / 3600 ∧ p.1 + p.2 = 50 / 60} :=
    Set.ext fun p => and_congr Iff.rfl (and_congr Iff.rfl (P08_condition_iff p))
  rw [hset, n_0_30, n_0_20]

/-- The two conditions of problem 8 at the sides 0;30 and 0;20, in both files. -/
theorem P08Answer_equiv : OldestOpen.BM13901.P08Answer ↔ OldestOpen.BM13901.Alt.P08Answer := by
  unfold OldestOpen.BM13901.P08Answer OldestOpen.BM13901.Alt.P08Answer
  rw [n_0_30, n_0_20]
  exact P08_condition_iff (1 / 2, 1 / 3)

/-- Seven steps, the same numbers and operations in the same order. After the numerals are rewritten, steps 1 and 2
differ only in writing "half of x" as `1 / 2 * x` (main) or `x / 2` (alternative), and step 6 only in the order of
the addition (main 0;05 + 0;25, alternative 0;25 + 0;05). -/
theorem P08Steps_equiv : OldestOpen.BM13901.P08Steps ↔ OldestOpen.BM13901.Alt.P08Steps := by
  unfold OldestOpen.BM13901.P08Steps OldestOpen.BM13901.Alt.P08Steps
  rw [n_0_21_40, n_0_10_50, n_0_10_25, n_0_00_25, n_0_50, n_0_25, n_0_05, n_0_30, n_0_20,
    one_div_mul_eq_div (2 : ℚ) (13 / 36), one_div_mul_eq_div (2 : ℚ) (5 / 6), add_comm (1 / 12 : ℚ) (5 / 12)]

end OldestOpen.BM13901

/-!
## Problems 9 and 10 (obv. ii 3-18)

Each pair is proved equivalent by rewriting one statement into the other. No proof uses the truth of either statement.

The two files write numbers differently: the main file uses reduced fractions (`13 / 36`), the Alt file spells out
the sexagesimal place values (`21 / 60 + 40 / 60 ^ 2`). The place-value lemmas `sx_*` below state, one numeral at
a time, that the two spellings are the same rational; this is the only arithmetic in the file, and it concerns
single numerals, never a relation of either statement. After those rewrites:

* **P09Problem**, **P09Answer**: the two definitions become the same term.
* **P09Steps**: steps 3, 4, 5, 7 become the same; steps 1 and 2 are "half of" written `1/2 * x` (main) and `x / 2`
  (Alt), matched by `mul_comm` and `div_eq_mul_one_div`; step 6 adds `0;05 + 0;25` (main) and `0;25 + 0;05` (Alt),
  matched by `add_comm`.
* **P10Problem**: the Alt file orders the pair (smaller side, larger side), the main file (larger side, smaller
  side). The Alt condition set is proved to be the preimage of the main condition set under `Prod.swap`, pointwise
  for every pair, using `seventh_iff` (`b = a - a/7 ↔ a - b = a/7` for all rationals `a b`); the Alt answer set is
  the preimage of the main answer set; and since `Prod.swap` is surjective, the preimage map is injective, so the
  two set equalities are equivalent.
* **P10Answer**: the second conjunct is `3 = 3;30 - 3;30/7` (main) and `3;30 - 3 = 3;30/7` (Alt), matched by
  `seventh_iff`.
* **P10Steps**: the conjuncts agree after the place-value rewrites, except the claim that 1,25 has no finite
  sexagesimal reciprocal: the main file quantifies a natural-number numerator, the Alt file an integer numerator
  (and the two existentials are in the opposite order). `nat_int_numerator` proves, for every exponent `n` and every
  positive `c`, that a solution with an integer numerator exists iff one with a natural numerator does (a
  reciprocal of a positive number is positive), so the two non-existence claims are equivalent.
-/

namespace OldestOpen.BM13901.Fidelity.P09P10

/-! ### Place values: each Alt numeral is the main file's reduced fraction

Each lemma concerns one numeral only (the same number written two ways), not any relation of either statement. -/

/-- `0;21 40 = 13/36`. -/
theorem sx_21_40 : (21 / 60 + 40 / 60 ^ 2 : ℚ) = 13 / 36 := by norm_num
/-- `0;10 50 = 13/72`. -/
theorem sx_10_50 : (10 / 60 + 50 / 60 ^ 2 : ℚ) = 13 / 72 := by norm_num
/-- `0;10 25 = 25/144`. -/
theorem sx_10_25 : (10 / 60 + 25 / 60 ^ 2 : ℚ) = 25 / 144 := by norm_num
/-- `0;00 25 = 1/144`. -/
theorem sx_00_25 : (25 / 60 ^ 2 : ℚ) = 1 / 144 := by norm_num
/-- `0;10 = 1/6`. -/
theorem sx_10 : (10 / 60 : ℚ) = 1 / 6 := by norm_num
/-- `0;05 = 1/12`. -/
theorem sx_05 : (5 / 60 : ℚ) = 1 / 12 := by norm_num
/-- `0;25 = 5/12`. -/
theorem sx_25 : (25 / 60 : ℚ) = 5 / 12 := by norm_num
/-- `0;30 = 1/2`. -/
theorem sx_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
/-- `0;20 = 1/3`. -/
theorem sx_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
/-- `0;15 = 1/4`. -/
theorem sx_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num
/-- `21;15 = 85/4`. -/
theorem sx_21_15 : (21 + 15 / 60 : ℚ) = 85 / 4 := by norm_num
/-- `3;30 = 7/2`. -/
theorem sx_3_30 : (3 + 30 / 60 : ℚ) = 7 / 2 := by norm_num
/-- `1,25 = 85`. -/
theorem sx_1_25 : (1 * 60 + 25 : ℚ) = 85 := by norm_num

/-- "`b` is less than `a` by a seventh of `a`", the main way (`b = a - a/7`) and the Alt way (`a - b = a/7`),
for all rationals `a`, `b`. -/
theorem seventh_iff (a b : ℚ) : b = a - a / 7 ↔ a - b = a / 7 := by
  constructor <;> intro h <;> linarith

/-- For every positive `c` and every exponent `n`: `c` times some `k / 60^n` with `k` natural is 1 iff `c` times
some `m / 60^n` with `m` an integer is 1. (A natural numerator is an integer one; conversely the numerator of a
reciprocal of a positive number is positive.) -/
theorem nat_int_numerator (c : ℚ) (hc : 0 < c) (n : ℕ) :
    (∃ k : ℕ, c * ((k : ℚ) / 60 ^ n) = 1) ↔ (∃ m : ℤ, c * ((m : ℚ) / 60 ^ n) = 1) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k : ℤ), by rw [Int.cast_natCast]; exact hk⟩
  · rintro ⟨m, hm⟩
    have h60 : (0 : ℚ) < 60 ^ n := by positivity
    have hm0 : 0 ≤ m := by
      by_contra h
      have hneg : (m : ℚ) < 0 := by exact_mod_cast not_le.mp h
      have hlt : c * ((m : ℚ) / 60 ^ n) < 0 :=
        mul_neg_of_pos_of_neg hc (div_neg_of_neg_of_pos hneg h60)
      linarith
    refine ⟨m.toNat, ?_⟩
    have hcast : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
    rw [hcast]
    exact hm

end OldestOpen.BM13901.Fidelity.P09P10

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P09P10

/-- Problem 9: after writing the Alt numerals 0;21 40, 0;10, 0;30, 0;20 as 13/36, 1/6, 1/2, 1/3, the two
definitions are the same term (same pair order, same conditions, same answer set). -/
theorem P09Problem_equiv : OldestOpen.BM13901.P09Problem ↔ OldestOpen.BM13901.Alt.P09Problem := by
  unfold OldestOpen.BM13901.P09Problem OldestOpen.BM13901.Alt.P09Problem
  rw [sx_21_40, sx_10, sx_30, sx_20]

/-- Problem 9, answer: after the place-value rewrites the two definitions are the same term. -/
theorem P09Answer_equiv : OldestOpen.BM13901.P09Answer ↔ OldestOpen.BM13901.Alt.P09Answer := by
  unfold OldestOpen.BM13901.P09Answer OldestOpen.BM13901.Alt.P09Answer
  rw [sx_21_40, sx_10, sx_30, sx_20]

/-- Problem 9, steps: conjunct by conjunct, the Alt numerals are rewritten to the main fractions; steps 1 and 2
("half of") also need `1/2 * x = x / 2`, and step 6 the order of the summands. -/
theorem P09Steps_equiv : OldestOpen.BM13901.P09Steps ↔ OldestOpen.BM13901.Alt.P09Steps := by
  unfold OldestOpen.BM13901.P09Steps OldestOpen.BM13901.Alt.P09Steps
  -- (1) half of 0;21 40 is 0;10 50: main `1/2 * x`, Alt `x / 2`
  have h1 : ((1 / 2 : ℚ) * (13 / 36) = 13 / 72) ↔
      ((21 / 60 + 40 / 60 ^ 2 : ℚ) / 2 = 10 / 60 + 50 / 60 ^ 2) := by
    rw [sx_21_40, sx_10_50, mul_comm (1 / 2 : ℚ) (13 / 36), ← div_eq_mul_one_div]
  -- (2) half of 0;10 is 0;05: main `1/2 * x`, Alt `x / 2`
  have h2 : ((1 / 2 : ℚ) * (1 / 6) = 1 / 12) ↔ ((10 / 60 : ℚ) / 2 = 5 / 60) := by
    rw [sx_10, sx_05, mul_comm (1 / 2 : ℚ) (1 / 6), ← div_eq_mul_one_div]
  -- (3) 0;05 times 0;05 is 0;00 25
  have h3 : ((1 / 12 : ℚ) * (1 / 12) = 1 / 144) ↔ ((5 / 60 : ℚ) * (5 / 60) = 25 / 60 ^ 2) := by
    rw [sx_05, sx_00_25]
  -- (4) 0;10 50 minus 0;00 25 is 0;10 25
  have h4 : ((13 / 72 : ℚ) - 1 / 144 = 25 / 144) ↔
      ((10 / 60 + 50 / 60 ^ 2 : ℚ) - 25 / 60 ^ 2 = 10 / 60 + 25 / 60 ^ 2) := by
    rw [sx_10_50, sx_10_25, sx_00_25]
  -- (5) 0;10 25 squares 0;25
  have h5 : ((5 / 12 : ℚ) ^ 2 = 25 / 144 ∧ 0 ≤ (5 / 12 : ℚ)) ↔
      ((25 / 60 : ℚ) ^ 2 = 10 / 60 + 25 / 60 ^ 2 ∧ 0 ≤ (25 / 60 : ℚ)) := by
    rw [sx_10_25, sx_25]
  -- (6) 0;05 + 0;25 (main) and 0;25 + 0;05 (Alt) is 0;30
  have h6 : ((1 / 12 : ℚ) + 5 / 12 = 1 / 2) ↔ ((25 / 60 : ℚ) + 5 / 60 = 30 / 60) := by
    rw [sx_25, sx_05, sx_30, add_comm (5 / 12 : ℚ) (1 / 12)]
  -- (7) 0;25 minus 0;05 is 0;20
  have h7 : ((5 / 12 : ℚ) - 1 / 12 = 1 / 3) ↔ ((25 / 60 : ℚ) - 5 / 60 = 20 / 60) := by
    rw [sx_25, sx_05, sx_20]
  exact and_congr h1 (and_congr h2 (and_congr h3 (and_congr h4 (and_congr h5 (and_congr h6 h7)))))

/-- Problem 10: the Alt pair is (smaller side, larger side), the main pair (larger side, smaller side). The Alt
condition set is the preimage of the main condition set under `Prod.swap` (checked for every pair), and so is the
Alt answer set; `Prod.swap` is surjective, so taking preimages is injective and the two set equalities are
equivalent. -/
theorem P10Problem_equiv : OldestOpen.BM13901.P10Problem ↔ OldestOpen.BM13901.Alt.P10Problem := by
  unfold OldestOpen.BM13901.P10Problem OldestOpen.BM13901.Alt.P10Problem
  -- the conditions agree at every pair, with the coordinates swapped
  have hcond : {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 + p.2 ^ 2 = 21 + 15 / 60 ∧
      p.2 - p.1 = p.2 / 7} =
      Prod.swap ⁻¹'
        {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 85 / 4 ∧ p.2 = p.1 - p.1 / 7} := by
    ext ⟨x, y⟩
    change (0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = 21 + 15 / 60 ∧ y - x = y / 7) ↔
      (0 < y ∧ 0 < x ∧ y ^ 2 + x ^ 2 = 85 / 4 ∧ x = y - y / 7)
    rw [sx_21_15, add_comm (y ^ 2) (x ^ 2), seventh_iff y x]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h2, h1, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h2, h1, h3, h4⟩
  -- the answer sets agree, with the coordinates swapped
  have hans : ({((3 : ℚ), (3 + 30 / 60 : ℚ))} : Set (ℚ × ℚ)) =
      Prod.swap ⁻¹' ({(7 / 2, 3)} : Set (ℚ × ℚ)) := by
    rw [sx_3_30]
    ext ⟨x, y⟩
    change (x, y) = ((3 : ℚ), (7 / 2 : ℚ)) ↔ (y, x) = ((7 / 2 : ℚ), (3 : ℚ))
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  rw [hcond, hans]
  exact (Set.preimage_injective.mpr Prod.swap_surjective).eq_iff.symm

/-- Problem 10, answer: after writing 3;30 and 21;15 as 7/2 and 85/4, the first conjuncts are the same and the
second conjuncts are matched by `seventh_iff` (`3 = 3;30 - 3;30/7` vs `3;30 - 3 = 3;30/7`). -/
theorem P10Answer_equiv : OldestOpen.BM13901.P10Answer ↔ OldestOpen.BM13901.Alt.P10Answer := by
  unfold OldestOpen.BM13901.P10Answer OldestOpen.BM13901.Alt.P10Answer
  rw [sx_3_30, sx_21_15]
  exact and_congr Iff.rfl (seventh_iff (7 / 2) 3)

/-- Problem 10, steps: after the place-value rewrites seven conjuncts are the same; the reciprocal claim is
matched by swapping the two existentials and `nat_int_numerator` (natural vs integer numerator). -/
theorem P10Steps_equiv : OldestOpen.BM13901.P10Steps ↔ OldestOpen.BM13901.Alt.P10Steps := by
  unfold OldestOpen.BM13901.P10Steps OldestOpen.BM13901.Alt.P10Steps
  rw [sx_21_15, sx_3_30, sx_1_25, sx_15, sx_30]
  have hrecip : (¬ ∃ k m : ℕ, (85 : ℚ) * ((k : ℚ) / 60 ^ m) = 1) ↔
      (¬ ∃ n : ℕ, ∃ m : ℤ, (85 : ℚ) * ((m : ℚ) / 60 ^ n) = 1) :=
    not_congr (exists_comm.trans (exists_congr fun n => nat_int_numerator 85 (by norm_num) n))
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr hrecip Iff.rfl)))

end OldestOpen.BM13901

/-!
## Problem 11 (obv. ii 19-26)

All three pairs are proved equivalent by rewriting the Alt statement into the main one; no equivalence proof uses the truth or falsity of
either statement.

The two files write the numbers differently: the main file reduces each sexagesimal value to a fraction
(`28;15 = 113/4`, `3;30 = 7/2`, `1,53 = 113`), the Alt file keeps the place values (`28 + 15/60`, `3 + 30/60`,
`1 * 60 + 53`). The lemmas `n_*` below identify each Alt numeral with the main one (one lemma per number); they are
facts about which rational a numeral denotes, not about the problem. One relation is also written differently:
"exceeds by a seventh" is `c₁ = c₂ + c₂/7` in the main file and `c₁ - c₂ = c₂/7` in the Alt file
(`sub_eq_iff_eq_add'`).

* **P11Problem**: the two conditions agree at every pair `p` (same positivity hypotheses, `28 + 15/60` is `113/4`,
  `p.1 - p.2 = p.2/7 ↔ p.1 = p.2 + p.2/7`), so the solution sets are equal, and the stated solution
  `(4, 3 + 30/60)` is `(4, 7/2)`.
* **P11Answer**: the same two relations with the same numbers, after the numerals are identified and the
  subtraction is moved across.
* **P11Steps**: the same eight relations, in the same order, with the same numbers (the sum of o ii 22 at the
  tablet's reading, `49 + 1,04 = 1,53`, is `49 + 64 = 113` in the main file and `49 + (1*60+4) = 1*60+53` in the
  Alt). After the Alt numerals are rewritten (`1*60+4` to `64`,
  `1*60+53` to `113`, `15/60` to `1/4`, `28+15/60` to `113/4`, `30/60` to `1/2`, `3+30/60` to `7/2`), the two
  conjunctions are syntactically the same up to the names of the bound variables `n k` / `k m`, and `rw` closes the
  goal by `rfl`. No conjunct is evaluated.
-/

namespace OldestOpen.BM13901.Fidelity.P11

theorem n_28_15 : (28 + 15 / 60 : ℚ) = 113 / 4 := by norm_num
theorem n_3_30 : (3 + 30 / 60 : ℚ) = 7 / 2 := by norm_num
theorem n_1_04 : (1 * 60 + 4 : ℚ) = 64 := by norm_num
theorem n_1_53 : (1 * 60 + 53 : ℚ) = 113 := by norm_num
theorem n_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num
theorem n_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num

end OldestOpen.BM13901.Fidelity.P11

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P11

/-- Problem 11: the two conditions agree at every pair `p`: the same positivity hypotheses, `28 + 15/60` is
`113/4`, and `p.1 - p.2 = p.2/7` is `p.1 = p.2 + p.2/7` (`sub_eq_iff_eq_add'`). So the solution sets are equal,
and the stated solution `(4, 3 + 30/60)` is `(4, 7/2)`. -/
theorem P11Problem_equiv : OldestOpen.BM13901.P11Problem ↔ OldestOpen.BM13901.Alt.P11Problem := by
  have hcond : ∀ p : ℚ × ℚ,
      (0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 113 / 4 ∧ p.1 = p.2 + p.2 / 7) ↔
      (0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 28 + 15 / 60 ∧ p.1 - p.2 = p.2 / 7) := by
    intro p
    rw [n_28_15, sub_eq_iff_eq_add']
  have hset : {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 113 / 4 ∧ p.1 = p.2 + p.2 / 7} =
      {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 28 + 15 / 60 ∧ p.1 - p.2 = p.2 / 7} :=
    Set.ext hcond
  unfold OldestOpen.BM13901.P11Problem OldestOpen.BM13901.Alt.P11Problem
  rw [hset, n_3_30]

/-- Problem 11, answer: the same two relations with the same numbers, with `3 + 30/60` for `7/2`,
`28 + 15/60` for `113/4`, and `4 - 3;30 = 3;30/7` moved across to `4 = 3;30 + 3;30/7`. -/
theorem P11Answer_equiv : OldestOpen.BM13901.P11Answer ↔ OldestOpen.BM13901.Alt.P11Answer := by
  unfold OldestOpen.BM13901.P11Answer OldestOpen.BM13901.Alt.P11Answer
  rw [n_3_30, n_28_15, sub_eq_iff_eq_add']

/-- Problem 11, steps: the same eight relations in the same order (the third is the sum of o ii 22 at the tablet's
reading, `49 + 1,04 = 1,53`). Rewriting the Alt numerals (`1 * 60 + 4` for `64`, `1 * 60 + 53` for `113`, `15 / 60` for `1 / 4`, `28 + 15 / 60` for `113 / 4`, `30 / 60` for `1 / 2`,
`3 + 30 / 60` for `7 / 2`) turns the Alt conjunction into the main one, up to the names of the bound variables of
the reciprocal clause; `rw` then closes the goal by `rfl`. `28 + 15/60` and `3 + 30/60` are rewritten before
`15/60` and `30/60`, which occur inside them. -/
theorem P11Steps_equiv : OldestOpen.BM13901.P11Steps ↔ OldestOpen.BM13901.Alt.P11Steps := by
  unfold OldestOpen.BM13901.P11Steps OldestOpen.BM13901.Alt.P11Steps
  rw [n_28_15, n_3_30, n_1_04, n_1_53, n_15, n_30]

end OldestOpen.BM13901

/-!
## Problem 12 (obv. ii 27-35)

The two files write the same numbers differently: the main file as reduced fractions (`13 / 36`), the alternative
digit by digit in sexagesimal (`21 / 60 + 40 / 60 ^ 2`). Each `_equiv` theorem first rewrites the alternative's
numerals into the main file's fractions (the `n_…` lemmas, which compare numerals only), then matches what is left
by rewriting. No entry is evaluated or proved true or false on either side.

* `P12Problem`: the two condition sets agree at every ordered pair of rationals (`P12_condition_iff`), so the two
  sets are equal, and the answer sets are the same two pairs in the same order.
* `P12Answer`: the instance `(1/2, 1/3)` of the same pointwise lemma.
* `P12Error1`, `P12Error2`: closed numeric statements; after the numerals are rewritten they are syntactically equal.
* `P12Steps`: the same seven steps in the same order. After the numerals are rewritten, "half of 0;21 40" is
  `1 / 2 * x` in the main file and `x / 2` in the alternative (`one_div_mul_eq_div`), and the addition
  0;04 10 + 0;10 50 is written in the opposite order (`add_comm`). The two wrong steps (0;10 50 x 0;10 50 =
  0;01 57 46 40, and 0;00 17 46 40 squares 0;04 10) are the entries `P12Error1` and `P12Error2` in both files.
-/

namespace OldestOpen.BM13901.Fidelity.P12

/-! ### Sexagesimal numerals of the alternative as the main file's fractions

Each lemma identifies one number written two ways (Robson's place values `0;a b c d = a/60 + b/60^2 + c/60^3 +
d/60^4`). They compare numerals only; none of them is one of the entries. The tablet's 46 (not the editor's 21) is
in both files' 0;01 57 46 40 and 0;00 17 46 40. -/

/-- 0;21 40 = 13/36. -/
theorem n_0_21_40 : (21 / 60 + 40 / 60 ^ 2 : ℚ) = 13 / 36 := by norm_num
/-- 0;10 = 1/6. -/
theorem n_0_10 : (10 / 60 : ℚ) = 1 / 6 := by norm_num
/-- 0;30 = 1/2. -/
theorem n_0_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
/-- 0;20 = 1/3. -/
theorem n_0_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
/-- 0;10 50 = 13/72. -/
theorem n_0_10_50 : (10 / 60 + 50 / 60 ^ 2 : ℚ) = 13 / 72 := by norm_num
/-- 0;01 57 46 40 = 53/1620 (the tablet's 46). -/
theorem n_0_01_57_46_40 : (1 / 60 + 57 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 53 / 1620 := by norm_num
/-- 0;01 40 = 1/36. -/
theorem n_0_01_40 : (1 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 36 := by norm_num
/-- 0;00 17 46 40 = 2/405 (the tablet's 46). -/
theorem n_0_00_17_46_40 : (17 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 2 / 405 := by norm_num
/-- 0;04 10 = 5/72. -/
theorem n_0_04_10 : (4 / 60 + 10 / 60 ^ 2 : ℚ) = 5 / 72 := by norm_num
/-- 0;15 = 1/4. -/
theorem n_0_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num
/-- 0;06 40 = 1/9. -/
theorem n_0_06_40 : (6 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 9 := by norm_num

/-- Problem 12's conditions agree at every ordered pair: the same sum of the areas and the same product of the
sides, 0;21 40 and 0;10 written as fractions against sexagesimal digits. -/
theorem P12_condition_iff (p : ℚ × ℚ) :
    (p.1 ^ 2 + p.2 ^ 2 = 13 / 36 ∧ p.1 * p.2 = 1 / 6) ↔
      (p.1 ^ 2 + p.2 ^ 2 = 21 / 60 + 40 / 60 ^ 2 ∧ p.1 * p.2 = 10 / 60) := by
  rw [n_0_21_40, n_0_10]

end OldestOpen.BM13901.Fidelity.P12

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P12

/-- Same set of ordered pairs of positive rationals (the conditions agree at every pair), and the same two pairs,
(0;30, 0;20) and (0;20, 0;30), in the same order. -/
theorem P12Problem_equiv : OldestOpen.BM13901.P12Problem ↔ OldestOpen.BM13901.Alt.P12Problem := by
  unfold OldestOpen.BM13901.P12Problem OldestOpen.BM13901.Alt.P12Problem
  have hset : {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 13 / 36 ∧ p.1 * p.2 = 1 / 6}
      = {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧
          p.1 ^ 2 + p.2 ^ 2 = 21 / 60 + 40 / 60 ^ 2 ∧ p.1 * p.2 = 10 / 60} :=
    Set.ext fun p => and_congr Iff.rfl (and_congr Iff.rfl (P12_condition_iff p))
  rw [hset, n_0_30, n_0_20]

/-- The two conditions of problem 12 at the sides 0;30 and 0;20, in both files. -/
theorem P12Answer_equiv : OldestOpen.BM13901.P12Answer ↔ OldestOpen.BM13901.Alt.P12Answer := by
  unfold OldestOpen.BM13901.P12Answer OldestOpen.BM13901.Alt.P12Answer
  rw [n_0_30, n_0_20]
  exact P12_condition_iff (1 / 2, 1 / 3)

/-- 0;10 50 times 0;10 50 is 0;01 57 46 40 (the tablet's 46), in both files: `13/72 * 13/72 = 53/1620`. -/
theorem P12Error1_equiv : OldestOpen.BM13901.P12Error1 ↔ OldestOpen.BM13901.Alt.P12Error1 := by
  unfold OldestOpen.BM13901.P12Error1 OldestOpen.BM13901.Alt.P12Error1
  rw [n_0_10_50, n_0_01_57_46_40]

/-- 0;00 17 46 40 squares 0;04 10 (`b^2 = a ∧ 0 ≤ b`), in both files: `(5/72)^2 = 2/405 ∧ 0 ≤ 5/72`. -/
theorem P12Error2_equiv : OldestOpen.BM13901.P12Error2 ↔ OldestOpen.BM13901.Alt.P12Error2 := by
  unfold OldestOpen.BM13901.P12Error2 OldestOpen.BM13901.Alt.P12Error2
  rw [n_0_04_10, n_0_00_17_46_40]

/-- Problem 12's seven correct procedure steps in both files: `13/36 / 2 = 13/72`, `1/6 * 1/6 = 1/36`,
`53/1620 - 1/36 = 2/405` (the tablet's 46), `13/72 + 5/72 = 1/4`, `(1/2)^2 = 1/4 ∧ 0 ≤ 1/2`, `13/72 - 5/72 = 1/9`,
`(1/3)^2 = 1/9 ∧ 0 ≤ 1/3`. Proved by rewriting the alternative's numerals, `1 / 2 * x = x / 2` and the order of one
addition, without deciding any conjunct. -/
theorem P12Steps_equiv : OldestOpen.BM13901.P12Steps ↔ OldestOpen.BM13901.Alt.P12Steps := by
  unfold OldestOpen.BM13901.P12Steps OldestOpen.BM13901.Alt.P12Steps
  rw [n_0_21_40, n_0_10_50, n_0_01_57_46_40, n_0_00_17_46_40, n_0_01_40, n_0_04_10, n_0_06_40, n_0_10, n_0_15,
    n_0_30, n_0_20, one_div_mul_eq_div (2 : ℚ) (13 / 36), add_comm (5 / 72 : ℚ) (13 / 72)]

end OldestOpen.BM13901

/-!
## Problem 13 (obv. ii 36-43)

The two files write the same numbers differently: the main file as reduced fractions (`17 / 36`), the alternative
digit by digit in sexagesimal (`28 / 60 + 20 / 60 ^ 2`). The `n_…` lemmas identify each number written both ways
(numerals only); rewriting the alternative with them turns it into the main file's text.

* `P13Problem`: the two condition sets agree at every pair `p : ℚ × ℚ` (`P13_condition_iff`, by rewriting
  0;28 20 = 17/36), and the right-hand sides are the same pair (0;40 = 2/3, 0;10 = 1/6), so the two set equations
  are the same statement. Neither is solved.
* `P13Answer`: closed numeric statement, same numbers and operations; rewriting the numerals makes the two
  syntactically equal. Neither is evaluated.
* `P13Steps`: the same six conjuncts in the same order (o ii 38, o ii 40-43). Rewriting the alternative's numerals
  makes the two syntactically equal; the bound variable of the reciprocal clause is `m` in one file and `n` in the
  other, which Lean does not distinguish. Neither is evaluated. Both follow the entry split: the slip of o ii 39 is
  `P13Error1` only, and the unwritten product "you combine 1 and 1" is in neither.
* `P13Error1`: the same term in both files (`Iff.rfl`).
-/

namespace OldestOpen.BM13901.Fidelity.P13

/-! ## Numerals

Each lemma identifies one number written two ways (Robson's place values `a,b;c d = 60a + b + c/60 + d/3600`). They
compare numerals only; none of them is a step of the problem. -/

theorem n_0_28_20 : (28 / 60 + 20 / 60 ^ 2 : ℚ) = 17 / 36 := by norm_num

theorem n_0_01_40 : (1 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 36 := by norm_num

theorem n_0_40 : (40 / 60 : ℚ) = 2 / 3 := by norm_num

theorem n_0_10 : (10 / 60 : ℚ) = 1 / 6 := by norm_num

/-- The two problem conditions agree at every pair: same positivity, same sum of areas (0;28 20 = 17/36), same
"a quarter" relation `p.2 = p.1 / 4`. -/
theorem P13_condition_iff (p : ℚ × ℚ) :
    (0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 17 / 36 ∧ p.2 = p.1 / 4) ↔
      (0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 28 / 60 + 20 / 60 ^ 2 ∧ p.2 = p.1 / 4) := by
  rw [n_0_28_20]

end OldestOpen.BM13901.Fidelity.P13

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P13

theorem P13Problem_equiv : OldestOpen.BM13901.P13Problem ↔ OldestOpen.BM13901.Alt.P13Problem := by
  unfold OldestOpen.BM13901.P13Problem OldestOpen.BM13901.Alt.P13Problem
  have hset : {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 17 / 36 ∧ p.2 = p.1 / 4} =
      {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 28 / 60 + 20 / 60 ^ 2 ∧ p.2 = p.1 / 4} :=
    Set.ext P13_condition_iff
  rw [hset, n_0_40, n_0_10]

theorem P13Answer_equiv : OldestOpen.BM13901.P13Answer ↔ OldestOpen.BM13901.Alt.P13Answer := by
  unfold OldestOpen.BM13901.P13Answer OldestOpen.BM13901.Alt.P13Answer
  rw [n_0_28_20, n_0_40, n_0_10]

theorem P13Error1_equiv : OldestOpen.BM13901.P13Error1 ↔ OldestOpen.BM13901.Alt.P13Error1 :=
  Iff.rfl

/-- The two steps conjunctions are the same statement: rewriting the alternative's sexagesimal numerals
(0;01 40 = 1/36, 0;28 20 = 17/36, 0;10 = 1/6, 0;40 = 2/3) turns it into the main file's conjunction, term for term.
No conjunct is evaluated. -/
theorem P13Steps_equiv : OldestOpen.BM13901.P13Steps ↔ OldestOpen.BM13901.Alt.P13Steps := by
  unfold OldestOpen.BM13901.P13Steps OldestOpen.BM13901.Alt.P13Steps
  rw [n_0_01_40, n_0_28_20, n_0_10, n_0_40]

end OldestOpen.BM13901

/-!
## Problem 14 (obv. ii 44 - rev. i 8')

The main file writes each number as a reduced fraction (0;25 25 = 61/144, 1;26 40 = 13/9, ...); the second writes
it digit by digit in sexagesimal (0;25 25 = 25/60 + 25/60^2, 1;26 40 = 1 + 26/60 + 40/60^2, ...). Each proof rewrites
the second file's sexagesimal numerals into the main file's fractions, one closed numeral identity at a time, and
then the two statements are the same term. No statement is evaluated or proved true, and no `_true` theorem is used.
The only difference beyond notation is in step 9 of the procedure, where the two files add the same two numbers in
opposite order (`add_comm`).
-/

namespace OldestOpen.BM13901

/-! The numeral identities used below. Each turns one of the second file's sexagesimal numbers into the main file's
reduced fraction for the same number; none of them is a statement of either formalization. -/

/-- bm-13901-14-problem: the two condition sets agree at every pair `p` (0;25 25 = 61/144, 0;05 = 1/12), and the
stated solution is the same pair (0;30 = 1/2, 0;25 = 5/12). -/
theorem P14Problem_equiv : OldestOpen.BM13901.P14Problem ↔ OldestOpen.BM13901.Alt.P14Problem := by
  have hS : (25 / 60 + 25 / 60 ^ 2 : ℚ) = 61 / 144 := by norm_num
  have h5 : (5 / 60 : ℚ) = 1 / 12 := by norm_num
  have h30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
  have h25 : (25 / 60 : ℚ) = 5 / 12 := by norm_num
  have hcond : ∀ p : ℚ × ℚ,
      (0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 61 / 144 ∧ p.2 = 2 / 3 * p.1 + 1 / 12) ↔
      (0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 25 / 60 + 25 / 60 ^ 2 ∧ p.2 = 2 / 3 * p.1 + 5 / 60) := by
    intro p
    rewrite [hS, h5]
    with_reducible exact Iff.rfl
  have hset : {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 61 / 144 ∧ p.2 = 2 / 3 * p.1 + 1 / 12} =
      {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = 25 / 60 + 25 / 60 ^ 2 ∧
        p.2 = 2 / 3 * p.1 + 5 / 60} :=
    Set.ext hcond
  unfold OldestOpen.BM13901.P14Problem OldestOpen.BM13901.Alt.P14Problem
  rewrite [hset, h30, h25]
  with_reducible exact Iff.rfl

/-- bm-13901-14-answer: the same two equations at the same pair, first side 0;30 = 1/2 and second side
0;25 = 5/12, with 0;25 25 = 61/144 and 0;05 = 1/12. -/
theorem P14Answer_equiv : OldestOpen.BM13901.P14Answer ↔ OldestOpen.BM13901.Alt.P14Answer := by
  have hS : (25 / 60 + 25 / 60 ^ 2 : ℚ) = 61 / 144 := by norm_num
  have h5 : (5 / 60 : ℚ) = 1 / 12 := by norm_num
  have h30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
  have h25 : (25 / 60 : ℚ) = 5 / 12 := by norm_num
  unfold OldestOpen.BM13901.P14Answer OldestOpen.BM13901.Alt.P14Answer
  rewrite [hS, h30, h25, h5]
  with_reducible exact Iff.rfl

/-- bm-13901-14-steps: the same sixteen equalities in the same order, each with the same numbers and operations.
The second file's sexagesimal numbers are rewritten into the main file's fractions (composite numbers first, so
that a digit such as `25 / 60` is rewritten only where it stands alone). Step 9 adds 0;00 11 06 40 and 0;36 06 40
in opposite orders (main `1/324 + 65/108`, second `65/108 + 1/324`), closed by `add_comm`. Step 12 binds its two
natural numbers under different names (`k m` and `n k`), which is the same term. -/
theorem P14Steps_equiv : OldestOpen.BM13901.P14Steps ↔ OldestOpen.BM13901.Alt.P14Steps := by
  -- composite sexagesimal numbers
  have hS : (25 / 60 + 25 / 60 ^ 2 : ℚ) = 61 / 144 := by norm_num            -- 0;25 25
  have h2640 : (26 / 60 + 40 / 60 ^ 2 : ℚ) = 4 / 9 := by norm_num            -- 0;26 40
  have h12640 : (1 + 26 / 60 + 40 / 60 ^ 2 : ℚ) = 13 / 9 := by norm_num      -- 1;26 40
  have h360640 : (36 / 60 + 6 / 60 ^ 2 + 40 / 60 ^ 3 : ℚ) = 65 / 108 := by norm_num   -- 0;36 06 40
  have h0320 : (3 / 60 + 20 / 60 ^ 2 : ℚ) = 1 / 18 := by norm_num            -- 0;03 20
  have h001106 : (11 / 60 ^ 2 + 6 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 1 / 324 := by norm_num   -- 0;00 11 06 40
  have h36174 : (36 / 60 + 17 / 60 ^ 2 + 46 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 49 / 81 := by norm_num
    -- 0;36 17 46 40
  have h4640 : (46 / 60 + 40 / 60 ^ 2 : ℚ) = 7 / 9 := by norm_num            -- 0;46 40
  have h4320 : (43 / 60 + 20 / 60 ^ 2 : ℚ) = 13 / 18 := by norm_num          -- 0;43 20
  have h0025 : (25 / 60 ^ 2 : ℚ) = 1 / 144 := by norm_num                    -- 0;00 25
  -- single-digit sexagesimal numbers
  have h25 : (25 / 60 : ℚ) = 5 / 12 := by norm_num
  have h30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
  have h40 : (40 / 60 : ℚ) = 2 / 3 := by norm_num
  have h5 : (5 / 60 : ℚ) = 1 / 12 := by norm_num
  have h20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
  unfold OldestOpen.BM13901.P14Steps OldestOpen.BM13901.Alt.P14Steps
  rewrite [hS, h2640, h12640, h360640, h0320, h001106, h36174, h4640, h4320, h0025,
    h25, h30, h40, h5, h20, add_comm (65 / 108 : ℚ) (1 / 324)]
  with_reducible exact Iff.rfl

end OldestOpen.BM13901

/-!
## Problem 15 (rev. i 9'-19')

`P15ProblemReal` is a companion definition of the main file (not an entry), so it has no counterpart here.

The two files write the same numbers differently: the main file as reduced fractions (`337 / 720`), the alternative
digit by digit in sexagesimal (`28 / 60 + 5 / 60 ^ 2`). Each `_equiv` theorem rewrites the alternative's numerals
into the main file's fractions (the `n_…` lemmas, which compare numerals only); what is left is then the same
statement. No entry is evaluated or proved true on either side.

* `P15Problem`: the conditions agree at every quadruple (`P15_condition_iff`), so the two solution sets are equal,
  and both say the set is empty. The main file writes the quadruple's components as projections (`p.1`, `p.2.1`,
  ...), the alternative by pattern (`(a, b, c, d)`).
* `P15Answer`, `P15Error2`: the same numbers and operations, after the numerals are identified.
* `P15Steps`: the same nine steps in the same order, with the same numbers; after the numerals are rewritten the two
  statements are the same (the reciprocal step's bound variables are `k m` in one file and `m n` in the other).
  Neither has the restored square of rev. i 13' (not an entry) or the quotient of rev. i 15'-16' (`P15Error2`).
-/

namespace OldestOpen.BM13901.Fidelity.P15

/-! ### Sexagesimal numerals of the alternative as the main file's fractions

Each lemma identifies one number written two ways (Robson's place values `a;b c = a + b/60 + c/60^2`). They compare
numerals only; none of them is one of the entries. -/

/-- 0;28 05 = 337/720. -/
theorem n_0_28_05 : (28 / 60 + 5 / 60 ^ 2 : ℚ) = 337 / 720 := by norm_num
/-- 1;48 20 = 65/36. -/
theorem n_1_48_20 : (1 + 48 / 60 + 20 / 60 ^ 2 : ℚ) = 65 / 36 := by norm_num
/-- 0;26 40 = 4/9. -/
theorem n_0_26_40 : (26 / 60 + 40 / 60 ^ 2 : ℚ) = 4 / 9 := by norm_num
/-- 0;06 40 = 1/9. -/
theorem n_0_06_40 : (6 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 9 := by norm_num
/-- 0;40 = 2/3. -/
theorem n_0_40 : (40 / 60 : ℚ) = 2 / 3 := by norm_num
/-- 0;30 = 1/2. -/
theorem n_0_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
/-- 0;20 = 1/3. -/
theorem n_0_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
/-- 0;15 = 1/4. -/
theorem n_0_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num

/-- Problem 15's conditions agree at every quadruple `(a, b, c, d)` of rationals: the same four positivity
hypotheses, the same sum of the four areas, and the same three ratios (2/3, 1/2, 1/3 of the first side); 0;28 05
is written `337 / 720` against `28 / 60 + 5 / 60 ^ 2`. -/
theorem P15_condition_iff (a b c d : ℚ) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 337 / 720 ∧
        b = 2 / 3 * a ∧ c = 1 / 2 * a ∧ d = 1 / 3 * a) ↔
      (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 28 / 60 + 5 / 60 ^ 2 ∧
        b = 2 / 3 * a ∧ c = 1 / 2 * a ∧ d = 1 / 3 * a) := by
  rw [n_0_28_05]

end OldestOpen.BM13901.Fidelity.P15

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P15

/-- The same set of quadruples of positive rationals (the conditions agree at every quadruple; the main file reads
the components as `p.1, p.2.1, p.2.2.1, p.2.2.2`, the alternative names them `(a, b, c, d)`), and both say it is
empty. -/
theorem P15Problem_equiv : OldestOpen.BM13901.P15Problem ↔ OldestOpen.BM13901.Alt.P15Problem := by
  unfold OldestOpen.BM13901.P15Problem OldestOpen.BM13901.Alt.P15Problem
  have hset : {p : ℚ × ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 337 / 720 ∧
        p.2.1 = 2 / 3 * p.1 ∧ p.2.2.1 = 1 / 2 * p.1 ∧ p.2.2.2 = 1 / 3 * p.1} =
      {(a, b, c, d) : ℚ × ℚ × ℚ × ℚ |
        0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 28 / 60 + 5 / 60 ^ 2 ∧
        b = 2 / 3 * a ∧ c = 1 / 2 * a ∧ d = 1 / 3 * a} :=
    Set.ext fun ⟨a, b, c, d⟩ => P15_condition_iff a b c d
  rw [hset]

/-- The text's answer (0;30, 0;20, 0;15, and the fourth side as the product 0;30 x 0;20) against the four
conditions with the total 0;28 05, in both files: the same numbers and operations in the same order. -/
theorem P15Answer_equiv : OldestOpen.BM13901.P15Answer ↔ OldestOpen.BM13901.Alt.P15Answer := by
  unfold OldestOpen.BM13901.P15Answer OldestOpen.BM13901.Alt.P15Answer
  rw [n_0_28_05, n_0_30, n_0_20, n_0_15]

/-- 1;48 20 x 0;15 = 0;28 05 in both files: `65/36 * 1/4 = 337/720`. -/
theorem P15Error2_equiv : OldestOpen.BM13901.P15Error2 ↔ OldestOpen.BM13901.Alt.P15Error2 := by
  unfold OldestOpen.BM13901.P15Error2 OldestOpen.BM13901.Alt.P15Error2
  rw [n_1_48_20, n_0_28_05, n_0_15]

/-- Problem 15's nine correct procedure steps in both files: `1 * 1 = 1`, `2/3 * 2/3 = 4/9`, `1/2 * 1/2 = 1/4`,
`1/9 + 1/4 + 4/9 + 1 = 65/36`, no `k / 60^m` with `65/36 * (k / 60^m) = 1`, `(1/2)^2 = 1/4 ∧ 0 ≤ 1/2`,
`1/2 * 1 = 1/2`, `1/2 * 2/3 = 1/3`, `1/2 * 1/2 = 1/4`. Proved by rewriting the alternative's numerals into the main
file's fractions, after which the two statements are the same; no conjunct is decided. -/
theorem P15Steps_equiv : OldestOpen.BM13901.P15Steps ↔ OldestOpen.BM13901.Alt.P15Steps := by
  unfold OldestOpen.BM13901.P15Steps OldestOpen.BM13901.Alt.P15Steps
  rw [n_1_48_20, n_0_26_40, n_0_06_40, n_0_40, n_0_30, n_0_20, n_0_15]

end OldestOpen.BM13901

/-!
## Problem 16 (rev. i 20'-25')

The two files write the same numbers differently: the main file as reduced fractions (`1 / 12`), the alternative
digit by digit in sexagesimal (`5 / 60`, `1 / 60 + 40 / 60 ^ 2`). Each `_equiv` theorem first rewrites the
alternative's numerals into the main file's fractions (the `n_…` lemmas, which compare numerals only and are not
entries), then matches what is left by rewriting. No entry is evaluated or proved true or false on either side.

* `P16Problem`: the two conditions agree at every rational `s` (`P16_condition_iff`, `0;05` written `1 / 12` against
  `5 / 60`), so the two sets are equal; rewriting `0;30` makes the two statements the same.
* `P16Answer`: rewriting `0;30`, it is the instance `s = 1/2` of the same pointwise lemma.
* `P16Steps`: the same seven steps in the same order, including the product of rev. i 22' at the tablet's reading,
  `0;30 × 0;20 = 0;10` (`1 / 2 * (1 / 3) = 1 / 6` in the main file, `30 / 60 * (20 / 60) = 10 / 60` in the
  alternative). After the numerals are rewritten, "a third of 1" and "half of 1" are `1 / 3 * 1` and `1 / 2 * 1` in
  the main file and `1 / 3` and `1 / 2` in the alternative (`mul_one`).
-/

namespace OldestOpen.BM13901.Fidelity.P16

/-! ### Sexagesimal numerals of the alternative as the main file's fractions

Each lemma identifies one number written two ways (Robson's place values `a,b;c d = 60a + b + c/60 + d/3600`). They
compare numerals only; none of them is one of the entries. -/

/-- 0;05 = 1/12. -/
theorem n_0_05 : (5 / 60 : ℚ) = 1 / 12 := by norm_num
/-- 0;30 = 1/2. -/
theorem n_0_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
/-- 0;20 = 1/3. -/
theorem n_0_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
/-- 0;10 = 1/6. -/
theorem n_0_10 : (10 / 60 : ℚ) = 1 / 6 := by norm_num
/-- 0;01 40 = 1/36. -/
theorem n_0_01_40 : (1 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 36 := by norm_num
/-- 0;06 40 = 1/9. -/
theorem n_0_06_40 : (6 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 9 := by norm_num

/-- Problem 16's condition agrees at every rational `s`: the same area less a third of the side, `s ^ 2 - s / 3` in
both files, and 0;05 written `1 / 12` against `5 / 60`. -/
theorem P16_condition_iff (s : ℚ) : s ^ 2 - s / 3 = 1 / 12 ↔ s ^ 2 - s / 3 = 5 / 60 := by
  rw [n_0_05]

end OldestOpen.BM13901.Fidelity.P16

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P16

/-- Same set of positive rational sides (the conditions agree at every `s`), and the same answer set `{0;30}`. -/
theorem P16Problem_equiv : OldestOpen.BM13901.P16Problem ↔ OldestOpen.BM13901.Alt.P16Problem := by
  unfold OldestOpen.BM13901.P16Problem OldestOpen.BM13901.Alt.P16Problem
  have hset : {s : ℚ | 0 < s ∧ s ^ 2 - s / 3 = 1 / 12} = {s : ℚ | 0 < s ∧ s ^ 2 - s / 3 = 5 / 60} :=
    Set.ext fun s => and_congr Iff.rfl (P16_condition_iff s)
  rw [hset, n_0_30]

/-- The condition of problem 16 at the side 0;30, in both files. -/
theorem P16Answer_equiv : OldestOpen.BM13901.P16Answer ↔ OldestOpen.BM13901.Alt.P16Answer := by
  unfold OldestOpen.BM13901.P16Answer OldestOpen.BM13901.Alt.P16Answer
  rw [n_0_30]
  exact P16_condition_iff (1 / 2)

/-- Problem 16's seven procedure steps in both files: `1/3 * 1 = 1/3`, `1/2 * 1 = 1/2`, `1/2 * 1/3 = 1/6` (rev. i 22'
at the tablet's reading), `1/6 * 1/6 = 1/36`, `1/36 + 1/12 = 1/9`, `(1/3)^2 = 1/9 ∧ 0 ≤ 1/3`, `1/6 + 1/3 = 1/2`. Proved by rewriting the alternative's numerals and
the main file's `x * 1` (`mul_one`), after which the two sides are the same, without deciding any conjunct. -/
theorem P16Steps_equiv : OldestOpen.BM13901.P16Steps ↔ OldestOpen.BM13901.Alt.P16Steps := by
  unfold OldestOpen.BM13901.P16Steps OldestOpen.BM13901.Alt.P16Steps
  rw [n_0_20, n_0_30, n_0_10, n_0_01_40, n_0_05, n_0_06_40, mul_one (1 / 3 : ℚ), mul_one (1 / 2 : ℚ)]

end OldestOpen.BM13901

/-!
## Problems 17 and 18 (rev. i 26'-46')

The two files write the same numbers differently: the main file as reduced fractions (`2451 / 4`, `7 / 18`), the
alternative digit by digit in sexagesimal (`10 * 60 + 12 + 45 / 60`, `23 / 60 + 20 / 60 ^ 2`). The `n_…` lemmas
identify each number written both ways (numerals only); rewriting the alternative with them turns it into the main
file's text.

* `P17Problem`, `P18Problem`: the two condition sets agree at every triple `p : ℚ × ℚ × ℚ` (`P17_condition_iff`,
  `P18_condition_iff`, by rewriting the numerals), and the right-hand sides are the same triple, so the two set
  equations are the same statement. Neither is solved.
* `P17Answer`, `P18Answer`, `P17Steps`: closed numeric statements with the same numbers and operations in the same
  order; rewriting the numerals makes the two syntactically equal. Nothing is evaluated.
* `P18Steps`: the same sixteen steps in the same order, the first being 0;10 times 1 is 0;10 (rev. i 38'
  `10 ša i-te-ru a-na 1 ta-na-ši 10`). Rewriting the alternative's numerals and the order of three additions
  (0;06 40 + 0;01 40, 0;45 + 0;15, 0;20 + 0;10 in the alternative against 0;01 40 + 0;06 40, 0;15 + 0;45,
  0;10 + 0;20 in the main file) turns it into the main file's text. Nothing is evaluated.
-/

namespace OldestOpen.BM13901.Fidelity.P17P18

/-! ## Numerals

Each lemma identifies one number written two ways (Robson's place values `a,b;c d = 60a + b + c/60 + d/3600`). They
compare numerals only; none of them is a step of the problem. -/

/-- 10,12;45 = 2451/4. -/
theorem n_10_12_45 : (10 * 60 + 12 + 45 / 60 : ℚ) = 2451 / 4 := by norm_num
/-- 24;30 = 49/2. -/
theorem n_24_30 : (24 + 30 / 60 : ℚ) = 49 / 2 := by norm_num
/-- 3;30 = 7/2. -/
theorem n_3_30 : (3 + 30 / 60 : ℚ) = 7 / 2 := by norm_num
/-- 0;30 = 1/2. -/
theorem n_0_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num
/-- 40,01 = 2401. -/
theorem n_40_01 : (40 * 60 + 1 : ℚ) = 2401 := by norm_num
/-- 40,51 = 2451. -/
theorem n_40_51 : (40 * 60 + 51 : ℚ) = 2451 := by norm_num
/-- 0;15 = 1/4. -/
theorem n_0_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num
/-- 0;23 20 = 7/18. -/
theorem n_0_23_20 : (23 / 60 + 20 / 60 ^ 2 : ℚ) = 7 / 18 := by norm_num
/-- 0;10 = 1/6. -/
theorem n_0_10 : (10 / 60 : ℚ) = 1 / 6 := by norm_num
/-- 0;20 = 1/3. -/
theorem n_0_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num
/-- 0;06 40 = 1/9. -/
theorem n_0_06_40 : (6 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 9 := by norm_num
/-- 0;01 40 = 1/36. -/
theorem n_0_01_40 : (1 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 36 := by norm_num
/-- 0;08 20 = 5/36. -/
theorem n_0_08_20 : (8 / 60 + 20 / 60 ^ 2 : ℚ) = 5 / 36 := by norm_num
/-- 0;45 = 3/4. -/
theorem n_0_45 : (45 / 60 : ℚ) = 3 / 4 := by norm_num

/-- Problem 17's conditions agree at every triple: same positivity, same sum of areas (10,12;45 written `2451 / 4`
against `10 * 60 + 12 + 45 / 60`), same chain "each side a seventh of the one before". -/
theorem P17_condition_iff (p : ℚ × ℚ × ℚ) :
    (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2451 / 4 ∧ p.2.1 = p.1 / 7 ∧ p.2.2 = p.2.1 / 7) ↔
    (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 10 * 60 + 12 + 45 / 60 ∧
      p.2.1 = p.1 / 7 ∧ p.2.2 = p.2.1 / 7) := by
  rw [n_10_12_45]

/-- Problem 18's conditions agree at every triple: same positivity, same sum of areas (0;23 20 written `7 / 18`
against `23 / 60 + 20 / 60 ^ 2`), same chain "each side exceeds the one before by 0;10" (`1 / 6` against
`10 / 60`). -/
theorem P18_condition_iff (p : ℚ × ℚ × ℚ) :
    (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 7 / 18 ∧ p.2.1 = p.1 + 1 / 6 ∧ p.2.2 = p.2.1 + 1 / 6) ↔
    (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 23 / 60 + 20 / 60 ^ 2 ∧
      p.2.1 = p.1 + 10 / 60 ∧ p.2.2 = p.2.1 + 10 / 60) := by
  rw [n_0_23_20, n_0_10]

end OldestOpen.BM13901.Fidelity.P17P18

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P17P18

/-- Same set of triples of positive rationals (the conditions agree at every triple), and the same answer triple
(24;30, 3;30, 0;30) = (49/2, 7/2, 1/2). -/
theorem P17Problem_equiv : OldestOpen.BM13901.P17Problem ↔ OldestOpen.BM13901.Alt.P17Problem := by
  unfold OldestOpen.BM13901.P17Problem OldestOpen.BM13901.Alt.P17Problem
  have hset : {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 2451 / 4 ∧ p.2.1 = p.1 / 7 ∧ p.2.2 = p.2.1 / 7} =
      {t : ℚ × ℚ × ℚ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 10 * 60 + 12 + 45 / 60 ∧
        t.2.1 = t.1 / 7 ∧ t.2.2 = t.2.1 / 7} :=
    Set.ext P17_condition_iff
  rw [hset, n_24_30, n_3_30, n_0_30]

/-- The conditions of problem 17 at the sides 24;30, 3;30, 0;30, in both files: same numbers, same operations. -/
theorem P17Answer_equiv : OldestOpen.BM13901.P17Answer ↔ OldestOpen.BM13901.Alt.P17Answer := by
  unfold OldestOpen.BM13901.P17Answer OldestOpen.BM13901.Alt.P17Answer
  rw [n_10_12_45, n_24_30, n_3_30, n_0_30]

/-- Ten steps, the same numbers and operations in the same order. After the numerals are rewritten the two
conjunctions are the same term (the bound variables of "the reciprocal of 40,51 cannot be solved" are named
`k m` in the main file and `k n` in the alternative, in the same order). -/
theorem P17Steps_equiv : OldestOpen.BM13901.P17Steps ↔ OldestOpen.BM13901.Alt.P17Steps := by
  unfold OldestOpen.BM13901.P17Steps OldestOpen.BM13901.Alt.P17Steps
  rw [n_10_12_45, n_40_01, n_40_51, n_24_30, n_3_30, n_0_30, n_0_15]

/-- Same set of triples of positive rationals (the conditions agree at every triple), and the same answer triple
(0;10, 0;20, 0;30) = (1/6, 1/3, 1/2). -/
theorem P18Problem_equiv : OldestOpen.BM13901.P18Problem ↔ OldestOpen.BM13901.Alt.P18Problem := by
  unfold OldestOpen.BM13901.P18Problem OldestOpen.BM13901.Alt.P18Problem
  have hset : {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 7 / 18 ∧ p.2.1 = p.1 + 1 / 6 ∧ p.2.2 = p.2.1 + 1 / 6} =
      {t : ℚ × ℚ × ℚ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 23 / 60 + 20 / 60 ^ 2 ∧
        t.2.1 = t.1 + 10 / 60 ∧ t.2.2 = t.2.1 + 10 / 60} :=
    Set.ext P18_condition_iff
  rw [hset, n_0_10, n_0_20, n_0_30]

/-- The conditions of problem 18 at the sides 0;10, 0;20, 0;30, in both files: same numbers, same operations. -/
theorem P18Answer_equiv : OldestOpen.BM13901.P18Answer ↔ OldestOpen.BM13901.Alt.P18Answer := by
  unfold OldestOpen.BM13901.P18Answer OldestOpen.BM13901.Alt.P18Answer
  rw [n_0_23_20, n_0_10, n_0_20, n_0_30]

/-- Sixteen steps, the same numbers and operations in the same order. Rewriting the alternative's numerals and swapping
the addends of three sums (`add_comm` at 0;06 40 + 0;01 40, 0;45 + 0;15 and 0;20 + 0;10) makes the two conjunctions
the same term; no conjunct is decided. -/
theorem P18Steps_equiv : OldestOpen.BM13901.P18Steps ↔ OldestOpen.BM13901.Alt.P18Steps := by
  unfold OldestOpen.BM13901.P18Steps OldestOpen.BM13901.Alt.P18Steps
  rw [n_0_23_20, n_0_06_40, n_0_01_40, n_0_08_20, n_0_10, n_0_20, n_0_30, n_0_15, n_0_45,
    add_comm (1 / 9 : ℚ) (1 / 36), add_comm (3 / 4 : ℚ) (1 / 4), add_comm (1 / 3 : ℚ) (1 / 6)]

end OldestOpen.BM13901

/-!
## Problems 19, 22 and 23 (rev. i 47'-51', rev. ii 1'-11')

The two files write the same numbers differently: the main file as reduced fractions (`47 / 120`), the alternative
digit by digit in sexagesimal (`23 / 60 + 30 / 60 ^ 2`). The `n_…` lemmas identify each number written both ways
(numerals only); rewriting the alternative with them turns it into the main file's text, up to the order of the
terms of a sum.

* `P19Problem`: the two condition sets agree at every pair `p : ℚ × ℚ` (`P19_condition_iff`): the alternative's
  extra hypothesis `0 < p.1` follows from `0 < p.2` and `p.2 < p.1`, and the numbers agree (0;23 30 = 47/120,
  0;50 = 5/6). So the two "solution set is empty" statements are the same statement. Neither is solved.
* `P19Error1`: closed numeric statement, same numbers and operations (0;23 20 = 7/18, 0;45 40 = 137/180);
  rewriting the numerals makes the two syntactically equal. Neither is evaluated.
* Problem 22: not an entry, so neither file defines it and there is nothing to compare. Only fragments of the
  procedure survive (rev. ii 1'-5'), and none of them states a condition or a value. It is listed with problems 20
  and 21 in the text's `not_entries` (RULES §2).
* `P23Problem`: the two condition sets agree at every `s : ℚ` (`P23_condition_iff`: `4 s + s^2` and `s^2 + 4 s`,
  0;41 40 = 25/36), and the right-hand sides are the same number (0;10 = 1/6). Neither is solved.
* `P23Answer`: closed numeric statement, same numbers and operations with the two summands swapped; rewriting the
  numerals and `add_comm` makes the two syntactically equal. Neither is evaluated.
* `P23Steps`: six conjuncts, the same in both files after rewriting the numerals; the third has its summands
  swapped (`1 + 0;10 25` against `0;10 25 + 1`), fixed by `add_comm`. Neither is evaluated.
-/

namespace OldestOpen.BM13901.Fidelity.P19P23

/-! ## Numerals

Each lemma identifies one number written two ways (Robson's place values `a,b;c d = 60a + b + c/60 + d/3600`). They
compare numerals only; none of them is a step of a problem. -/

theorem n_0_23_30 : (23 / 60 + 30 / 60 ^ 2 : ℚ) = 47 / 120 := by norm_num

theorem n_0_50 : (50 / 60 : ℚ) = 5 / 6 := by norm_num

theorem n_0_23_20 : (23 / 60 + 20 / 60 ^ 2 : ℚ) = 7 / 18 := by norm_num

theorem n_0_45_40 : (45 / 60 + 40 / 60 ^ 2 : ℚ) = 137 / 180 := by norm_num

theorem n_0_41_40 : (41 / 60 + 40 / 60 ^ 2 : ℚ) = 25 / 36 := by norm_num

theorem n_0_10 : (10 / 60 : ℚ) = 1 / 6 := by norm_num

theorem n_0_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num

theorem n_0_10_25 : (10 / 60 + 25 / 60 ^ 2 : ℚ) = 25 / 144 := by norm_num

theorem n_1_10_25 : (1 + 10 / 60 + 25 / 60 ^ 2 : ℚ) = 169 / 144 := by norm_num

theorem n_1_05 : (1 + 5 / 60 : ℚ) = 13 / 12 := by norm_num

theorem n_0_05 : (5 / 60 : ℚ) = 1 / 12 := by norm_num

/-- The two problem-19 conditions agree at every pair: the same sum `p.1^2 + p.2^2 + (p.1 - p.2)^2` (0;23 30 =
47/120), the same sum of sides (0;50 = 5/6), the same order `p.2 < p.1`, and the same positivity (the alternative's
`0 < p.1` follows from `0 < p.2` and `p.2 < p.1`). -/
theorem P19_condition_iff (p : ℚ × ℚ) :
    (0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 47 / 120 ∧ p.1 + p.2 = 5 / 6) ↔
      (0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧
        p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 23 / 60 + 30 / 60 ^ 2 ∧
        p.1 + p.2 = 50 / 60) := by
  rw [n_0_23_30, n_0_50]
  constructor
  · rintro ⟨h2, h21, h3, h4⟩
    exact ⟨h2.trans h21, h2, h21, h3, h4⟩
  · rintro ⟨_, h2, h21, h3, h4⟩
    exact ⟨h2, h21, h3, h4⟩

/-- The two problem-23 conditions agree at every `s`: the same positivity, and four sides plus the area, written
`4 s + s^2` and `s^2 + 4 s`, equal to the same number (0;41 40 = 25/36). -/
theorem P23_condition_iff (s : ℚ) :
    (0 < s ∧ 4 * s + s ^ 2 = 25 / 36) ↔ (0 < s ∧ s ^ 2 + 4 * s = 41 / 60 + 40 / 60 ^ 2) := by
  rw [n_0_41_40, add_comm (s ^ 2) (4 * s)]

end OldestOpen.BM13901.Fidelity.P19P23

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P19P23

theorem P19Problem_equiv : OldestOpen.BM13901.P19Problem ↔ OldestOpen.BM13901.Alt.P19Problem := by
  unfold OldestOpen.BM13901.P19Problem OldestOpen.BM13901.Alt.P19Problem
  have hset :
      {p : ℚ × ℚ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 47 / 120 ∧ p.1 + p.2 = 5 / 6} =
        {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧
          p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 = 23 / 60 + 30 / 60 ^ 2 ∧
          p.1 + p.2 = 50 / 60} :=
    Set.ext P19_condition_iff
  rw [hset]

theorem P19Error1_equiv : OldestOpen.BM13901.P19Error1 ↔ OldestOpen.BM13901.Alt.P19Error1 := by
  unfold OldestOpen.BM13901.P19Error1 OldestOpen.BM13901.Alt.P19Error1
  rw [n_0_23_20, n_0_45_40]

theorem P23Problem_equiv : OldestOpen.BM13901.P23Problem ↔ OldestOpen.BM13901.Alt.P23Problem := by
  unfold OldestOpen.BM13901.P23Problem OldestOpen.BM13901.Alt.P23Problem
  have hset : {s : ℚ | 0 < s ∧ 4 * s + s ^ 2 = 25 / 36} =
      {s : ℚ | 0 < s ∧ s ^ 2 + 4 * s = 41 / 60 + 40 / 60 ^ 2} :=
    Set.ext P23_condition_iff
  rw [hset, n_0_10]

theorem P23Answer_equiv : OldestOpen.BM13901.P23Answer ↔ OldestOpen.BM13901.Alt.P23Answer := by
  unfold OldestOpen.BM13901.P23Answer OldestOpen.BM13901.Alt.P23Answer
  rw [n_0_41_40, n_0_10, add_comm ((1 / 6 : ℚ) ^ 2) (4 * (1 / 6))]

theorem P23Steps_equiv : OldestOpen.BM13901.P23Steps ↔ OldestOpen.BM13901.Alt.P23Steps := by
  unfold OldestOpen.BM13901.P23Steps OldestOpen.BM13901.Alt.P23Steps
  rw [n_1_10_25, n_0_10_25, n_1_05, n_0_05, n_0_10, n_0_15, n_0_41_40, add_comm (25 / 144 : ℚ) 1]

end OldestOpen.BM13901

/-!
## Problem 24 (rev. ii 12' - left edge 6)

The two files write the same numbers differently: the main file as reduced fractions (`35 / 72`), the alternative
digit by digit in sexagesimal (`29 / 60 + 10 / 60 ^ 2`). The `n_…` lemmas rewrite each sexagesimal numeral of the
alternative into the main file's fraction; they compare numerals only and are not entries. Where one numeral is part
of another (`0;25` and `0;00 25` inside `0;25 25`, `0;05` and `0;00 50` inside `0;05 50`), the longer one is rewritten
first.

* `P24Problem`: the two condition sets agree at every triple `p : ℚ × ℚ × ℚ` (`P24_condition_iff`: the same
  positivity, the same sum of areas 0;29 10, the same two linear relations with 0;05 and 0;02 30), so the two sets are
  equal; rewriting 0;30, 0;25 and 0;15 makes the two statements the same.
* `P24Answer`: a closed numeric statement, the same numbers and operations; rewriting turns one into the other.
* `P24Error1` to `P24Error4`: closed numeric statements, the same numbers and operations; rewriting turns one into the
  other without deciding whether they are true.
* `P24Steps`: the same 20 conjuncts in the same order (the procedure's correct stated values; the four wrong
  computations are `P24Error1` to `P24Error4` in both files). Rewriting the alternative's numerals turns one
  conjunction into the other, and no conjunct is decided.
-/

namespace OldestOpen.BM13901.Fidelity.P24

/-! ## Numerals

Each lemma identifies one number written two ways (Robson's place values `a,b;c d = 60a + b + c/60 + d/3600`). They
compare numerals only; none of them is a step of a problem. -/

theorem n_0_29_10 : (29 / 60 + 10 / 60 ^ 2 : ℚ) = 35 / 72 := by norm_num

theorem n_0_05 : (5 / 60 : ℚ) = 1 / 12 := by norm_num

theorem n_0_02_30 : (2 / 60 + 30 / 60 ^ 2 : ℚ) = 1 / 24 := by norm_num

theorem n_0_30 : (30 / 60 : ℚ) = 1 / 2 := by norm_num

theorem n_0_25 : (25 / 60 : ℚ) = 5 / 12 := by norm_num

theorem n_0_15 : (15 / 60 : ℚ) = 1 / 4 := by norm_num

theorem n_0_10 : (10 / 60 : ℚ) = 1 / 6 := by norm_num

theorem n_0_40 : (40 / 60 : ℚ) = 2 / 3 := by norm_num

theorem n_0_20 : (20 / 60 : ℚ) = 1 / 3 := by norm_num

theorem n_0_00_25 : (25 / 60 ^ 2 : ℚ) = 1 / 144 := by norm_num

theorem n_0_25_25 : (25 / 60 + 25 / 60 ^ 2 : ℚ) = 61 / 144 := by norm_num

theorem n_0_03_45 : (3 / 60 + 45 / 60 ^ 2 : ℚ) = 1 / 16 := by norm_num

theorem n_0_26_40 : (26 / 60 + 40 / 60 ^ 2 : ℚ) = 4 / 9 := by norm_num

theorem n_0_06_40 : (6 / 60 + 40 / 60 ^ 2 : ℚ) = 1 / 9 := by norm_num

theorem n_1_33_20 : (1 + 33 / 60 + 20 / 60 ^ 2 : ℚ) = 14 / 9 := by norm_num

theorem n_0_05_50 : (5 / 60 + 50 / 60 ^ 2 : ℚ) = 7 / 72 := by norm_num

theorem n_0_03_20 : (3 / 60 + 20 / 60 ^ 2 : ℚ) = 1 / 18 := by norm_num

theorem n_0_00_50 : (50 / 60 ^ 2 : ℚ) = 1 / 72 := by norm_num

theorem n_0_04_10 : (4 / 60 + 10 / 60 ^ 2 : ℚ) = 5 / 72 := by norm_num

theorem n_0_04_20 : (4 / 60 + 20 / 60 ^ 2 : ℚ) = 13 / 180 := by norm_num

theorem n_0_00_17_21_40 : (17 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 25 / 5184 := by norm_num

theorem n_0_06_07_21_40 : (6 / 60 + 7 / 60 ^ 2 + 21 / 60 ^ 3 + 40 / 60 ^ 4 : ℚ) = 529 / 5184 := by norm_num

theorem n_0_19_10 : (19 / 60 + 10 / 60 ^ 2 : ℚ) = 23 / 72 := by norm_num

theorem n_0_12_30 : (12 / 60 + 30 / 60 ^ 2 : ℚ) = 5 / 24 := by norm_num

/-- The two problem-24 conditions agree at every triple: the same positivity of the three sides, the same sum of
areas (0;29 10 = 35/72), the second side two-thirds of the first plus 0;05 (= 1/12), and the third half of the second
plus 0;02 30 (= 1/24). -/
theorem P24_condition_iff (p : ℚ × ℚ × ℚ) :
    (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 35 / 72 ∧
      p.2.1 = 2 / 3 * p.1 + 1 / 12 ∧
      p.2.2 = 1 / 2 * p.2.1 + 1 / 24) ↔
    (0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 29 / 60 + 10 / 60 ^ 2 ∧
      p.2.1 = 2 / 3 * p.1 + 5 / 60 ∧
      p.2.2 = 1 / 2 * p.2.1 + (2 / 60 + 30 / 60 ^ 2)) := by
  rw [n_0_29_10, n_0_05, n_0_02_30]

end OldestOpen.BM13901.Fidelity.P24

namespace OldestOpen.BM13901

open OldestOpen.BM13901.Fidelity.P24

theorem P24Problem_equiv : OldestOpen.BM13901.P24Problem ↔ OldestOpen.BM13901.Alt.P24Problem := by
  unfold OldestOpen.BM13901.P24Problem OldestOpen.BM13901.Alt.P24Problem
  have hset :
      {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 35 / 72 ∧
        p.2.1 = 2 / 3 * p.1 + 1 / 12 ∧
        p.2.2 = 1 / 2 * p.2.1 + 1 / 24} =
      {p : ℚ × ℚ × ℚ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 29 / 60 + 10 / 60 ^ 2 ∧
        p.2.1 = 2 / 3 * p.1 + 5 / 60 ∧
        p.2.2 = 1 / 2 * p.2.1 + (2 / 60 + 30 / 60 ^ 2)} :=
    Set.ext P24_condition_iff
  rw [hset, n_0_30, n_0_25, n_0_15]

theorem P24Answer_equiv : OldestOpen.BM13901.P24Answer ↔ OldestOpen.BM13901.Alt.P24Answer := by
  unfold OldestOpen.BM13901.P24Answer OldestOpen.BM13901.Alt.P24Answer
  rw [n_0_29_10, n_0_02_30, n_0_05, n_0_30, n_0_25, n_0_15]

theorem P24Error1_equiv : OldestOpen.BM13901.P24Error1 ↔ OldestOpen.BM13901.Alt.P24Error1 := by
  unfold OldestOpen.BM13901.P24Error1 OldestOpen.BM13901.Alt.P24Error1
  rw [n_0_25_25, n_0_00_25]

theorem P24Error2_equiv : OldestOpen.BM13901.P24Error2 ↔ OldestOpen.BM13901.Alt.P24Error2 := by
  unfold OldestOpen.BM13901.P24Error2 OldestOpen.BM13901.Alt.P24Error2
  rw [n_0_26_40, n_0_10, n_0_40]

theorem P24Error3_equiv : OldestOpen.BM13901.P24Error3 ↔ OldestOpen.BM13901.Alt.P24Error3 := by
  unfold OldestOpen.BM13901.P24Error3 OldestOpen.BM13901.Alt.P24Error3
  rw [n_0_00_17_21_40, n_0_04_10, n_0_04_20]

theorem P24Error4_equiv : OldestOpen.BM13901.P24Error4 ↔ OldestOpen.BM13901.Alt.P24Error4 := by
  unfold OldestOpen.BM13901.P24Error4 OldestOpen.BM13901.Alt.P24Error4
  rw [n_0_12_30, n_0_15]

/-- Problem 24, the procedure: the alternative's 20 conjuncts are the main file's, in the same order, with each
sexagesimal numeral written as the main file's fraction. Proved by rewriting the numerals (longer numerals first,
where a shorter one is part of them) and closing by reflexivity; no conjunct is decided. -/
theorem P24Steps_equiv : OldestOpen.BM13901.P24Steps ↔ OldestOpen.BM13901.Alt.P24Steps := by
  unfold OldestOpen.BM13901.P24Steps OldestOpen.BM13901.Alt.P24Steps
  rw [n_0_25_25, n_0_05_50, n_0_00_17_21_40, n_0_06_07_21_40, n_0_05, n_0_02_30, n_0_00_25, n_0_29_10,
    n_0_03_45, n_0_40, n_0_26_40, n_0_20, n_0_06_40, n_1_33_20, n_0_03_20, n_0_00_50, n_0_04_10,
    n_0_19_10, n_0_15, n_0_30, n_0_25, n_0_12_30]

end OldestOpen.BM13901
