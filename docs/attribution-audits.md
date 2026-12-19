# Attribution audits

Each record below checks whether an author really said what an entry, or a modern source, credits them with. The
checks work from the original text (RULES §2). The quotes were read against page images of the editions cited.

## December 2026

### Nicomachus, *Introduction to Arithmetic* I.14–16 (c. 100 CE)

Greek: Hoche (Teubner, 1866), pp. 36–44, checked against the archive.org scans. English: D'Ooge (1926), pp. 207–212.

| Claim | Grade | Where |
|---|---|---|
| Every perfect number is even | word for word | I.16.3: "and always to be even" (πάντως εἶναι ἐν ἀρτίοις). He says it again in I.16.4: Euclid's rule "neither passes by any of the perfect numbers". |
| There are infinitely many perfect numbers | plain meaning | I.16.4: "the result will be a perfect number; and so on to infinity" (καὶ τοῦτο μέχρις ἀπείρου) |
| Perfect numbers end alternately in 6 and 8 | word for word; false | I.16.3, same sentence as "always even" |
| One perfect number in every order of magnitude | contested | I.16.7: "and so on, as far as it is convenient for one to follow". Robbins (1926, p. 52) writes "if he means to imply". Iamblichus (Pistelli p. 33) is the first to state it outright; it is false. |
| Euclid's rule produces only perfect numbers | word for word; true | I.16.4 (Euclid, Elements IX.36) |

Notes:
- In I.14.1 he introduces perfect numbers within a division of the even numbers. His definition in I.16.2 is for
  any number, and evenness is asserted separately in I.16.3.
- Hoche's printing has the misprint "νὲ" for "ἐν" in I.16.3. Manuscripts C, S and H omit ἐν, with the same meaning.
- The I.16.4 grade was argued both ways. On the narrower reading, only the procedure goes on forever; it is
  recorded on the entry.

### "Brahmagupta's three squares problem" (Choudhry, arXiv:2611.19315, 2026)

The paper asks for x, y with x + y, x − y and xy + 1 all squares, and calls the "complete solution" still open.

- **Brahmagupta's problem.** *Brāhmasphuṭasiddhānta* 18.83 (628 CE; Colebrooke 1817 §81) is an astronomical
  challenge about the Sun's minute and second residues on a Wednesday and a Thursday: "a person solving this within a
  year is a mathematician". It asks for one pair of numbers.
- **His answer.** Verse 18.72 (Colebrooke §80) gives a general rule that answers it: x = 2a²(a² + b²)/b⁴,
  y = 2a²(a² − b²)/b⁴. The rule is correct.
- **The example.** The paper credits Brahmagupta with the example (40, 24). It comes from the commentator
  Pṛthūdakasvāmin (c. 864), whose worked answer also contains an arithmetic slip: he gives the Thursday day count
  as 5509, where his own constants give 5507.
- **Later treatment.** Dickson (*History* II, 1920, p. 444) treats the problem as solved. No source before 2026 was
  found that asks for all solutions.
- **Verdict.** Brahmagupta's problem is a find-one problem, solved by its author. The open "find all solutions"
  version is not said by Brahmagupta: it is a new problem, dated 2026.

Sanskrit: GRETIL, Hayashi's digitization of Dvivedin's 1902 edition. Its note "Cb.72" on 18.72 is a slip for Cb.80.

### Congruent numbers: the anonymous Arabic fragment (copied 969–972)

The fragment is in Paris, BnF arabe 2457, fol. 81r–86r. It was read in Woepcke's French translation (Atti
dell'Accademia Pontificia de' Nuovi Lincei 14, 1861, pp. 211–259); the Arabic itself was not checked.

- **What the fragment contains.** It proves (x ± y)² = z² ± 2xy. It calls this the best method for finding "a
  square to which a known number can be added or subtracted, leaving squares". It then tabulates the resulting
  numbers for 34 right triangles.
- **What it does not contain.** It never asks which numbers have this property, never says that any number fails,
  and names no number given in advance. Every number in its table is a multiple of 24.
- **Where the classification comes from.**
  - The list 5, 6, 14, 15, … is Woepcke's reduction of that table, made in 1861.
  - The first claim that some numbers fail is Fibonacci's (*Liber quadratorum*, c. 1225).
  - "Decide which n are congruent" is a modern framing (for example Dickson, *History* II, p. 459; Schappacher).
- **Verdict.** The classification problem is not said in the source, which is also outside the catalogue's scope
  (RULES §7). The entry was removed.

**Recheck under the "given number" test (December 2026).** This was rechecked after the reading A / reading B
question came up for Ibn al-Khawwām 26–27. There are two 10th-century texts, both translated by Woepcke in Atti 14
(1861):

- The anonymous fragment, §17–18 (pp. 241–253).
- The treatise that follows it in the same manuscript, by Abū Jaʿfar Muḥammad ibn al-Ḥusayn (pp. 301–324, 343–354,
  ending at fol. 92r). He is usually identified with al-Khāzin, and Anbouba 1979 is probably an edition of the same
  treatise.

What the texts say:

- **Abū Jaʿfar's statement of purpose** (p. 350). The aim of knowing these triangles is "to find a number that has a
  root such that, if a (certain) number is added to it, the sum has a root, and if the same number is subtracted,
  the remainder has a root". He then shows that the number added and subtracted is twice the product of the legs.
- **His shortcut** (p. 352). "If our aim is only to find" such a square, take any two numbers, and "what we obtain
  is the number added and subtracted." The number is an output, found together with the square. It is not handed
  over in advance.
- **The anonymous fragment.** Its phrase "a known number" in §18 follows directly after §17. There, "a known number"
  is the number that a triangle produces. Its table lists those outputs. Nothing in either text starts from a number
  supplied in advance, says what to do when a number is not in the table, or says that any number fails.

What scholars say:

- Woepcke (pp. 253, 351) reads both texts as the congruent-number problem "k being a given number".
- Schappacher (citing Anbouba 1979, pp. 136f, and Rashed 1979) credits al-Khāzin with formulating "decide whether a
  given squarefree integer is the area of a right triangle".
- Both are restatements. Neither points to wording in which the number is given first. Rashed 1979 (Persée, behind
  a bot check) and Anbouba 1979 were not read.

**Verdict: not said stands, and more firmly than before.** This differs from Ibn al-Khawwām 27, which reads "we
want to divide a given number into two cubes". There the number is the input of the problem. Here the texts ask
for a square and a number together and solve that themselves. If contested entries were ever counted, these texts
would not move the backup before 1277.

How the modern claim grew, step by step:

- **Abū Jaʿfar (10th century)** says the aim is a square such that adding or subtracting "a number" gives squares.
  The number is then produced from a triangle.
- **Woepcke (1861)** translates it as "un (certain) nombre". His bracket marks "certain" as his own addition. In his
  notes he calls this "the problem of congruent numbers, k being a given number". In 1861 that name meant solving
  this pair of equations, as in Fibonacci's challenge with 5. Woepcke adds that the Arabs had no means of telling
  whether a given number works.
- **Dickson (1920, II p. 459)** writes "a certain number k".
- **Schappacher (1998)** says he follows Rashed's account. He states that al-Khāzin "formulated" the modern decision
  problem, and he quotes no wording.
- **Wikipedia ("Congruent number", 2026)** cites Dickson for "a given number" and Schappacher for al-Khāzin's
  "formulation of the congruent number problem".

At each step the number moves from something the author computes toward something handed to him.

**Dating under our rules (December 2026).** The question "here is a number: is it congruent?" is first worked on in
the 1850s. The texts in order, from Dickson, *History* II, ch. 16, pp. 459–466:

| Text | What it does | Counts? |
|---|---|---|
| Diophantus III.22, V.9 (c. 250) | Uses h² ± 2ab = (a ± b)², but never starts from a given number. Genocchi (1855) notes that Diophantus never treats a right triangle with a given area. | No |
| The two Arabic texts (10th century) | Produce the number from a triangle (see above). | No |
| Fibonacci, *Liber quadratorum* (1225) | Solves the case of 5. States that no square is congruent and that many numbers are not congruent. Both claims are true, so they are settled. | Only as settled claims |
| Ibn al-Khawwām #18 (1277); Bahāʾ al-Dīn, problem 2 (c. 1600) | Ask about 10 only. It is not congruent (Genocchi 1855). | No |
| Gosselin (1577) | Starts from a number already known to be congruent and finds its square. | No |
| Barlow (1811); Cunliffe (1818) | Prove that 1 and 2 are not congruent. Give a method "when n is given". | Close |
| Genocchi (1855); Collins (1855 abstract, 1858 tract "on the possible and impossible cases…") | Sort numbers into congruent and not: no prime 8m + 3 is congruent, and the only congruent numbers below 20 are 5, 6, 7, 13, 14 and 15. | Most likely first |

The result is about 1855, provisionally. It is later than Goldbach (1742), so it does not affect the ranking. The site
shows this in the "Why aren't … listed?" box, parallel to Brahmagupta (2026). Genocchi's and Collins's own papers
have not been read. They are pre-1931 and public domain, and they would fix the exact date and grade.

## Backup search, brief (December 2026)

This was a quick pass through published lists of open problems, looking for anything posed between Nicomachus
(c. 100 CE) and Euler's 1742 statement of Goldbach's conjecture. The lists were Wikipedia's *List of unsolved problems
in mathematics* and *List of conjectures*, the usual "oldest problem" candidates, and Derouiche, arXiv:2511.08400
(2025). It was not a comprehensive search.

- **Ibn al-Khawwām, al-Fawāʾid al-Bahāʾiyya (Isfahan, Shaʿbān 675 AH, which began around 8 January 1277; Fazlıoğlu and
  Derouiche print "January 1276", a conversion slip): the best lead.**
  - **What it is.** The last chapter lists 33 problems that the author says nobody has solved, so the attribution
    is clean. Bahāʾ al-Dīn al-ʿĀmilī (c. 1600) repeats seven of them. The source is Fazlıoğlu (Osmanlı Bilimi
    Araştırmaları 1, 1995), which builds on Abdeljaouad's 1986 study.
  - **Most are settled.** Two are the n = 3 and n = 4 cases of Fermat's Last Theorem. Another asks for a square that
    stays a square when 10 is added or subtracted; that is impossible, because 10 is not a congruent number.
  - **All 33 have now been checked.** See the next section.
- **Perfect cuboid: not confirmed.** It is often traced to Halcke (1719). But Halcke only found the smallest Euler
  brick (44, 117, 240), whose space diagonal is not an integer. No evidence was found that he asked for one whose
  space diagonal is an integer, and the first person to pose that question is unclear.
- **Amicable numbers: not confirmed.** Three questions are open: are there infinitely many pairs, a pair of opposite
  parity, or a coprime pair? No statement of them from before 1742 was found.
- **Infinitely many Mersenne primes; more Fermat primes: later.** No early poser was found. Eisenstein (1844)
  conjectured infinitely many Fermat primes.
- **Odd perfect numbers in Descartes (1638) and Frenicle (1657): no use as a backup.** This is the same problem as
  Nicomachus's, so it would be settled together with his.
- **Kepler (1611) and Fermat's claims: settled.**

Result: Goldbach (1742) remains the backup.

## Ibn al-Khawwām's 33 unsolved problems (December 2026)

**Sources.** The wording of each problem comes from two independent modern renderings:

- Fazlıoğlu, "İbn el-Havvâm, eserleri ve el-Fevâid el-Bahâiyye…'deki çözümsüz problemler bahsi", *Osmanlı Bilimi
  Araştırmaları* 1 (1995). It is open access on DergiPark (article file 13359) and covers all 33 problems, each with a
  formula.
- Derouiche, arXiv:2511.08400 (2025). It leaves out problems 7 and 24, and many of its formulas are wrong.

Problems 1, 4, 8, 17, 18, 19, 24 and 32 were also checked against al-ʿĀmilī's seven problems (1, 4, 8, 17, 18,
19, 24 and 32 in Ibn al-Khawwām's numbering), in Nesselmann's German translation (*Essenz der Rechenkunst*, 1843,
archive.org `essenzderrechenk00amil`). Tomov, "Mathematical remarks on a list of problems attributed to Ibn
al-Khawwām" (Zenodo 22978633, 2026, CC BY), corrects Derouiche and gives proofs for problems 11, 16, 17, 21 and 28.

The Arabic text was not consulted. Fazlıoğlu reads every problem as asking for positive rational numbers, and so
does this check. The rational-point computations were done with PARI/GP 2.19: ellrank gives a proved rank, and
hyperellratpoints searches for points.

| # | Problem (short) | Status | How |
|---|---|---|---|
| 1 | Two squares whose sum and difference are squares | Impossible | Fermat's right-triangle theorem |
| 2 | Three squares with a square sum, and the squares of any two summing to the square of the third | Impossible | Adding the three conditions forces zero (Tomov §4.3); each is also Fermat n = 4 |
| 3 | Right triangle with square sides (x⁴ + y⁴ = z⁴) | Impossible | Fermat n = 4 |
| 4 | Split 10 so (x + √x)(y + √y) = a given number | Solved | Reduces to a quartic (Ferrari, 1545) |
| 5 | Split 10 so (x/y + y/x)²·x = a given number | Solved | Quartic (Ferrari); Tomov §4.7 |
| 6 | Split 10 so x√x + y√y = a given number | Solved | Cubic S³ − 30S + 2a = 0 (Tomov §2) |
| 7 | x⁴ + x² + 1 a square | Impossible | Euler; Adrain 1825 (x⁴ + x²y² + y⁴ = z²) |
| 8 | Three squares in continued proportion with a square sum | Impossible | Same equation as 7; PARI rank 0 |
| 9 | Two squares X, Y with X(X + Y) = Y² | Impossible | Y/X would be the golden ratio |
| 10 | Four squares that come back after repeated multiplication | Only the trivial answer (1s) | Elementary |
| 11 | x² + y² = 10 with x² + x and y² + y squares | Impossible | Tomov §4.5 (mod 7) |
| 12 | A cube plus 1 is a cube | Impossible | Fermat n = 3 (Euler) |
| 13 | x³/y³ + y³/x³ a square | Impossible | Reduces to x⁴ + y⁴ = z² (Fermat); PARI rank 0 |
| 14 | Two squares, (x/y + y/x)·x² a square | Impossible | Reduces to x⁴ + y⁴ = z² (Fermat) |
| 15 | Split 10, a given-number condition | Solved | Cubic (Cardano, 1545) |
| 16 | 10x + 10 − x² a square | Impossible | (x − 5)² + y² = 35, and 7 divides 35 (criterion already in Abū Kāmil; Tomov §4.1). The reverse order of subtraction has the answer x = 11. |
| 17 | Zayd and ʿAmr's inheritances | Solved: real answer, not rational | Quartic u⁴ − 20u² + u + 95 = 0 (Marre 1846; Tomov §4.2) |
| 18 | x² + 10 and x² − 10 both squares | Impossible | 10 is not a congruent number (Genocchi); PARI rank 0 |
| 19 | x² + x + 2 and x² − x − 2 both squares | Solved: x = 34/15 | Genocchi 1885 (cited by Fazlıoğlu); Tomov §4.6 |
| 20 | x⁴ + 10x + 10 a square | Solved: x = 3 | Libri (cited by Fazlıoğlu); Tomov §4.6 |
| 21 | A square, minus its root, times its root, gives the square | Solved | Cubic; no rational root (Tomov §4.4) |
| 22 | Two numbers, difference 10√y, x/y + y/x = √y | Solved | Cubic (Cardano) |
| 23 | A cube whose difference from its own square is a square | Impossible, except the trivial cube 1 (difference 0) | Reduces to Euler's results on y² = x³ ± 1; PARI rank 0 |
| 24 | A cube split into two cubes | Impossible | Fermat n = 3 |
| 25 | Split a given number, quotient condition | Solved | Cubic (Cardano) |
| 26 | Split an assumed number into a cube and a square | See below | |
| 27 | Split an assumed number into two cubes | See below | |
| 28 | A square-root equation in one square | Solved: two real answers, not rational | Tomov §3 |
| 29 | Garments: xy = a, x + √y = b | Solved | Cubic (Cardano) |
| 30 | Three cubes whose product is a given number | Possible exactly when the number is a cube | Elementary |
| 31 | A wage of x√x/30 | Solved | x = (30a)^(2/3) |
| 32 | Split 10 so x/y + y/x equals one part | Solved | Cubic x³ − 8x² − 20x + 100 = 0 (Cardano) |
| 33 | Split 10, a given-number condition | Solved | Cubic (Cardano) |

**Problem 2 is not the perfect cuboid.** A loose reading of problem 2 would be "three squares whose sum is a square
and the sum of any two of them is a square". That is the perfect cuboid problem, which is still open. Both
renderings agree that the condition is on the *squares* of the squares, with each pair adding to the square of the
third. On that reading the problem is trivially impossible. Settling this fully would mean checking the Arabic.

**Problems 26 and 27: contested at best.** "Split an assumed number into two cubes" (and into a cube and a square)
can be read in two ways.

- **As written: do it for whatever number you are given.** This cannot be done.
  - 1 is not a sum of two positive rational cubes (Fermat n = 3).
  - 1 is not a positive rational cube plus a positive rational square (Euler: the only rational solutions of
    y² = x³ + 1 have x = −1, 0 or 2).
- **Broader: say which numbers can be split, and how.** This is still open. No method is known that works for every
  number, because deciding it for a given number amounts to finding the rank of an elliptic curve. The author did
  not ask this. Under RULES §2 (rules 2 and 4), the broader question is a later, stronger problem, so it is
  contested at best.

**Result.** None of the 33 problems is an open problem under the rules. Goldbach (1742) remains the backup.

### Follow-up: the Arabic and Diophantus (December 2026)

**The Arabic.** The 2025 paper prints one page of the base text (Sadr Madrasa copy, its Figure 1). Its lower half
opens the chapter. It reads:

> فصل في ذكر المسائل التي لا يمكن أن يؤتى بجواب واحد منها، ولسنا ندّعي أن نقيم البرهان على امتناعها، وإنما نقول
> إنّا لا يمكننا حلّها…

"Section on the problems for which not a single answer can be given. We do not claim to prove that they are
impossible; we only say that we cannot solve them…"

Problems 1–3 and the start of problem 4 follow. Problem 2 reads «ومجموع مربعي كل اثنين منها مثل مربع العدد الثالث»
("the sum of the squares of each two of them equals the square of the third number"). That confirms the literal
reading.

**Problems 26 and 27 in Arabic.** These come from the critical edition in Fazlıoğlu 1995, Appendix 2 (pp.
122–125), which collates ten manuscripts, including BL Or. 5615 and India Office 771.

- 26: «نريد أن نقسم عددا مفروضا بقسمين أحدهما مكعّبا والآخر مربّعا» ("We want to divide a given number into two
  parts, one of them a cube and the other a square").
- 27: «نريد أن نقسم عددا مفروضا بقسمين مكعبين» ("We want to divide a given number into two cubes").

The edition's chapter heading matches the Sadr Madrasa page, with «عملها» ("do them") where that page reads
«حلها» ("solve them"). It goes on: «فمن كان في قوته الوصول إليها، ففي قوته ما ليس في قوتنا» ("whoever can reach
them has a power we do not have").

*mafrūḍ* («مفروض», "posited, given") is the standard word for a datum. The same word is used in problems 4, 5, 6,
15 and 25 for a given value that a result must equal. So the number is fixed in advance by whoever poses the
problem, not chosen by the solver. There is no qualifier such as "any number whatever", "if possible" or "which
numbers". The translations were therefore accurate, and the Arabic does not decide between the two readings.

(The 1995 edition was found after the manuscript hunt below. Kāshānī's autograph commentary, Penn LJS 296, ends
before the chapter, and the scanned copies elsewhere were blocked or not listed as digitized.)

**How "an assumed number" was read.** Nesselmann's 1843 edition of al-ʿĀmilī reports a commentator's note on the
same phrase in the problem that is Ibn al-Khawwām's problem 4. The note gives three cases:

- if any number at all is meant, the problem is easy;
- if a number given by someone else is meant, the solution is unknown;
- if 10 is meant, the problem is impossible.

**Diophantus.** Two sources were checked. Heath's English translation (1910, public domain) covers the Greek books.
For the Arabic books IV–VII, the source is Sesiano 1982 (Springer, doi:10.1007/978-1-4613-8174-7), read from a copy
obtained through a university login. Its appendix (pp. 461–483) lists every problem in all ten surviving books as a
formula. Its section on Diophantine problems found in Islamic authors but not in Diophantus (pp. 81–83) was also read.

- IV.1: "To divide a given number into two cubes such that the sum of their sides is a given number" (370 =
  343 + 27). The extra condition makes this an ordinary equation, which Diophantus solves. It is not the same
  problem.
- The porism quoted in V.16 says the difference of any two cubes is also a sum of two cubes. That is a claim
  about one class of numbers, not the general question.
- No Greek problem splits a given number into a cube and a square.
- Where a given-number problem is not always solvable, Diophantus states a necessary condition on the number.
  In V.9 that condition is essentially which numbers are sums of two squares. So by the conventions of the genre,
  a complete answer to "split a given number into two cubes" would include saying which numbers allow it.

- Arabic books IV–VII: there is no problem of the form "given number = cube + cube" or "given number = cube +
  square". Cube problems there make a sum or difference of cubes into a square (IV,1–2), or make expressions into
  cubes. V,7 is the Greek IV.1 problem again, with the sum of the roots given and a stated condition on the numbers.
  Sesiano marks the Greek IV.1 and IV.2 as later additions to the text.
- Sesiano's survey of Abū Kāmil and al-Karajī has no problem of this type.

**Effect on the grade.** Diophantus did not pose problem 26 or 27 first. Neither problem appears in any of the ten
surviving books. Three books are lost, so this cannot be ruled out completely. Three things strengthen
the "open" reading of 26 and 27:

- the author says he is not claiming the problems are impossible;
- Diophantus's practice of stating conditions on the given number;
- the commentator's "solution unknown".

The Arabic of 26 and 27 has now been read, and it never asks which numbers work. The grade stays **contested**.
No earlier statement was found, so if either problem is ever upgraded, the date is Ibn al-Khawwām's (1277).

**What others have said about the two readings.** No one found takes a side on 26 or 27. Those who noticed that
"a given number" is ambiguous split it into cases instead of choosing:

- **ʿImād al-Dīn al-Kāshī (commentary, 1320)**, as reported by Fazlıoğlu 1995, pp. 112–113. He discusses the same
  phrase in problem 4. If it means any number, which the problem does not make clear, there is no solution. If it
  must be a whole number, the answer is 24.
- **A later commentator on al-ʿĀmilī's copy of problem 4** (Nesselmann 1843). There are three cases: a number you
  choose (easy), a number someone else picks (solution unknown), or 10 (impossible).
- **Fazlıoğlu 1995.** On problem 4, he says that if a specific number was meant, it should have been stated, so that
  one could check whether the problem can be solved (p. 113). His note on 27 (p. 91) is muddled: it says
  infinitely many "rational or irrational" pairs exist for most numbers. It does not call the problem open or
  solved. His note on 26 cites Mordell on y² = x³ + k.
- **Derouiche 2025.** He writes "x³ + y³ = n, given n" and offers no discussion. His title calls all 33 "open
  problems" loosely.
- **Tomov 2026** (a mathematician commenting on Derouiche). He names both readings: one fixed number, or a sorting
  of all numbers. He says this has to be settled from the original source before any of the problems can be called
  open. He does not choose.

Not read: Abdeljaouad and Hedfi 1986 (Algiers colloquium, proceedings 1988, pp. 155–178), which Derouiche calls
the most thorough study, and Mawaldi's 1989 dissertation, vol. 3. Neither is online. These are the two sources most
likely to hold a view.

The grade stays **contested**. No published reader says that reading B is clearly meant.

**Decision (December 2026).** The ranking now counts contested entries, which are marked on the site. Problems 26
and 27 are listed as entries (`problems/ibn-al-khawwam-cube-and-square.yaml`, `problems/ibn-al-khawwam-two-cubes.yaml`).
They are dated 1277: Shaʿbān 675 AH began around 8 January 1277, and the studies above print 1276. "Next in line"
now shows the next open entry at each grade:

- counting contested readings: 26 and 27 (1277);
- plain meaning: Goldbach (1742);
- word for word: Goldbach (1742).
