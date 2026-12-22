# Attribution audits

Each audit below verifies whether a historical author actually stated a problem or claim attributed to them in an entry or in modern secondary literature. All checks work directly from primary texts (`docs/RULES.md` §2), with quotations verified against page images of the cited editions.

## December 2026

### Nicomachus of Gerasa, *Introduction to Arithmetic* I.14–16 (c. 100 CE)

Greek text: Hoche (Teubner, 1866), pp. 36–44, verified against Archive.org page scans. English translation: D'Ooge (1926), pp. 207–212.

| Claim | Grade | Source locus |
|---|---|---|
| Every perfect number is even | Word for word | I.16.3: "and always to be even" (`πάντως εἶναι ἐν ἀρτίοις`). Repeated in I.16.4: Euclid's rule "neither passes by any of the perfect numbers." |
| There are infinitely many perfect numbers | Contested (revised from plain meaning) | I.16.4: "the result will be a perfect number; and so on to infinity" (`καὶ τοῦτο μέχρις ἀπείρου`). |
| Perfect numbers end alternately in 6 and 8 | Word for word (false) | I.16.3, in the same sentence as "always even." |
| One perfect number in every order of magnitude | Contested | I.16.7: "and so on, as far as it is convenient for one to follow." Robbins (1926, p. 52) hedges with "if he means to imply." Iamblichus (Pistelli, p. 33) is the first to state it explicitly; it is false. |
| Euclid's rule produces only perfect numbers | Word for word (true) | I.16.4 (Euclid, *Elements* IX.36). |

Notes:
- Although I.14.1 introduces perfect numbers within a classification of even numbers, I.16.2 defines them for arbitrary numbers, and evenness is asserted separately in I.16.3.
- Hoche prints a typographical error (`νὲ` for `ἐν`) in I.16.3; manuscripts C, S, and H omit `ἐν` without changing the sense.
- The grade for I.16.4 was revised from *plain meaning* to *contested* in December 2026 after an independent reader of the Greek judged the narrower reading—that only the summing-and-testing procedure continues indefinitely, without asserting infinitely many perfect numbers—to be plausible. Both readings are recorded on the entry.

### "Brahmagupta's three squares problem" (Choudhry, arXiv:2611.19315, 2026)

Choudhry asks for all $x, y$ such that $x + y$, $x - y$, and $xy + 1$ are simultaneously squares, and describes the complete solution as an open problem going back to Brahmagupta.

- **Brahmagupta's actual problem.** *Brāhmasphuṭasiddhānta* 18.83 (628 CE; Colebrooke 1817, §81) poses an astronomical puzzle involving the Sun's minute and second residues on a Wednesday and a Thursday ("a person solving this within a year is a mathematician"). It asks for a single pair of numbers.
- **Brahmagupta's solution.** Verse 18.72 (Colebrooke §80) provides a general parametric rule that answers it: $x = 2a^2(a^2 + b^2)/b^4$, $y = 2a^2(a^2 - b^2)/b^4$. The rule is valid.
- **Origin of the example.** Choudhry credits Brahmagupta with the numerical example $(40, 24)$. It actually comes from the commentator Pṛthūdakasvāmin (c. 864), whose worked calculation contains a minor arithmetic slip (giving the Thursday day count as 5509 where his own constants yield 5507).
- **Later literature.** Dickson (*History of the Theory of Numbers* II, 1920, p. 444) treats the problem as solved. No source before 2026 asks for *all* solutions.
- **Verdict:** **Not said.** Brahmagupta posed a find-one problem and solved it himself. Asking for all solutions is a new problem dating to 2026.

Sanskrit text consulted: GRETIL (Hayashi's digitization of Dvivedin's 1902 edition; its marginal note "Cb.72" on 18.72 is a slip for Cb.80).

### Congruent numbers: the 10th-century Arabic texts

An anonymous fragment in Paris, BnF arabe 2457, fol. 81r–86r (copied 969–972), and the treatise immediately following it in the same manuscript by Abū Jaʿfar Muḥammad ibn al-Ḥusayn (fol. 86r–92r, usually identified with al-Khāzin; Anbouba 1979 likely edits the same treatise) were both read in Woepcke's French translation (*Atti dell'Accademia Pontificia de' Nuovi Lincei* 14, 1861, pp. 211–259, 301–324, 343–354). The Arabic manuscript itself was not consulted.

- **What the anonymous fragment does (§17–18, pp. 241–253).** It proves $(x \pm y)^2 = z^2 \pm 2xy$, describes this as the best method for finding "a square to which a known number can be added or subtracted, leaving squares," and tabulates the resulting numbers for 34 right triangles (every entry in its table is a multiple of 24). Its phrase "a known number" in §18 refers directly back to §17—meaning the number produced by a chosen triangle, not a number supplied in advance.
- **What Abū Jaʿfar does (pp. 350–352).** He states that the purpose of studying right triangles is "to find a number that has a root such that, if a (certain) number is added to it, the sum has a root, and if the same number is subtracted, the remainder has a root," and shows that the added/subtracted number is twice the product of the legs. On p. 352 he adds: "If our aim is only to find" such a square, pick any two numbers, and "what we obtain is the number added and subtracted." The congruent number is an *output* generated together with the square, never an input chosen beforehand.
- **What neither text does.** Neither text starts from an arbitrary given number, asks which numbers qualify, states what to do when a number is absent from the table, or asserts that any number fails.
- **How the modern attribution drifted:**
  1. **Abū Jaʿfar (10th century):** Generates the square and the number jointly from a right triangle.
  2. **Woepcke (1861, pp. 253, 351):** Translates "a number" as *un (certain) nombre* (bracketing *certain* as his own insertion), reduces the anonymous table to $5, 6, 14, 15, \dots$, and refers in his notes to "the problem of congruent numbers, $k$ being a given number"—adding that Arab mathematicians had no method to tell whether a given number works.
  3. **Dickson (1920, II, p. 459):** Writes "a certain number $k$."
  4. **Schappacher (1998):** Following Rashed (1979) and Anbouba (1979) (neither of which was accessible online for direct check), credits al-Khāzin with formulating the modern decision problem ("decide whether a given squarefree integer is the area of a right triangle") without quoting wording where the number is given in advance.
  5. **Wikipedia ("Congruent number", 2026):** Cites Dickson for "a given number" and Schappacher for al-Khāzin's "formulation of the congruent number problem."

  At each step in the secondary literature, the number gradually shifted from an output computed by the author into an input handed to the author.
- **Verdict:** **Not said.** Unlike Ibn al-Khawwām's problem 27 ("we want to divide a given number into two cubes"), where the target number is the input, the 10th-century texts ask for a square and a number together and solve that problem themselves. The entry was removed (and these texts also lie outside the pre-120 CE catalog scope).

**Provisional date of the classification problem under our rules:** We first dated the decision question "given $n$, is $n$ congruent?" to the 1850s, working from Dickson (*History* II, ch. 16, pp. 459–466). Reading Pacioli's 1494 *Summa* directly moves it back to 1494:

| Text | What it actually does | Counts as the open classification problem? |
|---|---|---|
| Diophantus, *Arithmetica* III.22, V.9 (c. 250) | Uses $h^2 \pm 2ab = (a \pm b)^2$, but never starts from a given area (as Genocchi noted in 1855). | No |
| Two 10th-century Arabic texts | Generate the number from a right triangle (see above). | No |
| Fibonacci, *Liber quadratorum* (1225) | Solves $n = 5$; asserts that no square is congruent and that many numbers fail (both true, hence settled). | Settled claims only |
| Ibn al-Khawwām #18 (1277); Bahāʾ al-Dīn, problem 2 (c. 1600) | Ask about $n = 10$ alone (not congruent; Genocchi 1855). | No |
| Pacioli, *Summa de arithmetica* (1494), fols. 14v and 15v | Asks it of a number supplied in advance and calls the answer "difficillima" (see below). | Yes, provisionally the first |
| Tartaglia, *General trattato* II (1556), fols. 143r–144r (read in OCR only) | Repeats Pacioli: very difficult, with rules that work only by trial. | Repeats Pacioli |
| Gosselin (1577) | Starts from a number already known to be congruent and finds its square. | No |
| Barlow (1811); Cunliffe (1817) | Prove 1 and 2 are not congruent; give a method "when $n$ is given." | Close |
| Genocchi (1855); Collins (1855 abstract; 1858 tract "on the possible and impossible cases…") | Systematically classify numbers as congruent or not: prove no prime $8m + 3$ is congruent and identify all congruent numbers below 20 ($5, 6, 7, 13, 14, 15$). | Yes; the first systematic answers we know of |

**What Pacioli says** (read on the page images of the [Smithsonian copy](https://archive.org/details/summadearithmeti00paci); abbreviations expanded):

- **The question (fol. 15v).** "Molte volte a noi sira proposto un numero et siremo domandati se'l si pozza trovare un quadrato che trattone el ditto numero resti quadrato e giontoli el ditto numero facia quadrato. La qual resposta a darla fia difficillima." In English: many times a number will be put to us, and we will be asked whether a square can be found that leaves a square when the number is subtracted and makes a square when it is added; giving the answer is very difficult.
- **Fractions are allowed.** The first example is $n = 6$, answered by $6\tfrac14$.
- **No complete rule.** The method is to search a table of known congruent numbers for one whose quotient by $n$ is a square. If the search fails, Pacioli says only that the question must be solved by other rules. Fol. 14v says that Leonardo of Pisa worked hard to give rules, but "generaliter non servano a tutte" (in general they do not serve for all cases), so one must search "a tastoni" (by feel).
- **Limits of this reading.** Pacioli does not say outright that nobody can answer the question. The *Liber quadratorum* has not been re-read for an earlier wording. A second, independent reading of the same page images agrees on the wording. The passage has no formal grade yet.

This gives a provisional date of **1494**, after Ibn al-Khawwām (1277) and before Goldbach (1742).

**Status: settled in December 2026, on the same condition as Ibn al-Khawwām's problems 26 and 27.** Multiplying $n$ by a rational square does not change the answer, so it is enough to decide positive squarefree integers.

- **Every positive rational $n$.** [Tunnell (1983)](https://doi.org/10.1007/BF01389327) showed that a finite count decides whether $L(E_n, 1) = 0$ for $E_n\colon y^2 = x^3 - n^2x$. By the rank part of the Birch and Swinnerton-Dyer conjecture, that happens exactly when $n$ is congruent. OpenAI's December 2026 proof of the rank part is public but not yet peer-reviewed. Our companion paper [hexagon:2612.05753](https://hexagonmath.org/abs/2612.05753) and standalone Lean 4 package ([code](https://github.com/jacobalansussman/pacioli-congruent-lean)) prove termination and correctness of a computable Hecke–Mellin decision procedure for all $n \in \mathbb{Q}_{>0}$ taking weak BSD explicitly as a hypothesis (it has not been compiled together with OpenAI's proof).
- **$n \equiv 5, 6, 7 \pmod 8$.** Every such squarefree $n$ is congruent, assuming the rank part for $E_n$. This implication is checked in Lean in our earlier paper [hexagon:2612.05207](https://hexagonmath.org/abs/2612.05207) ([code](https://github.com/jacobalansussman/congruent-numbers-lean)), which `pacioli-congruent-lean` extends to all residue classes modulo 8.

If OpenAI's proof is withdrawn or a gap is found, the question is open again and becomes a backup dated 1494, ahead of Goldbach. The headline is unaffected either way. The papers of Genocchi and Collins have not been inspected firsthand.

## Brief backup search (December 2026)

A preliminary scan of published open-problem lists—Wikipedia's *List of unsolved problems in mathematics* and *List of conjectures*, common "oldest open problem" candidates, and Derouiche (arXiv:2511.08400, 2025)—was carried out to look for open problems between Nicomachus (c. 100 CE) and Euler's 1742 letter stating Goldbach's conjecture. This was not an exhaustive survey of the intervening period.

- **Ibn al-Khawwām, *al-Fawāʾid al-Bahāʾiyya* (Isfahan, Shaʿbān 675 AH, beginning around 8 January 1277; Fazlıoğlu and Derouiche print "January 1276" due to a calendar-conversion slip):** The strongest lead. Its closing chapter lists 33 problems that the author explicitly states nobody has solved (seven of which Bahāʾ al-Dīn al-ʿĀmilī later repeated around 1600). All 33 were audited individually below.
- **Perfect cuboid:** Often attributed to Paul Halcke (1719), who found the smallest Euler brick $(44, 117, 240)$ (whose space diagonal is irrational). No evidence was found that Halcke asked for an integer space diagonal; the first explicit statement of the perfect cuboid problem remains unidentified.
- **Amicable numbers:** Three questions remain open (whether infinitely many pairs exist, whether an opposite-parity pair exists, and whether a coprime pair exists), but no pre-1742 text posing any of them was found in this brief pass. (Superseded for the first question: see the survey of 120–1277 CE below.)
- **Infinitely many Mersenne or Fermat primes:** No pre-1742 poser was found (Eisenstein conjectured infinitely many Fermat primes in 1844).
- **Odd perfect numbers in Descartes (1638) and Frenicle (1657):** Not independent backups, because they repeat Nicomachus's problem and would be settled simultaneously with it.
- **Kepler's conjecture (1611) and Fermat's claims:** All settled.

## Audit of Ibn al-Khawwām's 33 unsolved problems (December 2026)

**Sources:**
- İhsan Fazlıoğlu, "İbn el-Havvâm, eserleri ve el-Fevâid el-Bahâiyye…'deki çözümsüz problemler bahsi," *Osmanlı Bilimi Araştırmaları* 1 (1995), open access via DergiPark (file 13359), which builds on Abdeljaouad (1986) and includes a critical Arabic edition of the 33 problems in Appendix 2 (pp. 122–125) collated from ten manuscripts (including BL Or. 5615 and India Office 771).
- Derouiche, arXiv:2511.08400 (2025), which omits problems 7 and 24 and misstates several formulas, though its Figure 1 reproduces one page of the Sadr Madrasa manuscript covering the chapter heading and problems 1–4.
- G. H. F. Nesselmann, *Essenz der Rechenkunst* (1843, Archive.org `essenzderrechenk00amil`), checked for the seven problems repeated by Bahāʾ al-Dīn al-ʿĀmilī (in his order, Ibn al-Khawwām #4, 18, 17, 24, 32, 8, and 19; the same list is in Fazlıoğlu 1995, p. 81).
- Tomov, "Mathematical remarks on a list of problems attributed to Ibn al-Khawwām" (Zenodo 22978633, 2026, CC BY), which corrects Derouiche and supplies proofs for problems 11, 16, 17, 21, and 28.

Following Fazlıoğlu, all problems are interpreted over the positive rational numbers. Rational-point checks below were verified in PARI/GP 2.19 (`ellrank` for proved Mordell–Weil ranks and `hyperellratpoints` for point searches).

| # | Problem (summary) | Status | Resolution |
|---|---|---|---|
| 1 | Two squares whose sum and difference are squares | Impossible | Fermat's right-triangle theorem |
| 2 | Three squares with a square sum, where the sum of the *squares* of any two equals the square of the third | Impossible | Summing the three conditions forces zero (Tomov §4.3); each equation is also Fermat $n = 4$ |
| 3 | Right triangle with square sides ($x^4 + y^4 = z^4$) | Impossible | Fermat $n = 4$ |
| 4 | Split 10 so $(x + \sqrt{x})(y + \sqrt{y}) = a$ (given) | Solved | Reduces to a quartic (Ferrari, 1545) |
| 5 | Split 10 so $(x/y + y/x)^2 \cdot x = a$ (given) | Solved | Quartic (Ferrari); Tomov §4.7 |
| 6 | Split 10 so $x\sqrt{x} + y\sqrt{y} = a$ (given) | Solved | Cubic $S^3 - 30S + 2a = 0$ (Tomov §2) |
| 7 | $x^4 + x^2 + 1$ a square | Impossible | Euler; Adrain 1825 ($x^4 + x^2y^2 + y^4 = z^2$) |
| 8 | Three squares in continued proportion with a square sum | Impossible | Same curve as #7; PARI rank 0 |
| 9 | Two squares $X, Y$ with $X(X + Y) = Y^2$ | Impossible | Forces $Y/X = \varphi$ (irrational) |
| 10 | Four squares returning after repeated multiplication | Trivial solution only (all 1s) | Elementary |
| 11 | $x^2 + y^2 = 10$ with $x^2 + x$ and $y^2 + y$ squares | Impossible | Tomov §4.5 (modulo 7) |
| 12 | A cube plus 1 is a cube | Impossible | Fermat $n = 3$ (Euler) |
| 13 | $x^3/y^3 + y^3/x^3$ a square | Impossible | Reduces to $x^4 + y^4 = z^2$ (Fermat); PARI rank 0 |
| 14 | Two squares with $(x/y + y/x) \cdot x^2$ a square | Impossible | Reduces to $x^4 + y^4 = z^2$ (Fermat) |
| 15 | Split 10 under a given-number condition | Solved | Cubic (Cardano, 1545) |
| 16 | $10x + 10 - x^2$ a square | Impossible | $(x - 5)^2 + y^2 = 35$, and $7 \mid 35$ (criterion known to Abū Kāmil; Tomov §4.1). Reversing the subtraction yields $x = 11$. |
| 17 | Zayd and ʿAmr's inheritances | Solved (real, non-rational) | Quartic $u^4 - 20u^2 + u + 95 = 0$ (Marre 1846; Tomov §4.2) |
| 18 | $x^2 + 10$ and $x^2 - 10$ both squares | Impossible | 10 is not a congruent number (Genocchi); PARI rank 0 |
| 19 | $x^2 + x + 2$ and $x^2 - x - 2$ both squares | Solved ($x = 34/15$) | Genocchi 1885 (cited by Fazlıoğlu); Tomov §4.6 |
| 20 | $x^4 + 10x + 10$ a square | Solved ($x = 3$) | Libri (cited by Fazlıoğlu); Tomov §4.6 |
| 21 | A square minus its root, times the root of that difference, equals the square: $(x^2 - x)\sqrt{x^2 - x} = x^2$ | Solved (no rational root) | Cubic $x^3 - 3x^2 + 2x - 1 = 0$ (Fazlıoğlu; Tomov §4.4) |
| 22 | Two numbers with difference $10\sqrt{y}$ and $x/y + y/x = \sqrt{y}$ | Solved | Cubic (Cardano) |
| 23 | A cube whose difference from its own square is a square | Impossible (except trivial $1$) | Reduces to Euler's theorem on $y^2 = x^3 \pm 1$; PARI rank 0 |
| 24 | A cube split into two cubes | Impossible | Fermat $n = 3$ |
| 25 | Split a given number under a quotient condition | Solved | Cubic (Cardano) |
| 26 | Split a given number into a cube and a square | **Contested** | See detailed analysis below |
| 27 | Split a given number into two cubes | **Contested** | See detailed analysis below |
| 28 | A square-root equation in one square | Solved (two real, non-rational roots) | Tomov §3 |
| 29 | Garments: $xy = a$, $x + \sqrt{y} = b$ | Solved | Cubic (Cardano) |
| 30 | Three cubes whose product is a given number | Solvable iff the number is a cube | Elementary |
| 31 | Wage of $x\sqrt{x}/30$ | Solved | $x = (30a)^{2/3}$ |
| 32 | Split 10 so $x/y + y/x$ equals one part | Solved | Cubic $x^3 - 8x^2 - 20x + 100 = 0$ (Cardano) |
| 33 | Split 10 under a given-number condition | Solved | Cubic (Cardano) |

### Primary Arabic check (problems 2, 26, and 27)

**Chapter heading (Sadr Madrasa copy, Derouiche Fig. 1, matching Fazlıoğlu Appendix 2 except for `حلّها` "solve them" vs. `عملها` "do them"):**

> فصل في ذكر المسائل التي لا يمكن أن يؤتى بجواب واحد منها، ولسنا ندّعي أن نقيم البرهان على امتناعها، وإنما نقول إنّا لا يمكننا حلّها…

"Section on the problems for which not a single answer can be given. We do not claim to prove that they are impossible; we only say that we cannot solve them…" Fazlıoğlu's edition continues: `فمن كان في قوته الوصول إليها، ففي قوته ما ليس في قوتنا` ("whoever has the power to reach them has a power we do not possess").

**Problem 2 is not the perfect cuboid.** A loose paraphrase ("three squares whose sum is a square and the sum of any two is a square") would match the open perfect cuboid problem. However, the Sadr Madrasa Arabic explicitly reads `ومجموع مربعي كل اثنين منها مثل مربع العدد الثالث` ("the sum of the *squares* of each two of them equals the square of the third number"), confirming the trivially impossible literal reading.

**Problems 26 and 27 (Fazlıoğlu 1995, Appendix 2, pp. 122–125):**
- **#26:** `نريد أن نقسم عددا مفروضا بقسمين أحدهما مكعّبا والآخر مربّعا` ("We want to divide a given number into two parts, one of them a cube and the other a square").
- **#27:** `نريد أن نقسم عددا مفروضا بقسمين مكعبين` ("We want to divide a given number into two cubes").

The Arabic participle *mafrūḍ* (`مفروض`, "posited, given") is the standard term for an input datum—used identically in problems 4, 5, 6, 15, and 25 for a value fixed in advance by the poser rather than chosen by the solver. Neither problem includes a qualifier such as "for any number," "when possible," or "which numbers." Two readings therefore remain possible:

- **Reading A (narrow — settled):** Solve it for *any* given positive rational number. This is **impossible**: $1$ is neither a sum of two positive rational cubes (Fermat $n = 3$) nor a sum of a positive rational cube and a positive rational square (Euler: the only rational solutions to $y^2 = x^3 + 1$ have $x \in \{-1, 0, 2\}$).
- **Reading B (broad — open):** Determine *which* given numbers can be split this way, and find the decomposition when possible. At the time of this audit this was **open**: no general algorithm was known, as deciding solvability amounts to computing the rank of an elliptic curve. (See "Settled on Reading B" below.)

(Kāshānī's autograph commentary, Penn LJS 296, ends before this chapter, and other manuscript scans were not available online.)

### Check against Diophantus

To verify whether either problem originated earlier in Diophantus's *Arithmetica*, all ten surviving books were checked—the six Greek books in Heath (1910, public domain) and the four Arabic books IV–VII in Sesiano (1982, Springer, `doi:10.1007/978-1-4613-8174-7`, Appendix pp. 461–483, plus pp. 81–83 on Islamic Diophantine problems absent from Diophantus):

- **Greek Book IV.1** ("divide a given number into two cubes such that the sum of their sides is a given number," $370 = 343 + 27$) imposes an extra condition that turns the problem into a solvable equation (and Sesiano marks Greek IV.1–2 as later interpolations).
- **Porism in Greek V.16** asserts only that the difference of any two cubes is also a sum of two cubes—a special class, not a general given number.
- No Greek book asks to split a given number into a cube and a square.
- **Arabic Books IV–VII** contain neither "given number = cube + cube" nor "given number = cube + square" (Arabic IV.1–2 make sums/differences of cubes into squares; Arabic V.7 repeats Greek IV.1 with the sum of the roots fixed). Sesiano's survey of Abū Kāmil and al-Karajī likewise lists neither problem.
- Notably, whenever a given-number problem in Diophantus is not universally solvable, Diophantus states a necessary condition (*diorismos*) on the given number (for example, in V.9, effectively characterizing sums of two squares). Under the conventions of the genre, a complete treatment of "split a given number into two cubes" would plausibly include specifying which numbers qualify.

Because three books of Diophantus are lost, an earlier origin cannot be ruled out completely, but no pre-1277 occurrence has been found.

### Scholarly views on the ambiguity

None of the commentaries or studies consulted decisively endorses Reading A or Reading B; authors who noticed the ambiguity of "a given number" instead broke it into cases:

- **ʿImād al-Dīn al-Kāshī (commentary, 1320; reported in Fazlıoğlu 1995, pp. 112–113):** On the same phrase in problem 4, notes that if it means an arbitrary number, there is no general solution; if it must be a specific integer, 24 works.
- **Later commentator on Bahāʾ al-Dīn's copy of problem 4 (Nesselmann 1843):** Distinguishes three cases—a number chosen by the solver (easy), a number chosen by someone else ("solution unknown"), or 10 (impossible).
- **Fazlıoğlu (1995):** On problem 4 (p. 113), remarks that if a specific value were intended it should have been stated so solvability could be checked. His note on #27 (p. 91) briefly observes that infinitely many "rational or irrational" solutions exist for most numbers without calling the problem open or settled; his note on #26 cites Mordell on $y^2 = x^3 + k$.
- **Derouiche (2025):** Transcribes #27 as "$x^3 + y^3 = n$, given $n$" without commentary and loosely labels all 33 problems "open problems" in his title.
- **Tomov (2026):** Explicitly identifies both readings (a single unspecified number vs. classifying all numbers) and concludes that the question cannot be declared open without settling the original intent, without choosing a side.

Not yet consulted (unavailable online): Abdeljaouad & Hedfi (1986, Algiers colloquium proceedings 1988, pp. 155–178) and Mawaldi's 1989 dissertation, vol. 3.

### Verdict (December 2026)

Three pieces of evidence favor Reading B: Ibn al-Khawwām explicitly refrains from claiming impossibility, Diophantine convention expects a *diorismos* stating which given numbers succeed, and the later Arabic commentator on *mafrūḍ* explicitly wrote "solution unknown." Nevertheless, the Arabic text itself never asks which numbers qualify.

Both problems are therefore graded **contested** and recorded as backup entries dated **1277** (`problems/ibn-al-khawwam-cube-and-square.yaml` and `problems/ibn-al-khawwam-two-cubes.yaml`). Under "Next in line," the site displays the next open problem at each grade:

- **Counting contested readings:** Ibn al-Khawwām #26 and #27 (1277);
- **Plain meaning and word for word:** Goldbach's conjecture (1742).

(Later in December 2026, the ongoing 120–1277 CE survey turned up older contested entries; see the survey section below.)

### Settled on Reading B (December 2026)

On December 19, 2026, OpenAI released a proof, formalized in Lean, of the rank part of the Birch and Swinnerton-Dyer conjecture for elliptic curves over ℚ ("The rank conjecture of Birch and Swinnerton-Dyer for elliptic curves over ℚ," `openai/math`, family 386). Given that theorem, Reading B is settled for both problems: a procedure decides, for every positive rational number, whether it can be split, and finds the two parts when it can. Both entries are now recorded as settled (`status: true`) and stay on the site crossed out.

**How the procedure works.** Problem 26 for a number $n$ asks for a rational point on $Y^2 = X^3 + m$ with $X < 0 < Y$; problem 27 asks for a rational point on $Y^2 = X^3 - 432m^2$ with $|Y| < 36m$ (in each case $m$ is a positive integer computed from $n$). The procedure runs two searches side by side. One lists pairs of positive rational numbers and tests them. The other computes rational approximations to $L(E, 1)$ until they show it is not zero. If the curve has positive rank, its rational points are dense on the real curve, so the first search finds a pair. If the rank is zero, the rank conjecture gives $L(E, 1) \neq 0$, so the second search stops; then only the finitely many torsion points need checking. The conditional form of this method goes back to Manin ("Cyclotomic fields and modular curves," *Russian Mathematical Surveys* 26:6, 1971).

**What has been checked.** Our own Lean development defines the procedure and proves that it answers correctly for every positive rational $n$ (`answer26_correct`, `answer27_correct`). It and OpenAI's formalization compile under Lean 4.34.1 with only the standard axioms and no `sorry`.

**Limits.**

- The proof is days old and has not been peer-reviewed. OpenAI's own catalog lists the review status of its formalization as "unchecked."
- Our Lean development is public (github.com/jacobalansussman/al-khawwam-lean) but has not been reviewed by anyone outside the project.
- Both were checked with an ordinary Lean build, not under the Comparator checker.
- That the procedure is computable rests on Lean compiling it without the `noncomputable` marker. It is not stated as a theorem (`ComputablePred`, RULES §4), which is why the Lean fields of the two entries stay empty.
- The procedure has not been run end to end, and no bound on its running time is proved.
- Reading A was settled long before, and the grade of both entries stays *contested*.

If the proof is withdrawn or a gap is found, both entries go back to open.

## Survey of 120–1277 CE: amicable numbers (December 2026)

The survey of texts from 120 to 1277 CE is still under way. Two independent readers each compiled the open candidates it had produced and checked one another's lists against page images of the editions. This section records what both verified directly. For every item it separates three questions: whether the mathematics is open, whether the author's words state the claim, and whether it is independent of an earlier entry.

**Notation.** For n ≥ 2, write M = 2ⁿ⁺¹ − 1, a = 3·2ⁿ⁻¹ − 1, b = 3·2ⁿ − 1, and c = 9·2²ⁿ⁻¹ − 1. Thābit's theorem states that if a, b, and c are prime, then 2ⁿab and 2ⁿc are amicable.

### Thābit ibn Qurra, Proposition 10 (c. 860–901)

- **Edition:** A. S. Saidan, *Amicable Numbers by Thābit ibn Qurra* (Amman, 1977), pp. 50 and 54, verified on page images.
- **The words:** The heading promises to show how to find amicable numbers "as many as we wish" (*kam shiʾnā*); the text twice instructs the reader to continue along the doubling series "until we reach" numbers that are prime.
- **Mathematics:** Whether infinitely many amicable pairs exist is open (Guy, *Unsolved Problems in Number Theory*, B4). Whether Thābit's rule itself yields infinitely many is also open; only n = 2, 4, and 7 are known.
- **Attribution:** Contested. Read broadly, the heading and loop assert infinitely many pairs; read narrowly, they merely announce a general construction, while the proof establishes only the conditional rule. Rashed (1983, p. 119) notes that neither the Arabic writers nor Fermat and Descartes seem to have doubted that the theorem yields infinitely many pairs.
- **Manuscripts:** Saidan prints the Aya Sofya 4830 text (1229 CE), which requires M, a, and b to be prime before testing c. The older Paris manuscript, BnF arabe 2457 (copied in 969 CE), names only a and b there (Saidan's apparatus, p. 54; quoted by Brentjes 1988, note 50), and Thābit's proof uses only a, b, and c. The heading has no variant.
- **Independence:** Independent of Nicomachus.
- **Entry:** `problems/thabit-infinitely-many-amicable.yaml`. This is now the earliest open backup when contested readings are counted.

### The three-prime rule: Ibn Sīnā, al-Baghdādī, and Ibn Fallūs

**The rule:** if M, a, and b are prime (n ≥ 2), then 2ⁿab and 2ⁿc are amicable. It corresponds to the Aya Sofya form of Thābit's theorem with the final condition (c prime) omitted.

**Mathematics.** Whenever a and b are odd primes, the pair is amicable if and only if c is prime (Annaby, arXiv:2302.12891, 2023, Lemmas 1 and 2; independently verified). Thus the rule asserts that M, a, and b all prime implies c prime.

- It holds at n = 2 (220 and 284) and n = 4 (17,296 and 18,416).
- For every one of the 52 Mersenne primes known beyond 31, either a or b is composite (Annaby checked the first 51; verified here for all 52, alongside a direct check of every n ≤ 3,000).
- Every Mersenne exponent below 77,232,917 has been tested exhaustively (GIMPS milestone, 8 September 2025), so no other n below that bound satisfies all three conditions.
- No proof is known that the conditions never hold again, or that c would be prime if they did. Annaby calls the rule an unsolved conjecture, and a December 2026 search found no later proof or refutation.
- With only a and b prime, the rule is false: n = 3 yields 2,024 and 2,296, which are not amicable.
- With n = 1 allowed and 2 counted as prime, the rule is also false: it yields 20 and 34, which are not amicable.

**Ibn Sīnā, *al-Shifāʾ*, Arithmetic, p. 28, lines 15–20 (c. 1020–1027).**

- **Edition:** ed. ʿAbd al-Ḥamīd Luṭfī Maẓhar, rev. Ibrāhīm Madkūr (Cairo, 1975), verified in the Qom offset reprint (Marʿashī Najafī, 1405 AH / 1984–85; 2nd printing 1433 AH / 2012 CE, ISBN 978-600-161-071-4), whose page and line numbers match citations to the 1975 Cairo print (and whose preface footnotes explicitly cite the 1975 Cairo edition).
- **The words:** As quoted in the entry. Two pronouns are dual ("with the two of them", "to the two of them"), while the noun "numbers," "their last," and "the last of the summed numbers" are plural and "prime" at line 17 is singular.
- **Apparatus in the edition:** Page 28 carries only one note (at line 4) and records no manuscript variant for lines 15–20. Because Madkūr's preface notes that Maẓhar collated three manuscripts, repaired copyist errors, and died before final publication, silence on p. 28 is weak evidence about the manuscripts.
- **Two published readings:** Rashed (1983, note 30a) reads the general three-prime rule, adding that this requires correcting the edition's reading (without specifying which words). Brentjes (1988, pp. 474–475) retains the first dual, takes the opening clause to refer back to the preceding example (220 and 284: 2 + 4 + 1 = 7), and reads a general two-prime rule, which is false at n = 3.
- **Context and editor's notes:** Lines 4–14 only list the divisors of 284 and 220 without singling out 2 and 4 or the sum 7; lines 1–3 treat "the even-times-even numbers" in general. Maẓhar's own remarks (p. 12) write M + 2ⁿ = b, M − 2ⁿ⁻¹ = a, and a + b = 9·2ⁿ⁻¹ − 2 for a general n (without stating which must be prime).
- **Independent manuscript check (MS Leiden, Cod. Or. 84, 1476–77 CE):** An uncollated 15th-century witness (`https://hdl.handle.net/1887.1/item:3351173`, f. 640r) reads non-dual pronouns in both places (*maʿahā* and *ʿalayhā*) and also reads non-dual *minhā* on f. 647v where Maẓhar's printed p. 67, line 17 prints an unnoted spurious dual (*minhumā*); Ibn Sīnā's own *Geometry* (Book IX, Prop. 36, p. 295) likewise uses non-dual *maʿahā* in the parallel Euclidean formula.
- **n = 1:** The sentence speaks of "numbers" with a last term and a preceding one, and on p. 31, line 21 Ibn Sīnā treats prime and composite as kinds of odd number. Still, he never explicitly says 2 is not prime, and he cross-references Euclid's *Elements*, where 2 is prime.
- **Attribution:** Contested. Although the Leiden manuscript and internal evidence strongly favor the three-prime reading, Maẓhar's published critical edition still prints the two duals without apparatus notes, two specialists disagree in print, and n ≥ 2 is inferred rather than stated verbatim.
- **Entry:** `problems/ibn-sina-amicable-rule.yaml`.

**al-Baghdādī, *al-Takmila fī al-ḥisāb*, pp. 230–231 (before 1037).**

- **Edition:** A. S. Saidan (Kuwait, 1985), verified on page images.
- **The words:** He states all three tests at the step after 220 and 284 (both numbers prime, and a prime left after subtracting the next even-times-even number), yet his closing loop sentence ("and this is its rule") mentions only the two primes.
- **Attribution:** Contested. Carrying all three tests to every step yields the open rule; taking the closing sentence literally yields the false two-prime rule. Because he defines four as the first even-times-even number, n starts cleanly at 2.
- **Entry:** `problems/al-baghdadi-amicable-rule.yaml`.

**Ibn Fallūs, *Kitāb iʿdād al-isrār*, chapter 2, section 13 (1194–1252).**

- **Edition:** The Arabic printed by Brentjes (1988, p. 473), verified on page images; the manuscripts themselves have not been inspected.
- **The rule:** The Arabic says "and two primes result" without an "if." Brentjes supplies the "if" to obtain the three-prime rule. Taken literally, it asserts that both derived numbers are prime whenever M is prime, which fails at n = 6 (M = 127; a = 95).
- **"Without end":** The passage closes "and in this way they are generated without end." Read broadly, this claims infinitely many amicable pairs (open); read narrowly, it means "and so on."
- **Attribution:** Contested for both entries.
- **Entries:** `problems/ibn-fallus-amicable-rule.yaml`, `problems/ibn-fallus-amicable-without-end.yaml`.

**Independence.** The rule is independent of Nicomachus, but not of Thābit ibn Qurra. All three authors transmit the same rule, and it is not known whether Ibn Sīnā or al-Baghdādī wrote first.

### How the four amicable statements depend on each other

The five entries amount to four distinct statements. For each n, write a = 3·2ⁿ⁻¹ − 1, b = 3·2ⁿ − 1, c = 9·2²ⁿ⁻¹ − 1, and M = 2ⁿ⁺¹ − 1. By Thābit's theorem, for n ≥ 2, whenever a and b are prime, the resulting pair is amicable if and only if c is prime.

1. There are infinitely many amicable pairs (Thābit's heading; Ibn Fallūs's "without end," read broadly).
2. Thābit's rule gives a pair for infinitely many n—that is, a, b, and c are all prime infinitely often (Thābit, on the stronger reading).
3. Whenever M, a, and b are prime (n ≥ 2), the pair is amicable (the rule in Ibn Sīnā, al-Baghdādī, and Ibn Fallūs).
4. That rule gives a pair for infinitely many n (Ibn Fallūs's "without end," read as a claim about his rule).

**One implies the next.** Statement 4 implies 2, because every pair the later rule produces has a, b, and c prime. Statement 2 implies 1. No argument is known for either converse.

**One question bears on three of them.** Statements 2, 3, and 4 all require a and b to be prime together. Suppose a and b are never both prime for any n above 7. Then:

- Statement 2 is false: Thābit's rule yields only the three known pairs (n = 2, 4, 7).
- Statement 4 is false, for the same reason.
- Statement 3 is true: for n from 2 to 7, M is prime only at n = 2, 4, and 6; at n = 6, a = 95 is composite; so only n = 2 and n = 4 meet the rule's conditions, and both give amicable pairs (220 and 284; 17,296 and 18,416).

Statement 1 would remain untouched, and proving statement 1 would settle none of the other three.

**What is known.** By our own computation (a probable-prime test, December 2026), a and b are both prime for n = 1, 2, 3, 4, and 7, and for no other n up to 5,000. Borho found no further pair from Thābit's rule up to n = 20,000 (cited by Brentjes 1988, p. 478).

**Limits.**

- This supposition is sufficient to settle the three statements, not necessary: each could be settled by something weaker. A single n where M, a, and b are prime and c is composite would refute statement 3 on its own.
- Nothing here is proved either way, and we make no claim about which outcome is likely.
- These links are our own observation; we have not searched the literature for them.

### Not entries

- **Later statements about perfect numbers:** Ibn Sīnā (Arithmetic, p. 32) states that every perfect number is even; al-Baghdādī, Boethius, and Fibonacci make equivalent claims. The mathematics is open and the wording is clear, but these restate Nicomachus and would be settled alongside his entries. Ibn Sīnā also repeats the false claim of one perfect number per decimal order and notes that final digits of 6 and 8 need not alternate (true).
- **Abū Jaʿfar's report** that earlier writers asked whether an odd perfect number exists (Brentjes 1987, p. 223): the same problem as Nicomachus's.
- **Ibn Fallūs's "third kind" of amicable numbers:** He defines the class (one even, one odd) without asking whether any such pair exists.
- **Settled claims encountered along the way:** al-Baghdādī's claim that 24 is the unique number whose proper divisors sum to one and a half times itself (false: 91,963,648 is another); al-Karajī's x⁴ + 10 = y² (no rational solution).

### Still unchecked

- Maẓhar's three manuscripts of Ibn Sīnā's Arithmetic (Bakhīt, Dār al-Kutub, Damad al-Jadīda) and a copy of the 1975 Cairo printing itself (beyond the Qom offset reprint and MS Leiden Or. 84).
- Which exact correction Rashed had in mind in 1983, note 30a (and whether Rashed 1994, p. 312 specifies it).
- The three manuscripts of Ibn Fallūs, and his own definition of prime.
- The composition date of Ibn Fallūs's treatise within his lifetime (1194–1252).
- Moving and rebuilding the Lean statements from the 120–1277 survey's Lean project into this repository.
