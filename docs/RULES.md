# Rules

These rules determine what the site displays as "the oldest open problem." Everything on the site is generated directly from `catalog/`, `problems/`, and `lean/` by `scripts/`; nothing is hand-edited into the HTML.

## 1. The definition

> **The oldest open problem** is the oldest documented mathematical problem or claim that remains unsolved: nobody has proved it true, disproved it, or proved that it is independent (neither provable nor disprovable).

A published proof settles an entry, whether or not it has been formalized in Lean. **Published means public:** anyone can read the proof and check it. It need not have appeared in a journal or been refereed; when a proof is new and has not been reviewed, the entry says so. A proof that has been retracted, or remains disputed in print, does not settle an entry.

**Lean is how the project verifies its own work.** It serves two purposes:
- **Formalizing open entries:** Every open problem is stated in Lean so there is no ambiguity about what remains unsolved. Automated checks verify that the Lean statement matches the primary source (§6).
- **Machine-checking older entries:** The headline implicitly claims that everything older has been settled. Each older entry cites the published proof that settles it, and Lean proofs are added over time so that the historical record before the headline is verified by machine rather than taken on trust. The site tracks how many older entries have been verified in Lean.

The goal is to get the headline right—an old theorem does not count as open merely because nobody has formalized it yet.

## 2. What counts as an entry

Any **mathematical claim, problem, or worked exercise stated in a documented text** qualifies as an entry. This includes:

- explicit questions ("find the number which…") and worked problems together with their stated answers;
- unproven assertions, such as Nicomachus's statement that perfect numbers are "always even";
- **false** assertions, such as Nicomachus's claim that perfect numbers end alternately in 6 and 8 (settled by proving the negation).

Each entry represents a single statement. A text with 84 problems yields at least 84 entries.

**Claims are formalized exactly as written, errors included.** The tablet's or manuscript's own reading is what gets formalized, so a scribe's slip becomes a `false` entry rather than disappearing silently. Any modern editor's correction is recorded in `source.emendation` but is never formalized in place of the source. Damaged passages restored by an editor are formalized as restored and marked accordingly (`lean.reading: restored`). For works preserved only through a manuscript tradition, the critical edition's text is used—except where the editor silently corrected a mathematical error, in which case the manuscript reading is formalized.

Every `false` entry records the kind of error (copying, computation, conceptual, or notation such as a shifted sexagesimal digit), its most likely origin (the original author, a later copyist, or a modern editor), and whether subsequent steps propagate the wrong value. Alongside the `true` entries, this makes error rates measurable across scribes, schools, eras, and cultures. An error introduced by a later copyist is dated to the witness that carries it, not to the original composition.

### Did the author really say it?

An entry belongs to an author only if the author's own text states it. Because modern books routinely restate ancient problems in modern terms and credit the restatement to the original author, every attribution is verified against the primary source—never against a history, survey, or encyclopedia.

1. **Start from the author's own words.** Each verified entry quotes the passage in the original language from a reliable edition, accompanied by a translation. Secondary sources (Dickson's *History*, survey papers, Wikipedia) serve only as leads, never as evidence.
2. **Match the problem precisely.** The formal entry must concern the same objects under the same conditions and ask the same question. Asking for *one* solution is not the same problem as asking for *all* solutions. If a later writer asks for more than the original author did, that is a new problem, dated to the first writer who asked it.
3. **Check answers the author provided.** A problem answered by its author is a *find* entry (§4). Once Lean confirms the answer, the problem is settled; antiquity alone does not make it open.
4. **Grade the attribution** according to how directly the passage supports the statement:

| Grade | Criterion | Example | Counts in ranking |
|---|---|---|---|
| **Word for word** | Translate the sentence directly and you have the statement. | Nicomachus I.16.3: perfect numbers are "always even." Entry: every perfect number is even. | Yes |
| **Plain meaning** | The author writes in historical idiom, and the natural reading of the sentence is the statement. | Euclid, *Elements* IX.20: "Prime numbers are more than any assigned multitude of prime numbers." Entry: there are infinitely many primes. | Yes |
| **Contested** | The relevant words are present, but careful readers disagree on what they mean. The entry presents both readings. | Nicomachus I.16.4: "the result will be a perfect number; and so on to infinity." Infinitely many perfect numbers, or only that the testing procedure continues indefinitely? | Yes (marked) |
| **Not said** | The author never states it: it is an unstated assumption, a later restatement, or merely a logical consequence of what was written. | Brahmagupta asks for one pair of numbers and supplies a rule solving it (*Brāhmasphuṭasiddhānta* 18.72, 18.83). Asking for *all* such pairs is a new question from 2026. | Not an entry |

   A logical consequence is not a quotation. Fermat claimed that every number $2^{2^n} + 1$ is prime, which is false; that claim is his entry. Although "there are infinitely many Fermat primes" would follow from it, Fermat never posed that question, so it is not credited to him.

5. **Title and state entries in the author's own terms.** Every entry is named, stated, and formalized as the author posed it. If a later theorem proves the claim equivalent to a famous modern problem, that equivalence is noted in `caveat` or `notes` (for example, "equivalent to the Riemann hypothesis, Robin 1984") without changing the entry's title, date, or status. The author's claim was open from the day it was written until it was settled, regardless of whether anyone knew of the modern equivalence.

Quotes and attribution grades are verified automatically, without manual sign-off (§6).

## 3. Dating

- An entry is dated to the **scholarly date of composition** of its source text, given as a range of years (`earliest`, `latest`; negative integers denote BCE, and there is no year 0).
- The **earliest surviving witness** (oldest tablet, papyrus, manuscript, or later quotation) is recorded separately.
- **Ranking order:** Entries are sorted by `latest` (the date by which the problem had certainly been posed), then by `earliest`, then by `id`. Entries tied for oldest share the headline (for example, Nicomachus's two problems come from the same work).
- Copies of older originals are dated to the original. The Rhind Mathematical Papyrus, for instance, is a copy from c. 1550 BCE of an original composed around 1850 BCE.
- Works known only through later quotations, translations, or summaries are dated to the original author, with the preserving text recorded as the earliest witness (for example, Hippocrates of Chios via Simplicius quoting Eudemus, or Menelaus's *Spherics*, whose Greek is lost and which survives in Arabic).

### The record can change

The headline reflects the documents known today and can move whenever:
- new material is excavated;
- a tablet in a museum storeroom is read for the first time;
- a palimpsest is recovered with new imaging techniques; or
- a known text is redated or re-read.

All four have happened in recent memory:
- Multispectral imaging of the Archimedes Palimpsest (1999–2008) recovered new text of the *Method* and the *Stomachion*.
- The Tsinghua bamboo slips, acquired in 2008, yielded a decimal multiplication table from c. 305 BCE.
- Radiocarbon dating published in 2017 suggested that parts of the Bakhshali manuscript may be centuries older than previously thought (a finding still debated).
- Thousands of mathematical cuneiform tablets in museum collections remain unpublished.

If a cache of Old Babylonian tablets turned up tomorrow asking whether P = NP, the headline would jump back nearly four thousand years—once the tablets were published, dated, verified to ask that exact question (§2), and formalized in Lean. Until then, they would be tracked as known but unpublished material (§7).

The headline therefore means: the oldest open problem **in the published record as cataloged here**. Known unpublished collections are tracked in the catalog—with notes on whether they may contain problems—so that the likeliest sources of future change remain visible.

## 4. When an entry is settled

An entry is settled by a published proof (§1), recorded in `proof`. If a Lean proof also exists, it is recorded in `lean.resolution`.

| Entry kind | Settled by |
|---|---|
| **yes-no** (a single proposition) | A proof of the statement, a proof of its negation, or a proof of independence. |
| **classification** ("which $n$ have property $P$?") | An explicit **finite list proved complete**, an algorithm proved to decide $P$ correctly for every $n$ (formalized in Lean as `ComputablePred P`), or a proof that no such algorithm exists. |
| **find** ("find $x$ such that…") | An explicit answer proved correct—and proved unique or exhaustive if the text asks for all solutions. An answer supplied by the source text is itself a claim and receives its own entry. |
| **construction** ("construct $X$ with straightedge and compass") | A proof that the construction succeeds, or a proof that it is impossible. |

Individual instances of a classification problem (such as "is 157 a congruent number?") may also be recorded as separate entries.

**Why `ComputablePred`:** In classical Lean, the bare existential "there exists a function `f : ℕ → Bool` such that `f n = true ↔ P n`" is trivially provable for every predicate and therefore proves nothing. Mathlib's `ComputablePred` requires the decision procedure to be genuinely computable, capturing what it actually means to know how to decide $P$.

## 5. What "verified in Lean" means

These standards govern the Lean checks of §1. They determine whether an entry counts as *verified in Lean*, not whether it is settled in mathematics.

- **Pinned toolchain:** Lean 4 with the Mathlib revision pinned in `lean/lake-manifest.json`. Every proof must live in `lean/` or in that pinned version of Mathlib and be referenced from `lean/`.
- **Standard axioms only:** No `sorry`. Running `#print axioms` on the resolving declaration may report only `propext`, `Classical.choice`, and `Quot.sound`. Any other axiom—including `sorryAx` or `Lean.ofReduceBool` (from `native_decide`)—fails the audit.
- **Independence is measured against ZFC** (the standard axioms of set theory), unless the problem concerns a different axiom system (see below). A statement $\varphi$ is independent when it is proved that, if ZFC is consistent, then both $\text{ZFC} + \varphi$ and $\text{ZFC} + \neg\varphi$ are consistent. Checking this in Lean requires expressing $\varphi$ as a first-order sentence in Mathlib's model theory and proving that it faithfully matches the entry's Lean statement in Mathlib's model of ZFC (`ZFSet`).
  - **Why not Lean's own foundation?** Mathlib's foundation (dependent type theory with propositional extensionality, quotient soundness, and choice) cannot serve as the yardstick: proving inside Lean that a statement is unprovable in Lean would imply Lean's own consistency, which Gödel's second incompleteness theorem rules out. Independence must be measured against a weaker theory that Lean can formalize, and ZFC is the standard choice.
  - **Lean is stronger than ZFC.** As Carneiro (*The Type Theory of Lean*, 2019) shows, Lean's logic is modeled in ZFC plus countably many inaccessible cardinals, and Lean's universes provide models of ZFC—so Lean proves ZFC consistent. A statement can therefore be independent of ZFC yet provable in Lean. In that case, the entry is marked `true` or `false` with its ZFC independence noted.
  - **Problems about a specific axiom system** are judged against that system instead. For example, whether Euclid's parallel postulate follows from his other postulates is measured against a formalization of neutral plane geometry (such as Hilbert's or Tarski's axioms). The entry names the system, and Lean must prove that both the system plus the statement and the system plus its negation admit models.
  - **Current limitation:** A published independence proof settles an entry, but Lean verification of independence proofs is not yet supported. The validator rejects `lean.resolution` on any `independent` entry so that the check fails closed until support is implemented.
- Formal proofs in other proof assistants (Isabelle, Rocq/Coq, HOL Light, etc.) are recorded in `other_formalizations` for reference, but do not count as verified in Lean.

## 6. Statement faithfulness (no manual sign-off)

There is no manual approval gate. Instead, a formal statement is accepted once automated verification passes:

1. **Independent formalizations:** At least two formalizations are written independently from the original-language source text and proved logically equivalent in Lean.
2. **Adversarial review:** A reviewer agent attempts to break the formalization by looking for vacuous hypotheses, mismatched quantifiers, off-by-one bounds, or trivially true encodings.

The result is stored in `lean.fidelity` (`unchecked`, `passed`, or `failed`).

Attribution (§2) is verified the same way:
- One agent grades the attribution solely from the quoted passage and the entry's statement.
- A second agent tries to lower the grade, checking for narrower readings, shifted quantifiers or domains, or phrasing imported from modern secondary literature.
- If the two agents disagree on how to interpret the passage, the grade is `contested`; otherwise, the lower grade applies.

The grade is stored in `source.attribution`. Until this check runs, the grade remains `unchecked` and the entry is excluded from the ranking. Entries graded `word-for-word`, `plain-meaning`, or `contested` all count in the ranking, with contested entries clearly marked. Below the headline, the remaining open entries are listed chronologically, and the next open entry at each strictness tier (including contested readings, plain meaning or stricter, and word for word) is labeled "Next in line."

## 7. Sources

- **Scope:** All cultures and languages up to and including Nicomachus of Gerasa (c. 100 CE). A text falls in scope if its earliest plausible composition date is 120 CE or earlier; texts whose date range extends past 120 CE are flagged as *borderline*. The catalog aims to cover everything older than the headline so that nothing earlier is overlooked.
- **Backups:** Entries composed after 120 CE are recorded only as backups in case the headline problems are ever settled, and the site marks them as outside the systematic survey. The current backups are:
  - counting contested readings: Thābit ibn Qurra's Proposition 10 on amicable numbers (c. 860–901);
  - plain meaning and word for word: Goldbach's conjecture (1742).

  The other open backups on record are all graded *contested*: the amicable-number rule in Ibn Sīnā (c. 1020–1027), al-Baghdādī (before 1037), and Ibn Fallūs (before 1252); and Ibn Fallūs's statement that amicable numbers are generated "without end." For each entry, the site separates three questions: whether the mathematics is open, how directly the author's words state the claim, and whether the entry is independent of an earlier one.

  Ibn al-Khawwām's problems 26 and 27 (1277, graded *contested*) and Luca Pacioli's congruent number decision question (*Summa de arithmetica*, 1494, fols. 14v–15v, graded *plain meaning*) are recorded as settled in December 2026 and shown crossed out on the home page. In each case, the proof rests on OpenAI's proof of the rank part of the Birch and Swinnerton-Dyer conjecture, which is public (§1) but only days old and not yet peer-reviewed, combined with the decision reduction for the problem (our machine-checked Lean development at github.com/jacobalansussman/al-khawwam-lean for Ibn al-Khawwām, and Tunnell's 1983 criterion plus our standalone Lean 4 weak-BSD-only decision procedure at github.com/jacobalansussman/pacioli-congruent-lean and hexagonmath.org/abs/2612.05753 for Pacioli). If the weak BSD proof is withdrawn or a gap is found, these entries return to the open list (§1).

  Our second (120–1277 CE) and third (1278–1600 CE) surveys are completed across the digital sources we could obtain and search; later centuries have only been searched briefly. The 1278–1600 CE sweep found no new still-open problems independent of Nicomachus and Thābit ibn Qurra beyond Pacioli's 1494 congruent number question (`docs/attribution-audits.md`). Many print-only, manuscript-only, or copyrighted works could not be checked, so earlier backups may still emerge from unchecked editions or manuscripts.
- **Three tiers**, all tracked in `catalog/`:
  1. **Published:** Editions exist. This is the corpus from which entries are extracted and formalized.
  2. **Known unpublished:** Material known to exist—such as unedited museum tablets—recorded with notes on whether it may contain mathematical problems.
  3. **Known lost:** Works attested only by title or later quotation whose text does not survive.
- **Historical context:** Because this project documents human history as well as mathematics, each catalog entry records provenance, transmission history, and cultural context alongside mathematical content.
- **Copyright:** Original-language texts are stored in `corpus/` only when redistribution is legally permitted: editions in the US public domain (such as 19th-century critical editions and works published before 1931), digital texts under open licenses (CC0, CC BY, CC BY-SA, or non-commercial Creative Commons licenses), or texts whose hosting project allows copying with attribution (such as CDLI). Copyrighted modern editions and translations are cited and linked rather than copied; freely downloadable legitimate copies may be kept outside git for local research only. See [`docs/CORPUS.md`](CORPUS.md) for details.
