# Rules

These rules decide what the site shows as "the oldest open problem." Everything is computed from the files in
`catalog/` and `problems/`, and from the Lean code in `lean/`, by `scripts/`. Nothing on the site is written by hand.

## 1. The definition

> **The oldest open problem** is the oldest documented mathematical problem or claim that nobody has settled: no one
> has proved it true, proved it false, or proved that it can be neither proved nor disproved.

A published proof settles an entry, whether or not it has been checked in Lean. A proof that has been retracted, or
that is disputed in print, does not.

**Lean is how the project checks its own work.** It has two jobs:
- **Open entries are stated in Lean**, so it is exact what is unsolved. An automated check confirms that the Lean
  statement says what the source says (§6).
- **Older entries are checked off in Lean.** The headline says that everything older has been settled. Each older
  entry records the published proof that settles it, and Lean proofs are added over time. That way the claim is
  machine-checked instead of taken on trust. The site shows how many older entries have been checked.

The point is to get the headline right. An old statement does not become interesting just because nobody has
formalized it yet.

## 2. What counts as an entry

Any **mathematical claim, problem, or worked exercise stated in a documented text** counts as an entry. This
includes:

- explicit questions ("find the number which...") and worked problems with their stated answers;
- assertions made without proof, such as Nicomachus's statement that perfect numbers are "always even";
- assertions that are **false**, for example Nicomachus's claim that perfect numbers end alternately in 6 and 8.
  A false claim is settled once its negation is proved.

Each entry is one statement. A text with 84 problems gives at least 84 entries.

**Claims are formalized as the source reads, errors included.** A tablet's or manuscript's own reading is what gets
formalized, so a scribe's slip becomes a false entry rather than disappearing. A modern editor's correction is
recorded in `source.emendation` but is never what is formalized. Damaged passages that an editor restores are
formalized as restored and marked so. For texts that survive only through a manuscript tradition, the critical
edition's text is used, except where the editor corrected a mathematical error; there the manuscripts' reading is
formalized.

Every false entry records what kind of error it is (copying, computation, conceptual, or notation such as a
misplaced sexagesimal digit), where it most likely arose (the author, a later copyist, or a modern edition), and
whether later steps compute with the wrong value. Together with the true entries, this makes error rates
measurable by scribe, school, period, and culture. An error known to come from a later copyist is dated by the
witness that carries it, not by the composition.

### Did the author really say it?

An entry belongs to an author only if the author's own text says it. Modern books often restate an old problem in
modern terms and then credit the old author with the restatement, so every attribution is checked against the
original text, never against a history, survey, or encyclopedia.

1. **Start from the author's words.** The entry quotes the passage in the original language from a reliable edition,
   with a translation. Secondary sources (Dickson's *History*, survey papers, Wikipedia) are leads, not evidence.
2. **Match the problem exactly.** The entry must be about the same objects, under the same conditions, and must ask
   for the same thing. Asking for one solution is a different problem from asking for all of them. If a later
   writer asks for more than the author did, that is a new problem, dated to the first writer who asked it.
3. **Check answers the author gave.** A problem the author answered is a *find* entry (§4). It is settled once Lean
   confirms the answer; being old does not make it open.
4. **Grade the attribution** by how much reading it takes to get from the author's words to the entry:

| Grade | Test | Example | Counts in the ranking |
|---|---|---|---|
| **Word for word** | Translate the sentence and you have the statement. | Nicomachus I.16.3: perfect numbers are "always even". Entry: every perfect number is even. | yes |
| **Plain meaning** | The author says it in his own idiom, and the natural reading of his sentence is the statement. | Nicomachus I.16.4: "the result will be a perfect number; and so on to infinity". Entry: there are infinitely many perfect numbers. | yes |
| **Contested** | The words are there, but careful readers disagree about what they mean. The entry gives both readings. | Nicomachus I.16.7: "and so on, as far as it is convenient for one to follow". One perfect number for every number of digits, or only "keep calculating"? | yes, marked |
| **Not said** | The author never says it. It was only assumed, it is a later restatement, or it only follows by deduction from what he said. | Brahmagupta asks for one pair of numbers and answers it himself (*Brāhmasphuṭasiddhānta* 18.72, 18.83). Asking for all such pairs is a question first raised in 2026. | not an entry |

   A deduction is not a quotation. Fermat claimed that every number 2^(2^n) + 1 is prime, which is false. That claim
   is his entry. "There are infinitely many primes of this form" would follow from it, but Fermat never asked it, so
   it is not credited to him.

5. **Name entries as the author stated them.** Each entry is named, stated, and formalized in the author's own
   terms. When a later theorem shows that an entry is equivalent to a famous modern problem, that goes in the
   entry's caveat or notes, for example "equivalent to the Riemann hypothesis (Robin, 1984)". Such a connection never
   changes the entry's date or status. The author's claim was open from the day it was written until it was
   settled, whether or not anyone knew of the connection. The entry is still never retitled as the modern problem.

The quote and the grade are checked automatically, with no human sign-off (§6).

## 3. Dating

- An entry's date is the **scholarly date of composition** of the text it comes from, given as a range of years
  (`earliest`, `latest`; negative numbers are BCE, and there is no year 0).
- The **earliest surviving witness** (oldest manuscript, tablet, papyrus, or later quotation) is recorded as well.
- **Ranking:** entries are ordered by `latest` (the date by which the problem had certainly been posed), then by
  `earliest`, then by id. Entries tied with the oldest one are shown together; for example, Nicomachus's two
  problems come from the same text.
- Copies of older originals are dated by the original. For example, the Rhind papyrus is a copy from about 1550 BCE
  of a text from about 1850 BCE.
- Works known only from later quotations, translations, or summaries are dated by the original author. The
  quotation that preserves them is recorded as the earliest witness. Examples: Hippocrates of Chios, known through
  Simplicius quoting Eudemus; Menelaus, whose Greek is lost and who survives in Arabic.

### The record can change

The headline reflects the documents known today. It can move when:
- something new is excavated;
- a tablet sitting in a museum storeroom is read for the first time;
- a palimpsest is imaged with new techniques;
- a known text is re-dated or re-read.

This has happened often:
- The Archimedes Palimpsest, imaged between 1999 and 2008, gave new text of the *Method* and the *Stomachion*.
- The Tsinghua bamboo slips, acquired in 2008, include a decimal multiplication table from about 305 BCE.
- Radiocarbon dates published in 2017 suggested that parts of the Bakhshali manuscript are centuries older than had
  been thought; the result is disputed.
- Thousands of cuneiform tablets in museum collections have never been published.

Imagine a cache of Old Babylonian tablets turning up tomorrow that asks whether P = NP. The headline would move back
nearly four thousand years. That would happen only once the tablets were published, dated, and shown to ask that
question as stated (§2), and once the question was formalized in Lean. Until then they would be known but
unpublished material (§7).

So the headline means: the oldest open problem **in the published record as catalogued here**. Known but unpublished
material is tracked in the catalog with a note on whether it may contain problems, so the likely sources of change
are visible.

## 4. When an entry is settled

An entry is settled by a published proof (§1). The entry records that proof in `proof`. A Lean proof, if one exists,
goes in `lean.resolution`.

| Kind of entry | Settled when there is |
|---|---|
| **yes/no** (a single statement) | a proof of the statement, a proof of its negation, or a proof of independence |
| **classification** ("which n have property P?") | an explicit **finite list proved complete**, or an algorithm proved to decide P correctly for every n. In Lean, the algorithm is a proof of `ComputablePred P`. A proof that no such algorithm exists also settles it. |
| **find** ("find the x such that...") | an explicit answer, proved correct, and proved to be the only answer if the text asks for all of them. An answer the text itself gives is also a claim, and gets its own entry. |
| **construction** ("construct X with straightedge and compass") | a proof that the construction exists, or a proof that it is impossible |

Each individual case of a classification problem (for example, "is 157 a congruent number?") may be recorded as a
separate, smaller entry.

**Why `ComputablePred`:** in classical Lean, the statement "there is a function `f : ℕ → Bool` with `f n = true ↔
P n`" is trivially true and so says nothing. `ComputablePred` from Mathlib requires the decision procedure to be
genuinely computable, so it is the meaningful formal version of "we know how to decide which n."

## 5. What "checked in Lean" means

These are the standards for the Lean checks of §1. They decide whether an entry counts as *checked in Lean*, not
whether it is settled.

- Lean 4 with the Mathlib version pinned in `lean/lake-manifest.json`. The proof is either in `lean/` or in that
  Mathlib and referenced from `lean/`.
- No `sorry`. `#print axioms` for the resolving declaration may list only `propext`, `Classical.choice`, and
  `Quot.sound`. Anything else, including `sorryAx` or `Lean.ofReduceBool` (from `native_decide`), fails the check.
- **Independence is measured against ZFC**, the standard axioms of set theory, unless the problem itself is about
  another axiom system (see below). A problem is independent when it is proved that, if ZFC is consistent, then so
  are ZFC + φ and ZFC + ¬φ. To check this in Lean, φ is written as a first-order sentence of set theory using
  Mathlib's model theory. Lean must also prove that φ is faithful: the entry's Lean statement holds exactly when φ
  holds in Mathlib's model of ZFC (`ZFSet`).
  - **Why not Lean's own foundation?** Mathlib is built on Lean's dependent type theory with three axioms:
    propositional extensionality, quotient soundness and choice. That theory cannot be the yardstick. A proof inside
    Lean that some statement is unprovable in Lean would show that Lean is consistent, and Gödel's second
    incompleteness theorem rules that out. Independence has to be measured against a weaker theory that Lean can
    describe, and ZFC is the standard one.
  - **Lean is stronger than ZFC.** Carneiro (*The Type Theory of Lean*, 2019) models Lean's logic in ZFC plus
    countably many inaccessible cardinals, and Lean's universes give models of ZFC, so Lean proves that ZFC is
    consistent. A statement can therefore be independent of ZFC and still have a Lean proof. When Lean proves the
    statement or its negation, the entry is `true` or `false`, with the ZFC independence noted.
  - **Problems about an axiom system** are measured against that system instead. For example, whether Euclid's
    parallel postulate follows from his other postulates is measured against a formalization of plane geometry
    without it, such as Hilbert's or Tarski's axioms. The entry states the system, and Lean must prove that the
    system together with the statement, and the system together with its negation, both have models.
  - A published independence proof settles the entry. Checking independence in Lean is not supported yet: the
    validator rejects a Lean resolution on an `independent` entry until such checks are written, so the check fails
    closed.
- Formal proofs in other systems (Isabelle, Coq/Rocq, HOL Light, ...) are recorded in an entry's notes. They do not
  count as checked in Lean.

## 6. Faithfulness of the formal statement (no human sign-off)

There is no human review step. Instead, a formal statement is accepted when automated checks pass:

1. **Independent formalizations:** at least two formalizations are written separately from the original-language
   text, and they are proved equivalent in Lean.
2. **Adversarial review:** an agent tries to show that the Lean statement does not say what the text says. It checks
   for vacuous hypotheses, wrong quantifiers, off-by-one ranges, or a "trivially true" encoding.

The result is stored as `lean.fidelity` on each entry (`unchecked`, `passed`, or `failed`).

The attribution (§2) is checked the same way:
- An agent that sees only the quoted passage and the entry's statement grades the attribution independently.
- A second agent tries to lower the grade: it looks for a narrower reading of the words, a changed quantifier or
  domain, or wording that comes from a modern source rather than the text.
- If the agents disagree about how to read the words, the entry is *contested*. Otherwise the lower of their grades
  is used.

The grade is stored as `source.attribution`. Until the check has run, it is `unchecked`, and an unchecked entry does
not count for the ranking. Word-for-word, plain-meaning and contested entries all count, and contested ones are
marked. Below the headline, the site's "Next in line" shows the next open entry at each grade: counting contested
readings, in plain meaning (or word for word), and word for word.

## 7. Sources

- **Scope:** all cultures and all languages, up to and including Nicomachus of Gerasa (c. 100 CE). A text is in
  scope if its earliest plausible composition date is 120 CE or earlier. Texts whose date range runs past 120 CE are
  flagged as *borderline*. The survey has to cover everything older than the headline, to confirm that nothing
  older is still open.
- **Backups:** entries from after 120 CE are recorded only as backups, in case the headline problems are settled.
  The site marks them as outside the survey. The current backups are:
  - counting contested readings: Ibn al-Khawwām's problems 26 and 27 (1277);
  - in plain meaning and word for word: Goldbach's conjecture (1742).

  The period between Nicomachus and 1742 has been searched only briefly, so an earlier backup may exist.
- **Three tiers**, each recorded in `catalog/`:
  1. **Published:** editions exist. This is the corpus we formalize from.
  2. **Known unpublished:** material known to exist but not yet edited, for example tablets in museum collections.
     It is recorded with a note on whether it may contain problems.
  3. **Known lost:** works attested by title or quotation whose text does not survive.
- This is a project of human history and culture as well as mathematics. Each catalog entry records provenance,
  how the text was transmitted, and its historical and cultural context, not only its mathematical content.
- **Copyright:** an original-language text is stored in `corpus/` only when copying it is allowed. That means the
  edition is in the public domain in the US (for example 19th-century critical editions, or anything published
  before 1931), or the digital text is released under an open licence (CC0, CC BY, CC BY-SA, or a non-commercial
  CC licence), or its host's terms allow copying with credit (CDLI). Copyrighted modern editions and translations
  are cited and linked, not copied. When they are freely downloadable from a legitimate source, a copy may be kept
  outside git for the project's own research. `docs/CORPUS.md` gives the details.
