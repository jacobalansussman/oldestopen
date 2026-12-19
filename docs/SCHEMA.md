# Data schema

There are two kinds of YAML file, checked by `npm run validate`:

- `catalog/<slice>/<id>.yaml`: one **source text**, such as a tablet, papyrus, treatise, group of school tablets,
  or lost work.
- `problems/<id>.yaml`: one **entry**, meaning one problem or claim (see `docs/RULES.md` §2).

Conventions used in both:

- **Years** are integers; negative numbers are BCE (`-1650` is 1650 BCE) and there is no year 0.
- **Ids** are lowercase slugs (`a-z`, `0-9`, `-`) and must equal the file name without `.yaml`.
- **Unknown values:** leave out the key, or use `null`. Never guess museum numbers, dates, or URLs.
- **Text in the original language and script** (Greek, Akkadian transliteration, Chinese, Sanskrit, hieratic
  transliteration, ...) is written as YAML block scalars (`|`), so quoting cannot break it.

## Catalog entry (`catalog/<slice>/<id>.yaml`)

```yaml
id: rhind-mathematical-papyrus           # required, = file name
title: Rhind Mathematical Papyrus        # required
aliases: [pBM EA 10057, pBM EA 10058, Ahmes Papyrus]   # museum numbers, other names (used for de-duplication)
region: egypt                            # required: egypt | mesopotamia | greek | roman | chinese | indian | other
culture: Egyptian, Second Intermediate Period (Hyksos, 15th Dynasty)
languages: [Middle Egyptian]
scripts: [hieratic]
author: null                             # known author, if any
scribe: Ahmose                           # named copyist, if any
kind: problem-text                       # required, see below
status: published                        # required: published | partially-published | unpublished | lost
transmission: original-artifact          # original-artifact | manuscript-tradition | indirect | translation-only | none
composition:                             # required: date of the text itself (of the original, for a copy)
  earliest: -1860
  latest: -1814
  note: Copied in regnal year 33 of Apepi from an original of the reign of Amenemhat III.
earliest_witness:                        # oldest surviving physical witness (or the later quotation)
  description: The papyrus itself.
  earliest: -1580
  latest: -1540
provenance: Thebes (bought in Luxor in 1858 by A. Henry Rhind)
location: British Museum, London (EA 10057, EA 10058); fragments in the Brooklyn Museum
contents:                                # required: summary
  summary: Tables of 2/n as unit fractions, then numbered problems on division of loaves, linear equations ...
  topics: [unit fractions, linear equations, areas, volumes, slopes of pyramids]
  approx_items: 84                       # rough number of problems / propositions / table lines
  item_unit: problems
  contains_claims: "yes"                 # "yes" | "no" | unclear (does it state problems or claims that need Lean entries?)
editions:
  - citation: "Peet, T. E. The Rhind Mathematical Papyrus. London, 1923."
    year: 1923
    type: edition+translation            # free text: edition, translation, edition+translation, facsimile, ...
    public_domain: likely                # "yes" | "no" | likely | unknown
    url: https://...
digital:                                 # online copies of the original-language text or images
  - name: British Museum collection online
    url: https://...
    content: images                      # images | transliteration | text | translation | metadata
    license: CC BY-NC-SA 4.0
unpublished_note: null                   # for status unpublished/partially-published: what is known, where, may it contain problems?
lost_note: null                          # for status lost: how we know it existed (testimonia), what it contained
history: |                               # historical and cultural context: who, where, why, how it was used and transmitted
  ...
references:                              # required, at least one: URLs or citations actually consulted
  - https://...
confidence: high                         # required: high | medium | low (how sure are the facts above?)
borderline: false                        # set automatically by the validator from composition (do not hand-edit)
```

**`kind`** takes one of these values:

| value | meaning |
|---|---|
| `treatise` | an authored work (Euclid's Elements, Nine Chapters) |
| `problem-text` | a tablet, papyrus, or slip of problems with solutions |
| `procedure-text` | computational procedures, for example in mathematical astronomy |
| `table` | multiplication, reciprocal, metrological, or other tables |
| `school-exercise` | student copies and exercises |
| `group` | many similar items catalogued together, with a count and a reference catalog |
| `fragment` | fragments of a work |
| `testimonium` | evidence about a work from later authors only |
| `passage` | a mathematical passage inside a non-mathematical work (Plato, the Bible, ...) |
| `inscription` | text on stone, metal, or a similar object |
| `object` | an artifact with mathematical content and little text |

**The `catalog/` directory** is divided into *slices*. Each slice is a folder that one researcher, human or agent,
fills in. The same text must not appear in two slices; `npm run validate` warns when aliases collide.

## Problem entry (`problems/<id>.yaml`)

```yaml
id: nicomachus-all-perfect-even          # required, = file name
title: Is every perfect number even?     # required: short question shown on the site
statement: |                             # required: the precise mathematical statement, in English
  Every perfect number is even; equivalently, no odd number equals the sum of its proper divisors.
caveat: |                                # optional: a short mathematical caveat shown on the site under the statement
  ...                                    # (an equivalent form, a dependence on another entry); keep notes: for the rest
kind: yes-no                             # required: yes-no | classification | find | construction
date:                                    # required: normally the composition date of source.text
  earliest: 60
  latest: 120
  note: null
source:                                  # required
  text: nicomachus-introduction-to-arithmetic   # catalog id, or null if the source is outside the catalog
  author: Nicomachus of Gerasa
  work: Introduction to Arithmetic
  locus: "I.16"
  citation: "..."
  witness: null                          # the physical witness the reading is taken from: a tablet (P-number or
                                         # museum number), papyrus or manuscript siglum; null for an edition's text
  scribe: null                           # copyist of that witness, if known (Ahmose for the Rhind papyrus)
  original: |                            # passage in the original language, exactly as the witness or edition has it
    ...                                  # (null until the corpus has it)
  translation: |
    ...
  emendation: null                       # a modern editor's correction of this passage: what, by whom, where.
                                         # Recorded, never formalized (RULES §2)
  attribution: word-for-word             # required: how directly the passage says it (RULES §2):
                                         #   unchecked      not yet checked against the original text
                                         #   word-for-word  translate the sentence and you have the statement
                                         #   plain-meaning  the natural reading of the author's own idiom
                                         #   contested      careful readers disagree about what the words mean
                                         # ("not said" is not a grade: such a claim is not an entry)
  attribution_note: null                 # why this grade; for contested, the other reading
status: open                             # required: open | true | false | independent (RULES §1: settled by any
                                         # published proof, in Lean or not)
proof:                                   # required unless status is open; absent on open entries
  citation: null                         # the published proof that settles it: who, where
  year: null                             # year of that proof
  note: null
lean:                                    # required
  statement: OldestOpen.Nicomachus.AllPerfectEven   # Lean declaration of the statement (a Prop), or null
  resolution: null                       # Lean theorem proving it (status true) or its negation (false), once checked
                                         # in Lean; null until then
  fidelity: unchecked                    # unchecked | passed | failed (docs/RULES.md §6)
  reading: edited                        # required: what the Lean statement formalizes:
                                         #   as-written  the witness's own reading, errors included
                                         #   restored    as written, with damaged signs restored by the editor
                                         #   edited      a critical edition's text (manuscript traditions)
error:                                   # an error in the source; required when status is false
  suspected: false                       # true: believed wrong but not yet disproved (status open)
  kind: computation                      # copying | computation | conceptual | notation | unknown
                                         #   notation: a place-value or numeral slip, e.g. a sexagesimal digit shifted
  origin: unknown                        # composition (the author) | transmission (a later copyist) |
                                         # edition (a modern editor's misreading) | unknown
  propagated: null                       # true if later steps compute with the wrong value (evidence the error is
                                         # original, not a copying slip); false if they use the right one; null
  expected: null                         # the correct value or wording
  note: null
other_formalizations: []                 # e.g. Isabelle/Coq proofs: noted, but they do not resolve anything
notes: |
  ...
```

These rules are enforced:

- `status` other than `open` requires `proof.citation`, the published proof that settles the entry. An open entry
  has no `proof` block.
- `lean.resolution` (checked in Lean) requires `lean.statement` and status `true` or `false`. On an `independent`
  entry it is rejected until Lean independence checks exist. Independence is measured against ZFC unless the
  problem is about another axiom system (docs/RULES.md §5).
- `source.text`, if given, must be an existing catalog id.
- `source.attribution` is required. Any grade other than `unchecked` requires the quote, `source.original` and
  `source.translation`. `contested` also requires `source.attribution_note`, giving the other reading.
- Open entries graded `word-for-word`, `plain-meaning` or `contested` count for the headline and "Next in line".
  Contested ones are marked, and "Next in line" also shows the next open entry at each stricter grade.
- `lean.reading` is required. If `source.emendation` is set, `lean.reading` must be `as-written`: the entry formalizes
  what the source says, not the editor's correction.
- `error` is required when `status` is `false`. On an `open` entry it is allowed only with `suspected: true`. A
  `true` entry cannot have one.
