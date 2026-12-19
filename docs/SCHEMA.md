# Data schema

The repository stores two kinds of YAML records, both validated by `npm run validate`:

- `catalog/<slice>/<id>.yaml`: one **source text**—a tablet, papyrus, treatise, group of school exercises, or lost work.
- `problems/<id>.yaml` (and `problems/listed/<text-id>/<id>.yaml`): one **entry**—a single mathematical problem, claim, or table (`docs/RULES.md` §2).

Shared conventions:

- **Years** are integers: negative numbers denote BCE (`-1650` is 1650 BCE), and there is no year 0.
- **IDs** are lowercase slugs (`a-z`, `0-9`, `-`) and must match the filename without `.yaml`.
- **Unknown values:** Omit the key or set it to `null`. Never guess museum numbers, dates, or URLs.
- **Original-language passages** (Greek, Akkadian transliteration, Chinese, Sanskrit, hieratic transliteration, Arabic, etc.) use YAML block scalars (`|`) so punctuation and quotes do not break parsing.

## Catalog entry (`catalog/<slice>/<id>.yaml`)

```yaml
id: rhind-mathematical-papyrus           # required; must match filename
title: Rhind Mathematical Papyrus        # required
aliases: [pBM EA 10057, pBM EA 10058, Ahmes Papyrus]   # museum numbers and alternate names (used for deduplication)
region: egypt                            # required: egypt | mesopotamia | greek | roman | chinese | indian | other
culture: Egyptian, Second Intermediate Period (Hyksos, 15th Dynasty)
languages: [Middle Egyptian]
scripts: [hieratic]
author: null                             # known author, if any
scribe: Ahmose                           # named copyist, if any
kind: problem-text                       # required; see table below
status: published                        # required: published | partially-published | unpublished | lost
transmission: original-artifact          # original-artifact | manuscript-tradition | indirect | translation-only | none
composition:                             # required: date of composition (of the original, for later copies)
  earliest: -1860
  latest: -1814
  note: Copied in regnal year 33 of Apepi from an original of the reign of Amenemhat III.
earliest_witness:                        # oldest surviving physical witness (or preserving quotation)
  description: The papyrus itself.
  earliest: -1580
  latest: -1540
provenance: Thebes (bought in Luxor in 1858 by A. Henry Rhind)
location: British Museum, London (EA 10057, EA 10058); fragments in the Brooklyn Museum
contents:                                # required: summary
  summary: Tables of 2/n as unit fractions, followed by numbered problems on loaf division, linear equations, ...
  topics: [unit fractions, linear equations, areas, volumes, pyramid slopes]
  approx_items: 84                       # approximate number of problems, propositions, or table lines
  item_unit: problems
  contains_claims: "yes"                 # "yes" | "no" | unclear (does it contain problems or claims for Lean?)
editions:
  - citation: "Peet, T. E. The Rhind Mathematical Papyrus. London, 1923."
    year: 1923
    type: edition+translation            # free text: edition, translation, edition+translation, facsimile, ...
    public_domain: likely                # "yes" | "no" | likely | unknown
    url: https://...
digital:                                 # online copies of original-language texts or images
  - name: British Museum collection online
    url: https://...
    content: images                      # images | transliteration | text | translation | metadata
    license: CC BY-NC-SA 4.0
unpublished_note: null                   # for unpublished/partially-published texts: what exists, where, and likely contents
lost_note: null                          # for lost works: attesting testimonia and known contents
history: |                               # historical and cultural context: authorship, use, and transmission
  ...
references:                              # required (at least one): URLs or citations actually consulted
  - https://...
confidence: high                         # required: high | medium | low
borderline: false                        # computed automatically by the validator from composition (do not hand-edit)
```

**Valid values for `kind`:**

| Value | Meaning |
|---|---|
| `treatise` | An authored treatise (e.g., Euclid's *Elements*, *Nine Chapters*) |
| `problem-text` | A tablet, papyrus, or slip containing worked problems |
| `procedure-text` | Computational rules or procedures, such as mathematical astronomy |
| `table` | Multiplication, reciprocal, metrological, or other numerical tables |
| `school-exercise` | Student copies and classroom exercises |
| `group` | A collection of similar items cataloged together with a count and reference catalog |
| `fragment` | Surviving fragments of a work |
| `testimonium` | Indirect evidence for a work preserved only in later authors |
| `passage` | A mathematical passage embedded in a non-mathematical work (e.g., Plato, the Bible) |
| `inscription` | Text inscribed on stone, metal, or similar durable media |
| `object` | A physical artifact with mathematical significance and little or no text |

**Slices:** `catalog/` is organized into regional or topical folders (*slices*). Each text must appear in only one slice; `npm run validate` flags colliding aliases across slices.

## Problem entry (`problems/<id>.yaml`)

```yaml
id: nicomachus-all-perfect-even          # required; must match filename
title: Is every perfect number even?     # required: short question or title shown on the site
statement: |                             # required: precise mathematical statement in English
  Every perfect number is even; equivalently, no odd number equals the sum of its proper divisors.
caveat: |                                # optional: brief mathematical caveat displayed beneath the statement
  ...                                    # (e.g., equivalence to a modern problem); put longer commentary in notes
kind: yes-no                             # required: yes-no | classification | find | construction
date:                                    # required: normally the composition date of source.text
  earliest: 60
  latest: 120
  note: null
source:                                  # required
  text: nicomachus-introduction-to-arithmetic   # catalog ID, or null if outside the pre-120 CE catalog
  author: Nicomachus of Gerasa
  work: Introduction to Arithmetic
  locus: "I.16"
  citation: "..."
  witness: null                          # specific physical witness (P-number, museum ID, papyrus, or MS siglum);
                                         # null when taken from a critical edition
  scribe: null                           # copyist of that witness, if known (e.g., Ahmose)
  original: |                            # original-language passage, exactly as written in the witness or edition
    ...                                  # (null if unavailable or withheld for copyright)
  translation: |
    ...
  emendation: null                       # modern editor's correction: what, by whom, and where
                                         # (recorded for reference, never formalized; RULES §2)
  attribution: word-for-word             # required: how directly the passage states the entry (RULES §2):
                                         #   unchecked      not yet audited against the original wording
                                         #   word-for-word  direct translation yields the statement
                                         #   plain-meaning  natural reading of the author's idiom
                                         #   contested      careful readers disagree on the meaning
                                         # ("not said" is not a valid grade; such claims are excluded)
  attribution_note: null                 # rationale for the grade; required for contested (giving the alternative reading)
status: open                             # required: open | true | false | independent (RULES §1: settled by any
                                         # published proof, whether or not verified in Lean)
proof:                                   # required when status != open; omitted on open entries
  citation: null                         # published proof settling the entry (author, work, location)
  year: null                             # year of that proof
  note: null
lean:                                    # required
  statement: OldestOpen.Nicomachus.AllPerfectEven   # Lean declaration of the Prop, or null
  resolution: null                       # Lean theorem proving the statement (true) or its negation (false), or null
  fidelity: unchecked                    # unchecked | passed | failed (docs/RULES.md §6)
  reading: edited                        # required: textual basis of the Lean formalization:
                                         #   as-written  the witness's own text, errors included
                                         #   restored    witness text with damaged signs restored by an editor
                                         #   edited      critical edition text (for manuscript traditions)
error:                                   # error metadata; required when status is false
  suspected: false                       # true if believed false but not yet disproved (allowed on open entries)
  kind: computation                      # copying | computation | conceptual | notation | unknown
                                         #   notation: place-value or numeral slip (e.g., shifted sexagesimal digit)
  origin: unknown                        # composition (author) | transmission (copyist) | edition (modern editor) | unknown
  propagated: null                       # true if later steps use the wrong value (evidence of an original error);
                                         # false if later steps use the correct value; null if not applicable
  expected: null                         # expected correct value or wording
  note: null
other_formalizations: []                 # e.g., Isabelle or Rocq/Coq proofs (recorded for reference only)
notes: |
  ...
```

## Validation rules

`npm run validate` enforces the following invariants:

- Any `status` other than `open` requires `proof.citation`. An `open` entry must not have a `proof` block.
- `lean.resolution` requires `lean.statement` and a `status` of `true` or `false`. It is rejected on `independent` entries until Lean independence checks are implemented (`docs/RULES.md` §5).
- `source.text`, when present, must reference an existing catalog ID.
- `source.attribution` is required. Any grade other than `unchecked` requires both `source.original` and `source.translation`. A `contested` grade also requires `source.attribution_note` explaining the alternative reading.
- Open entries graded `word-for-word`, `plain-meaning`, or `contested` are eligible for the headline and "Next in line." Contested entries are clearly marked, and "Next in line" shows the next open entry at each stricter tier.
- `lean.reading` is required. Whenever `source.emendation` is set, `lean.reading` must be `as-written` so that the source text—not the editor's correction—is formalized.
- `error` is required whenever `status` is `false`. On an `open` entry it is permitted only with `suspected: true`, and it is forbidden on `true` entries.
