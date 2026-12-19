# Corpus format

`corpus/` stores original-language source texts for the works listed in `catalog/`. Each catalog entry has a matching folder at `corpus/<slice>/<catalog-id>/` containing:

- any text files whose licenses permit redistribution (see **What may be committed** below); and
- `SOURCE.yaml`, which documents each file's origin, coverage, and license, as well as any files kept outside git in external storage (**the store**) and editions that can only be linked.

## Tools

- `npm run corpus:check` — validates every folder and `SOURCE.yaml`.
- `node scripts/corpus.mjs check <id> --fill` — computes and fills in `sha256` and `bytes` after adding or updating files.
- `npm run corpus:stats` — prints collection progress by region.
- `npm run corpus:audit` — inspects file contents to flag mismatches: wrong script for the stated language, English prose labeled as original text, stray HTML, empty or truncated files, cross-entry duplicates, and public-domain claims for post-1930 editions.

## External storage (the store)

Bulk materials that do not belong in git—such as page scans, raw corpus mirrors, and local-only research copies—live in an external directory configured via `$OLDESTOPEN_STORE` (defaulting in `scripts/corpus.mjs` to `/Volumes/PaperLabResearch/oldestopen`). Its subdirectories are:

| Directory | Contents |
|---|---|
| `mirror/` | Full open-corpus downloads cached once: Perseus `canonical-greekLit` and `canonical-latinLit`, Open Greek and Latin `First1KGreek`, ORACC project archives, and the 2022 CDLI dump (`mirror/cts-index.tsv` indexes all Greek and Latin works). |
| `raw/` | Per-text downloads as fetched (`raw/cdli/` via `scripts/fetch-cdli.mjs` and `raw/oracc/` via `scripts/oracc-extract.mjs`, each with an `index.json`). |
| `scans/` | Page images and PDFs of public-domain editions, organized under `scans/<slice>/<catalog-id>/`. |
| `local-only/` | Freely and legitimately downloadable material whose license prohibits redistribution (for example, copyrighted open-access articles). Never copied into git. |

`SOURCE.yaml` records the SHA-256 hash and origin URL of every store file it references so the store can be reproduced.

## What may be committed

Every file committed under `corpus/` must carry one of the following `license_class` values:

| Class | Meaning |
|---|---|
| `pd` | Public domain in the United States: published before 1931, a US work from 1931–1963 whose copyright was not renewed, or a US federal government work. |
| `cc0`, `cc-by`, `cc-by-sa` | Permissive open licenses. |
| `cc-by-nc`, `cc-by-nc-sa`, `cc-by-nd`, `cc-by-nc-nd` | Permitted for non-commercial use; `-nd` files must be kept verbatim. |
| `permissive-terms` | Host terms explicitly permit copying with attribution (e.g., CDLI: "may be freely copied, aggregated and re-used… with reference to CDLI"); requires `license_url`. |

All other materials are classified as `restricted` or `unknown` and are either placed in `local-only/` outside git or cited via `links:`.

Passages from ancient works may not be copied out of modern copyrighted critical editions: while the underlying ancient work is out of copyright, a modern editor's textual reconstruction, punctuation, and apparatus are protected.

## `SOURCE.yaml`

```yaml
id: plimpton-322                 # must match folder name and catalog ID
status: collected                # see status table below
summary: >-                      # one or two sentences describing what is stored and what is missing
  ORACC DCCMT transliteration of the whole tablet (CC0). CDLI has no transliteration.
files:                           # every file in this folder except SOURCE.yaml
  - path: P254790.oracc-dccmt.txt
    content: transliteration     # text | transliteration | translation | testimonium
    language: Old Babylonian Akkadian
    script: cuneiform, in Latin transliteration (ORACC conventions)
    coverage: complete           # complete | partial (partial requires coverage_note)
    coverage_note: null
    edition: E. Robson, ORACC DCCMT, after Neugebauer and Sachs, MCT (1945) text A
    edition_year: null
    source_url: https://oracc.museum.upenn.edu/dccmt/P254790
    license: This data is released under the CC0 license      # verbatim from source
    license_class: cc0
    license_url: https://creativecommons.org/publicdomain/zero/1.0/
    retrieved: 2026-12-13
    derived_from: mirror/oracc/_x/dccmt/dccmt/corpusjson/P254790.json   # store path or source URL
    sha256: ...                  # populated by --fill
    bytes: 1242
store:                           # files kept in external storage (same schema as files:, paths relative to store root)
  - path: scans/greek-hellenistic/euclid-elements/heiberg-1883-vol1.pdf
    content: scan                # scan | images | raw | text | transliteration | translation
    ...
links:                           # editions or digital texts cited but not stored
  - citation: "Neugebauer, O. and Sachs, A. Mathematical Cuneiform Texts. New Haven, 1945, text A."
    url: null
    content: edition+translation
    license: copyright (US publication 1945; renewal not checked)
    reason: copyright            # copyright | terms | not-digitized | access-restricted | too-large | duplicate | other
notes: |
  Variant numbering, standard edition notes, known errors in the digital text, etc.
checked: false                   # set to true only by the verification pass, never by the collector
```

**Valid values for `content`:**

- `text`: edited text in its original language and script (Greek, Latin, Chinese, Sanskrit, Hebrew, Arabic, etc.).
- `transliteration`: Latin-script transliteration for scripts not normally typeset (cuneiform, hieratic, hieroglyphic, Linear B, etc.).
- `translation`: translation (committed only if public domain or openly licensed).
- `testimonium`: original-language passage from a later author reporting on a lost work.
- `scan`, `images`, `raw`: external store only.

**Valid values for `status`:**

| Status | Meaning |
|---|---|
| `collected` | Complete published text is stored (at least one file with `coverage: complete`). |
| `partial` | Part of the text is stored (e.g., some tablets of a group or selected books of a treatise). |
| `testimonia` | The work itself is lost, and original-language testimonia are stored. |
| `scan-only` | Only page scans of a public-domain edition are in the store; no machine-readable text yet. |
| `link-only` | A digital original-language text exists online, but its license prohibits redistribution. |
| `not-digitized` | Published only in print, with no usable digital text or scan available. |
| `no-text` | Nothing exists to collect (lost without testimonia, or unpublished). |

## Conventions

- **Passages and excerpts:** For a `passage` entry (such as a few lines in Plato), store only the relevant passage with a few lines of context, name the file after its locus, and record the full-text origin in `derived_from`.
- **Formats:** Preserve standard scholarly formats (TEI XML, C-ATF) using `<name>.<format>`. Convert HTML sources to UTF-8 plain text while preserving section numbering, and never alter the words of the source text.
