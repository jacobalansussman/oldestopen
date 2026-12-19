# Corpus format

`corpus/` holds the texts themselves, in their original languages, for the entries in `catalog/`. Each catalog
entry gets one folder, `corpus/<slice>/<catalog-id>/`, with the same slice as its catalog file. The folder holds:

- the text files that may be committed (see **What may be committed**), and
- `SOURCE.yaml`, which records where every file came from, what it covers, and under which licence. It also lists
  the files kept outside git in the **store**, and the editions that could only be linked.

`npm run corpus:check` validates every folder. `node scripts/corpus.mjs check <id> --fill` fills in `sha256` and
`bytes` after you add or change a file. `npm run corpus:stats` counts collection status per region.
`npm run corpus:audit` opens every file and flags content that does not match its record: the wrong script for the
language, English prose labelled as original text, leftover HTML, empty or cut-off files, duplicates across entries,
and public-domain claims for editions from 1931 on.

## The store

Bulk material that does not belong in git lives in the **store**. By default the store is
`/Volumes/PaperLabResearch/oldestopen`; set `$OLDESTOPEN_STORE` to change it. The store holds:

| folder | contents |
|---|---|
| `mirror/` | whole open corpora, downloaded once: Perseus `canonical-greekLit` and `canonical-latinLit`, OGL `First1KGreek`, ORACC project zips, the 2022 CDLI dump. `mirror/cts-index.tsv` lists every Greek and Latin work in them. |
| `raw/` | per-text downloads as fetched. `raw/cdli/` comes from `scripts/fetch-cdli.mjs` and `raw/oracc/` from `scripts/oracc-extract.mjs`; each has an `index.json`. |
| `scans/` | page images and PDFs of public-domain editions, in `scans/<slice>/<catalog-id>/`. |
| `local-only/` | material that was freely and legitimately downloadable, but whose licence does not allow it to be passed on, for example open-access articles that remain under copyright. It is never copied into the repo. |

`SOURCE.yaml` records the sha256 and origin URL of every store file it uses, so the store can be rebuilt.

## What may be committed

Files in the repo must have one of these `license_class` values:

| class | meaning |
|---|---|
| `pd` | the edition is in the public domain in the US: published before 1931, a US work published 1931-1963 whose copyright was not renewed, or a US government work |
| `cc0`, `cc-by`, `cc-by-sa` | open licences |
| `cc-by-nc`, `cc-by-nc-sa`, `cc-by-nd`, `cc-by-nc-nd` | allowed because the project is non-commercial; `-nd` files must be stored verbatim |
| `permissive-terms` | the host's terms allow copying with credit (for example CDLI: "may be freely copied, aggregated and re-used ... with reference to CDLI"); `license_url` is required |

Anything else is `restricted` or `unknown`. Such material goes only to `local-only/` in the store, or is linked.

Copying a passage of an ancient text out of a modern copyrighted edition is not allowed, even though the ancient text
itself is not copyrighted. The edition's reconstruction, punctuation and apparatus are the editor's work.

## SOURCE.yaml

```yaml
id: plimpton-322                 # = folder name = catalog id
status: collected                # see the table below
summary: >-                      # one or two sentences: what is stored, and what is missing
  ORACC DCCMT transliteration of the whole tablet (CC0). CDLI has no transliteration.
files:                           # every file in this folder, except SOURCE.yaml
  - path: P254790.oracc-dccmt.txt
    content: transliteration     # text | transliteration | translation | testimonium
    language: Old Babylonian Akkadian
    script: cuneiform, in Latin transliteration (ORACC conventions)
    coverage: complete           # complete | partial; partial needs coverage_note
    coverage_note: null
    edition: E. Robson, ORACC DCCMT, after Neugebauer and Sachs, MCT (1945) text A
    edition_year: null
    source_url: https://oracc.museum.upenn.edu/dccmt/P254790
    license: This data is released under the CC0 license      # as the source states it
    license_class: cc0
    license_url: https://creativecommons.org/publicdomain/zero/1.0/
    retrieved: 2026-12-13
    derived_from: mirror/oracc/_x/dccmt/dccmt/corpusjson/P254790.json   # store path or URL of what was converted
    sha256: ...                  # filled by --fill
    bytes: 1242
store:                           # files in the store, same keys as files:, path relative to the store root
  - path: scans/greek-hellenistic/euclid-elements/heiberg-1883-vol1.pdf
    content: scan                # scan | images | raw | text | transliteration | translation
    ...
links:                           # editions or digital texts not stored
  - citation: "Neugebauer, O. and Sachs, A. Mathematical Cuneiform Texts. New Haven, 1945, text A."
    url: null
    content: edition+translation
    license: copyright (US publication 1945; renewal not checked)
    reason: copyright            # copyright | terms | not-digitized | access-restricted | too-large | duplicate | other
notes: |
  Anything a later reader needs: variant numbering, which edition is standard, known errors in the digital text.
checked: false                   # set to true by the verification pass (agents), never by the collector
```

**`content`** takes these values:

- `text`: the edited text in its original language and script, such as Greek, Latin, Chinese, Sanskrit or Hebrew.
- `transliteration`: a rendering in Latin letters of a text whose script is not normally typeset, such as cuneiform,
  hieratic, hieroglyphic or Linear B.
- `translation`: a translation. Optional; it is stored only when it is public domain or openly licensed.
- `testimonium`: an original-language passage by a later author that reports on this work, for lost works.
- `scan`, `images` and `raw`: store only.

**`status`** says how much of the original-language text we have:

| status | meaning |
|---|---|
| `collected` | the whole published text is stored (at least one file with `coverage: complete`) |
| `partial` | some of it is stored, for example some tablets of a group or one book of a work |
| `testimonia` | the work is lost, and the original-language testimonia are stored |
| `scan-only` | only page images of a public-domain edition are stored (in the store); no machine-readable text yet |
| `link-only` | a digital original-language text exists, but its licence does not allow us to store it |
| `not-digitized` | the text is published only in print, with no digital text or usable scan |
| `no-text` | nothing to collect: lost without testimonia, or unpublished |

**Passages and excerpts.** For a `passage` entry, such as a few lines of Plato, store only the relevant passage, with
a few lines of context. Name the file after its locus, and give the full-text source in `derived_from`.

**Formats.** Keep the source's own format when it is a standard one (TEI XML, C-ATF), and name the file
`<what>.<format>`. Convert HTML pages to UTF-8 plain text, keeping the section numbering. Never change the
words of the text.
