# The Oldest Open Math Problem

A public catalog and website tracking **the oldest documented unsolved mathematical problem or claim**—neither proved true, disproved, nor shown to be independent. The **Oldest Open Math Problem project** runs systematic historical sweeps across global mathematical traditions and uses Lean 4 to machine-check the record: open problems are formalized in Lean to make their statements unambiguous, and older settled claims are proved or disproved in Lean rather than taken on trust. See [`docs/RULES.md`](docs/RULES.md) for the full methodology.

The provisional headline consists of two problems from Nicomachus of Gerasa (c. 100 CE): whether every perfect number is even, and whether there are infinitely many perfect numbers. Both are quoted from the original Greek and graded under the attribution rules ([`docs/RULES.md`](docs/RULES.md) §2). If both are ever settled, the next known backups are Thābit ibn Qurra's claim about amicable numbers (c. 860–901, graded *contested*) and Goldbach's conjecture (Euler's letter of 1742, the next entry graded *plain meaning* or *word for word*). The remaining open entries between them are all graded *contested*: the three-prime amicable-number rule in Ibn Sīnā, al-Baghdādī, and Ibn Fallūs (11th–13th centuries), and Ibn Fallūs's statement that amicable numbers are generated "without end." Ibn al-Khawwām's problems 26 and 27 (1277, graded *contested*) and Luca Pacioli's congruent number decision question (1494, graded *plain meaning*) are recorded as settled in December 2026 conditional on OpenAI's un-peer-reviewed weak BSD proof and stay on the site crossed out ([`docs/attribution-audits.md`](docs/attribution-audits.md); Ibn al-Khawwām paper at <https://hexagonmath.org/abs/2612.05289>, Lean repository at <https://github.com/jacobalansussman/al-khawwam-lean>; Pacioli paper at <https://hexagonmath.org/abs/2612.05753>, Lean repository at <https://github.com/jacobalansussman/pacioli-congruent-lean>).

### Survey scope and difference between sweeps

1. **Pre-120 CE survey (completed, exhaustive):** Catalogs every known mathematical source text up to Nicomachus of Gerasa (c. 100 CE)—including school exercises, administrative arithmetic, and calculation tables—and extracts every problem, claim, and stated computation.
2. **120–1277 CE survey (completed, substantive texts):** Covers mathematical treatises and problem collections across Arabic/Islamic, Greek/Byzantine, Indian, Chinese, Hebrew, Latin European, and Armenian traditions from Nicomachus through Ibn al-Khawwām (1277 CE), across all obtainable digital sources (focusing on substantive mathematical propositions and open-problem candidates rather than routine mercantile tables).
3. **1278–1600 CE survey (completed, substantive texts):** Extends the substantive-text sweep across all seven traditions from 1278 through 1600 CE across all obtainable digital sources. No additional still-open problems independent of Nicomachus or Thābit ibn Qurra were found in this period; the principal independent historical finding is that the general congruent number decision problem first appears explicitly in Luca Pacioli's *Summa de arithmetica* (1494, fols. 14v–15v) and is likewise settled conditional on OpenAI's December 2026 weak BSD proof ([`docs/attribution-audits.md`](docs/attribution-audits.md)). Centuries after 1600 CE have only been searched briefly. Across all post-120 CE sweeps, many print-only, manuscript-only, or copyrighted works could not be checked, so earlier open backups may still emerge.

## Current status (December 2026)

- **Catalog:** **2,109** source texts cataloged through 1600 CE (**1,119** up to c. 100 CE in `catalog/<slice>/`, **580** from 120–1277 CE in `catalog/survey-120-1277/`, and **410** from 1278–1600 CE in `catalog/survey-1278-1600/`).
- **Extracted entries:** **12,494** entries in total—**11,218** entries across 685 pre-120 CE source texts, **1,217** settled entries from the 120–1277 CE survey (`problems/survey-120-1277/`), **50** settled entries (`41` true, `9` false) from the 1278–1600 CE survey (`problems/survey-1278-1600/`), and **9** later backup entries (`6` open and `3` settled in December 2026, shown crossed out on the home page). **8** entries are currently open (the 2 Nicomachus headlines + 6 later backups); no entry older than Nicomachus is open.
- **Lean verification:** **10,769** settled entries are verified in Lean (**9,782** proved true, **987** disproved)—comprising **9,874** pre-120 CE entries in `lean/OldestOpen/` and **895** settled 120–1277 CE entries in `lean/OldestOpen1277/` (24 modules, zero `sorry`, standard axioms only). In addition, **8** open entries are formalized in Lean, **673** settled entries have Lean statements awaiting proof, and **1,044** settled entries have no Lean formalization in this repo (including the **2** Ibn al-Khawwām problems, whose Lean proof is kept in <https://github.com/jacobalansussman/al-khawwam-lean> and verified publicly on Prove2.me: `AlKhawwam.run26_correct` and `AlKhawwam.run27_correct`, and Pacioli's 1494 congruent number decision problem, whose standalone Lean 4 weak-BSD-only decision procedure is kept in <https://github.com/jacobalansussman/pacioli-congruent-lean>, described in <https://hexagonmath.org/abs/2612.05753>, and verified publicly on Prove2.me: `PacioliCongruent.pacioli_race_decides` and `PacioliCongruent.decidePacioli_iff`).
- **Verification depth:** The headline entries, the 120–1277 open backups, and two trial texts (BM 13901 and Euclid's *Elements*, Book I) were audited against primary sources; the remaining entries come from a single reading (`attribution: unchecked`). **2,168** pre-120 CE entries also have an independent second Lean formalization proved equivalent to the first (`lean.fidelity: passed`).
- **Unread texts & copyright:** Texts that are lost, unpublished, unavailable, print-only, or illegible in scans are recorded in `catalog/`. Quotations and translations from editions still under copyright are withheld from public entries.

Live site: **https://oldestopenmathproblem.com**

## Repository layout

| Path | Contents |
|---|---|
| `docs/RULES.md` | Project definitions and rules: what counts as open, attribution grading, dating, settlement criteria, and Lean checks |
| `docs/SCHEMA.md` | YAML schemas for catalog records and problem entries |
| `docs/attribution-audits.md` | Primary-source attribution audits, with citations and verdicts |
| `docs/CORPUS.md` | Corpus layout, licensing rules, and `SOURCE.yaml` specification |
| `catalog/<slice>/*.yaml` | Every known mathematical source text up to c. 100 CE (published, known unpublished, and known lost) |
| `catalog/survey-120-1277/*.yaml` | Substantive mathematical source texts cataloged in the completed 120–1277 CE survey (580 texts) |
| `catalog/survey-1278-1600/*.yaml` | Substantive mathematical source texts cataloged in the completed 1278–1600 CE survey (410 texts) |
| `schools.yaml` | Historical overview of mathematical traditions across eras (rendered on `/schools`) |
| `problems/*.yaml` | Headline, backup, and trial entries, each linked to a source text and a Lean statement |
| `problems/listed/<text-id>/*.yaml` | Entries extracted from the pre-120 CE corpus, grouped one folder per source text |
| `problems/survey-120-1277/*.yaml` | Copyright-flattened settled entries from the completed 120–1277 CE survey (1,217 entries) |
| `problems/survey-1278-1600/*.yaml` | Copyright-flattened settled entries from the completed 1278–1600 CE survey (50 entries) |
| `corpus/<slice>/<id>/` | Original-language texts whose licenses allow redistribution, each accompanied by a `SOURCE.yaml` |
| `lean/` | Lean 4 + Mathlib (`v4.37.0-rc2`) formal statements and proofs: `OldestOpen/` (`Calc/`, `Listed/`, `Fidelity/` for pre-120 CE) and `OldestOpen1277/` (24 modules for 120–1277 CE) |
| `colab/` | Helper scripts for running Lean builds on remote Colab workers (`colab/fleet.sh`) |
| `scripts/` | Build and verification tooling: `validate`, `stats`, `build`, `audit-lean`, `corpus`, `fetch-cdli`, and `oracc-extract` |
| `site/` | Static assets (stylesheet, favicon, `robots.txt`); generated HTML is written to `_site/` |
| `wrangler.toml` | Cloudflare Workers static-assets deployment configuration for `_site/` |

## Commands

```sh
npm install
npm run validate        # validate catalog/ and problems/ against docs/SCHEMA.md
npm run stats           # print a scope report for the catalog
npm run build           # generate _site/ (open _site/index.html, or run npm run serve)
npm run audit:lean      # run the Lean audit on a Colab worker (declarations, proofs, and standard axioms only)
npm run corpus:check    # validate corpus/ against docs/CORPUS.md (use corpus:stats for collection progress)
colab/fleet.sh status   # inspect the remote Colab Lean workers
npm run deploy          # validate, build, and publish _site/ to Cloudflare
```

## Deploying

The website is purely static. `npm run deploy` validates the data, builds `_site/`, and uploads it via Wrangler (pinned in `package.json`) to Cloudflare Workers static assets. `wrangler.toml` binds `oldestopenmathproblem.com` and `www.oldestopenmathproblem.com`. No Worker script executes at runtime, so every page load is served as a static asset. The first deployment on a new machine requires `npx wrangler login`. Deployments are manual; pushing to GitHub does not trigger a publish.

## License

The project's original work (scripts, Lean code, catalog records, problem entries, and documentation) is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Source texts under `corpus/` are third-party editions and transcriptions that retain their original licenses, recorded per file in each folder's `SOURCE.yaml`. Quotations and translations from editions still under copyright are withheld from the entries.
