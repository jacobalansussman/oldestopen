# Oldest Open

A public catalog and website tracking **the oldest documented unsolved mathematical problem or claim**—neither proved true, disproved, nor shown to be independent. The project extracts every problem and claim from every known mathematical text up to Nicomachus of Gerasa (c. 100 CE), using Lean 4 to verify the work: open problems are formalized in Lean to make their statements unambiguous, and older settled claims are proved or disproved in Lean so that the record before the headline is machine-checked rather than taken on trust. See [`docs/RULES.md`](docs/RULES.md) for the full methodology.

The provisional headline consists of two problems from Nicomachus of Gerasa (c. 100 CE): whether every perfect number is even, and whether there are infinitely many perfect numbers. Both are quoted from the original Greek and graded under the attribution rules ([`docs/RULES.md`](docs/RULES.md) §2). If both are ever settled, the next known backups are Thābit ibn Qurra's claim about amicable numbers (c. 860–901, graded *contested*) and Goldbach's conjecture (Euler's letter of 1742, the next entry graded *plain meaning* or *word for word*). The remaining open entries between them are all graded *contested*: the three-prime amicable-number rule in Ibn Sīnā, al-Baghdādī, and Ibn Fallūs (11th–13th centuries), and Ibn Fallūs's statement that amicable numbers are generated "without end." Ibn al-Khawwām's problems 26 and 27 (1277), also graded *contested*, were open backups until December 2026; they are now recorded as settled, on a machine-checked proof that has not yet been peer-reviewed, and stay on the site crossed out ([`docs/attribution-audits.md`](docs/attribution-audits.md)). Our second survey covering 120–1277 CE is now completed across all obtainable digital sources, and a third survey covering 1278–1600 CE is under way (later centuries have only been searched briefly). Many print-only, manuscript-only, or copyrighted works could not be checked, so earlier open backups may still emerge.

## Current status (December 2026)

- **Catalog:** 1,119 source texts cataloged up to c. 100 CE.
- **Extracted entries:** Every obtainable text has been read and its problems, claims, and tables extracted—11,218 entries across 685 source texts, plus 8 later backup entries (11,226 in total; six of the eight are open and two were settled in December 2026). No entry older than Nicomachus is open.
- **Lean verification:** 9,874 settled entries are verified in Lean (8,931 proved true, 943 disproved); 8 entries are open; 673 settled entries have Lean statements awaiting proof; 669 could not be formalized in Lean; and 2 (Ibn al-Khawwām's problems) were settled with a Lean proof kept in a separate repository, github.com/jacobalansussman/al-khawwam-lean.
- **Verification depth:** The headline entries and two trial texts (BM 13901 and Euclid's *Elements*, Book I) were independently checked against the original wording; the remaining entries come from a single reading (`attribution: unchecked`). Roughly 2,200 entries also have an independent second Lean formalization proved equivalent to the first (`lean.fidelity: passed`).
- **Unread texts:** Texts that are lost, unpublished, unavailable, or illegible in scans are recorded in `catalog/` and in each `corpus/<slice>/<id>/SOURCE.yaml`.

Live site: **https://oldestopenmathproblem.com**

## Repository layout

| Path | Contents |
|---|---|
| `docs/RULES.md` | Project definitions and rules: what counts as open, attribution grading, dating, settlement criteria, and Lean checks |
| `docs/SCHEMA.md` | YAML schemas for catalog records and problem entries |
| `docs/attribution-audits.md` | Primary-source attribution audits, with citations and verdicts |
| `docs/CORPUS.md` | Corpus layout, licensing rules, and `SOURCE.yaml` specification |
| `catalog/<slice>/*.yaml` | Every known mathematical source text up to c. 100 CE (published, known unpublished, and known lost) |
| `schools.yaml` | Historical overview of mathematical traditions across three eras (rendered on `/schools`) |
| `problems/*.yaml` | Headline, backup, and trial entries, each linked to a source text and a Lean statement |
| `problems/listed/<text-id>/*.yaml` | Entries extracted from the full corpus, grouped one folder per source text |
| `corpus/<slice>/<id>/` | Original-language texts whose licenses allow redistribution, each accompanied by a `SOURCE.yaml` |
| `lean/` | Lean 4 + Mathlib formal statements and proofs: `Calc/` checks stated arithmetic, `Listed/` holds extracted claims, and `Fidelity/` holds independent second formalizations with equivalence proofs |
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
