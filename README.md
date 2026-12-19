# Oldest Open

A site tracking **the oldest documented unsolved mathematical problem or claim**—neither proved true, disproved, nor
shown to be independent. The survey lists every problem and claim in every known mathematical text up to Nicomachus
(c. 100 CE), using Lean to verify the project's work: open problems are formalized in Lean, and older settled claims
are proved or disproved in Lean over time. See [`docs/RULES.md`](docs/RULES.md) for the full rules.

The provisional headline holds Nicomachus of Gerasa's two problems (c. 100 CE): whether every perfect number is even,
and whether there are infinitely many perfect numbers. Both are quoted from his Greek and graded under the attribution
rules (RULES §2). If both are settled, the next known backups are Ibn al-Khawwām's problems 26 and 27 (1277, graded
contested) and Goldbach's conjecture (Euler's letter of 1742, the next entry in plain meaning and word for word). The
period between Nicomachus and 1742 has only been searched briefly.

## Where it stands (December 2026)

- **Catalog:** 1,119 source texts cataloged.
- **Listing:** Every obtainable text has been read and its problems, claims, and tables extracted: 11,218 entries
  across 685 source texts, plus 3 later backup entries (11,221 in all). No entry older than Nicomachus is open.
- **Lean:** 9,874 entries are verified in Lean (8,931 proved true, 943 disproved); another 673 have Lean statements
  awaiting proof, and 669 could not be formalized in Lean.
- **Verification depth:** The headline entries and two trial texts (BM 13901 and *Elements* Book I) were independently
  graded against the original wording; the remaining entries come from a single reading (`attribution: unchecked`).
  Roughly 2,200 entries also have an independent second Lean formalization proved equivalent to the first
  (`lean.fidelity: passed`).
- **Not read:** Texts that are lost, unpublished, unavailable, or illegible in scans (recorded in the catalog and each
  `corpus/<slice>/<id>/SOURCE.yaml`).

Live at **https://oldestopenmathproblem.com**.

## Layout

| Path | What |
|---|---|
| `docs/RULES.md` | the definitions: what counts as open, attribution, dating, when an entry is settled, the Lean checks |
| `docs/SCHEMA.md` | the YAML formats |
| `docs/attribution-audits.md` | attribution checks against the original texts, with sources and verdicts |
| `catalog/<slice>/*.yaml` | every known source text up to c. 100 CE: published, known unpublished, and known lost |
| `schools.yaml` | mathematical schools and traditions across three eras (rendered on `/schools`) |
| `problems/*.yaml` | the headline, backup and trial entries, each linked to a source and a Lean statement |
| `problems/listed/<text-id>/*.yaml` | the entries listed from the whole corpus, one folder per source text |
| `corpus/<slice>/<id>/` | the original-language texts, where copying is allowed, each with a `SOURCE.yaml` (docs/CORPUS.md) |
| `lean/` | Lean 4 + Mathlib: formal statements and proofs (built on the Colab workers). `Calc/` checks the arithmetic the texts state, `Listed/` holds the claims, `Fidelity/` the independent second statements and the proofs that they agree |
| `colab/` | the five Colab Lean workers: `colab/fleet.sh status / setup / build / lean` |
| `scripts/` | `validate`, `stats`, `build` (site), `audit-lean`, `corpus` (check, stats, lookup, import), `fetch-cdli`, `oracc-extract` |
| `site/` | stylesheet, favicon, robots.txt; pages are generated into `_site/` |
| `wrangler.toml` | Cloudflare deployment of `_site/` |

## Commands

```sh
npm install
npm run validate        # check catalog/ and problems/ against docs/SCHEMA.md
npm run stats           # scope report for the catalog
npm run build           # generate _site/ (open _site/index.html, or npm run serve)
npm run audit:lean      # Lean audit on a Colab worker: statements exist, proofs check, standard axioms only
npm run corpus:check    # check corpus/ against docs/CORPUS.md (npm run corpus:stats for progress)
colab/fleet.sh status   # the Colab Lean workers
npm run deploy          # validate, build and publish _site/ to Cloudflare
```

## Deploying

The site is static. `npm run deploy` validates the data, builds `_site/`, and uploads it with Wrangler (pinned in
`package.json`) to Cloudflare Workers static assets. `wrangler.toml` attaches `oldestopenmathproblem.com` and
`www.oldestopenmathproblem.com`. No Worker script runs, so every request is a free static-asset request. The first
deploy on a machine needs `npx wrangler login`. Deploys are manual; nothing publishes on push.

## License

The project's original work (scripts, Lean code, catalog, and entries) is licensed under the Apache License 2.0; see
[`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). Source texts stored under `corpus/` are third-party editions and
transcriptions and keep their own licenses, recorded for each file in its `SOURCE.yaml`. Quotations and translations
from editions still under copyright are omitted from the entries.
