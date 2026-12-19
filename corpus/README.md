# `corpus/`

Original-language source texts corresponding to entries in `catalog/`. Each cataloged work has a matching folder at `corpus/<slice>/<catalog-id>/` containing its redistributable text files and a `SOURCE.yaml` file that records the edition, license, coverage, and origin of each file.

Texts are committed here only when their license permits redistribution (`docs/RULES.md` §7). Copyrighted editions are cited and linked in `SOURCE.yaml`, and bulk artifacts such as page scans live in external storage outside git.

See [`docs/CORPUS.md`](../docs/CORPUS.md) for the specification. Validate all folders with `npm run corpus:check`, and view collection progress with `npm run corpus:stats`.
