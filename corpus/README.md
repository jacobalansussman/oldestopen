# corpus/

The texts themselves, in their original languages. There is one folder per catalog entry,
`corpus/<slice>/<catalog-id>/`, holding the text files and a `SOURCE.yaml` that records edition, licence, coverage
and origin for each one. Texts are stored only when copying is allowed (docs/RULES.md §7). Copyrighted editions are
linked in `SOURCE.yaml`, and bulk files such as scans live in the store outside git.

The format is in `docs/CORPUS.md`. Check it with `npm run corpus:check`, and see progress with
`npm run corpus:stats`.
