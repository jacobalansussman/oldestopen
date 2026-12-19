# `lean/`

Lean 4 + Mathlib project (versions pinned in `lean-toolchain` and `lake-manifest.json`) containing the formal statements and proofs referenced from `problems/`. In this repository's workflow, full builds are typically offloaded to remote Colab workers rather than run locally; see [`colab/README.md`](../colab/README.md) (or run `lake build` directly on any machine with enough RAM and disk space for Mathlib).

- `OldestOpen/<Source>.lean`: top-level statements (as `def ... : Prop`) and the theorems that resolve them.
- `OldestOpen/Calc/`, `OldestOpen/Listed/`, and `OldestOpen/Fidelity/`: arithmetic checks, extracted claims, and independent second formalizations with equivalence proofs.
- `OldestOpen.lean`: root module importing every file so that `lake build` type-checks the entire project.
- `npm run audit:lean`: verifies that every entry's statement and resolution declarations exist and depend only on standard axioms (`docs/RULES.md` §5).
