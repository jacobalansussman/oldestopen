# lean/

Lean 4 + Mathlib project (pinned in `lean-toolchain` and `lake-manifest.json`) with the formal statements and proofs
referenced from `problems/`. Builds run on the Colab workers, not on the Mac: see `colab/README.md`.

- `OldestOpen/<Source>.lean`: statements (as `def ... : Prop`) and, once found, the theorems resolving them.
- `OldestOpen.lean` imports every module, so `lake build` checks everything.
- The audit (`npm run audit:lean`) checks each entry's statement/resolution names and their axioms
  (docs/RULES.md §5).
