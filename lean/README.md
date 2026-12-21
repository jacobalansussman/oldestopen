# `lean/`

Lean 4 + Mathlib project (versions pinned in `lean-toolchain` and `lake-manifest.json`, `leanprover/lean4:v4.37.0-rc2`) containing the formal statements and proofs referenced from `problems/`. In this repository's workflow, full builds are typically offloaded to remote Colab workers rather than run locally; see [`colab/README.md`](../colab/README.md) (or run `lake build` directly on any machine with enough RAM and disk space for Mathlib).

- `OldestOpen/<Source>.lean`: top-level statements (as `def ... : Prop`) and the theorems that resolve them for the pre-120 CE survey.
- `OldestOpen/Calc/`, `OldestOpen/Listed/`, and `OldestOpen/Fidelity/`: arithmetic checks, extracted claims, and independent second formalizations with equivalence proofs (pre-120 CE).
- `OldestOpen.lean`: root module importing every pre-120 CE file.
- `OldestOpen1277/` and `OldestOpen1277.lean`: 24 Lean 4 modules formalizing and proving/disproving 895 settled claims and the open amicable-number backups from the completed 120–1277 CE survey (zero `sorry`, zero `native_decide`, standard axioms only).
- `npm run audit:lean`: verifies that every entry's statement and resolution declarations exist across `OldestOpen` and `OldestOpen1277` and depend only on standard axioms (`docs/RULES.md` §5).

The separate Lean 4 formalization settling Ibn al-Khawwām's Problems 26 and 27 (1277 CE) via weak BSD lives in <https://github.com/jacobalansussman/al-khawwam-lean> (with standalone Lean `v4.37.1` conditional-reduction core in <https://github.com/jacobalansussman/al-khawwam-palomar>).
