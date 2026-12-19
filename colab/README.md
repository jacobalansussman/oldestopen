# `colab/`: Remote Lean workers

Because Mathlib's build cache alone is roughly 7.5 GB, the maintainers run Lean builds for this repository on a pool of five high-RAM CPU Google Colab runtimes rather than on a laptop. Anyone with sufficient disk space and memory can instead run `lake build` locally inside `lean/`.

The helper script `colab/fleet.sh` drives up to five SSH-accessible Colab runtimes via slot scripts (`ssh.sh`, `ssh2.sh`, …, `ssh5.sh`) in `$COLAB_SLOT_DIR`:

1. **Provision workers:** Start the Colab runtimes and expose SSH wrapper scripts in `$COLAB_SLOT_DIR`.
2. **Initialize Lean on each worker:** Run `colab/fleet.sh setup`. This uploads `lean/` and runs `colab/setup.sh` on every reachable worker (installing `elan`, the pinned Lean toolchain, Mathlib's cache, and running `lake build`). Setup is idempotent and writes `/content/oldestopen/READY` when complete.
3. **Run builds and checks:**
   - `colab/fleet.sh status` — report CPU cores, RAM, load, readiness, and latest setup log line for each worker.
   - `colab/fleet.sh lean OldestOpen/Foo.lean` — sync `lean/` to the least-loaded ready worker and type-check a single file.
   - `colab/fleet.sh build [n]` — sync `lean/` and run `lake build`.
   - `colab/fleet.sh sh <n> '<command>'` — run an arbitrary command inside `lean/` on worker `n`.
   - `npm run audit:lean` — run the declaration and axiom audit (`docs/RULES.md` §5) on a ready worker.

Because Colab runtimes are ephemeral, re-run `colab/fleet.sh setup` whenever a runtime is recycled.
