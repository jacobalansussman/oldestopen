# colab/: the Lean workers

Lean builds for this repo run on five Colab machines (CPU, High-RAM), never on the Mac: Mathlib's cache alone is
~7.5 GB.

1. **Bring the Colabs up:** double-click **Colab Up** on the Desktop (or run `~/misc/colab/colab-up`). It starts
   the five notebooks and wires the slot scripts `ssh.sh` … `ssh5.sh` in
   `~/misc/fft/verify/checks/wht43/colab-run` (override with `COLAB_SLOT_DIR`).
2. **Make them Lean workers:** `colab/fleet.sh setup`. This pushes `lean/` and runs `setup.sh` on each one (elan,
   the pinned toolchain, Mathlib's cache, `lake build`). It is idempotent, and each worker writes
   `/content/oldestopen/READY` when done.
3. **Use them:**
   - `colab/fleet.sh status`: cores, RAM, load, READY, and the last log line for each worker
   - `colab/fleet.sh lean OldestOpen/Foo.lean`: syncs `lean/` to the least-loaded READY worker and checks one file
   - `colab/fleet.sh build [n]`: syncs and runs `lake build`
   - `colab/fleet.sh sh <n> '<command>'`: any command in the worker's `lean/`
   - `npm run audit:lean`: the axiom/statement audit (docs/RULES.md §5), run on a worker

Colab runtimes are temporary. After one is recycled, run Colab Up and then `colab/fleet.sh setup` again.
