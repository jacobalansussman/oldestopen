-- Root of the OldestOpen Lean library. Every module with a statement or proof referenced from problems/ is
-- imported here, so `lake build` checks all of them.
import OldestOpen.Nicomachus
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII
import OldestOpen.Archimedes.QuadratureParabola
import OldestOpen.BM13901
import OldestOpen.Listed
-- Arithmetic stated in the listed texts (generated; one module per text).
import OldestOpen.Calc
-- Fidelity checks (docs/RULES.md §6): independent second formalizations, proved equivalent to the statements above.
import OldestOpen.Fidelity.Nicomachus
import OldestOpen.Fidelity.EuclidBookI
import OldestOpen.Fidelity.EuclidBookII
import OldestOpen.Fidelity.BM13901
import OldestOpen.Fidelity.Listed
