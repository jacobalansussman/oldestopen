import Mathlib

/-!
# Nicomachus of Gerasa, *Introduction to Arithmetic* (c. 100 CE)

Formal statements for the entries in `problems/` that come from this text. Statements only: an entry is resolved
when a theorem proving the statement (or its negation) is added and named in the entry's `lean.resolution`.
-/

namespace OldestOpen.Nicomachus

/-- Every perfect number is even (equivalently, there is no odd perfect number).
Entry: `problems/nicomachus-all-perfect-even.yaml`. -/
def AllPerfectEven : Prop :=
  ∀ n : ℕ, n.Perfect → Even n

/-- There are infinitely many perfect numbers.
Entry: `problems/nicomachus-infinitely-many-perfect.yaml`. -/
def InfinitelyManyPerfect : Prop :=
  {n : ℕ | n.Perfect}.Infinite

end OldestOpen.Nicomachus
