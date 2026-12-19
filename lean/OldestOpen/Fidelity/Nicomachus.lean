import OldestOpen.Nicomachus
import OldestOpen.Fidelity.NicomachusBlind

/-!
# Fidelity check for the Nicomachus entries (docs/RULES.md §6)

`OldestOpen.Nicomachus.Blind` (in `NicomachusBlind.lean`) restates the two claims of *Introduction to Arithmetic*
I.16 from the Greek alone, without sight of the statements in `OldestOpen/Nicomachus.lean`. It defines a perfect
number from Nicomachus's own words (a number equal to the sum of its parts) instead of using Mathlib's `Nat.Perfect`.
This file proves that the two pairs of statements are equivalent. Each proof turns one statement into the other; no
statement is proved or refuted.
-/

namespace OldestOpen.Nicomachus

/-- Nicomachus's "parts" of `n` (the numbers below `n` that measure it) are Mathlib's proper divisors. -/
theorem Blind.parts_eq (n : ℕ) : Blind.parts n = n.properDivisors := by
  ext d
  simp only [Blind.parts, Finset.mem_filter, Finset.mem_Ico, Nat.mem_properDivisors]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩
    refine ⟨⟨?_, h2⟩, h3⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have := Nat.eq_zero_of_zero_dvd h3
      omega
    · exact hd

/-- "Equal to the sum of its own parts" is `Nat.Perfect`. -/
theorem Blind.isPerfect_iff (n : ℕ) : Blind.IsPerfect n ↔ n.Perfect := by
  unfold Blind.IsPerfect Nat.Perfect
  rw [Blind.parts_eq]
  exact and_comm

theorem AllPerfectEven_equiv : AllPerfectEven ↔ Blind.AllPerfectEven := by
  unfold AllPerfectEven Blind.AllPerfectEven
  exact forall_congr' fun n => imp_congr_left (Blind.isPerfect_iff n).symm

theorem InfinitelyManyPerfect_equiv : InfinitelyManyPerfect ↔ Blind.InfinitelyManyPerfect := by
  unfold InfinitelyManyPerfect Blind.InfinitelyManyPerfect
  have h : {n : ℕ | n.Perfect} = {n : ℕ | Blind.IsPerfect n} := by
    ext n
    exact (Blind.isPerfect_iff n).symm
  rw [h]

end OldestOpen.Nicomachus
