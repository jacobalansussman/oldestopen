import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Listed claims, unit r3u16, half b (Eratosthenes: Platonicus, the sieve, Cleomedes on the measurement)

Conventions:
* The sieve (Nicomachus I.13, Iamblichus In Nic.): the row of odd numbers from 3 is `Hb.row i = 2 i + 3`
  (`i = 0, 1, 2, …`; the number at index `i` stands in place `i + 1`). The measurer at index `i` (the number
  `2 i + 3`) strikes, starting from itself and passing over `2 (i + 1)` terms each time, the numbers at the indices
  `i + j (2 i + 3)`, `j ≥ 1`: `Hb.marks i n`. This positional rule is the procedure the texts describe; that the
  struck numbers are exactly the multiples of the measurer is part of what is claimed.
* "Prime and incomposite" is `Nat.Prime`. The "parts besides the one named from itself" of `N` (Nicomachus'
  ἑτερώνυμα μόρια) are the parts `1/d` for the divisors `d` with `1 < d < N`: `Hb.properDivs N`.
* Plane geometry uses `OldestOpen.Euclid.Pt`. The length of an arc or a circle is its 1-dimensional Hausdorff
  measure; the ratio of an arc to its circle is the quotient of these measures. The arc standing on the angle
  `AOB` at the centre `O` is the set of points of the circle lying within that angle (`Hb.arc`).
-/

namespace OldestOpen.Listed.r3u16

open OldestOpen.Euclid
open EuclideanGeometry Real ComplexConjugate

namespace Hb

/-- The row of odd numbers from 3: the number at index `i`. -/
def row (i : ℕ) : ℕ := 2 * i + 3

/-- The measurer at index `i` strikes the number at index `n`: passing over `2 (i+1)` terms at a time. -/
def marks (i n : ℕ) : Prop := ∃ j, 1 ≤ j ∧ n = i + j * (2 * i + 3)

/-- The divisors `d` of `N` with `1 < d < N` (the parts other than the unit-part named from `N` itself). -/
def properDivs (N : ℕ) : Finset ℕ := (Nat.divisors N).filter (fun d => 1 < d ∧ d < N)

lemma row_struck (i j : ℕ) : row (i + j * (2 * i + 3)) = row i * (2 * j + 1) := by
  unfold row; ring

lemma marks_lt {i n : ℕ} (h : marks i n) : i < n := by
  obtain ⟨j, hj, rfl⟩ := h
  have : 0 < j * (2 * i + 3) := Nat.mul_pos (by omega) (by omega)
  omega

lemma marks_iff (i n : ℕ) (h : i < n) : row i ∣ row n ↔ marks i n := by
  constructor
  · intro hd
    have h1 : row n = row i + 2 * (n - i) := by simp only [row]; omega
    rw [h1] at hd
    have h2 : row i ∣ 2 * (n - i) := (Nat.dvd_add_right (dvd_refl _)).1 hd
    have hc : Nat.Coprime (row i) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; simp only [row]; omega
    obtain ⟨j, hj⟩ := hc.dvd_of_dvd_mul_left h2
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp at hj; omega
    · refine ⟨j, hj0, ?_⟩
      have e : n = i + (n - i) := by omega
      rw [e, hj]; simp only [row]; ring
  · rintro ⟨j, -, rfl⟩
    rw [row_struck]; exact dvd_mul_right _ _

lemma div_marks {d n : ℕ} (hd : d ∣ row n) (h1 : 1 < d) (h2 : d < row n) :
    ∃ i, d = row i ∧ marks i n := by
  have hodd : d % 2 = 1 := by
    by_contra hc
    have h2d : 2 ∣ d := by omega
    have := dvd_trans h2d hd
    simp only [row] at this; omega
  have hd' : d = row ((d - 3) / 2) := by simp only [row]; omega
  have hlt : (d - 3) / 2 < n := by simp only [row] at h2; omega
  refine ⟨(d - 3) / 2, hd', (marks_iff _ _ hlt).1 ?_⟩
  rw [← hd']; exact hd

lemma not_prime_of_marks {i n : ℕ} (h : marks i n) : ¬ Nat.Prime (row n) := by
  obtain ⟨j, hj, rfl⟩ := h
  rw [row_struck]
  intro hp
  rcases Nat.prime_mul_iff.1 hp with ⟨-, h⟩ | ⟨-, h⟩
  · omega
  · simp only [row] at h; omega

lemma prime_of_unmarked {n : ℕ} (h : ∀ i, ¬ marks i n) : Nat.Prime (row n) := by
  rw [Nat.prime_def_lt]
  refine ⟨by simp only [row]; omega, fun m hm hmd => ?_⟩
  by_contra h1
  have hm0 : m ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hmd; simp [row] at hmd
  obtain ⟨i, -, hi⟩ := div_marks hmd (by omega) hm
  exact h i hi

lemma mem_pd {i n : ℕ} (h : marks i n) : row i ∈ properDivs (row n) := by
  obtain ⟨j, hj, rfl⟩ := h
  simp only [properDivs, Finset.mem_filter, Nat.mem_divisors]
  rw [row_struck]
  have : 3 ≤ row i := by simp only [row]; omega
  refine ⟨⟨dvd_mul_right _ _, Nat.mul_ne_zero (by omega) (by omega)⟩, by omega, ?_⟩
  nlinarith

end Hb

open Hb

/-- **`eratosthenes-platonicus-ratio-interval`** (Theon, Expos. 81.17–82.5 Hiller). "Eratosthenes in the
Platonicus says that interval and ratio are not the same … ratio arises both in different and in equal terms,
interval only in different ones … for the half to the double and the double to the half have not the same ratio,
but the same interval." Only the clause about ratio is mathematics that has one meaning; the text gives "interval"
no definition. Stated: for every positive magnitude `x`, the ratio of its half to its double differs from the
ratio of its double to its half. -/
def c28 : Prop := ∀ x : ℝ, 0 < x → (x / 2) / (2 * x) ≠ (2 * x) / (x / 2)

theorem c28_true : c28 := by
  intro x hx h
  have h1 : (x / 2) / (2 * x) = 1 / 4 := by field_simp; ring
  have h2 : (2 * x) / (x / 2) = 4 := by field_simp; ring
  rw [h1, h2] at h; norm_num at h

/-- **`eratosthenes-platonicus-generation`** (Theon, Expos. 83.14–84.6 Hiller). "The unit multiplied by itself
generates nothing, as the other numbers do, for once one is one; but by addition it grows without limit. … The
ratio of equals does not grow when compounded: when several equals are set in a row, the ratio of the extremes
remains equality." The flowing of the point into a line, the line into a surface and the surface into a body is a
description, not a claim. Stated: `1 · 1 = 1`, while every other number `n ≥ 2`
multiplied by itself grows (`n < n · n`, "as the other numbers do", R10); the sums of units exceed every number;
and for any row of equal positive magnitudes the compounded ratio of consecutive terms is the ratio of equality. -/
def c29 : Prop :=
  (1 : ℕ) * 1 = 1 ∧ (∀ n : ℕ, 2 ≤ n → n < n * n) ∧
    (∀ N : ℕ, ∃ m : ℕ, N < ∑ _i ∈ Finset.range m, (1 : ℕ)) ∧
    ∀ (n : ℕ) (a : ℕ → ℝ), (∀ i, 0 < a i) → (∀ i, a i = a 0) →
      ∏ i ∈ Finset.range n, (a i / a (i + 1)) = 1

theorem c29_true : c29 := by
  refine ⟨rfl, fun n hn => by nlinarith, fun N => ⟨N + 1, by simp⟩, fun n a hpos heq => ?_⟩
  apply Finset.prod_eq_one
  intro i _
  rw [heq i, heq (i + 1)]
  exact div_self (hpos 0).ne'

/-- **`eratosthenes-sieve-s1`** (Nicomachus, Intr. Arith. I.13.2). "Their generation is called by Eratosthenes
the sieve, since we take the odd numbers mixed together and undistinguished and by this method of generation
separate them, as by an instrument or sieve, the prime and incomposite apart, the secondary and composite apart …
Set out all the odd numbers in order from 3 in as long a row as possible, and starting from the first see which
numbers each can measure." Stated: the sieve separates exactly the primes: a number of the row is prime if and
only if no measurer strikes it. -/
def c30 : Prop := ∀ n : ℕ, Nat.Prime (row n) ↔ ∀ i, ¬ marks i n

theorem c30_true : c30 := fun _ =>
  ⟨fun hp i hm => not_prime_of_marks hm hp, prime_of_unmarked⟩

/-- **`eratosthenes-sieve-s2`** (Nicomachus I.13.3). "I find that the first can measure those that pass over two
between, as far as we care to go, not at random: the one placed first, passing over two, it will measure by the
quantity of the first in the row, that is by its own, three times; the next, leaving two from that, by the
quantity of the second, five times; the next, again leaving two, by that of the third, seven times; the next by
that of the fourth, nine times; and so on without end." Stated (no "only", R4): the numbers at indices `3j`
(`j ≥ 1`), each passing over two from the one before, are measured by 3, the `j`-th by the quantity of the `j`-th
number of the row. -/
def c31 : Prop :=
  ∀ j, 1 ≤ j → row (3 * j) = row 0 * row (j - 1) ∧ 3 * (j + 1) = 3 * j + 3

theorem c31_true : c31 := fun j hj => by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [row, Nat.add_sub_cancel]; constructor <;> ring

/-- **`eratosthenes-sieve-s3`** (Nicomachus I.13.3). "Then, going on to the second, I see which it can measure,
and I find all those leaving four between: the first by the quantity of the first in the row, three times; the
second by that of the second, five times; the third by that of the third, seven times; and so on always." Stated (no "only", R4): the numbers at indices `1 + 5j`
(`j ≥ 1`), each passing over four from the one before, are measured by 5, the `j`-th by the quantity of the `j`-th
number of the row. -/
def c32 : Prop :=
  ∀ j, 1 ≤ j → row (1 + 5 * j) = row 1 * row (j - 1) ∧ 1 + 5 * (j + 1) = 1 + 5 * j + 5

theorem c32_true : c32 := fun j hj => by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [row, Nat.add_sub_cancel]; constructor <;> ring

/-- **`eratosthenes-sieve-s4`** (Nicomachus I.13.3). "Again from the top the third, 7, taking up the measuring,
will measure those leaving six between: the very first by the quantity of 3, the first placed; the second by that
of 5, for this is second in order; the third by that of 7, for this too has the third place in the row." Stated (no "only", R4): the numbers at indices `2 + 7j`
(`j ≥ 1`), each passing over six from the one before, are measured by 7, the `j`-th by the quantity of the `j`-th
number of the row. -/
def c33 : Prop :=
  ∀ j, 1 ≤ j → row (2 + 7 * j) = row 2 * row (j - 1) ∧ 2 + 7 * (j + 1) = 2 + 7 * j + 7

theorem c33_true : c33 := fun j hj => by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [row, Nat.add_sub_cancel]; constructor <;> ring

/-- **`eratosthenes-sieve-s5`** (Nicomachus I.13.4). "And in the same proportion it will go on for you throughout
unhindered, so that the measurers succeed one another in the order of their place in the row; how many they leave
between follows the orderly progression of the even numbers from 2 without end, that is the doubling of the place
in which the measurer stands; and how many times, the orderly progression of the odd numbers from 3." Stated (no "only", R4): the measurer in place `k` (the
number `row (k-1)`) strikes the terms at indices `(k-1) + (2k+1) j`; each struck term is `2k + 1` places after the
one before (passing over `2k`), and the `(j+1)`-th struck term is the measurer taken `2(j+1) + 1` times (the odd
numbers from 3). -/
def c34 : Prop :=
  ∀ k, 1 ≤ k → ∀ j, (k - 1) + (2 * k + 1) * (j + 1) = (k - 1) + (2 * k + 1) * j + 2 * k + 1 ∧
    row ((k - 1) + (2 * k + 1) * (j + 1)) = row (k - 1) * (2 * (j + 1) + 1)

theorem c34_true : c34 := by
  intro k hk j
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, row]
  constructor <;> ring

/-- **`eratosthenes-sieve-s6`** (Nicomachus I.13.4). "If you mark the numbers with signs, you will find that those
taking up the measuring never all measure the same one at once, sometimes not even two the same, and that not all
the numbers set out fall under some measure of them, but some escape being measured by any at all, some are
measured by one only, some by two or more." Stated: no number of the row after the first is struck
by every measurer before it; some number is struck by no two different measurers (R10); some number is struck by
none; some by exactly one; some by two different measurers. -/
def c35 : Prop :=
  (∀ n, 1 ≤ n → ∃ i, i < n ∧ ¬ marks i n) ∧
    (∃ n, ¬ ∃ i₁ i₂, i₁ ≠ i₂ ∧ marks i₁ n ∧ marks i₂ n) ∧ (∃ n, ∀ i, ¬ marks i n) ∧
    (∃ n i, marks i n ∧ ∀ i', marks i' n → i' = i) ∧
    (∃ n i₁ i₂, i₁ ≠ i₂ ∧ marks i₁ n ∧ marks i₂ n)

theorem c35_true : c35 := by
  have u3 : ∀ i, marks i 3 → i = 0 := fun i hm => by
    have hl := marks_lt hm
    have hd := (marks_iff _ _ hl).2 hm
    interval_cases i <;> simp only [row] at hd <;> omega
  refine ⟨fun n hn => ⟨n - 1, by omega, fun hm => ?_⟩,
    ⟨3, fun ⟨i₁, i₂, hne, h₁, h₂⟩ => hne ((u3 _ h₁).trans (u3 _ h₂).symm)⟩, ⟨4, fun i hm => ?_⟩,
    ⟨3, 0, ⟨1, le_rfl, rfl⟩, u3⟩, ⟨6, 0, 1, by decide, ⟨2, by norm_num, rfl⟩, ⟨1, le_rfl, rfl⟩⟩⟩
  · have hd := (marks_iff _ _ (marks_lt hm)).2 hm
    simp only [row] at hd
    rw [show 2 * n + 3 = (2 * (n - 1) + 3) + 2 by omega] at hd
    have h2 := (Nat.dvd_add_right (dvd_refl _)).1 hd
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  · have hl := marks_lt hm
    have hd := (marks_iff _ _ hl).2 hm
    interval_cases i <;> simp only [row] at hd <;> omega

/-- **`eratosthenes-sieve-s7`** (Nicomachus I.13.4). "Those not measured at all, but escaping this, are prime and
incomposite, sifted out as by a sieve." -/
def c36 : Prop := ∀ n, (∀ i, ¬ marks i n) → Nat.Prime (row n)

theorem c36_true : c36 := fun _ h => prime_of_unmarked h

/-- **`eratosthenes-sieve-s8`** (Nicomachus I.13.4). "Those measured by one only, by its own quantity, will have
only one part named otherwise besides the one named from themselves; those measured by one, but by the quantity of
another and not its own, or by two together, will have more parts named otherwise besides the one named from
themselves; these then will be secondary and composite." Stated: (a) a number struck by exactly one measurer and
equal to that measurer times itself has exactly one divisor strictly between 1 and itself; (b) a number struck by
one measurer by a quantity other than its own, or by two different measurers, has at least two; (c) every struck
number is not prime. -/
def c37 : Prop :=
  (∀ n i, marks i n → (∀ i', marks i' n → i' = i) → row n = row i * row i →
      (properDivs (row n)).card = 1) ∧
    (∀ n, ((∃ i, marks i n ∧ (∀ i', marks i' n → i' = i) ∧ row n ≠ row i * row i) ∨
        (∃ i₁ i₂, i₁ ≠ i₂ ∧ marks i₁ n ∧ marks i₂ n)) → 2 ≤ (properDivs (row n)).card) ∧
    (∀ n i, marks i n → ¬ Nat.Prime (row n))

theorem c37_true : c37 := by
  refine ⟨fun n i hm huniq _ => ?_, fun n h => ?_, fun n i hm => not_prime_of_marks hm⟩
  · have : properDivs (row n) = {row i} := by
      ext d
      simp only [properDivs, Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hd, -⟩, h1, h2⟩
        obtain ⟨k, rfl, hk⟩ := div_marks hd h1 h2
        rw [huniq k hk]
      · intro hdi
        rw [hdi]
        have := mem_pd hm
        simp only [properDivs, Finset.mem_filter, Nat.mem_divisors] at this
        exact this
    rw [this, Finset.card_singleton]
  · rcases h with ⟨i, hm, -, hne⟩ | ⟨i₁, i₂, hne, h₁, h₂⟩
    · have hpd := mem_pd hm
      obtain ⟨j, hj, rfl⟩ := hm
      have hs := row_struck i j
      have q_mem : 2 * j + 1 ∈ properDivs (row (i + j * (2 * i + 3))) := by
        simp only [properDivs, Finset.mem_filter, Nat.mem_divisors]
        rw [hs]
        have : 3 ≤ row i := by simp only [row]; omega
        refine ⟨⟨dvd_mul_left _ _, Nat.mul_ne_zero (by omega) (by omega)⟩, by omega, ?_⟩
        nlinarith
      have hneq : row i ≠ 2 * j + 1 := fun h => hne (by rw [hs, ← h])
      have hsub : ({row i, 2 * j + 1} : Finset ℕ) ⊆ properDivs (row (i + j * (2 * i + 3))) :=
        Finset.insert_subset_iff.2 ⟨hpd, Finset.singleton_subset_iff.2 q_mem⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hneq] at this
    · have hneq : row i₁ ≠ row i₂ := by simp only [row]; omega
      have hsub : ({row i₁, row i₂} : Finset ℕ) ⊆ properDivs (row n) :=
        Finset.insert_subset_iff.2 ⟨mem_pd h₁, Finset.singleton_subset_iff.2 (mem_pd h₂)⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hneq] at this

/-- **`eratosthenes-sieve-s9`** (Nicomachus I.13.5). "The third kind, common to both, secondary and composite in
itself but prime and incomposite to another, will be the numbers produced when some prime and incomposite number
measures by its own quantity, if one so produced is compared with another having the same generation: as 9 (it
came from 3 measuring by its own quantity, three times), compared with 25 (it came from 5 measuring by its own
quantity, five times), has no common measure but the unit." Stated: for two different prime numbers of the row,
their squares are prime to one another and each is composite; and 9 and 25 have greatest common measure 1. -/
def c38 : Prop :=
  (∀ i j, i ≠ j → Nat.Prime (row i) → Nat.Prime (row j) →
      Nat.Coprime (row i * row i) (row j * row j) ∧ ¬ Nat.Prime (row i * row i) ∧
        ¬ Nat.Prime (row j * row j)) ∧ Nat.gcd 9 25 = 1

theorem c38_true : c38 := by
  refine ⟨fun i j hij hi hj => ?_, by norm_num⟩
  have hne : row i ≠ row j := by simp only [row]; omega
  have h := (Nat.coprime_primes hi hj).2 hne
  have sq : ∀ k, ¬ Nat.Prime (row k * row k) := fun k hp => by
    rcases Nat.prime_mul_iff.1 hp with ⟨-, h⟩ | ⟨-, h⟩ <;> simp only [row] at h <;> omega
  exact ⟨Nat.coprime_mul_iff_left.2 ⟨Nat.coprime_mul_iff_right.2 ⟨h, h⟩, Nat.coprime_mul_iff_right.2 ⟨h, h⟩⟩,
    sq i, sq j⟩

/-- **`eratosthenes-sieve-i1`** (Iamblichus, In Nic. p. 39–40 Pistelli). "Set out in a row the odd numbers in
order from 3, as long as possible; trying to measure with the first, you will be able to measure fully those of
the following that leave two between, without end; with the second those leaving four between; with the third
six, and with the fourth eight, and in general with each those leaving between double its own place. ... But the first, by its own magnitude, will measure three times the first measured after it, five
times the one after that, by the magnitude of the next ..." Stated (no "only", R4; with the multiplier, R10): the
measurer in place `k` strikes the terms at indices `(k-1) + (2k+1) j`, each `2k + 1` places after the one before
(leaving `2k` between); it measures each of them; and the `(j+1)`-th struck term is the measurer times the
`(j+1)`-th number of the row. -/
def c39 : Prop :=
  ∀ k, 1 ≤ k → ∀ j, (k - 1) + (2 * k + 1) * (j + 1) = (k - 1) + (2 * k + 1) * j + 2 * k + 1 ∧
    row (k - 1) ∣ row ((k - 1) + (2 * k + 1) * j) ∧
    row ((k - 1) + (2 * k + 1) * (j + 1)) = row (k - 1) * row j

theorem c39_true : c39 := by
  intro k hk j
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, row]
  exact ⟨by ring, ⟨2 * j + 1, by ring⟩, by ring⟩

/-- **`eratosthenes-sieve-i2`** (Iamblichus, In Nic. p. 40). "… whenever each of those set out, taking up the
measuring and multiplying itself, makes a square, as from three times three, 9." Stated: the square of each
measurer is among the numbers it strikes; and three times three is 9. -/
def c40 : Prop := (∀ i, ∃ n, marks i n ∧ row n = row i * row i) ∧ (3 : ℕ) * 3 = 9

theorem c40_true : c40 := by
  refine ⟨fun i => ⟨i + (i + 1) * (2 * i + 3), ⟨i + 1, by omega, rfl⟩, ?_⟩, rfl⟩
  rw [row_struck]; simp only [row]; ring

/-- **`eratosthenes-sieve-i3`** (Iamblichus, In Nic. p. 41–42). "Those marked by these measurings are clearly
secondary and composite, their common measure being the one that came upon them; those passed over, like what is
thrown out through a sieve, are prime and incomposite." -/
def c41 : Prop :=
  ∀ n, (∀ i, marks i n → row i ∣ row n ∧ ¬ Nat.Prime (row n)) ∧
    ((∀ i, ¬ marks i n) → Nat.Prime (row n))

theorem c41_true : c41 := fun n =>
  ⟨fun i hm => ⟨(marks_iff i n (marks_lt hm)).2 hm, not_prime_of_marks hm⟩, prime_of_unmarked⟩

/-- **`eratosthenes-measurement-of-the-earth-c1`** (Cleomedes 1.10.4). "Fourth, let this be assumed, which is shown
by the geometers: straight lines falling on parallel straight lines make the alternate angles equal." Stated: if
the straight lines `AB`, `CD` never meet, and the straight line through `G` on `AB` and `H` on `CD` (`G ≠ H`) has
`A` and `D` on opposite sides, then the alternate angles `AGH`, `GHD` are equal. -/
def c49 : Prop :=
  ∀ A B C D G H : Pt, A ≠ B → C ≠ D →
    (¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]) →
    G ∈ line[ℝ, A, B] → H ∈ line[ℝ, C, D] → G ≠ H →
    (line[ℝ, G, H]).SOppSide A D → ∠ A G H = ∠ G H D

namespace Hb

lemma refl_mem {s : AffineSubspace ℝ Pt} {x y : Pt} (hx : x ∈ s) (hy : y ∈ s) :
    AffineEquiv.pointReflection ℝ x y ∈ s := by
  rw [AffineEquiv.pointReflection_apply]
  exact AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.vsub_mem_direction hx hy) hx

end Hb

theorem c49_true : c49 := by
  intro A B C D G H hAB hCD hpar hG hH hGH hside
  set L := line[ℝ, G, H] with hLdef
  have hA : A ∉ L := hside.left_notMem
  have hD : D ∉ L := hside.right_notMem
  have hGL : G ∈ L := left_mem_affineSpan_pair ℝ G H
  have hHL : H ∈ L := right_mem_affineSpan_pair ℝ G H
  have hGA : G ≠ A := fun h => hA (h ▸ hGL)
  have hHD : H ≠ D := fun h => hD (h ▸ hHL)
  set B' := AffineEquiv.pointReflection ℝ G A
  set C' := AffineEquiv.pointReflection ℝ H D
  set E := AffineEquiv.pointReflection ℝ G H
  have hAB' : A ≠ B' := (sbtw_pointReflection_of_ne ℝ hGA).left_ne_right
  have hC'D : C' ≠ D := ((sbtw_pointReflection_of_ne ℝ hHD).left_ne_right).symm
  have le1 : line[ℝ, A, B'] ≤ line[ℝ, A, B] :=
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A B)
      (refl_mem hG (left_mem_affineSpan_pair ℝ A B))
  have le2 : line[ℝ, C', D] ≤ line[ℝ, C, D] :=
    affineSpan_pair_le_of_mem_of_mem (refl_mem hH (right_mem_affineSpan_pair ℝ C D))
      (right_mem_affineSpan_pair ℝ C D)
  have hnm : ¬ ∃ P : Pt, P ∈ line[ℝ, A, B'] ∧ P ∈ line[ℝ, C', D] :=
    fun ⟨P, h1, h2⟩ => hpar ⟨P, le1 h1, le2 h2⟩
  have hG' : G ∈ line[ℝ, A, B'] := (wbtw_pointReflection ℝ G A).mem_affineSpan
  have hH' : H ∈ line[ℝ, C', D] := (wbtw_pointReflection ℝ H D).symm.mem_affineSpan
  have hEH : line[ℝ, E, H] = L := by
    apply le_antisymm
    · exact affineSpan_pair_le_of_mem_of_mem (refl_mem hGL hHL) hHL
    · exact affineSpan_pair_le_of_mem_of_mem (wbtw_pointReflection ℝ G H).symm.mem_affineSpan
        (right_mem_affineSpan_pair ℝ E H)
  have hsb : Sbtw ℝ E G H := (sbtw_pointReflection_of_ne ℝ hGH).symm
  have hAB'o : L.SOppSide A B' := AffineSubspace.sOppSide_pointReflection hGL hA
  have hDC'o : L.SOppSide D C' := AffineSubspace.sOppSide_pointReflection hHL hD
  have hAC' : L.SSameSide A C' := hside.trans hDC'o
  have hB'D : L.SSameSide B' D := hAB'o.symm.trans hside
  have hGEH : G ∈ line[ℝ, E, H] := by rw [hEH]; exact hGL
  have hHEH : H ∈ line[ℝ, E, H] := right_mem_affineSpan_pair ℝ E H
  rw [← hEH] at hAC' hB'D hAB'o
  exact (OldestOpen.Euclid.BookI.Prop29_true A B' C' D E H G H hAB' hC'D hnm hG' hH' hGEH hHEH hsb
    hAC' hB'D hAB'o).1

namespace Hb

/-- The arc of the circle with centre `O` and radius `r` standing on the angle `AOB` at the centre: the points of
the circle within the angle. -/
def arc (O A B : Pt) (r : ℝ) : Set Pt := {P | dist P O = r ∧ ∠ A O P + ∠ P O B = ∠ A O B}

/-- The ratio of the arc to its own circle (lengths as 1-dimensional Hausdorff measure). -/
noncomputable def arcRatio (O A B : Pt) (r : ℝ) : ℝ :=
  (MeasureTheory.Measure.hausdorffMeasure 1 (arc O A B r) /
    MeasureTheory.Measure.hausdorffMeasure 1 (Metric.sphere O r)).toReal

lemma circ (u : ℂ) (hu : ‖u‖ = 1) : ∃ c : Circle, (c : ℂ) = u := by
  refine ⟨Circle.exp (Complex.arg u), ?_⟩
  rw [Circle.coe_exp]
  have := Complex.norm_mul_exp_arg_mul_I u
  rwa [hu, Complex.ofReal_one, one_mul] at this

lemma cx (a b a' b' : ℂ) (k : ℝ) (hk : 0 < k) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a‖ = ‖b‖) (ha' : ‖a'‖ = k * ‖a‖) (hb' : ‖b'‖ = k * ‖b‖)
    (hang : InnerProductGeometry.angle a b = InnerProductGeometry.angle a' b') :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, k • R a = a' ∧ k • R b = b' := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnk : ‖(k : ℂ)‖ = k := by simp [abs_of_pos hk]
  have ha'0 : a' ≠ 0 := by
    intro h; rw [h, norm_zero] at ha'; nlinarith
  have hb'0 : b' ≠ 0 := by
    intro h; rw [h, norm_zero, ← hab] at hb'; nlinarith
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  rw [Complex.angle_eq_abs_arg ha hb, Complex.angle_eq_abs_arg ha'0 hb'0] at hang
  have hw : ‖a' / b'‖ = ‖a / b‖ := by
    rw [norm_div, norm_div, ha', hb', ← hab, div_self (mul_pos hk hna).ne', div_self hna.ne']
  rcases abs_eq_abs.1 hang with h | h
  · have he : a' / b' = a / b := Complex.ext_norm_arg hw h.symm
    rw [div_eq_div_iff hb'0 hb] at he
    have hu : ‖a' / ((k : ℂ) * a)‖ = 1 := by
      rw [norm_div, norm_mul, hnk, ha', div_self (mul_pos hk hna).ne']
    obtain ⟨c, hc'⟩ := circ _ hu
    refine ⟨_root_.rotation c, ?_, ?_⟩
    · rw [_root_.rotation_apply, hc', Complex.real_smul]; field_simp
    · have e : b' = a' * b / a := by rw [eq_div_iff ha, he]; ring
      rw [_root_.rotation_apply, hc', e, Complex.real_smul]; field_simp
  · have hc : a' / b' = conj (a / b) := by
      apply Complex.ext_norm_arg
      · rw [hw, Complex.norm_conj]
      · rw [Complex.arg_conj]
        split_ifs with hπ
        · linarith [Complex.neg_pi_lt_arg (a' / b')]
        · linarith
    have hca : conj a ≠ 0 := (map_ne_zero _).2 ha
    rw [map_div₀, div_eq_div_iff hb'0 ((map_ne_zero _).2 hb)] at hc
    have hu : ‖a' / ((k : ℂ) * conj a)‖ = 1 := by
      rw [norm_div, norm_mul, hnk, Complex.norm_conj, ha', div_self (mul_pos hk hna).ne']
    obtain ⟨c, hc'⟩ := circ _ hu
    refine ⟨Complex.conjLIE.trans (_root_.rotation c), ?_, ?_⟩
    · rw [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, _root_.rotation_apply, hc',
        Complex.real_smul]
      field_simp
    · have e : b' = a' * conj b / conj a := by rw [eq_div_iff hca, hc]; ring
      rw [LinearIsometryEquiv.trans_apply, Complex.conjLIE_apply, _root_.rotation_apply, hc', e,
        Complex.real_smul]
      field_simp

lemma sim_exists (O A B O' A' B' : Pt) (k : ℝ) (hk : 0 < k) (hAO : A ≠ O) (hAB : dist A O = dist B O)
    (hA' : dist A' O' = k * dist A O) (hB' : dist B' O' = k * dist B O) (hang : ∠ A O B = ∠ A' O' B') :
    ∃ F G : Pt → Pt, (∀ x y, dist (F x) (F y) = k * dist x y) ∧
      (∀ x y, dist (G x) (G y) = k⁻¹ * dist x y) ∧ (∀ x, G (F x) = x) ∧ (∀ y, F (G y) = y) ∧
      (∀ x y z, ∠ (F x) (F y) (F z) = ∠ x y z) ∧ F O = O' ∧ F A = A' ∧ F B = B' := by
  let e : Pt ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hn : ∀ X Y : Pt, ‖e (X -ᵥ Y)‖ = dist X Y := fun X Y => by
    rw [LinearIsometryEquiv.norm_map]; exact (dist_eq_norm_vsub _ X Y).symm
  have hBO : B ≠ O := by
    intro h; rw [h, dist_self] at hAB; exact hAO (dist_eq_zero.1 hAB)
  have hang' : InnerProductGeometry.angle (e (A -ᵥ O)) (e (B -ᵥ O)) =
      InnerProductGeometry.angle (e (A' -ᵥ O')) (e (B' -ᵥ O')) := by
    have h1 := e.toLinearIsometry.angle_map (A -ᵥ O) (B -ᵥ O)
    have h2 := e.toLinearIsometry.angle_map (A' -ᵥ O') (B' -ᵥ O')
    simp only [LinearIsometryEquiv.coe_toLinearIsometry] at h1 h2
    rw [h1, h2]; exact hang
  obtain ⟨R, h1, h2⟩ := cx (e (A -ᵥ O)) (e (B -ᵥ O)) (e (A' -ᵥ O')) (e (B' -ᵥ O')) k hk
    (by rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff, vsub_eq_zero_iff_eq]; exact hAO)
    (by rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff, vsub_eq_zero_iff_eq]; exact hBO)
    (by rw [hn, hn, hAB]) (by rw [hn, hn, hA']) (by rw [hn, hn, hB']) hang'
  let L : Pt ≃ₗᵢ[ℝ] Pt := e.trans (R.trans e.symm)
  have hL : ∀ X Y : Pt, k • R (e (X -ᵥ O)) = e (Y -ᵥ O') → k • L (X -ᵥ O) = Y -ᵥ O' := by
    intro X Y h
    show k • e.symm (R (e (X -ᵥ O))) = Y -ᵥ O'
    rw [← map_smul, h, LinearIsometryEquiv.symm_apply_apply]
  have hsub : ∀ x y, (k • L (x -ᵥ O) +ᵥ O') -ᵥ (k • L (y -ᵥ O) +ᵥ O') = k • L (x -ᵥ y) := by
    intro x y
    rw [vadd_vsub_vadd_cancel_right, ← smul_sub, ← map_sub, vsub_sub_vsub_cancel_right]
  have hsubG : ∀ x y, (k⁻¹ • L.symm (x -ᵥ O') +ᵥ O) -ᵥ (k⁻¹ • L.symm (y -ᵥ O') +ᵥ O) =
      k⁻¹ • L.symm (x -ᵥ y) := by
    intro x y
    rw [vadd_vsub_vadd_cancel_right, ← smul_sub, ← map_sub, vsub_sub_vsub_cancel_right]
  refine ⟨fun x => k • L (x -ᵥ O) +ᵥ O', fun y => k⁻¹ • L.symm (y -ᵥ O') +ᵥ O, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [dist_eq_norm_vsub Pt, hsub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hk.le,
      ← dist_eq_norm_vsub Pt]
  · intro x y
    rw [dist_eq_norm_vsub Pt, hsubG, norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (inv_nonneg.2 hk.le), ← dist_eq_norm_vsub Pt]
  · intro x
    simp only [vadd_vsub, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ hk.ne', one_smul, vsub_vadd]
  · intro y
    simp only [vadd_vsub, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ hk.ne', one_smul, vsub_vadd]
  · intro x y z
    show InnerProductGeometry.angle _ _ = InnerProductGeometry.angle _ _
    rw [hsub, hsub, InnerProductGeometry.angle_smul_smul hk.ne']
    have := L.toLinearIsometry.angle_map (x -ᵥ y) (z -ᵥ y)
    simpa only [LinearIsometryEquiv.coe_toLinearIsometry] using this
  · show k • L (O -ᵥ O) +ᵥ O' = O'
    simp
  · show k • L (A -ᵥ O) +ᵥ O' = A'
    rw [hL A A' h1, vsub_vadd]
  · show k • L (B -ᵥ O) +ᵥ O' = B'
    rw [hL B B' h2, vsub_vadd]

lemma measure_scale (F G : Pt → Pt) (k : ℝ) (hk : 0 < k) (hF : ∀ x y, dist (F x) (F y) = k * dist x y)
    (hG : ∀ x y, dist (G x) (G y) = k⁻¹ * dist x y) (hGF : ∀ x, G (F x) = x) (s : Set Pt) :
    MeasureTheory.Measure.hausdorffMeasure 1 (F '' s) =
      ENNReal.ofReal k * MeasureTheory.Measure.hausdorffMeasure 1 s := by
  have l1 : LipschitzWith (Real.toNNReal k) F :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [hF, Real.coe_toNNReal _ hk.le]
  have l2 : LipschitzWith (Real.toNNReal k⁻¹) G :=
    LipschitzWith.of_dist_le_mul fun x y => by rw [hG, Real.coe_toNNReal _ (inv_nonneg.2 hk.le)]
  have i1 := l1.hausdorffMeasure_image_le zero_le_one s
  have i2 := l2.hausdorffMeasure_image_le zero_le_one (F '' s)
  rw [Set.image_image, (show (fun x => G (F x)) = id from funext hGF), Set.image_id] at i2
  simp only [ENNReal.rpow_one] at i1 i2
  have i1' : MeasureTheory.Measure.hausdorffMeasure 1 (F '' s) ≤
      ENNReal.ofReal k * MeasureTheory.Measure.hausdorffMeasure 1 s := i1
  have i2' : MeasureTheory.Measure.hausdorffMeasure 1 s ≤
      ENNReal.ofReal k⁻¹ * MeasureTheory.Measure.hausdorffMeasure 1 (F '' s) := i2
  apply le_antisymm i1'
  calc ENNReal.ofReal k * MeasureTheory.Measure.hausdorffMeasure 1 s
      ≤ ENNReal.ofReal k * (ENNReal.ofReal k⁻¹ * MeasureTheory.Measure.hausdorffMeasure 1 (F '' s)) :=
        by gcongr
    _ = MeasureTheory.Measure.hausdorffMeasure 1 (F '' s) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul]

end Hb

/-- **`eratosthenes-measurement-of-the-earth-c2`** (Cleomedes 1.10.4). "Fifth, that arcs standing on equal angles
are similar, that is, have the same proportion and the same ratio to their own circles, this too being shown by
the geometers. For whenever arcs stand on equal angles, if any one of them is a tenth part of its own circle, all
the others too will be tenth parts of their own circles." Stated: for circles of any centres and radii, arcs
standing on equal angles at the centres (angles neither zero nor straight) have the same ratio to their own
circles, and if the one is a tenth of its circle so is the other. -/
def c50 : Prop :=
  ∀ (O A B O' A' B' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
    dist A O = r → dist B O = r → dist A' O' = r' → dist B' O' = r' →
    0 < ∠ A O B → ∠ A O B < π → ∠ A O B = ∠ A' O' B' →
    arcRatio O A B r = arcRatio O' A' B' r' ∧
      (arcRatio O A B r = 1 / 10 → arcRatio O' A' B' r' = 1 / 10)

theorem c50_true : c50 := by
  intro O A B O' A' B' r r' hr hr' hA hB hA' hB' _ _ hang
  set k := r' / r with hkdef
  have hk : 0 < k := div_pos hr' hr
  have hkr : k * r = r' := by rw [hkdef]; field_simp
  have hAO : A ≠ O := by intro h; rw [h, dist_self] at hA; linarith
  obtain ⟨F, G, hF, hG, hGF, hFG, hFang, hFO, hFA, hFB⟩ := sim_exists O A B O' A' B' k hk hAO
    (by rw [hA, hB]) (by rw [hA', hA, hkr]) (by rw [hB', hB, hkr]) hang
  have hsurj : Function.Surjective F := fun y => ⟨G y, hFG y⟩
  have hd : ∀ P, dist (F P) O' = r' ↔ dist P O = r := by
    intro P
    rw [← hFO, hF, ← hkr]
    exact mul_right_inj' hk.ne'
  have harc : F '' arc O A B r = arc O' A' B' r' := by
    have : arc O A B r = F ⁻¹' arc O' A' B' r' := by
      ext P
      simp only [Set.mem_preimage, arc, Set.mem_setOf_eq]
      rw [hd P, ← hFA, ← hFB, ← hFO, hFang, hFang, hFang]
    rw [this, Set.image_preimage_eq _ hsurj]
  have hsph : F '' Metric.sphere O r = Metric.sphere O' r' := by
    have : Metric.sphere O r = F ⁻¹' Metric.sphere O' r' := by
      ext P
      simp only [Set.mem_preimage, Metric.mem_sphere]
      rw [hd P]
    rw [this, Set.image_preimage_eq _ hsurj]
  have heq : arcRatio O' A' B' r' = arcRatio O A B r := by
    unfold arcRatio
    rw [← harc, ← hsph, measure_scale F G k hk hF hG hGF, measure_scale F G k hk hF hG hGF,
      ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top]
  exact ⟨heq.symm, fun h => heq.trans h⟩

/-- **`eratosthenes-geographika-sail`** (Strabo, Geogr. 1.4.6). "The temperate zone ... is what the mathematicians
call a continuous circle returning upon itself, so that, if the extent of the Atlantic Ocean did not prevent, we
could sail from Iberia to India along one and the same parallel." The mathematics (R9): on a sphere of radius `R`
about the origin, the parallel at latitude `lat` (`|lat| < π/2`) is a (closed) circle of positive radius `R cos lat`
about the axis, in the plane at height `R sin lat`. -/
def c44 : Prop :=
  ∀ R lat : ℝ, 0 < R → |lat| < π / 2 →
    0 < R * cos lat ∧
    {p : EuclideanSpace ℝ (Fin 3) | ‖p‖ = R ∧ p 2 = R * sin lat} =
      {p : EuclideanSpace ℝ (Fin 3) | p 2 = R * sin lat ∧ p 0 ^ 2 + p 1 ^ 2 = (R * cos lat) ^ 2}

theorem c44_true : c44 := by
  intro R lat hR hlat
  have hc : 0 < cos lat :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le lat], by linarith [le_abs_self lat]⟩
  refine ⟨mul_pos hR hc, ?_⟩
  ext p
  simp only [Set.mem_setOf_eq]
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
  have hs := sin_sq_add_cos_sq lat
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h1, h2] at hn
    linear_combination (-1 : ℝ) * hn - R ^ 2 * hs
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    have e : ‖p‖ ^ 2 = R ^ 2 := by rw [hn, h2]; linear_combination h1 + R ^ 2 * hs
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 e

end OldestOpen.Listed.r3u16
