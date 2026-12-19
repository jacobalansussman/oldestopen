import OldestOpen.Listed.r1u01a
import OldestOpen.Listed.r1u01b
import OldestOpen.Fidelity.r1u01Blind

/-! Fidelity check for unit r1u01: main statements versus blind statements. -/

namespace OldestOpen.Fidelity.r1u01

open OldestOpen.Listed.r1u01

/-- "n has a reciprocal" in the main file's form is the blind file's `Regular`. -/
lemma recip_iff (n : ℕ) : (∃ m k : ℕ, n * m = 60 ^ k) ↔ Blind.Regular n := by
  constructor
  · rintro ⟨m, k, h⟩
    have hd : n ∣ 2 ^ (2 * k) * 3 ^ k * 5 ^ k := by
      have : (60 : ℕ) ^ k = 2 ^ (2 * k) * 3 ^ k * 5 ^ k := by
        rw [pow_mul, ← mul_pow, ← mul_pow]; norm_num
      rw [← this, ← h]; exact dvd_mul_right n m
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hy
    obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv
    obtain ⟨c, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hz
    exact ⟨a, b, c, rfl⟩
  · rintro ⟨a, b, c, rfl⟩
    have hd : 2 ^ a * 3 ^ b * 5 ^ c ∣ 60 ^ (a + b + c) := by
      rw [pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (by norm_num) a)
        (pow_dvd_pow_of_dvd (by norm_num) b)) (pow_dvd_pow_of_dvd (by norm_num) c)
    obtain ⟨m, hm⟩ := hd
    exact ⟨m, a + b + c, hm.symm⟩

theorem c06_equiv : OldestOpen.Listed.r1u01.c06 ↔ OldestOpen.Listed.r1u01.Blind.c06 :=
  forall₂_congr fun n _ => not_congr (recip_iff n)

theorem c07_equiv : OldestOpen.Listed.r1u01.c07 ↔ OldestOpen.Listed.r1u01.Blind.c07 :=
  forall₂_congr fun n _ => not_congr (recip_iff n)

theorem c08_equiv : OldestOpen.Listed.r1u01.c08 ↔ OldestOpen.Listed.r1u01.Blind.c08 :=
  forall₂_congr fun n _ => not_congr (recip_iff n)

theorem c09_equiv : OldestOpen.Listed.r1u01.c09 ↔ OldestOpen.Listed.r1u01.Blind.c09 := Iff.rfl

/-- A decreasing progression from `a` is the increasing one from `a - (n-1) d`, reversed. -/
lemma sum_down (n : ℕ) (a d : ℚ) :
    ∑ k ∈ Finset.range n, (a - k * d) = ∑ i ∈ Finset.range n, ((a - (n - 1) * d) + i * d) := by
  have := Finset.sum_range_reflect (fun i : ℕ => a - (n - 1) * d + i * d) n
  rw [← this]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have h1 : ((n - 1 - j : ℕ) : ℚ) = (n : ℚ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [h1]; ring

theorem c10_equiv : OldestOpen.Listed.r1u01.c10 ↔ OldestOpen.Listed.r1u01.Blind.c10 := by
  constructor
  · intro H n a d hn
    have := H n (a - (n - 1) * d) d hn
    rw [sum_down]; linarith
  · intro H n a d hn
    have := H n (a + (n - 1) * d) d hn
    rw [sum_down] at this
    simp only [add_sub_cancel_right] at this
    linarith

theorem c11_equiv : OldestOpen.Listed.r1u01.c11 ↔ OldestOpen.Listed.r1u01.Blind.c11 := Iff.rfl
theorem c12_equiv : OldestOpen.Listed.r1u01.c12 ↔ OldestOpen.Listed.r1u01.Blind.c12 := Iff.rfl
theorem c13_equiv : OldestOpen.Listed.r1u01.c13 ↔ OldestOpen.Listed.r1u01.Blind.c13 := Iff.rfl
theorem c14_equiv : OldestOpen.Listed.r1u01.c14 ↔ OldestOpen.Listed.r1u01.Blind.c14 := Iff.rfl

theorem c15_equiv : OldestOpen.Listed.r1u01.c15 ↔ OldestOpen.Listed.r1u01.Blind.c15 := by
  constructor
  · intro H s hs
    have hpos : 0 < s ^ 2 - (s / 2) ^ 2 := by nlinarith
    apply H s _ hs (Real.sqrt_pos.2 hpos)
    rw [Real.sq_sqrt hpos.le]; ring
  · intro H s h hs hh e
    rw [← H s hs]
    have : s ^ 2 - (s / 2) ^ 2 = h ^ 2 := by linarith
    rw [this, Real.sqrt_sq hh.le]

theorem c20_equiv : OldestOpen.Listed.r1u01.c20 ↔ OldestOpen.Listed.r1u01.Blind.c20 := by
  unfold c20 Blind.c20
  simp only [show (13 * 60 + 20 : ℚ) = 800 by norm_num]

theorem c21_equiv : OldestOpen.Listed.r1u01.c21 ↔ OldestOpen.Listed.r1u01.Blind.c21 := Iff.rfl

theorem c30_equiv : OldestOpen.Listed.r1u01.c30 ↔ OldestOpen.Listed.r1u01.Blind.c30 := Iff.rfl
theorem c31_equiv : OldestOpen.Listed.r1u01.c31 ↔ OldestOpen.Listed.r1u01.Blind.c31 := Iff.rfl
theorem c33_equiv : OldestOpen.Listed.r1u01.c33 ↔ OldestOpen.Listed.r1u01.Blind.c33 := Iff.rfl

theorem c34_equiv : OldestOpen.Listed.r1u01.c34 ↔ OldestOpen.Listed.r1u01.Blind.c34 := by
  constructor
  · intro H s hs; rw [← H s hs]; ring
  · intro H s hs; rw [← H s hs]; ring

macro "tms6eq" : tactic => `(tactic| (
  simp only [OldestOpen.Listed.r1u01.Blind.tms6]
  constructor <;> rintro ⟨k, x, hx, h⟩ <;> exact ⟨k, x, hx, by push_cast at h ⊢; linarith⟩))

theorem c36_equiv : OldestOpen.Listed.r1u01.c36 ↔ OldestOpen.Listed.r1u01.Blind.c36 := by
  unfold c36 Blind.c36; tms6eq
theorem c37_equiv : OldestOpen.Listed.r1u01.c37 ↔ OldestOpen.Listed.r1u01.Blind.c37 := by
  unfold c37 Blind.c37; tms6eq
theorem c38_equiv : OldestOpen.Listed.r1u01.c38 ↔ OldestOpen.Listed.r1u01.Blind.c38 := by
  unfold c38 Blind.c38; tms6eq
theorem c39_equiv : OldestOpen.Listed.r1u01.c39 ↔ OldestOpen.Listed.r1u01.Blind.c39 := by
  unfold c39 Blind.c39; tms6eq
theorem c40_equiv : OldestOpen.Listed.r1u01.c40 ↔ OldestOpen.Listed.r1u01.Blind.c40 := by
  unfold c40 Blind.c40; tms6eq
theorem c41_equiv : OldestOpen.Listed.r1u01.c41 ↔ OldestOpen.Listed.r1u01.Blind.c41 := by
  unfold c41 Blind.c41; tms6eq
theorem c42_equiv : OldestOpen.Listed.r1u01.c42 ↔ OldestOpen.Listed.r1u01.Blind.c42 := by
  unfold c42 Blind.c42; tms6eq
theorem c43_equiv : OldestOpen.Listed.r1u01.c43 ↔ OldestOpen.Listed.r1u01.Blind.c43 := by
  unfold c43 Blind.c43; tms6eq
theorem c44_equiv : OldestOpen.Listed.r1u01.c44 ↔ OldestOpen.Listed.r1u01.Blind.c44 := by
  unfold c44 Blind.c44; tms6eq
theorem c45_equiv : OldestOpen.Listed.r1u01.c45 ↔ OldestOpen.Listed.r1u01.Blind.c45 := by
  unfold c45 Blind.c45; tms6eq
theorem c46_equiv : OldestOpen.Listed.r1u01.c46 ↔ OldestOpen.Listed.r1u01.Blind.c46 := by
  unfold c46 Blind.c46; tms6eq
theorem c47_equiv : OldestOpen.Listed.r1u01.c47 ↔ OldestOpen.Listed.r1u01.Blind.c47 := by
  unfold c47 Blind.c47; tms6eq
theorem c48_equiv : OldestOpen.Listed.r1u01.c48 ↔ OldestOpen.Listed.r1u01.Blind.c48 := by
  unfold c48 Blind.c48; tms6eq
theorem c49_equiv : OldestOpen.Listed.r1u01.c49 ↔ OldestOpen.Listed.r1u01.Blind.c49 := by
  unfold c49 Blind.c49; tms6eq
theorem c50_equiv : OldestOpen.Listed.r1u01.c50 ↔ OldestOpen.Listed.r1u01.Blind.c50 := by
  unfold c50 Blind.c50; tms6eq

end OldestOpen.Fidelity.r1u01
