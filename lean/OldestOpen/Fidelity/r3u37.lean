import OldestOpen.Listed.r3u37a
import OldestOpen.Listed.r3u37b
import OldestOpen.Fidelity.r3u37Blind

/-!
# r3u37: main statements vs blind statements

Equivalences proved by turning one statement into the other. Pairs that differ in content
(c06, c07, c08, c09, c10, c14, c41, c43, c45, c46) have no theorem here.
-/

namespace OldestOpen.Fidelity.r3u37

open OldestOpen.Listed

theorem c05_equiv : r3u37.c05 ↔ r3u37.Blind.c05 := by
  have hset : {n : ℕ | 0 < n ∧ r3u37.Ha.Square n ∧ r3u37.Ha.Triangular n} =
      {n : ℕ | 0 < n ∧ IsSquare n ∧ r3u37.Blind.Triangular n} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, ⟨k, -, hk⟩, ⟨m, hm, hm'⟩⟩
      refine ⟨hn, ⟨k, hk⟩, ⟨m, hm, ?_⟩⟩
      obtain ⟨j, hj⟩ := Nat.even_mul_succ_self m
      rw [hj] at hm' ⊢
      omega
    · rintro ⟨hn, ⟨k, hk⟩, ⟨m, hm, hm'⟩⟩
      refine ⟨hn, ⟨k, Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega), hk⟩, ⟨m, hm, ?_⟩⟩
      obtain ⟨j, hj⟩ := Nat.even_mul_succ_self m
      rw [hj] at hm' ⊢
      omega
  unfold r3u37.c05 r3u37.Blind.c05
  rw [hset]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by norm_num, by norm_num, h⟩
  · rintro ⟨_, _, h⟩
    exact ⟨⟨by norm_num, by norm_num⟩, h⟩

theorem cone_eq (V O n : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    r3u37.Ha.solidCone V O n r = r3u37.Blind.solidCone V O n r := by
  ext X
  simp only [r3u37.Ha.solidCone, r3u37.Blind.solidCone, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, B, h1, h2, h3⟩
    exact ⟨B, h1, h2, t, ht, h3⟩
  · rintro ⟨B, h1, h2, t, ht, h3⟩
    exact ⟨t, ht, B, h1, h2, h3⟩

theorem c21_equiv : r3u37.c21 ↔ r3u37.Blind.c21 := by
  constructor
  · intro h V c n r s _ hr hk hs0 hs1
    obtain ⟨C, ρ, hρ, hC, hset⟩ := h V c n r hr hk (s * inner ℝ (V - c) n)
      (by rwa [mul_div_cancel_right₀ _ hk]) (by rwa [mul_div_cancel_right₀ _ hk])
    exact ⟨C, ρ, hρ, hC, by rw [← cone_eq]; exact hset⟩
  · intro h V O n r hr hk c h0 h1
    have hn : n ≠ 0 := by rintro rfl; simp at hk
    obtain ⟨C, ρ, hρ, hC, hset⟩ := h V O n r (c / inner ℝ (V - O) n) hn hr hk h0 h1
    rw [div_mul_cancel₀ c hk] at hC hset
    exact ⟨C, ρ, hρ, hC, by rw [cone_eq]; exact hset⟩

theorem c22_equiv : r3u37.c22 ↔ r3u37.Blind.c22 := Iff.rfl

theorem c42_equiv : r3u37.c42 ↔ r3u37.Blind.c42 := Iff.rfl

theorem c44_equiv : r3u37.c44 ↔ r3u37.Blind.c44 := by
  constructor
  · intro h a b _ _ hea heb
    exact h a b (by obtain ⟨k, hk⟩ := hea; omega) (by obtain ⟨k, hk⟩ := heb; omega) hea heb
  · intro h a b ha hb hea heb
    exact h a b (by omega) (by omega) hea heb

theorem c47_equiv : r3u37.c47 ↔ r3u37.Blind.c47 := Iff.rfl

theorem c49_equiv : r3u37.c49 ↔ r3u37.Blind.c49 := by
  have e1 : {n : ℕ | 2 ≤ n ∧ IsSquare n} = {n : ℕ | 1 < n ∧ IsSquare n} := by
    ext n; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  have e2 : {n : ℕ | 1 ≤ n ∧ IsSquare n} = {n : ℕ | 0 < n ∧ IsSquare n} := by
    ext n; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  unfold r3u37.c49 r3u37.Blind.c49
  rw [e1, e2]
  constructor
  · rintro ⟨h4, h5, h1, h4', h5'⟩
    exact ⟨h5, h4, fun _ => ⟨h1, h4', h5'⟩⟩
  · rintro ⟨h5, h4, hi⟩
    obtain ⟨h1, h4', h5'⟩ := hi ⟨1, rfl⟩
    exact ⟨h4, h5, h1, h4', h5'⟩

theorem c50_equiv : r3u37.c50 ↔ r3u37.Blind.c50 := by
  have t : (∃ k : ℕ, 2 * 5 = k * (k + 1)) ↔ r3u37.Blind.Triangular 5 :=
    ⟨fun ⟨k, hk⟩ => ⟨k, Nat.one_le_iff_ne_zero.mpr (by rintro rfl; norm_num at hk), hk⟩,
      fun ⟨k, _, hk⟩ => ⟨k, hk⟩⟩
  have p : Nat.Perfect 5 ↔ ∑ i ∈ Nat.properDivisors 5, i = 5 :=
    ⟨fun h => h.1, fun h => ⟨h, by norm_num⟩⟩
  have c : (∃ k : ℕ, k ^ 3 = 5) ↔ ∃ k : ℕ, 5 = k ^ 3 :=
    ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩
  unfold r3u37.c50 r3u37.Blind.c50
  rw [t, p, c]

theorem c13_equiv : r3u37.c13 ↔ r3u37.Blind.c13 := Iff.rfl

theorem c25_equiv : r3u37.c25 ↔ r3u37.Blind.c25 := Iff.rfl

theorem c38_equiv : r3u37.c38 ↔ r3u37.Blind.c38 := Iff.rfl

end OldestOpen.Fidelity.r3u37
