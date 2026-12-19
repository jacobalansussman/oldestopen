import OldestOpen.Listed.r1u05a
import OldestOpen.Listed.r1u05b
import OldestOpen.Fidelity.r1u05Blind

/-!
# Fidelity check, unit r1u05

For each shared name proved here, `<name>_equiv : OldestOpen.Listed.r1u05.<name> ↔
OldestOpen.Listed.r1u05.Blind.<name>`, each direction rewriting one statement into the other.
Where the two sides differ in content no equivalence is stated (see the unit's fidelity report).
-/

namespace OldestOpen.Listed.r1u05

theorem c01_equiv : c01 ↔ Blind.c01 := by
  have cube_root : ∀ t : ℝ, 0 ≤ t → (t ^ 3) ^ ((1 : ℝ) / 3) = t := fun t ht => by
    rw [one_div]; exact_mod_cast Real.pow_rpow_inv_natCast ht (by norm_num : (3 : ℕ) ≠ 0)
  have root_cube : ∀ t : ℝ, 0 ≤ t → (t ^ ((1 : ℝ) / 3)) ^ 3 = t := fun t ht => by
    rw [one_div]; exact_mod_cast Real.rpow_inv_natCast_pow ht (by norm_num : (3 : ℕ) ≠ 0)
  constructor
  · intro h n m hn hm hnc ⟨k, hk⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
    have hx : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hmk : (m : ℝ) ^ ((1 : ℝ) / 3) = k := by
      rw [← hk]; push_cast; exact cube_root _ (by positivity)
    rw [hmk]
    exact h n hnc _ hx (root_cube _ (by positivity)) k hk0
  · intro h n hnc x hx hx3 k hk
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hnc ⟨0, by norm_num⟩)
    have key := h n (k ^ 3) hn (by positivity) hnc ⟨k, rfl⟩
    have hxr : (n : ℝ) ^ ((1 : ℝ) / 3) = x := by rw [← hx3]; exact cube_root x hx.le
    have hkr : ((k ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = k := by
      push_cast; exact cube_root _ (by positivity)
    rwa [hxr, hkr] at key

theorem c07_equiv : c07 ↔ Blind.c07 := by
  have hcyl : ∀ d x y : ℝ, (x - d / 2) ^ 2 + y ^ 2 = (d / 2) ^ 2 ↔ x ^ 2 + y ^ 2 = d * x :=
    fun d x y => ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  unfold c07 Blind.c07
  simp only [hcyl]
  constructor
  · intro h c d hc hcd
    obtain ⟨⟨x, y, z, hz, h1, h2, h3⟩, h4⟩ := h d c hc hcd
    exact ⟨⟨x, y, z, hz, h1, h2, h3.symm⟩, fun x y z hne h1 h2 h3 => h4 x y z hne h1 h2 h3.symm⟩
  · intro h a c hc hca
    obtain ⟨⟨x, y, z, hz, h1, h2, h3⟩, h4⟩ := h c a hc hca
    exact ⟨⟨x, y, z, hz, h1, h2, h3.symm⟩, fun x y z hne h1 h2 h3 => h4 x y z hne h1 h2 h3.symm⟩

theorem c08_equiv : c08 ↔ Blind.c08 := Iff.rfl

theorem c10_equiv : c10 ↔ Blind.c10 := Iff.rfl

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

theorem c12_equiv : c12 ↔ Blind.c12 := Iff.rfl

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · rintro h a b n hn hb hab ⟨m, hm⟩
    exact h n a b hn hb (by rw [mul_comm n a, mul_comm (n + 1) b]; exact hab) ⟨m, hm.symm⟩
  · rintro h n a b hn hb hab ⟨m, hm⟩
    exact h a b n hn hb (by rw [mul_comm a n, mul_comm b (n + 1)]; exact hab) ⟨m, hm.symm⟩

/-- The two sides agree for `b > 0`; the main side also covers `b = 0`, where its leastness
hypothesis forces `a = 1` and its conclusion is immediate. -/
theorem c14_equiv : c14 ↔ Blind.c14 := by
  constructor
  · intro h a b ha hb hl
    have hl' : ∀ c d : ℕ, 0 < c → a * d = b * c → a ≤ c := by
      intro c d hc hcd
      refine hl c d hc (Nat.pos_of_ne_zero ?_) hcd
      rintro rfl
      have := Nat.mul_pos hb hc
      rw [mul_zero] at hcd
      rw [← hcd] at this
      exact lt_irrefl 0 this
    obtain ⟨hc, hn⟩ := h a b ha hl'
    exact ⟨hc, fun n hn0 hab => hn n hn0 (by rw [mul_comm n a, mul_comm (n + 1) b]; exact hab)⟩
  · intro h a b ha hl
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have : a ≤ 1 := hl 1 0 one_pos (by simp)
      obtain rfl : a = 1 := by omega
      exact ⟨Nat.coprime_one_left _, fun n hn hn' => by simp at hn'; omega⟩
    · obtain ⟨hc, hn⟩ := h a b ha hb (fun c d hc _ hcd => hl c d hc hcd)
      exact ⟨hc, fun n hn1 hab => hn n hn1 (by rw [mul_comm a n, mul_comm b (n + 1)]; exact hab)⟩

theorem c15_equiv : c15 ↔ Blind.c15 := Iff.rfl

theorem c17_equiv : c17 ↔ Blind.c17 :=
  ⟨fun h x y a b => h a b x y, fun h a b x y => h x y a b⟩

theorem c22_equiv : c22 ↔ Blind.c22 := by
  unfold c22 Blind.c22
  rw [Set.ssubset_univ_iff, Ne, Set.eq_univ_iff_forall, not_forall]
  exact Iff.rfl

theorem c24_equiv : c24 ↔ Blind.c24 := Iff.rfl

theorem c25_equiv : c25 ↔ Blind.c25 := Iff.rfl

theorem c29_equiv : c29 ↔ Blind.c29 := Iff.rfl

/-- Counting the odd numbers among `0, ..., 2N-1` or among `1, ..., 2N` gives the same number. -/
lemma c30_count (N : ℕ) :
    ((Finset.range (2 * N)).filter Odd).card =
      ((Finset.range (2 * N)).filter (fun i => Odd (i + 1))).card := by
  apply Finset.card_bij' (fun a _ => a - 1) (fun a _ => a + 1)
  all_goals intro a ha
  all_goals simp only [Finset.mem_filter, Finset.mem_range, Nat.odd_iff] at ha ⊢
  all_goals omega

theorem c30_equiv : c30 ↔ Blind.c30 := by
  unfold c30 Blind.c30
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, fun n => by rw [c30_count]; exact h6 n⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, h5, fun n => by rw [← c30_count]; exact h6 n⟩

theorem c31_equiv : c31 ↔ Blind.c31 := Iff.rfl

theorem c32_equiv : c32 ↔ Blind.c32 := Iff.rfl

/-- The blind side's two named examples are the cases `1 + 1/2` and `0 + 1/3` of the general rule. -/
theorem c33_equiv : c33 ↔ Blind.c33 := by
  constructor
  · intro h
    have h' : ∀ m p k : ℕ, 0 < p → p < k → ¬ ∃ n : ℤ, ((m : ℚ) + (p : ℚ) / k) = n :=
      fun m p k hp hpk ⟨z, hz⟩ => h m p k hp hpk ⟨z, hz.symm⟩
    refine ⟨fun ⟨z, hz⟩ => h' 1 1 2 one_pos one_lt_two ⟨z, ?_⟩,
      fun ⟨z, hz⟩ => h' 0 1 3 one_pos (by norm_num) ⟨z, ?_⟩, h'⟩
    · rw [← hz]; norm_num
    · rw [← hz]; norm_num
  · intro h n p q hp hpq ⟨z, hz⟩
    exact h.2.2 n p q hp hpq ⟨z, hz.symm⟩

theorem c36_equiv : c36 ↔ Blind.c36 := Iff.rfl

/-- Conjuncts matched: squares (one mean), cubes (two means), cubes (never one mean). The blind
side also allows the number `0` in the first and third conjuncts, where zero means work. -/
theorem c37_equiv : c37 ↔ Blind.c37 := by
  unfold c37 Blind.c37
  constructor
  · rintro ⟨hA, hB, hC⟩
    refine ⟨fun a b => ?_, fun a b ha hb ⟨m, hm⟩ => hC a b ha hb ⟨m, by rw [hm]; ring⟩,
      fun a b => ?_⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨0, by simp⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact ⟨0, by simp⟩
      obtain ⟨x, hx⟩ := hA a b ha hb
      exact ⟨x, by rw [← hx]; ring⟩
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨0, 0, by simp⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact ⟨0, 0, by simp⟩
      obtain ⟨x, y, hx, hy⟩ := hB a b ha hb
      exact ⟨x, y, by rw [← hx]; ring, by rw [← hy]; ring⟩
  · rintro ⟨hA, hC, hB⟩
    refine ⟨fun m n _ _ => ?_, fun m n _ _ => ?_,
      fun m n hm hn ⟨x, hx⟩ => hC m n hm hn ⟨x, by rw [← hx]; ring⟩⟩
    · obtain ⟨x, hx⟩ := hA m n
      exact ⟨x, by rw [hx]; ring⟩
    · obtain ⟨x, y, hx, hy⟩ := hB m n
      exact ⟨x, y, by rw [hx]; ring, by rw [hy]; ring⟩

theorem c42_equiv : c42 ↔ Blind.c42 := Iff.rfl

/-- For `y > 0`, `x = q y` with `q` rational exactly when `x / y` is not irrational. -/
lemma c49_aux (x y : ℝ) (hy : 0 < y) : (∃ q : ℚ, x = q * y) ↔ ¬ Irrational (x / y) := by
  unfold Irrational
  rw [not_not, Set.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q, by rw [mul_div_assoc, div_self hy.ne', mul_one]⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [hq, div_mul_cancel₀ x hy.ne']⟩

theorem c49_equiv : c49 ↔ Blind.c49 := by
  unfold c49 Blind.c49
  constructor
  · rintro ⟨⟨x, y, hx, hy, hq⟩, ⟨x', y', hx', hy', hn⟩⟩
    refine ⟨⟨x', y', hx', hy', ?_⟩, ⟨x, y, hx, hy, (c49_aux _ _ hy).1 hq⟩⟩
    rwa [c49_aux _ _ hy', not_not] at hn
  · rintro ⟨⟨x', y', hx', hy', hi⟩, ⟨x, y, hx, hy, hr⟩⟩
    refine ⟨⟨x, y, hx, hy, (c49_aux _ _ hy).2 hr⟩, ⟨x', y', hx', hy', ?_⟩⟩
    rw [c49_aux _ _ hy', not_not]; exact hi

theorem c09_equiv : c09 ↔ Blind.c09 := Iff.rfl

theorem c18_equiv : c18 ↔ Blind.c18 := Iff.rfl

theorem c19_equiv : c19 ↔ Blind.c19 := Iff.rfl

theorem c20_equiv : c20 ↔ Blind.c20 := Iff.rfl

theorem c21_equiv : c21 ↔ Blind.c21 := Iff.rfl

theorem c26_equiv : c26 ↔ Blind.c26 := Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c35_equiv : c35 ↔ Blind.c35 := Iff.rfl

theorem c38_equiv : c38 ↔ Blind.c38 := Iff.rfl

theorem c40_equiv : c40 ↔ Blind.c40 := Iff.rfl

theorem c43_equiv : c43 ↔ Blind.c43 := Iff.rfl

/-- Counting `P` among `1, ..., n` by shifting `range n`. -/
lemma c50_count (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range n).filter (fun i => P (i + 1))).card = ((Finset.Icc 1 n).filter P).card := by
  have : (Finset.Icc 1 n).filter P =
      ((Finset.range n).filter (fun i => P (i + 1))).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨x - 1, ⟨by omega, by rwa [Nat.sub_add_cancel h1]⟩, by omega⟩
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hp⟩
  rw [this, Finset.card_map]

theorem c50_equiv : c50 ↔ Blind.c50 := by
  unfold c50 Blind.c50
  constructor
  · rintro ⟨h1, h⟩
    refine ⟨h1, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [← c50_count Odd, ← c50_count Even]; exact h n hn
  · rintro ⟨h1, h⟩
    refine ⟨h1, fun n _ => ?_⟩
    rw [c50_count Odd, c50_count Even]; exact h n

end OldestOpen.Listed.r1u05
