import OldestOpen.Listed.r1u06a
import OldestOpen.Listed.r1u06b
import OldestOpen.Fidelity.r1u06Blind

/-!
# Fidelity check, unit r1u06

Equivalences between the main statements (`OldestOpen.Listed.r1u06`) and the blind statements
(`OldestOpen.Listed.r1u06.Blind`). Not proved because the contents differ: c01 (blind adds the explicit
lists, which the source does not give), c15 (blind: convex polygonal bases, right cones only), c31, c36
(blind's ranges of values), c40 (blind: plane polygons turned by every angle; main: solids turned about an
axis). One side only: c16 (blind; attribution, not statable), c20 (main).
-/

namespace OldestOpen.Listed.r1u06

open EuclideanGeometry Real OldestOpen.Euclid

/-- Blind's count of composites (`1 < k`, not prime) is the main one (not 1, not prime) on `1, …, n`. -/
private lemma equal_iff (n : ℕ) : Blind.EqualIncompComp n ↔ nIncomp n = nComp n := by
  have h1 : nIncomp n = ((Finset.Icc 1 n).filter (fun k => k = 1 ∨ k.Prime)).card := by
    unfold nIncomp incomp; congr 1
  have h2 : nComp n = ((Finset.Icc 1 n).filter (fun k => 1 < k ∧ ¬ k.Prime)).card := by
    unfold nComp incomp
    congr 1
    refine Finset.filter_congr (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    rw [not_or]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
  unfold Blind.EqualIncompComp
  rw [h1, h2]

theorem c02_equiv : OldestOpen.Listed.r1u06.c02 ↔ Blind.c02 := by
  unfold OldestOpen.Listed.r1u06.c02 Blind.c02
  simp only [equal_iff]

theorem c03_equiv : OldestOpen.Listed.r1u06.c03 ↔ Blind.c03 := by
  unfold OldestOpen.Listed.r1u06.c03 Blind.c03
  simp only [equal_iff]

theorem c04_equiv : OldestOpen.Listed.r1u06.c04 ↔ Blind.c04 := by
  unfold OldestOpen.Listed.r1u06.c04 Blind.c04
  rw [show List.range' 1 4 = [1, 2, 3, 4] from rfl]

theorem c05_equiv : OldestOpen.Listed.r1u06.c05 ↔ Blind.c05 := Iff.rfl

theorem c18_equiv : OldestOpen.Listed.r1u06.c18 ↔ Blind.c18 := Iff.rfl

theorem c19_equiv : OldestOpen.Listed.r1u06.c19 ↔ Blind.c19 := by
  unfold OldestOpen.Listed.r1u06.c19 Blind.c19
  refine forall_congr' fun a => forall_congr' fun c => imp_congr_right fun _ =>
    imp_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · rintro ⟨x, y, hx, hy, h1, h2⟩; exact ⟨y, x, hy, hx, h1, h2⟩
    · rintro ⟨u, v, hu, hv, h1, h2⟩; exact ⟨v, u, hv, hu, h1, h2⟩
  · constructor
    · intro h u v hu hv h1 h2; exact h v u hv hu h1 h2
    · intro h x y hx hy h1 h2; exact h y x hy hx h1 h2

private lemma tri_div (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)

theorem c21_equiv : OldestOpen.Listed.r1u06.c21 ↔ Blind.c21 := by
  unfold OldestOpen.Listed.r1u06.c21 Blind.c21 hexagonal triangular
  refine and_congr ?_ (not_congr ?_)
  · constructor
    · intro h n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, rfl⟩
      · obtain ⟨m, _, hm⟩ := h _ ⟨n, hn, rfl⟩
        exact ⟨m, by rw [← hm, Nat.mul_div_cancel_left _ two_pos]⟩
    · rintro h k ⟨n, hn, rfl⟩
      obtain ⟨m, hm⟩ := h n
      refine ⟨m, ?_, by rw [hm, tri_div]⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have : 1 ≤ n * (2 * n - 1) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        rw [hm] at this; norm_num at this
      · exact hm0
  · constructor
    · intro h k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact ⟨0, rfl⟩
      · obtain ⟨n, _, hn⟩ := h _ ⟨k, hk, tri_div k⟩
        exact ⟨n, hn⟩
    · rintro h T ⟨m, hm1, hm⟩
      obtain ⟨n, hn⟩ := h m
      rw [← hm, Nat.mul_div_cancel_left _ two_pos] at hn
      refine ⟨n, ?_, hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have : 1 ≤ m * (m + 1) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        rw [← hm, hn] at this; norm_num at this
      · exact hn0

theorem c25_equiv : OldestOpen.Listed.r1u06.c25 ↔ Blind.c25 := by
  unfold OldestOpen.Listed.r1u06.c25 Blind.c25
  constructor
  · rintro h ⟨p, q, hq, hpq⟩
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have : 0 < 2 * q ^ 2 := by positivity
        omega
      · exact hp
    exact h q p (by exact_mod_cast hq) (by exact_mod_cast hp) (by exact_mod_cast hpq)
      ⟨p, q, hp, hq, mul_comm _ _⟩
  · rintro h s d hs _ hds ⟨m, n, _, hn, hmn⟩
    apply h
    refine ⟨m, n, hn, ?_⟩
    have e : (m : ℝ) ^ 2 * s ^ 2 = 2 * (n : ℝ) ^ 2 * s ^ 2 := by
      linear_combination (-(m * s + n * d)) * hmn + (n : ℝ) ^ 2 * hds
    have := mul_right_cancel₀ (pow_ne_zero 2 hs.ne') e
    exact_mod_cast this

theorem c26_equiv : OldestOpen.Listed.r1u06.c26 ↔ Blind.c26 := Iff.rfl

theorem c28_equiv : OldestOpen.Listed.r1u06.c28 ↔ Blind.c28 := Iff.rfl

private lemma right_angle_iff (P A B : Pt) : ∠ P A B = π / 2 ↔ inner ℝ (P - A) (B - A) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  rfl

theorem c30_equiv : OldestOpen.Listed.r1u06.c30 ↔ Blind.c30 := by
  unfold OldestOpen.Listed.r1u06.c30 Blind.c30
  constructor
  · intro h A B C D hAB _ _ h1 h2
    rw [Set.disjoint_left]
    intro X hX1 hX2
    exact h A B C D hAB ((right_angle_iff _ _ _).2 h1) ((right_angle_iff _ _ _).2 h2) ⟨X, hX1, hX2⟩
  · rintro h A B P Q hAB hP hQ ⟨X, hX1, hX2⟩
    rw [right_angle_iff] at hP hQ
    by_cases hPA : P = A <;> by_cases hQB : Q = B
    · subst hPA hQB
      have h1 : X = P := by simpa using hX1
      have h2 : X = Q := by simpa using hX2
      exact hAB (h1.symm.trans h2)
    · subst hPA
      have h1 : X = P := by simpa using hX1
      subst h1
      have hC : X + (Q - B) ≠ X := by
        intro hC; apply hQB
        rw [← sub_eq_zero, ← add_sub_cancel_left X (Q - B), hC, sub_self]
      have hi : inner ℝ (X + (Q - B) - X) (B - X) = 0 := by
        rw [add_sub_cancel_left, ← neg_sub X B, inner_neg_right, hQ, neg_zero]
      exact Set.disjoint_left.1 (h X B (X + (Q - B)) Q hAB hC hQB hi hQ)
        (by apply left_mem_affineSpan_pair) hX2
    · subst hQB
      have h2 : X = Q := by simpa using hX2
      subst h2
      have hD : X + (P - A) ≠ X := by
        intro hD; apply hPA
        rw [← sub_eq_zero, ← add_sub_cancel_left X (P - A), hD, sub_self]
      have hi : inner ℝ (X + (P - A) - X) (A - X) = 0 := by
        rw [add_sub_cancel_left, ← neg_sub X A, inner_neg_right, hP, neg_zero]
      exact Set.disjoint_left.1 (h A X P (X + (P - A)) hAB hPA hD hP hi) hX1
        (by apply left_mem_affineSpan_pair)
    · exact Set.disjoint_left.1 (h A B P Q hAB hPA hQB hP hQ) hX1 hX2

theorem c32_equiv : OldestOpen.Listed.r1u06.c32 ↔ Blind.c32 := Iff.rfl

theorem c33_equiv : OldestOpen.Listed.r1u06.c33 ↔ Blind.c33 := Iff.rfl

theorem c34_equiv : OldestOpen.Listed.r1u06.c34 ↔ Blind.c34 := Iff.rfl

theorem c35_equiv : OldestOpen.Listed.r1u06.c35 ↔ Blind.c35 := by
  unfold OldestOpen.Listed.r1u06.c35 Blind.c35
  constructor
  · intro h A B C _ hAB hAC hd
    exact h B C A hAB hAC (by rw [dist_comm A, hd, dist_comm])
  · intro h A B C hCA hCB hd
    by_cases hAB : A = B
    · subst hAB
      rw [midpoint_self, dist_self, dist_eq_zero] at hd
      exact (hCA hd).elim
    · exact h C A B hAB hCA hCB (by rw [dist_comm, hd, dist_comm])

theorem c42_equiv : OldestOpen.Listed.r1u06.c42 ↔ Blind.c42 := by
  unfold OldestOpen.Listed.r1u06.c42 Blind.c42
  constructor
  · intro h A B C D hAB _ hs; exact h A B C D hAB hs
  · intro h A B C D hAB hs; exact h A B C D hAB hs.left_ne_right hs

theorem c45_equiv : OldestOpen.Listed.r1u06.c45 ↔ Blind.c45 := by
  unfold OldestOpen.Listed.r1u06.c45 Blind.c45
  constructor
  · intro h n hn
    have := Set.ext_iff.1 h n
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rw [← this]
    exact ⟨fun hk => ⟨hn, hk⟩, fun h => h.2⟩
  · intro h
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, hk⟩; exact (h n hn).1 hk
    · intro hn
      have h3 : 3 ≤ n := by rcases hn with rfl | rfl | rfl <;> norm_num
      exact ⟨h3, (h n h3).2 hn⟩

theorem c46_equiv : OldestOpen.Listed.r1u06.c46 ↔ Blind.c46 := by
  have e3 : arccos (-1 / √5) = arccos (-(√5) / 5) := by
    congr 1
    rw [neg_div, neg_div, neg_inj, div_eq_div_iff (by positivity) (by norm_num),
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have e4 : arccos (-(√5 / 3)) = arccos (-(√5) / 3) := by rw [neg_div]
  show ((∃ k : ℕ, (k : ℝ) * arccos (1 / 3) = 2 * π) ∧ (∃ k : ℕ, (k : ℝ) * (π / 2) = 2 * π) ∧
      ¬ (∃ k : ℕ, (k : ℝ) * arccos (-1 / 3) = 2 * π) ∧
      ¬ (∃ k : ℕ, (k : ℝ) * arccos (-1 / √5) = 2 * π) ∧
      ¬ (∃ k : ℕ, (k : ℝ) * arccos (-(√5 / 3)) = 2 * π)) ↔ Blind.c46
  rw [e3, e4]
  unfold Blind.c46
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ s
    fin_cases s
    · exact iff_of_true h0 (Or.inl rfl)
    · exact iff_of_true h1 (Or.inr rfl)
    · exact iff_of_false h2 (by decide)
    · exact iff_of_false h3 (by decide)
    · exact iff_of_false h4 (by decide)
  · intro h
    exact ⟨(h 0).2 (Or.inl rfl), (h 1).2 (Or.inr rfl), fun hk => absurd ((h 2).1 hk) (by decide),
      fun hk => absurd ((h 3).1 hk) (by decide), fun hk => absurd ((h 4).1 hk) (by decide)⟩

theorem c47_equiv : OldestOpen.Listed.r1u06.c47 ↔ Blind.c47 := by
  unfold OldestOpen.Listed.r1u06.c47 Blind.c47
  constructor
  · intro h hmem
    obtain ⟨q, hq⟩ := Set.mem_range.1 hmem
    have hq0 : (0 : ℝ) < q := by rw [hq]; positivity
    have hnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq0)
    have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hm : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
    have hqe : (q : ℝ) * q.den = q.num.toNat := by
      rw [hm, Rat.cast_def, div_mul_cancel₀ _ hden.ne']
    have h2 : ((q.num.toNat : ℕ) : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 := by
      rw [← hqe, hq, mul_pow, Real.sq_sqrt (by norm_num)]
    exact h q.den q.num.toNat hden h2 ⟨1, q.num.toNat, q.den, one_pos, by ring, by ring⟩
  · rintro h s d hs hds ⟨w, m, n, hw, hd, hsn⟩
    have hn : (n : ℝ) ≠ 0 := by
      rintro h0; rw [h0, zero_mul] at hsn; linarith
    rw [hd, hsn] at hds
    have e : ((m : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2) * w ^ 2 = 0 := by linear_combination hds
    have hmn2 : (m : ℝ) ^ 2 = 2 * (n : ℝ) ^ 2 := by
      rcases mul_eq_zero.1 e with h1 | h1
      · linarith
      · exact absurd h1 (pow_pos hw 2).ne'
    have key : ((m : ℝ) / n) ^ 2 = 2 := by
      rw [div_pow, hmn2, mul_div_assoc, div_self (pow_ne_zero 2 hn), mul_one]
    have hs2 : √2 = (m : ℝ) / n := by
      rw [← key, Real.sqrt_sq (by positivity)]
    exact h (Set.mem_range.2 ⟨(m : ℚ) / n, by push_cast; exact hs2.symm⟩)

theorem c48_equiv : OldestOpen.Listed.r1u06.c48 ↔ Blind.c48 := Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r1u06.c49 ↔ Blind.c49 := Iff.rfl

theorem c50_equiv : OldestOpen.Listed.r1u06.c50 ↔ Blind.c50 := by
  unfold OldestOpen.Listed.r1u06.c50 Blind.c50
  constructor
  · intro h A B C _ hAB hAC _ hd
    exact h B C A hAB hAC (by rw [dist_comm A, hd, dist_comm])
  · intro h A B C hCA hCB hd
    by_cases hAB : A = B
    · subst hAB
      rw [midpoint_self, dist_self, dist_eq_zero] at hd
      exact (hCA hd).elim
    · exact h C A B hAB hCA hCB (by rw [dist_midpoint_left, dist_midpoint_right])
        (by rw [dist_comm, hd, dist_comm])

end OldestOpen.Listed.r1u06
