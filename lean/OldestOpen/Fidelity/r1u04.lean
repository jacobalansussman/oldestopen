import OldestOpen.Listed.r1u04a
import OldestOpen.Listed.r1u04b
import OldestOpen.Fidelity.r1u04Blind

/-!
# r1u04: fidelity of the main statements against the blind ones

Each `<name>_equiv` turns one statement into the other.
-/

namespace OldestOpen.Fidelity.r1u04

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry Real MeasureTheory

private theorem cons_trans {S T : Set Pt} {p : Pt} (hT : ∀ t ∈ T, Constructible S t)
    (h : Constructible T p) : Constructible S p := by
  induction h with
  | base hp => exact hT _ hp
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

private theorem area_closedBall_eq (O : Pt) (r : ℝ) :
    area (Metric.closedBall O r) = area (Metric.ball O r) := by
  unfold area; rw [Measure.addHaar_closedBall_eq_addHaar_ball]

theorem c01_equiv : OldestOpen.Listed.r1u04.c01 ↔ OldestOpen.Listed.r1u04.Blind.c01 := by
  constructor
  · intro hm O A
    by_cases h : O = A
    · subst h
      refine ⟨O, O, .base (by simp), .base (by simp), ?_⟩
      simp [area]
    · obtain ⟨A', B', _, _, hA, hB, _, _, _, harea⟩ := hm O A h
      exact ⟨A', B', hA, hB, by rw [harea, area_closedBall_eq]⟩
  · intro hb O P hOP
    obtain ⟨X, Y, hX, hY, hXY⟩ := hb O P
    have hpos : 0 < area (Metric.ball O (dist P O)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ (dist_pos.2 (Ne.symm hOP))).ne'
        measure_ball_lt_top.ne
    rw [area_closedBall_eq] at hXY
    have hne : X ≠ Y := by
      rintro rfl
      rw [dist_self] at hXY
      linarith
    obtain ⟨D, E, hD, hE, h1, h2, h3, a1, a2, a3, a4⟩ := Prop46_true X Y hne
    have lift : ∀ t ∈ ({X, Y} : Set Pt), Constructible {O, P} t := by
      rintro t (rfl | rfl)
      exacts [hX, hY]
    refine ⟨X, D, E, Y, hX, cons_trans lift hD, cons_trans lift hE, hY,
      ⟨?_, h1.trans h2.symm, h2.trans h3.symm, h3.trans (dist_comm X Y), a1, a2, a3, a4⟩, ?_⟩
    · intro h
      rw [← h, dist_self] at h1
      exact hne (dist_eq_zero.1 h1.symm)
    · rw [h1, hXY]

theorem c08_equiv : OldestOpen.Listed.r1u04.c08 ↔ OldestOpen.Listed.r1u04.Blind.c08 := Iff.rfl

private theorem keyR (n k : ℕ) (hn : 3 ≤ n) :
    (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π ↔ k * (n - 2) = 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e : m + 3 - 2 = m + 1 := by omega
  rw [e]
  have hpos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have r : (k : ℝ) * ((((m + 3 : ℕ) : ℝ) - 2) * π / ((m + 3 : ℕ) : ℝ)) =
      ((k : ℝ) * ((m : ℝ) + 1)) * π / ((m : ℝ) + 3) := by push_cast; ring
  rw [r, div_eq_iff hpos.ne']
  constructor
  · intro h
    have h' : ((k : ℝ) * ((m : ℝ) + 1)) * π = (2 * ((m : ℝ) + 3)) * π := by rw [h]; ring
    have := mul_right_cancel₀ pi_ne_zero h'
    exact_mod_cast this
  · intro h
    have h' : (k : ℝ) * ((m : ℝ) + 1) = 2 * ((m : ℝ) + 3) := by exact_mod_cast h
    rw [h']; ring

private theorem keyQ (n k : ℕ) (hn : 3 ≤ n) :
    (k : ℚ) * (2 * ((n : ℚ) - 2) / n) = 4 ↔ k * (n - 2) = 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e : m + 3 - 2 = m + 1 := by omega
  rw [e]
  have hpos : (0 : ℚ) < (m : ℚ) + 3 := by positivity
  have r : (k : ℚ) * (2 * (((m + 3 : ℕ) : ℚ) - 2) / ((m + 3 : ℕ) : ℚ)) =
      2 * ((k : ℚ) * ((m : ℚ) + 1)) / ((m : ℚ) + 3) := by push_cast; ring
  rw [r, div_eq_iff hpos.ne']
  constructor
  · intro h
    have h' : (k : ℚ) * ((m : ℚ) + 1) = 2 * ((m : ℚ) + 3) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (k : ℚ) * ((m : ℚ) + 1) = 2 * ((m : ℚ) + 3) := by exact_mod_cast h
    rw [h']; ring

theorem c11_equiv : OldestOpen.Listed.r1u04.c11 ↔ OldestOpen.Listed.r1u04.Blind.c11 := by
  constructor
  · intro hm n k hn
    rw [keyQ n k hn]
    constructor
    · intro h
      have hmem : n ∈ {n : ℕ | 3 ≤ n ∧ ∃ k : ℕ, (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π} :=
        ⟨hn, k, (keyR n k hn).2 h⟩
      rw [hm] at hmem
      rcases hmem with rfl | rfl | rfl
      · left; exact ⟨rfl, by omega⟩
      · right; left; exact ⟨rfl, by omega⟩
      · right; right; exact ⟨rfl, by omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  · intro hb
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, k, hk⟩
      rcases (hb n k hn).1 ((keyQ n k hn).2 ((keyR n k hn).1 hk)) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
        simp [h]
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, 6, (keyR 3 6 (by norm_num)).2
          ((keyQ 3 6 (by norm_num)).1 ((hb 3 6 (by norm_num)).2 (Or.inl ⟨rfl, rfl⟩)))⟩
      · exact ⟨by norm_num, 4, (keyR 4 4 (by norm_num)).2
          ((keyQ 4 4 (by norm_num)).1 ((hb 4 4 (by norm_num)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      · exact ⟨by norm_num, 3, (keyR 6 3 (by norm_num)).2
          ((keyQ 6 3 (by norm_num)).1 ((hb 6 3 (by norm_num)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩

theorem c12_equiv : OldestOpen.Listed.r1u04.c12 ↔ OldestOpen.Listed.r1u04.Blind.c12 := Iff.rfl

theorem c15_equiv : OldestOpen.Listed.r1u04.c15 ↔ OldestOpen.Listed.r1u04.Blind.c15 := Iff.rfl

private theorem pang_polar (ρ φ : ℝ) (hρ : 0 < ρ) (h0 : 0 ≤ φ) (hπ : φ ≤ π) :
    OldestOpen.Listed.r1u04.Blind.pang (ρ * Real.cos φ, ρ * Real.sin φ) = φ := by
  unfold OldestOpen.Listed.r1u04.Blind.pang
  dsimp only
  have : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  rw [this, Real.sqrt_sq hρ.le, mul_div_cancel_left₀ _ hρ.ne', arccos_cos h0 hπ]

theorem c23_equiv : OldestOpen.Listed.r1u04.c23 ↔ OldestOpen.Listed.r1u04.Blind.c23 := by
  have hφ : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 ≤ π / 2 * (1 - t) ∧ π / 2 * (1 - t) ≤ π := by
    intro t h0 h1
    constructor
    · exact mul_nonneg (by positivity) (by linarith)
    · nlinarith [pi_pos]
  constructor
  · intro hm a ha p ⟨t, ⟨ht0, ht1⟩, ρ, hρ, hp, hp2⟩
    have := hm a t ρ p ha ht0 ht1 hρ hp hp2
    have hpa : OldestOpen.Listed.r1u04.Blind.pang p = π / 2 * (1 - t) := by
      rw [hp]; exact pang_polar ρ _ hρ (hφ t ht0 ht1).1 (hφ t ht0 ht1).2
    rw [hpa]; exact this
  · intro hb a τ ρ Z ha h0 h1 hρ hZ hZ2
    have := hb a ha Z ⟨τ, ⟨h0, h1⟩, ρ, hρ, hZ, hZ2⟩
    have hpa : OldestOpen.Listed.r1u04.Blind.pang Z = π / 2 * (1 - τ) := by
      rw [hZ]; exact pang_polar ρ _ hρ (hφ τ h0 h1).1 (hφ τ h0 h1).2
    rwa [hpa] at this

theorem c28_equiv : OldestOpen.Listed.r1u04.c28 ↔ OldestOpen.Listed.r1u04.Blind.c28 := by
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨by norm_num, by norm_num, d, h1.symm, h2.symm, h3.symm⟩
  · rintro ⟨_, _, d, h1, h2, h3⟩
    exact ⟨d, h1.symm, h2.symm, h3.symm⟩

private theorem gens (n : ℕ) (h2 : 2 ≤ n) :
    OldestOpen.Listed.r1u04.generates n ↔ ∃ k, 2 ≤ k ∧ n * k ≤ 10 := by
  unfold OldestOpen.Listed.r1u04.generates
  constructor
  · rintro ⟨b, hb, h⟩; exact ⟨b, (Finset.mem_Icc.1 hb).1, h⟩
  · rintro ⟨k, hk, h⟩; exact ⟨k, Finset.mem_Icc.2 ⟨hk, by nlinarith⟩, h⟩

private theorem gend (n : ℕ) (h10 : n ≤ 10) :
    OldestOpen.Listed.r1u04.generated n ↔ ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ a * b = n := by
  unfold OldestOpen.Listed.r1u04.generated
  constructor
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, (Finset.mem_Icc.1 ha).1, (Finset.mem_Icc.1 hb).1, h⟩
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨a, Finset.mem_Icc.2 ⟨ha, by nlinarith⟩, b, Finset.mem_Icc.2 ⟨hb, by nlinarith⟩, h⟩

theorem c29_equiv : OldestOpen.Listed.r1u04.c29 ↔ OldestOpen.Listed.r1u04.Blind.c29 := by
  constructor
  · intro hm n h2 h10
    have := hm n (Finset.mem_Icc.2 ⟨h2, h10⟩)
    rwa [gens n h2, gend n h10] at this
  · intro hb n hn
    obtain ⟨h2, h10⟩ := Finset.mem_Icc.1 hn
    rw [gens n h2, gend n h10]
    exact hb n h2 h10

theorem c32_equiv : OldestOpen.Listed.r1u04.c32 ↔ OldestOpen.Listed.r1u04.Blind.c32 := by
  constructor
  · intro hm s t hs ht h
    have h' : t ^ 2 = (2 * s) ^ 2 := by rw [h, hm s hs]
    exact (pow_left_inj₀ ht.le (by positivity) two_ne_zero).1 h'
  · intro hb s hs
    have := hb s (√2 * s) hs (by positivity) (by rw [mul_pow, Real.sq_sqrt (by norm_num)])
    rw [← this, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem c33_equiv : OldestOpen.Listed.r1u04.c33 ↔ OldestOpen.Listed.r1u04.Blind.c33 := by
  constructor
  · intro hm t ht h
    exact ⟨by norm_num, by norm_num, hm t ht.le h⟩
  · intro hb s hs h
    have hpos : 0 < s := lt_of_le_of_ne hs (by rintro rfl; norm_num at h)
    exact (hb s hpos h).2.2

theorem c38_equiv : OldestOpen.Listed.r1u04.c38 ↔ OldestOpen.Listed.r1u04.Blind.c38 := by
  constructor
  · intro h
    refine ⟨?_, ?_, h⟩
    · simpa using h 3 (by norm_num) (by norm_num) (by rintro ⟨r, hr⟩; (have : r ≤ 2 := by nlinarith); interval_cases r <;> omega)
    · simpa using h 5 (by norm_num) (by norm_num) (by rintro ⟨r, hr⟩; (have : r ≤ 2 := by nlinarith); interval_cases r <;> omega)
  · intro h
    exact h.2.2

theorem c39_equiv : OldestOpen.Listed.r1u04.c39 ↔ OldestOpen.Listed.r1u04.Blind.c39 := Iff.rfl

theorem c40_equiv : OldestOpen.Listed.r1u04.c40 ↔ OldestOpen.Listed.r1u04.Blind.c40 :=
  ⟨fun h n m => h m n, fun h m n => h n m⟩

theorem c41_equiv : OldestOpen.Listed.r1u04.c41 ↔ OldestOpen.Listed.r1u04.Blind.c41 := by
  constructor
  · rintro hm n m hm0 ⟨k, rfl⟩ hn
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0)
    have := hm k n hk (fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩)
    simpa only [Nat.cast_pow] using this
  · intro hb k n hk hn
    have := hb n (k ^ 3) (by positivity) ⟨k, rfl⟩ (fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩)
    simpa only [Nat.cast_pow] using this

theorem c42_equiv : OldestOpen.Listed.r1u04.c42 ↔ OldestOpen.Listed.r1u04.Blind.c42 := Iff.rfl

theorem c46_equiv : OldestOpen.Listed.r1u04.c46 ↔ OldestOpen.Listed.r1u04.Blind.c46 := Iff.rfl

theorem c47_equiv : OldestOpen.Listed.r1u04.c47 ↔ OldestOpen.Listed.r1u04.Blind.c47 := Iff.rfl

theorem c48_equiv : OldestOpen.Listed.r1u04.c48 ↔ OldestOpen.Listed.r1u04.Blind.c48 := Iff.rfl

theorem c49_equiv : OldestOpen.Listed.r1u04.c49 ↔ OldestOpen.Listed.r1u04.Blind.c49 := Iff.rfl

theorem c50_equiv : OldestOpen.Listed.r1u04.c50 ↔ OldestOpen.Listed.r1u04.Blind.c50 :=
  ⟨fun h n m => h m n, fun h m n => h n m⟩

end OldestOpen.Fidelity.r1u04
