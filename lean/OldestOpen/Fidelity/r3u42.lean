import OldestOpen.Listed.r3u42a
import OldestOpen.Listed.r3u42b
import OldestOpen.Fidelity.r3u42Blind

/-!
# Fidelity check, unit r3u42: main statements against the blind ones.
-/

namespace OldestOpen.Listed.r3u42.Fidelity

open Real EuclideanGeometry OldestOpen.Euclid MeasureTheory Metric

theorem c02_equiv : OldestOpen.Listed.r3u42.c02 ↔ OldestOpen.Listed.r3u42.Blind.c02 := Iff.rfl

theorem c04_equiv : OldestOpen.Listed.r3u42.c04 ↔ OldestOpen.Listed.r3u42.Blind.c04 := by
  unfold OldestOpen.Listed.r3u42.c04 OldestOpen.Listed.r3u42.Blind.c04
    OldestOpen.Listed.r3u42.Blind.Superparticular
  decide

theorem c05_equiv : OldestOpen.Listed.r3u42.c05 ↔ OldestOpen.Listed.r3u42.Blind.c05 := Iff.rfl

theorem c08_equiv : OldestOpen.Listed.r3u42.c08 ↔ OldestOpen.Listed.r3u42.Blind.c08 := by
  unfold OldestOpen.Listed.r3u42.c08 OldestOpen.Listed.r3u42.Blind.c08
  norm_num

theorem c10_equiv : OldestOpen.Listed.r3u42.c10 ↔ OldestOpen.Listed.r3u42.Blind.c10 := Iff.rfl

theorem c11_equiv : OldestOpen.Listed.r3u42.c11 ↔ OldestOpen.Listed.r3u42.Blind.c11 := by
  have hG : ∀ n, OldestOpen.Listed.r3u42.Ha.Gens n ↔ OldestOpen.Listed.r3u42.Blind.Generates n := by
    intro n
    constructor
    · rintro ⟨m, -, h2, h3⟩; exact ⟨m, h2, h3⟩
    · rintro ⟨m, h2, h3⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨2, by norm_num, le_refl _, by simp⟩
      · exact ⟨m, by nlinarith, h2, h3⟩
  have hD : ∀ n, n ≤ 10 →
      (OldestOpen.Listed.r3u42.Ha.Gend n ↔ OldestOpen.Listed.r3u42.Blind.Generated n) := by
    intro n hn
    constructor
    · rintro ⟨a, -, b, -, ha, hb, h⟩; exact ⟨a, b, ha, hb, h⟩
    · rintro ⟨a, b, ha, hb, h⟩; exact ⟨a, by nlinarith, b, by nlinarith, ha, hb, h⟩
  unfold OldestOpen.Listed.r3u42.c11 OldestOpen.Listed.r3u42.Blind.c11
  constructor
  · rintro ⟨h1, ⟨h48, h22⟩, ⟨h23, h6⟩, h3, h5, h9, h32, h10⟩
    refine ⟨fun n h2 h10' => ?_, ⟨h22, h48⟩, ⟨h23, (hG 6).not.mp h6⟩,
      ⟨(hD 3 (by norm_num)).not.mp h3, (hD 5 (by norm_num)).not.mp h5⟩, h9, h32, h10⟩
    rw [← hG, ← hD n h10']; exact h1 n (by omega) h2
  · rintro ⟨h1, ⟨h22, h48⟩, ⟨h23, h6⟩, ⟨h3, h5⟩, h9, h32, h10⟩
    refine ⟨fun n h11 h2 => ?_, ⟨h48, h22⟩, ⟨h23, (hG 6).not.mpr h6⟩,
      (hD 3 (by norm_num)).not.mpr h3, (hD 5 (by norm_num)).not.mpr h5, h9, h32, h10⟩
    rw [hG, hD n (by omega)]; exact h1 n h2 (by omega)

theorem c12_equiv : OldestOpen.Listed.r3u42.c12 ↔ OldestOpen.Listed.r3u42.Blind.c12 := by
  unfold OldestOpen.Listed.r3u42.c12 OldestOpen.Listed.r3u42.Blind.c12
  constructor
  · rintro ⟨h1, h2, -⟩
    refine ⟨fun a b c ha hb hc h => h1 a b c ha hb hc h, fun n => ?_⟩
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact h2 (k + 1) (by omega)
  · rintro ⟨h1, h2⟩
    have step : ∀ n : ℕ, 1 ≤ n →
        OldestOpen.Listed.r3u42.Ha.compose (1, n, n ^ 2) = (1, n + 1, (n + 1) ^ 2) := by
      intro n hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have e := h2 (k + 1)
      rw [Function.iterate_succ_apply', h2 k] at e
      exact e
    refine ⟨fun a b c ha hb hc h => h1 a b c ha hb hc h, step, ?_, ?_, ?_, ?_⟩
    · have := step 1 le_rfl; norm_num at this; exact this
    · have := step 2 (by norm_num); norm_num at this; exact this
    · have := step 3 (by norm_num); norm_num at this; exact this
    · have := step 4 (by norm_num); norm_num at this; exact this

theorem c14_equiv : OldestOpen.Listed.r3u42.c14 ↔ OldestOpen.Listed.r3u42.Blind.c14 := by
  unfold OldestOpen.Listed.r3u42.c14 OldestOpen.Listed.r3u42.Blind.c14
  constructor
  · rintro ⟨h, -⟩
    exact ⟨fun a b c hc hcb hba he => h a b c (by omega) (by omega) hc (by omega), by norm_num⟩
  · rintro ⟨h, -⟩
    refine ⟨fun a b c ha hb hc he => ?_, by norm_num⟩
    rcases lt_trichotomy b a with hl | hl | hl
    · exact h a b c hc (by omega) hl (by omega)
    · omega
    · have := h c b a ha (by omega) (by omega) (by omega); omega

theorem c15_equiv : OldestOpen.Listed.r3u42.c15 ↔ OldestOpen.Listed.r3u42.Blind.c15 := by
  unfold OldestOpen.Listed.r3u42.c15 OldestOpen.Listed.r3u42.Blind.c15
  constructor
  · rintro ⟨h, -⟩; exact ⟨h, by norm_num⟩
  · rintro ⟨h, -⟩; exact ⟨h, by norm_num⟩

theorem c16_equiv : OldestOpen.Listed.r3u42.c16 ↔ OldestOpen.Listed.r3u42.Blind.c16 := by
  unfold OldestOpen.Listed.r3u42.c16 OldestOpen.Listed.r3u42.Blind.c16
  constructor
  · rintro ⟨-, h, -⟩
    refine ⟨fun a b c h1 h2 h3 h4 => ?_, by norm_num⟩
    obtain ⟨x, y⟩ := h a b c h1 h2 h3 h4
    exact ⟨x, by exact_mod_cast y⟩
  · rintro ⟨h, -⟩
    refine ⟨by norm_num, fun a b c h1 h2 h3 h4 => ?_, by norm_num⟩
    obtain ⟨x, y⟩ := h a b c h1 h2 h3 h4
    exact ⟨x, by exact_mod_cast y⟩

/-- For `B` strictly between `A` and `C`, `BD ⟂ BA` iff `BD ⟂ AC`. -/
lemma perp_iff {A B C : Pt} (hs : Sbtw ℝ A B C) (D : Pt) :
    inner ℝ (A -ᵥ B) (D -ᵥ B) = 0 ↔ inner ℝ (D -ᵥ B) (C -ᵥ A) = 0 := by
  obtain ⟨⟨l, ⟨-, -⟩, hB⟩, hBA, -⟩ := hs
  have hl0 : l ≠ 0 := by rintro rfl; rw [AffineMap.lineMap_apply_zero] at hB; exact hBA hB.symm
  subst hB
  have e : A -ᵥ AffineMap.lineMap A C l = -(l • (C -ᵥ A)) := by
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub]
  rw [e, inner_neg_left, real_inner_smul_left, neg_eq_zero, mul_eq_zero, real_inner_comm]
  simp [hl0]

theorem c17_equiv : OldestOpen.Listed.r3u42.c17 ↔ OldestOpen.Listed.r3u42.Blind.c17 := by
  unfold OldestOpen.Listed.r3u42.c17 OldestOpen.Listed.r3u42.Blind.c17
  constructor
  · intro h A B C hs
    obtain ⟨D, hc, hm, hABD, hADC, hr⟩ := h A B C hs
    refine ⟨D, hc, hm, ?_, ?_, hADC, hr⟩
    · exact (perp_iff hs D).mp
        ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mpr hABD)
    · rintro rfl
      have := hs.angle₁₂₃_eq_pi
      rw [this] at hADC
      linarith [Real.pi_pos]
  · intro h A B C hs
    obtain ⟨D, hc, hm, hi, -, hADC, hr⟩ := h A B C hs
    exact ⟨D, hc, hm,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp ((perp_iff hs D).mpr hi),
      hADC, hr⟩

lemma vol_closedBall (x : OldestOpen.Listed.r3u42.Hb.E3) (r : ℝ) (hr : 0 ≤ r) :
    (volume (closedBall x r)).toReal =
      r ^ 3 * (volume (ball (0 : OldestOpen.Listed.r3u42.Hb.E3) 1)).toReal := by
  rw [Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem c43_equiv : OldestOpen.Listed.r3u42.c43 ↔ OldestOpen.Listed.r3u42.Blind.c43 := by
  unfold OldestOpen.Listed.r3u42.c43 OldestOpen.Listed.r3u42.Blind.c43 OldestOpen.Listed.r3u42.Blind.vol
  constructor
  · intro h g hg
    have := h 0 0 0 0 g hg
    rw [OldestOpen.Listed.r3u42.Hb.vol_ball _ (10 / 2) (by norm_num),
      OldestOpen.Listed.r3u42.Hb.vol_ball _ (80182 / 2) (by norm_num),
      OldestOpen.Listed.r3u42.Hb.vol_ball _ (g / 2) (by positivity),
      OldestOpen.Listed.r3u42.Hb.vol_ball _ (16 * 12 * g / 2) (by positivity)] at this
    rw [vol_closedBall _ (10 / 2) (by norm_num), vol_closedBall _ (80182 / 2) (by norm_num),
      vol_closedBall _ (g / 2) (by positivity), vol_closedBall _ (192 * g / 2) (by positivity)]
    convert this using 2 <;> ring
  · intro h x y z w g hg
    have := h g hg
    rw [vol_closedBall _ (10 / 2) (by norm_num), vol_closedBall _ (80182 / 2) (by norm_num),
      vol_closedBall _ (g / 2) (by positivity), vol_closedBall _ (192 * g / 2) (by positivity)] at this
    rw [OldestOpen.Listed.r3u42.Hb.vol_ball _ (10 / 2) (by norm_num),
      OldestOpen.Listed.r3u42.Hb.vol_ball _ (80182 / 2) (by norm_num),
      OldestOpen.Listed.r3u42.Hb.vol_ball _ (g / 2) (by positivity),
      OldestOpen.Listed.r3u42.Hb.vol_ball _ (16 * 12 * g / 2) (by positivity)]
    convert this using 2 <;> ring

theorem c01_equiv : OldestOpen.Listed.r3u42.c01 ↔ OldestOpen.Listed.r3u42.Blind.c01 := Iff.rfl

theorem c03_equiv : OldestOpen.Listed.r3u42.c03 ↔ OldestOpen.Listed.r3u42.Blind.c03 := Iff.rfl

theorem c07_equiv : OldestOpen.Listed.r3u42.c07 ↔ OldestOpen.Listed.r3u42.Blind.c07 := Iff.rfl

theorem c09_equiv : OldestOpen.Listed.r3u42.c09 ↔ OldestOpen.Listed.r3u42.Blind.c09 := Iff.rfl

theorem c13_equiv : OldestOpen.Listed.r3u42.c13 ↔ OldestOpen.Listed.r3u42.Blind.c13 := Iff.rfl

theorem c20_equiv : OldestOpen.Listed.r3u42.c20 ↔ OldestOpen.Listed.r3u42.Blind.c20 := Iff.rfl

theorem c22_equiv : OldestOpen.Listed.r3u42.c22 ↔ OldestOpen.Listed.r3u42.Blind.c22 := c43_equiv

theorem c35_equiv : OldestOpen.Listed.r3u42.c35 ↔ OldestOpen.Listed.r3u42.Blind.c35 := Iff.rfl

theorem c36_equiv : OldestOpen.Listed.r3u42.c36 ↔ OldestOpen.Listed.r3u42.Blind.c36 := Iff.rfl

theorem c37_equiv : OldestOpen.Listed.r3u42.c37 ↔ OldestOpen.Listed.r3u42.Blind.c37 := Iff.rfl

end OldestOpen.Listed.r3u42.Fidelity
