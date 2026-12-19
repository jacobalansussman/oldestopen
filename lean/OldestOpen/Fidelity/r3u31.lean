import OldestOpen.Listed.r3u31a
import OldestOpen.Listed.r3u31b
import OldestOpen.Fidelity.r3u31Blind

/-!
# r3u31 (Geminus, Introduction to the Phenomena): equivalence of main and blind statements

Each proof rewrites one statement into the other (the two models of a parallel's size, the order
of the letters, a witness taken as a difference); none uses the truth of either side.
The remaining records differ in content or are left unproved; see
`work/list/lean-out/r3u31-fidelity.json`.
-/

namespace OldestOpen.Listed.r3u31.Fidelity

open Real

/-- the blind size of the parallel `z = sin x` is the main size `cos x` -/
lemma rad_sin (x : ℝ) (h : 0 ≤ cos x) : Blind.radius (sin x) = Ha.radius x := by
  unfold Blind.radius Ha.radius
  rw [show 1 - sin x ^ 2 = cos x ^ 2 by nlinarith [sin_sq_add_cos_sq x]]
  exact Real.sqrt_sq h

theorem c03_equiv : OldestOpen.Listed.r3u31.c03 ↔ OldestOpen.Listed.r3u31.Blind.c03 := by
  simp only [OldestOpen.Listed.r3u31.c03, Blind.c03, Ha.alt, Blind.alt, Blind.dot, Ha.zenith,
    Blind.zen, Ha.NP, Ha.SP]

theorem c04_equiv : OldestOpen.Listed.r3u31.c04 ↔ OldestOpen.Listed.r3u31.Blind.c04 := by
  have key : ∀ ε φ : ℝ, 0 < ε → 0 < φ → φ < π / 2 - ε →
      Blind.radius (sin ε) = Ha.radius ε ∧ Blind.radius (-sin ε) = Ha.radius (-ε) ∧
      Blind.radius 0 = Ha.radius 0 ∧ Blind.radius (cos φ) = Ha.radius (π / 2 - φ) ∧
      Blind.radius (-cos φ) = Ha.radius (-(π / 2 - φ)) := by
    intro ε φ he hp hpe
    have c1 : 0 ≤ cos ε := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have c2 : 0 ≤ cos (π / 2 - φ) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    refine ⟨rad_sin ε c1, ?_, ?_, ?_, ?_⟩
    · rw [← sin_neg]; exact rad_sin (-ε) (by rw [cos_neg]; exact c1)
    · simp [Blind.radius, Ha.radius]
    · rw [← sin_pi_div_two_sub]; exact rad_sin (π / 2 - φ) c2
    · rw [← sin_pi_div_two_sub, ← sin_neg]; exact rad_sin (-(π / 2 - φ)) (by rw [cos_neg]; exact c2)
  constructor
  · rintro h ε φ ⟨he, hp, hpe⟩
    obtain ⟨k1, k2, k3, k4, k5⟩ := key ε φ he hp (by linarith)
    obtain ⟨⟨a, b⟩, c, d, e, f⟩ := h ε φ he hp (by linarith)
    rw [k1, k2, k3, k4, k5]; exact ⟨a, b, c, e, d, f⟩
  · intro h ε φ he hp hpe
    obtain ⟨k1, k2, k3, k4, k5⟩ := key ε φ he hp hpe
    have := h ε φ ⟨he, hp, by linarith⟩
    rw [k1, k2, k3, k4, k5] at this
    obtain ⟨a, b, c, e, d, f⟩ := this
    exact ⟨⟨a, b⟩, c, d, e, f⟩

theorem c09_equiv : OldestOpen.Listed.r3u31.c09 ↔ OldestOpen.Listed.r3u31.Blind.c09 := by
  have key : ∀ ε φ : ℝ, 0 < ε → ε < π / 2 → 0 < φ → φ < π / 2 →
      (Blind.radius (sin ε) < Blind.radius (cos φ) ↔ Ha.radius ε < Ha.radius (π / 2 - φ)) ∧
      ((cos φ < sin ε ∧ 0 < cos φ ∧ -cos φ < 0 ∧ -sin ε < -cos φ) ↔
        (π / 2 - φ < ε ∧ 0 < π / 2 - φ ∧ -(π / 2 - φ) < 0 ∧ -ε < -(π / 2 - φ))) := by
    intro ε φ h1 h2 h3 h4
    have c1 : 0 ≤ cos ε := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have c2 : 0 ≤ cos (π / 2 - φ) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have e1 : cos φ < sin ε ↔ π / 2 - φ < ε := by
      rw [← sin_pi_div_two_sub]
      exact strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have e2 : 0 < cos φ ↔ 0 < π / 2 - φ :=
      ⟨fun _ => by linarith, fun _ => cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
    refine ⟨?_, ?_⟩
    · rw [rad_sin ε c1, ← sin_pi_div_two_sub, rad_sin _ c2]
    · constructor
      · rintro ⟨a, b, -, -⟩
        have := e1.1 a; have := e2.1 b
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨a, b, -, -⟩
        have := e1.2 a; have := e2.2 b
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  constructor
  · intro h ε φ h1 h2 h3 h4 hr
    obtain ⟨k1, k2⟩ := key ε φ h1 h2 h3 h4
    exact k2.2 (h ε φ h1 h2 h3 h4 (k1.1 hr))
  · intro h ε φ h1 h2 h3 h4 hr
    obtain ⟨k1, k2⟩ := key ε φ h1 h2 h3 h4
    exact k2.1 (h ε φ h1 h2 h3 h4 (k1.2 hr))

theorem c32_equiv : OldestOpen.Listed.r3u31.c32 ↔ OldestOpen.Listed.r3u31.Blind.c32 := by
  unfold OldestOpen.Listed.r3u31.c32 Blind.c32
  constructor
  · rintro ⟨h1, h2⟩ F H m hpos h
    have hpos' : (0 : ℝ) < F + H := by exact_mod_cast hpos
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · subst hm
      have hq : ((29 * H + 30 * F : ℚ) : ℝ) = (((H + F) * (59 / 2) : ℚ) : ℝ) := by
        push_cast; linarith
      exact (h1 H F (by exact_mod_cast hq)).symm
    · set q : ℚ := (29 * H + 30 * F) / (H + F) with hqdef
      have hpq : (0 : ℚ) < H + F := by exact_mod_cast (by omega : 0 < H + F)
      have hqm : (q : ℝ) = m := by
        rw [hqdef]; push_cast
        rw [div_eq_iff (by linarith)]
        linarith
      have hq : 59 / 2 < q := by
        have : ((59 / 2 : ℚ) : ℝ) < (q : ℝ) := by rw [hqm]; push_cast; linarith
        exact_mod_cast this
      exact h2 q hq H F (by omega) (by rw [hqdef]; field_simp)
  · intro h
    refine ⟨fun H F hHF => ?_, fun m hm H F hpos hHF => ?_⟩
    · rcases Nat.eq_zero_or_pos (F + H) with h0 | h0
      · omega
      · have hr : (30 * F + 29 * H : ℝ) = (F + H) * 29.5 := by
          have : ((29 * H + 30 * F : ℚ) : ℝ) = (((H + F) * (59 / 2) : ℚ) : ℝ) := by
            rw [hHF]
          push_cast at this; norm_num; linarith
        exact ((h F H 29.5 h0 hr).1 rfl).symm
    · have hr : (30 * F + 29 * H : ℝ) = (F + H) * (m : ℝ) := by
        have : ((29 * H + 30 * F : ℚ) : ℝ) = (((H + F) * m : ℚ) : ℝ) := by rw [hHF]
        push_cast at this; linarith
      have hm' : (29.5 : ℝ) < m := by
        have : ((59 / 2 : ℚ) : ℝ) < (m : ℝ) := by exact_mod_cast hm
        push_cast at this; norm_num; linarith
      exact (h F H m (by omega) hr).2 hm'

theorem c50_equiv : OldestOpen.Listed.r3u31.c50 ↔ OldestOpen.Listed.r3u31.Blind.c50 := by
  unfold OldestOpen.Listed.r3u31.c50 Blind.c50
  constructor
  · intro h a b c ha hab hbc he
    exact h a b c (b - a) ha (by omega) (by omega) (by omega)
  · intro h a b c d ha hd hb hc
    exact h a b c ha (by omega) (by omega) (by omega)

end OldestOpen.Listed.r3u31.Fidelity
