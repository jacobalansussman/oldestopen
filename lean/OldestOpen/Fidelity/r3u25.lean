import OldestOpen.Listed.r3u25a
import OldestOpen.Listed.r3u25b
import OldestOpen.Fidelity.r3u25Blind

/-!
# Fidelity check for unit r3u25 (Hipparchus, Hypsicles, Polybius, Maitrayaniya Sulbasutra)

Equivalences `cNN_equiv : OldestOpen.Listed.r3u25.cNN ↔ OldestOpen.Listed.r3u25.Blind.cNN`. Each proof turns one
statement into the other: terms in arithmetical progression given as a sequence `t` with `t (i+1) = t i - d` are the
terms `a - i d` (`Ha.ap`), a line cut in extreme and mean ratio given by whole and greater segment is the one given
by its two segments, and the east-end right angle of the Sulbasutra is the west-end one with the poles exchanged.
-/

namespace OldestOpen.Listed.r3u25.Fid

open EuclideanGeometry OldestOpen.Euclid Real
open OldestOpen.Listed.r3u25

theorem c03_equiv : c03 ↔ Blind.c03 := Iff.rfl

theorem c05_equiv : c05 ↔ Blind.c05 := by
  unfold c05 Blind.c05
  have e : ∀ R : ℝ, 2 * π * R * Real.cos (24 * π / 180) = 2 * π * (R * Real.cos (24 * π / 180)) :=
    fun R => by ring
  simp only [e, sub_pos]

theorem c07_equiv : c07 ↔ Blind.c07 := by
  unfold c07 Blind.c07
  constructor
  · intro h k a d hk hd hpos
    have hp : ∀ i, i < 2 * k → 0 < (fun i : ℕ => a - (i : ℝ) * d) i := by
      intro i hi
      have h1 : ((i : ℝ) + 1) ≤ 2 * (k : ℝ) := by exact_mod_cast (show i + 1 ≤ 2 * k by omega)
      show 0 < a - (i : ℝ) * d
      nlinarith
    have := h k (fun i => a - (i : ℝ) * d) d hk hd hp (fun i _ => by push_cast; ring)
    rw [Finset.sum_Ico_eq_sum_range, show 2 * k - k = k by omega]
    simp only [Nat.cast_add] at this ⊢
    linarith
  · intro h n t d hn hd hpos hstep
    have ap := Ha.ap hstep
    have hl : 0 < t 0 - (2 * (n : ℝ) - 1) * d := by
      have h1 := hpos (2 * n - 1) (by omega)
      rw [ap _ (by omega)] at h1
      have e : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rwa [e] at h1
    have := h n (t 0) d hn hd hl
    rw [Finset.sum_Ico_eq_sum_range, show 2 * n - n = n by omega] at this
    rw [Finset.sum_congr rfl (fun i hi => ap i (by simp at hi; omega)),
      Finset.sum_congr rfl (fun i hi => ap (n + i) (by simp at hi; omega))]
    push_cast at this ⊢
    linarith

theorem c08_equiv : c08 ↔ Blind.c08 := by
  unfold c08 Blind.c08
  constructor
  · intro h k a d _ hd hpos
    have hp : ∀ i, i < 2 * k + 1 → 0 < (fun i : ℕ => a - (i : ℝ) * d) i := by
      intro i hi
      have h1 : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show i ≤ 2 * k by omega)
      show 0 < a - (i : ℝ) * d
      nlinarith
    exact h k (fun i => a - (i : ℝ) * d) d hd hp (fun i _ => by push_cast; ring)
  · intro h n t d hd hpos hstep
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have ap := Ha.ap hstep
    have hl : 0 < t 0 - 2 * (n : ℝ) * d := by
      have h1 := hpos (2 * n) (by omega)
      rw [ap _ (by omega)] at h1
      push_cast at h1
      linarith
    have := h n (t 0) d hn hd hl
    rw [Finset.sum_congr rfl (fun i hi => ap i (by simp at hi; omega)), ap n (by omega)]
    exact this

theorem c09_equiv : c09 ↔ Blind.c09 := by
  unfold c09 Blind.c09
  constructor
  · intro h k a d hk hd hpos j hj
    have hp : ∀ i, i < 2 * k → 0 < (fun i : ℕ => a - (i : ℝ) * d) i := by
      intro i hi
      have h1 : ((i : ℝ) + 1) ≤ 2 * (k : ℝ) := by exact_mod_cast (show i + 1 ≤ 2 * k by omega)
      show 0 < a - (i : ℝ) * d
      nlinarith
    exact h k (fun i => a - (i : ℝ) * d) d hk hd hp (fun i _ => by push_cast; ring) j (2 * k - 1 - j)
      (by omega)
  · intro h n t d hn hd hpos hstep j j' hjj
    have ap := Ha.ap hstep
    have hl : 0 < t 0 - (2 * (n : ℝ) - 1) * d := by
      have h1 := hpos (2 * n - 1) (by omega)
      rw [ap _ (by omega)] at h1
      have e : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rwa [e] at h1
    obtain rfl : j' = 2 * n - 1 - j := by omega
    have := h n (t 0) d hn hd hl j (by omega)
    rw [Finset.sum_congr rfl (fun i hi => ap i (by simp at hi; omega)), ap j (by omega),
      ap (2 * n - 1 - j) (by omega)]
    exact this

lemma emr_lt {w g l : ℝ} (h : Blind.EMR w g l) : l < g := by
  obtain ⟨hg, hl, hw, hr⟩ := h
  rw [div_eq_div_iff hg.ne' hl.ne', hw] at hr
  nlinarith

theorem c26_equiv : c26 ↔ Blind.c26 := by
  unfold c26 Blind.c26
  constructor
  · intro h w g l w' g' l' h1 h2
    have k1 := emr_lt h1
    have k2 := emr_lt h2
    obtain ⟨hg, hl, hw, hr⟩ := h1
    obtain ⟨hg', hl', hw', hr'⟩ := h2
    subst hw hw'
    exact h _ _ _ _ hg (by linarith) (by linarith) (by rw [add_sub_cancel_left]; exact hr)
      hg' (by linarith) (by linarith) (by rw [add_sub_cancel_left]; exact hr')
  · intro h a x b y hx hxa _ hr hy hyb _ hr'
    exact h a x (a - x) b y (b - y) ⟨hx, by linarith, by ring, hr⟩ ⟨hy, by linarith, by ring, hr'⟩

theorem c46_equiv : c46 ↔ Blind.c46 := by
  unfold c46 Blind.c46
  constructor
  · intro h W E S h1 h2 h3
    rw [angle_comm]
    exact (h W E S S h1).1 h2 h3
  · intro h W E P Q h1
    refine ⟨fun h2 h3 => ?_, fun h2 h3 => ?_⟩
    · rw [angle_comm]; exact h W E P h1 h2 h3
    · rw [angle_comm]; exact h E W Q (by rwa [dist_comm]) h2 h3

/-! ### Sky models: the main halves' rising/setting are the independent `Rises`/`Sets` -/

private lemma hasDerivAt_height (φ ε l t : ℝ) :
    HasDerivAt (Blind.height φ (Blind.ecl ε l)) (Ha.vel φ ε l (t : Real.Angle)) t := by
  have := ((((Real.hasDerivAt_cos t).const_mul (Real.cos l)).add
    ((Real.hasDerivAt_sin t).const_mul (Real.sin l * Real.cos ε))).const_mul (Real.cos φ)).add_const
    (Real.sin φ * (Real.sin l * Real.sin ε))
  convert this using 1
  · funext x; simp [Blind.height, Blind.ecl]
  · simp only [Ha.vel, Real.Angle.cos_coe, Real.Angle.sin_coe]; ring

private lemma height_eq (φ ε l t : ℝ) :
    Blind.height φ (Blind.ecl ε l) t = Ha.alt φ ε l (t : Real.Angle) := by
  simp [Blind.height, Blind.ecl, Ha.alt, Real.Angle.cos_coe, Real.Angle.sin_coe]

private lemma rises_iff (φ ε l t : ℝ) : Blind.Rises φ (Blind.ecl ε l) t ↔ Ha.rises φ ε l (t : Real.Angle) := by
  unfold Blind.Rises Ha.rises; rw [(hasDerivAt_height φ ε l t).deriv, height_eq]

private lemma sets_iff (φ ε l t : ℝ) : Blind.Sets φ (Blind.ecl ε l) t ↔ Ha.sets φ ε l (t : Real.Angle) := by
  unfold Blind.Sets Ha.sets; rw [(hasDerivAt_height φ ε l t).deriv, height_eq]

private lemma ex_angle {P : Real.Angle → Prop} : (∃ s : Real.Angle, P s) ↔ ∃ t : ℝ, P (t : Real.Angle) := by
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s.toReal, by rwa [s.coe_toReal]⟩
  · rintro ⟨t, ht⟩; exact ⟨_, ht⟩

private lemma riseTime_iff (φ ε a b T : ℝ) :
    Blind.RiseTime φ ε a b T ↔ 0 ≤ T ∧ T < 2 * π ∧ Ha.arcRises φ ε a b (T : Real.Angle) := by
  unfold Blind.RiseTime Ha.arcRises
  simp only [rises_iff, Real.Angle.coe_add, ex_angle (P := fun s => Ha.rises φ ε a s ∧ Ha.rises φ ε b (s + T))]

private lemma setTime_iff (φ ε a b T : ℝ) :
    Blind.SetTime φ ε a b T ↔ 0 ≤ T ∧ T < 2 * π ∧ Ha.arcSets φ ε a b (T : Real.Angle) := by
  unfold Blind.SetTime Ha.arcSets
  simp only [sets_iff, Real.Angle.coe_add, ex_angle (P := fun s => Ha.sets φ ε a s ∧ Ha.sets φ ε b (s + T))]

private lemma angle_rep (τ : Real.Angle) : ∃ T : ℝ, 0 ≤ T ∧ T < 2 * π ∧ (T : Real.Angle) = τ := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : Real.Angle) = τ := ⟨τ.toReal, τ.coe_toReal⟩
  have h := toIcoMod_mem_Ico Real.two_pi_pos 0 x
  refine ⟨toIcoMod Real.two_pi_pos 0 x, h.1, by simpa using h.2, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul, Real.Angle.coe_sub, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi, smul_zero,
    sub_zero]

theorem c10_equiv : c10 ↔ Blind.c10 := by
  unfold c10 Blind.c10
  constructor
  · rintro h φ ε ⟨hφ, hε, hφε⟩ e he T
    rw [riseTime_iff, riseTime_iff]
    rcases he with rfl | rfl
    · rw [show (0 : ℝ) - π / 2 = -(π / 2) by ring, show (0 : ℝ) + π / 2 = π / 2 by ring]
      exact and_congr_right fun _ => and_congr_right fun _ => (h φ ε hφ hε hφε T).1
    · rw [show π - π / 2 = π / 2 by ring, show π + π / 2 = 3 * π / 2 by ring]
      exact and_congr_right fun _ => and_congr_right fun _ => (h φ ε hφ hε hφε T).2
  · intro h φ ε hφ hε hφε τ
    obtain ⟨T, h0, h1, rfl⟩ := angle_rep τ
    have A := h φ ε ⟨hφ, hε, hφε⟩ 0 (Or.inl rfl) T
    have B := h φ ε ⟨hφ, hε, hφε⟩ π (Or.inr rfl) T
    rw [riseTime_iff, riseTime_iff] at A B
    rw [show (0 : ℝ) - π / 2 = -(π / 2) by ring, show (0 : ℝ) + π / 2 = π / 2 by ring] at A
    rw [show π - π / 2 = π / 2 by ring, show π + π / 2 = 3 * π / 2 by ring] at B
    simp only [h0, h1, true_and] at A B
    exact ⟨A, B⟩

theorem c12_equiv : c12 ↔ Blind.c12 := by
  unfold c12 Blind.c12
  constructor
  · rintro h φ ε ⟨hφ, hε, hφε⟩ k T
    rw [riseTime_iff, setTime_iff]
    have e1 : (k : ℝ) * π / 6 = ((k : ℕ) : ℝ) * (π / 6) := by first | ring | (push_cast; ring) | (simp; ring)
    have e2 : ((k : ℝ) + 1) * π / 6 = (((k : ℕ) : ℝ) + 1) * (π / 6) := by first | ring | (push_cast; ring) | (simp; ring)
    rw [e1, e2]
    exact and_congr_right fun _ => and_congr_right fun _ => h φ ε hφ hε hφε k k.isLt T
  · intro h φ ε hφ hε hφε k hk τ
    obtain ⟨T, h0, h1, rfl⟩ := angle_rep τ
    have A := h φ ε ⟨hφ, hε, hφε⟩ ⟨k, hk⟩ T
    rw [riseTime_iff, setTime_iff] at A
    have e1 : ((⟨k, hk⟩ : Fin 12) : ℝ) * π / 6 = (k : ℝ) * (π / 6) := by first | ring | (push_cast; ring) | (simp; ring)
    have e2 : (((⟨k, hk⟩ : Fin 12) : ℝ) + 1) * π / 6 = ((k : ℝ) + 1) * (π / 6) := by first | ring | (push_cast; ring) | (simp; ring)
    rw [e1, e2] at A
    simpa only [h0, h1, true_and] using A

/-! ### The half-b sky model -/

private lemma hasDerivAt_heightB (ε φ l t : ℝ) :
    HasDerivAt (Blind.height φ (Blind.ecl ε l)) (Hb.altDot ε φ l t) t := by
  have := ((((Real.hasDerivAt_cos t).const_mul (Real.cos l)).add
    ((Real.hasDerivAt_sin t).const_mul (Real.sin l * Real.cos ε))).const_mul (Real.cos φ)).add_const
    (Real.sin φ * (Real.sin l * Real.sin ε))
  convert this using 1
  · funext x; simp [Blind.height, Blind.ecl]
  · simp only [Hb.altDot]; ring

private lemma height_eqB (ε φ l t : ℝ) : Blind.height φ (Blind.ecl ε l) t = Hb.alt ε φ l t := by
  simp [Blind.height, Blind.ecl, Hb.alt]; ring

private lemma risesB (ε φ l t : ℝ) : Blind.Rises φ (Blind.ecl ε l) t ↔ Hb.Rises ε φ l t := by
  unfold Blind.Rises Hb.Rises; rw [(hasDerivAt_heightB ε φ l t).deriv, height_eqB]

private lemma setsB (ε φ l t : ℝ) : Blind.Sets φ (Blind.ecl ε l) t ↔ Hb.Sets ε φ l t := by
  unfold Blind.Sets Hb.Sets; rw [(hasDerivAt_heightB ε φ l t).deriv, height_eqB]

private lemma nightB (ε φ s t₁ t₂ : ℝ) : Blind.Night φ ε s t₁ t₂ ↔ Hb.Night ε φ s t₁ t₂ := by
  unfold Blind.Night Hb.Night; simp only [risesB, setsB, height_eqB]

private lemma risenB (ε φ t₁ t₂ : ℝ) : Blind.RisenIn φ ε t₁ t₂ = Hb.RisenIn ε φ t₁ t₂ := by
  unfold Blind.RisenIn Hb.RisenIn; simp only [risesB]

theorem c38_equiv : c38 ↔ Blind.c38 := by
  unfold c38 Blind.c38 Blind.Sky
  simp only [nightB, risenB]
  constructor
  · rintro h φ ε ⟨hφ, hε, hφε⟩; exact h ε φ hε hφ hφε
  · intro h ε φ hε hφ hφε; exact h φ ε ⟨hφ, hε, hφε⟩

theorem c39_equiv : c39 ↔ Blind.c39 := by
  unfold c39 Blind.c39 Blind.Sky
  simp only [nightB, risenB]
  constructor
  · rintro h φ ε ⟨hφ, hε, hφε⟩; exact h ε φ hε hφ hφε
  · intro h ε φ hε hφ hφε; exact h φ ε ⟨hφ, hε, hφε⟩

theorem c44_equiv : c44 ↔ Blind.c44 := Iff.rfl

end OldestOpen.Listed.r3u25.Fid
