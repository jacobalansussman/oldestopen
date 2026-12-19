import Mathlib
import OldestOpen.Listed.r3u19a
import OldestOpen.Listed.r3u19b
import OldestOpen.Fidelity.r3u19Blind

/-!
# r3u19: main statements against the independent ones

Equivalences proved here: `c13_equiv` (II.1), `c14_equiv` (II.2).  The bridge is `cone_hyp`: every hyperbola of the blind file,
together with its opposite branch, is a section of a cone in the blind sense, so the blind file's `HypRep`
hypothesis (which carries `ConeSection`) is satisfied by every frame hyperbola `Hyp C e f` of the main file.
-/

namespace OldestOpen.Listed.r3u19

open OldestOpen.Euclid

namespace Fid

lemma exists_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hs : Real.sqrt (1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 s with h0 | h0
  · refine ⟨Real.arccos c, Real.cos_arccos hc1 hc2, ?_⟩
    rw [Real.sin_arccos, hs, abs_of_nonneg h0]
  · refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos hc1 hc2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_neg h0, neg_neg]

lemma pt_ext {X Y : Pt} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- A blind hyperbola with its opposite branch is a section of a cone. -/
lemma cone_hyp (C u w : Pt) (a b : ℝ) (hw : ‖w‖ = 1) (huw : Blind.wedge u w ≠ 0) (ha : 0 < a)
    (hb : 0 < b) : Blind.ConeSection (Blind.hyp C u w a b ∪ Blind.hyp C (-u) w a b) := by
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have h := hw
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  refine ⟨![C 0, C 1, b], ![C 0 + a * u 0, C 1 + a * u 1, b], ![w 0, w 1, 0], ![0, 0, -1], b, ?_, ?_, ?_,
    hb, ?_, ?_, ?_⟩
  · simp [Blind.dot3]; nlinarith [hw2]
  · simp [Blind.dot3]
  · simp [Blind.dot3]
  · simp only [Blind.det3, Blind.wedge] at huw ⊢
    simp
    intro h
    apply huw
    have : a * (u 0 * w 1 - u 1 * w 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact h'
  · simp; exact hb.ne'
  · ext X
    simp only [Set.mem_union, Set.mem_setOf_eq, Blind.coneSurf, Blind.hyp, Blind.emb]
    constructor
    · rintro (⟨x, y, hX, h1, h2⟩ | ⟨x, y, hX, h1, h2⟩)
      · have hcs : (y * a / (b * x)) ^ 2 + (a / x) ^ 2 = 1 := by
          field_simp; field_simp at h1; nlinarith [h1]
        obtain ⟨θ, hc, hs⟩ := exists_angle hcs
        refine ⟨θ, x / a, ?_⟩
        ext i; fin_cases i
        · simp [hX, hc]; field_simp; ring
        · simp [hX, hc]; field_simp; ring
        · simp [hs]; field_simp; ring
      · have hcs : (-(y * a / (b * x))) ^ 2 + (-(a / x)) ^ 2 = 1 := by
          rw [neg_sq, neg_sq]; field_simp; field_simp at h1; nlinarith [h1]
        obtain ⟨θ, hc, hs⟩ := exists_angle hcs
        refine ⟨θ, -(x / a), ?_⟩
        ext i; fin_cases i
        · simp [hX, hc]; field_simp; ring
        · simp [hX, hc]; field_simp; ring
        · simp [hs]; field_simp; ring
    · rintro ⟨θ, s, hX⟩
      have e0 := congrFun hX 0
      have e1 := congrFun hX 1
      have e2 := congrFun hX 2
      simp at e0 e1 e2
      have hsin : s * Real.sin θ = 1 := by
        have : b * (1 - s * Real.sin θ) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hb.ne'
        · linarith
      have hpt : X = C + (s * a) • u + (s * b * Real.cos θ) • w := by
        apply pt_ext
        · simp; linarith
        · simp; linarith
      have hsq : (s * a) ^ 2 / a ^ 2 - (s * b * Real.cos θ) ^ 2 / b ^ 2 = 1 := by
        field_simp
        have := Real.sin_sq_add_cos_sq θ
        nlinarith [hsin, this]
      rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; simp at hsin) with hs | hs
      · right
        refine ⟨-(s * a), s * b * Real.cos θ, by rw [hpt]; module, by rw [neg_sq]; exact hsq, by
          nlinarith⟩
      · left
        exact ⟨s * a, s * b * Real.cos θ, hpt, hsq, by positivity⟩

lemma hyp_eq (C u w : Pt) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Blind.hyp C u w a b = Ha.Hyp C (a • u) (b • w) := by
  ext X
  constructor
  · rintro ⟨x, y, hX, h1, h2⟩
    refine ⟨x / a, y / b, ?_, ?_, div_pos h2 ha⟩
    · rw [hX, smul_smul, smul_smul, div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ hb.ne']
    · rw [div_pow, div_pow]; exact h1
  · rintro ⟨s, t, hX, h1, h2⟩
    refine ⟨s * a, t * b, by rw [hX, smul_smul, smul_smul], ?_, mul_pos h2 ha⟩
    rw [mul_pow, mul_pow, mul_div_assoc, mul_div_assoc, div_self (pow_ne_zero 2 ha.ne'),
      div_self (pow_ne_zero 2 hb.ne'), mul_one, mul_one]; exact h1

lemma unit_norm {e : Pt} (he : e ≠ 0) : ‖‖e‖⁻¹ • e‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]

lemma smul_unit {e : Pt} (he : e ≠ 0) : ‖e‖ • (‖e‖⁻¹ • e) = e := by
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he), one_smul]

/-- Every frame hyperbola of the main file is a blind `HypRep`. -/
lemma rep_of_frame {C e f : Pt} (h : Ha.Indep e f) :
    Blind.HypRep (Ha.Hyp C e f) C (‖e‖⁻¹ • e) (‖f‖⁻¹ • f) ‖e‖ ‖f‖ := by
  have he := Ha.ne_left h
  have hf := Ha.ne_right h
  have hep : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hfp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hw : Blind.wedge (‖e‖⁻¹ • e) (‖f‖⁻¹ • f) ≠ 0 := by
    have : Blind.wedge (‖e‖⁻¹ • e) (‖f‖⁻¹ • f) = ‖e‖⁻¹ * ‖f‖⁻¹ * Ha.cross e f := by
      simp [Blind.wedge, Ha.cross]; ring
    rw [this]; exact mul_ne_zero (by positivity) h
  have hK : Ha.Hyp C e f = Blind.hyp C (‖e‖⁻¹ • e) (‖f‖⁻¹ • f) ‖e‖ ‖f‖ := by
    rw [hyp_eq C _ _ hep hfp, smul_unit he, smul_unit hf]
  refine ⟨⟨unit_norm he, unit_norm hf, hw⟩, hep, hfp, hK, ?_⟩
  rw [hK]; exact cone_hyp C _ _ _ _ (unit_norm hf) hw hep hfp

end Fid

open Fid

/-! ## II.1 -/

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · intro H K C u w a b hR s
    obtain ⟨⟨hu, hw, huw⟩, ha, hb, hK, -⟩ := hR
    have h : Ha.Indep (a • u) (b • w) := by
      have : Ha.cross (a • u) (b • w) = a * b * Blind.wedge u w := by
        simp [Blind.wedge, Ha.cross]; ring
      show Ha.cross _ _ ≠ 0
      rw [this]; exact mul_ne_zero (by positivity) huw
    have hT : Ha.Touches (Ha.Hyp C (a • u) (b • w)) (Ha.HypIn C (a • u) (b • w)) (C + a • u) (b • w) := by
      refine ⟨?_, Ha.ne_right h, fun l => ?_⟩
      · have := (Ha.mem_hyp h C 1 0).2 ⟨by norm_num, one_pos⟩
        simpa using this
      · have hp : C + a • u + l • (b • w) = C + (1 : ℝ) • (a • u) + l • (b • w) := by rw [one_smul]
        rw [hp, Ha.mem_hypIn h]
        rintro ⟨h1, -⟩
        nlinarith [sq_nonneg l]
    have hμ : ‖(1 : ℝ) • (b • w)‖ ^ 2 = Ha.figure (a • u) (b • w) / 4 := by
      rw [one_smul, Ha.fig_quarter (Ha.ne_left h)]
    obtain ⟨H1, H2⟩ := H C (a • u) (b • w) h (b • w) hT 1 hμ
    rw [hK, hyp_eq C u w ha hb]
    constructor
    · apply H1
      rw [Ha.mem_line2]
      exact ⟨s, by simp only [Blind.e₁]; module⟩
    · apply H2
      rw [Ha.mem_line2]
      exact ⟨s, by simp only [Blind.e₂]; module⟩
  · intro H C e f h τ hT μ hμ
    obtain ⟨-, hτ0, hTi⟩ := hT
    obtain ⟨k, hk⟩ := Ha.tan_hyp h (s0 := 1) (t0 := 0) (by norm_num) one_pos
      (fun l => by simpa using hTi l)
    have hk' : τ = k • f := by rw [hk]; simp
    have hf : ‖f‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr (Ha.ne_right h); positivity
    rw [Ha.fig_quarter (Ha.ne_left h), hk', smul_smul, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at hμ
    have hc : (μ * k) ^ 2 = 1 := mul_right_cancel₀ hf (by rw [one_mul]; exact hμ)
    have hc' : μ * k = 1 ∨ μ * k = -1 := by
      have : (μ * k - 1) * (μ * k + 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    have hR := rep_of_frame (C := C) h
    have he := Ha.ne_left h
    have hf0 := Ha.ne_right h
    have H' := fun s => H _ _ _ _ _ _ hR s
    simp only [Blind.e₁, Blind.e₂, smul_unit he, smul_unit hf0] at H'
    constructor
    · intro X hX
      obtain ⟨r, rfl⟩ := Ha.mem_line2.1 hX
      rcases hc' with h1 | h1
      · have : C + r • (C + e + μ • τ - C) = C + r • (e + f) := by
          rw [hk', smul_smul, h1, one_smul]; abel_nf
        rw [this]; exact (H' r).1
      · have : C + r • (C + e + μ • τ - C) = C + r • (e - f) := by
          rw [hk', smul_smul, h1, neg_one_smul]; abel_nf
        rw [this]; exact (H' r).2
    · intro X hX
      obtain ⟨r, rfl⟩ := Ha.mem_line2.1 hX
      rcases hc' with h1 | h1
      · have : C + r • (C + e - μ • τ - C) = C + r • (e - f) := by
          rw [hk', smul_smul, h1, one_smul]; abel_nf
        rw [this]; exact (H' r).2
      · have : C + r • (C + e - μ • τ - C) = C + r • (e + f) := by
          rw [hk', smul_smul, h1, neg_one_smul]; abel_nf
        rw [this]; exact (H' r).1

/-! ## II.2 -/

theorem c14_equiv : c14 ↔ Blind.c14 := by
  constructor
  · intro H K C u w a b hR α β hα hβ
    obtain ⟨⟨hu, hw, huw⟩, ha, hb, hK, -⟩ := hR
    have h : Ha.Indep (a • u) (b • w) := by
      have : Ha.cross (a • u) (b • w) = a * b * Blind.wedge u w := by
        simp [Blind.wedge, Ha.cross]; ring
      show Ha.cross _ _ ≠ 0
      rw [this]; exact mul_ne_zero (by positivity) huw
    have hT : Ha.Touches (Ha.Hyp C (a • u) (b • w)) (Ha.HypIn C (a • u) (b • w)) (C + a • u) (b • w) := by
      refine ⟨?_, Ha.ne_right h, fun l => ?_⟩
      · have := (Ha.mem_hyp h C 1 0).2 ⟨by norm_num, one_pos⟩
        simpa using this
      · have hp : C + a • u + l • (b • w) = C + (1 : ℝ) • (a • u) + l • (b • w) := by rw [one_smul]
        rw [hp, Ha.mem_hypIn h]
        rintro ⟨h1, -⟩
        nlinarith [sq_nonneg l]
    have hμ : ‖(1 : ℝ) • (b • w)‖ ^ 2 = Ha.figure (a • u) (b • w) / 4 := by
      rw [one_smul, Ha.fig_quarter (Ha.ne_left h)]
    obtain ⟨X, hX, hXl⟩ := H C (a • u) (b • w) h (b • w) hT 1 hμ α β hα hβ
    obtain ⟨r, rfl⟩ := Ha.mem_line2.1 hXl
    refine ⟨r, ?_⟩
    rw [hK, hyp_eq C u w ha hb]
    convert hX using 1
    simp only [Blind.e₁, Blind.e₂]; module
  · intro H C e f h τ hT μ hμ a b ha hb
    obtain ⟨-, hτ0, hTi⟩ := hT
    obtain ⟨k, hk⟩ := Ha.tan_hyp h (s0 := 1) (t0 := 0) (by norm_num) one_pos
      (fun l => by simpa using hTi l)
    have hk' : τ = k • f := by rw [hk]; simp
    have hf : ‖f‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr (Ha.ne_right h); positivity
    rw [Ha.fig_quarter (Ha.ne_left h), hk', smul_smul, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at hμ
    have hc : (μ * k) ^ 2 = 1 := mul_right_cancel₀ hf (by rw [one_mul]; exact hμ)
    have hc' : μ * k = 1 ∨ μ * k = -1 := by
      have : (μ * k - 1) * (μ * k + 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    have hR := rep_of_frame (C := C) h
    have he := Ha.ne_left h
    have hf0 := Ha.ne_right h
    rcases hc' with h1 | h1
    · obtain ⟨s, hs⟩ := H _ _ _ _ _ _ hR a b ha hb
      simp only [Blind.e₁, Blind.e₂, smul_unit he, smul_unit hf0] at hs
      refine ⟨_, hs, Ha.mem_line2.2 ⟨s, ?_⟩⟩
      rw [hk', smul_smul, h1, one_smul]; abel_nf
    · obtain ⟨s, hs⟩ := H _ _ _ _ _ _ hR b a hb ha
      simp only [Blind.e₁, Blind.e₂, smul_unit he, smul_unit hf0] at hs
      refine ⟨_, hs, Ha.mem_line2.2 ⟨s, ?_⟩⟩
      rw [hk', smul_smul, h1, neg_one_smul]; module


end OldestOpen.Listed.r3u19
