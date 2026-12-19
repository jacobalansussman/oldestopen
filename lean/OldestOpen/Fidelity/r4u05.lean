import OldestOpen.Listed.r4u05a
import OldestOpen.Listed.r4u05b
import OldestOpen.Fidelity.r4u05Blind

/-! Fidelity check for unit r4u05: main statements versus blind statements. -/

namespace OldestOpen.Fidelity.r4u05

open OldestOpen.Listed.r4u05 EuclideanGeometry OldestOpen.Euclid
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 ext2 affInd_iff mem_line_det mem_line_iff dist_sq2
  dist_eq_of_sq C_reflect C_mid area_pgram)
open scoped Real

/-! ## Apollonius -/

lemma thr_iff (M Γ Z H : Pt) (a b : ℝ) : Blind.Through M Γ Z H a b ↔ Ha.Cut M Γ Z H a b := by
  unfold Blind.Through Ha.Cut
  change (Ha.P M Γ a ≠ Ha.P M Z b ∧ Collinear ℝ {Ha.P M Γ a, Ha.P M Z b, H}) ↔ _
  constructor
  · rintro ⟨hne, hc⟩
    exact ⟨hne, hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne⟩
  · rintro ⟨hne, hm⟩
    exact ⟨hne, collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _) hm⟩

lemma rk (M Γ Z : Pt) : dist Z M / dist M Γ = dist Z M / dist Γ M := by rw [dist_comm M Γ]

lemma loc13_iff (M Γ Z H : Pt) (e θ : ℝ) :
    Ha.Loc13 M Γ Z H e θ ↔ Blind.Frame M Γ Z H e θ ∧ Blind.Loc13 e θ := by
  unfold Ha.Loc13 Blind.Frame Blind.Loc13
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [div_lt_one (by linarith)] at h7
    exact ⟨⟨h1, h2⟩, h3, h5, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h5, h7⟩
    refine ⟨h1, h2, h3, by linarith, h5, by linarith, ?_⟩
    rw [div_lt_one (by linarith)]; linarith

lemma loc14_iff (M Γ Z H : Pt) (e θ : ℝ) :
    Ha.Loc14 M Γ Z H e θ ↔ Blind.Frame M Γ Z H e θ ∧ Blind.Loc14 e θ := by
  unfold Ha.Loc14 Blind.Frame Blind.Loc14
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2⟩, h3, h4, h5⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

lemma l13b {M Γ Z H : Pt} {e θ a b : ℝ} (hL : Ha.Loc13 M Γ Z H e θ) (ha : a < 0)
    (hc : Ha.Cut M Γ Z H a b) : 0 < b ∧ b < 1 := by
  obtain ⟨hfr, hH, he, he1, hθ, hθ1, _⟩ := hL
  have hrel := Ha.rel_of_cut hfr hH hc
  have h0 : b * (a - e) = a * θ := by linear_combination hrel
  have h1 : (b - θ) * (a - e) = θ * e := by linear_combination hrel
  constructor
  · by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (by linarith : 0 ≤ -b) (by linarith : 0 ≤ e - a), mul_neg_of_neg_of_pos ha hθ]
  · by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (by linarith : 0 ≤ b - θ) (by linarith : 0 ≤ e - a), mul_pos hθ he]

lemma l14_1 {M Γ Z H : Pt} {e θ a b : ℝ} (hL : Ha.Loc14 M Γ Z H e θ) (ha : 1 < a)
    (hc : Ha.Cut M Γ Z H a b) : θ < b := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hrel := Ha.rel_of_cut hfr hH hc
  have h1 : (b - θ) * (a - e) = θ * e := by linear_combination hrel
  by_contra hcon; push Not at hcon
  nlinarith [mul_nonneg (by linarith : 0 ≤ θ - b) (by linarith : 0 ≤ a - e), mul_pos (by linarith : (0:ℝ) < θ) he]

lemma l14_3 {M Γ Z H : Pt} {e θ a b : ℝ} (hL : Ha.Loc14 M Γ Z H e θ) (ha : 0 < a) (hae : a < e)
    (hc : Ha.Cut M Γ Z H a b) : b < 0 := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hrel := Ha.rel_of_cut hfr hH hc
  have h0 : b * (a - e) = a * θ := by linear_combination hrel
  by_contra hcon; push Not at hcon
  nlinarith [mul_nonneg hcon (by linarith : 0 ≤ e - a), mul_pos ha (by linarith : (0:ℝ) < θ)]

lemma l14_4 {M Γ Z H : Pt} {e θ a b : ℝ} (hL : Ha.Loc14 M Γ Z H e θ) (hb0 : 0 < b) (hb1 : b < 1)
    (hc : Ha.Cut M Γ Z H a b) : Blind.aZ e θ < a ∧ a < 0 := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hrel := Ha.rel_of_cut hfr hH hc
  have h0 : a * (θ - b) = - (b * e) := by linear_combination -hrel
  have ha : a < 0 := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg hcon (by linarith : 0 ≤ θ - b), mul_pos hb0 he]
  refine ⟨?_, ha⟩
  unfold Blind.aZ
  rw [neg_div, neg_lt, lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - b) (by linarith : 0 < e - a)]

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h M Γ Z H n₁ n₂ o₁ o₂ p q hF hL ⟨h12, h34⟩ hlt
    have hL' := (loc13_iff M Γ Z H p q).2 ⟨hF, hL⟩
    obtain ⟨a, b, ha, hc, hr, c1, c2⟩ :=
      h _ M Γ Z H n₁ n₂ o₁ o₂ p q hL' h12 h34 subset_rfl (by rwa [← rk])
    exact ⟨a, b, ⟨ha, l13b hL' ha hc⟩, (thr_iff ..).2 hc, hr, c1, c2⟩
  · intro h S M Γ Z H n₁ n₂ o₁ o₂ e θ hL h12 h34 hS hlt
    obtain ⟨hF, hL'⟩ := (loc13_iff M Γ Z H e θ).1 hL
    obtain ⟨a, b, ⟨ha, _⟩, hc, hr, c1, c2⟩ :=
      h M Γ Z H n₁ n₂ o₁ o₂ e θ hF hL' ⟨h12, h34⟩ (by rwa [rk])
    exact ⟨a, b, ha, (thr_iff ..).1 hc, hr, c1.mono hS, c2.mono hS⟩

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h M Γ Z H p q a b hF hL ⟨ha, _⟩ hc
    rw [rk]; exact h M Γ Z H p q a b ((loc13_iff ..).2 ⟨hF, hL⟩) ha ((thr_iff ..).1 hc)
  · intro h M Γ Z H e θ a b hL ha hc
    obtain ⟨hF, hL'⟩ := (loc13_iff M Γ Z H e θ).1 hL
    rw [← rk]; exact h M Γ Z H e θ a b hF hL' ⟨ha, l13b hL ha hc⟩ ((thr_iff ..).2 hc)

theorem c03_equiv : c03 ↔ Blind.c03 := by
  constructor
  · intro h M Γ Z H n₁ n₂ o₁ o₂ p q hF hL ⟨h12, h34⟩
    have hL' := (loc14_iff M Γ Z H p q).2 ⟨hF, hL⟩
    obtain ⟨a, b, ha, hc, hr, c1, c2⟩ := h _ M Γ Z H n₁ n₂ o₁ o₂ p q hL' h12 h34 subset_rfl
    exact ⟨a, b, ⟨ha, l14_1 hL' ha hc⟩, (thr_iff ..).2 hc, hr, c1, c2⟩
  · intro h S M Γ Z H n₁ n₂ o₁ o₂ e θ hL h12 h34 hS
    obtain ⟨hF, hL'⟩ := (loc14_iff M Γ Z H e θ).1 hL
    obtain ⟨a, b, ⟨ha, _⟩, hc, hr, c1, c2⟩ := h M Γ Z H n₁ n₂ o₁ o₂ e θ hF hL' ⟨h12, h34⟩
    exact ⟨a, b, ha, (thr_iff ..).1 hc, hr, c1.mono hS, c2.mono hS⟩

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · intro h M Γ Z H n₁ n₂ o₁ o₂ p q hF hL ⟨h12, h34⟩ hgt
    have hL' := (loc14_iff M Γ Z H p q).2 ⟨hF, hL⟩
    obtain ⟨a, b, ha, hae, hc, hr, c1, c2⟩ :=
      h _ M Γ Z H n₁ n₂ o₁ o₂ p q hL' h12 h34 subset_rfl (by rwa [← rk])
    exact ⟨a, b, ⟨ha, hae, l14_3 hL' ha hae hc⟩, (thr_iff ..).2 hc, hr, c1, c2⟩
  · intro h S M Γ Z H n₁ n₂ o₁ o₂ e θ hL h12 h34 hS hgt
    obtain ⟨hF, hL'⟩ := (loc14_iff M Γ Z H e θ).1 hL
    obtain ⟨a, b, ⟨ha, hae, _⟩, hc, hr, c1, c2⟩ :=
      h M Γ Z H n₁ n₂ o₁ o₂ e θ hF hL' ⟨h12, h34⟩ (by rwa [rk])
    exact ⟨a, b, ha, hae, (thr_iff ..).1 hc, hr, c1.mono hS, c2.mono hS⟩

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro h M Γ Z H p q a b hF hL ⟨ha, hae, _⟩ hc
    rw [rk]; exact h M Γ Z H p q a b ((loc14_iff ..).2 ⟨hF, hL⟩) ha hae ((thr_iff ..).1 hc)
  · intro h M Γ Z H e θ a b hL ha hae hc
    obtain ⟨hF, hL'⟩ := (loc14_iff M Γ Z H e θ).1 hL
    rw [← rk]; exact h M Γ Z H e θ a b hF hL' ⟨ha, hae, l14_3 hL ha hae hc⟩ ((thr_iff ..).2 hc)

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro h M Γ Z H n₁ n₂ o₁ o₂ p q hF hL ⟨h12, h34⟩ hlt
    have hL' := (loc14_iff M Γ Z H p q).2 ⟨hF, hL⟩
    obtain ⟨a, b, hb0, hb1, hc, hr, c1, c2⟩ :=
      h _ M Γ Z H n₁ n₂ o₁ o₂ p q hL' h12 h34 subset_rfl (by rwa [← rk])
    obtain ⟨h1, h2⟩ := l14_4 hL' hb0 hb1 hc
    exact ⟨a, b, ⟨h1, h2, hb0, hb1⟩, (thr_iff ..).2 hc, hr, c1, c2⟩
  · intro h S M Γ Z H n₁ n₂ o₁ o₂ e θ hL h12 h34 hS hlt
    obtain ⟨hF, hL'⟩ := (loc14_iff M Γ Z H e θ).1 hL
    obtain ⟨a, b, ⟨_, _, hb0, hb1⟩, hc, hr, c1, c2⟩ :=
      h M Γ Z H n₁ n₂ o₁ o₂ e θ hF hL' ⟨h12, h34⟩ (by rwa [rk])
    exact ⟨a, b, hb0, hb1, (thr_iff ..).1 hc, hr, c1.mono hS, c2.mono hS⟩

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro h M Γ Z H p q a b hF hL ⟨_, _, hb0, hb1⟩ hc
    rw [rk]; exact h M Γ Z H p q a b ((loc14_iff ..).2 ⟨hF, hL⟩) hb0 hb1 ((thr_iff ..).1 hc)
  · intro h M Γ Z H e θ a b hL hb0 hb1 hc
    obtain ⟨hF, hL'⟩ := (loc14_iff M Γ Z H e θ).1 hL
    obtain ⟨h1, h2⟩ := l14_4 hL hb0 hb1 hc
    rw [← rk]; exact h M Γ Z H e θ a b hF hL' ⟨h1, h2, hb0, hb1⟩ ((thr_iff ..).2 hc)

/-! ## Hypsicles -/

lemma poly_closed (d n : ℕ) : 2 * Blind.polygonal (d + 2) (n + 1) = (n + 1) * (d * n + 2) := by
  induction n with
  | zero => simp [Blind.polygonal]
  | succ n ih =>
    rw [Blind.polygonal, mul_add, ih, Nat.add_sub_cancel]
    push_cast; ring

theorem c30_equiv : c30 ↔ Blind.c30 := by
  have key : ∀ d n : ℕ, 1 ≤ n → ∀ s : ℕ,
      (Hb.Polygonal (d + 2) n s ↔ s = Blind.polygonal (d + 2) n) := by
    intro d n hn s
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold Hb.Polygonal
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ← poly_closed]
    constructor
    · intro h; omega
    · intro h; rw [h]
  constructor
  · intro h d n hd hn; exact (key d n hn _).1 (h d n hd hn)
  · intro h d n hd hn; exact (key d n hn _).2 (h d n hd hn)

/-! ## Hero -/

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro h a b hab
    obtain ⟨x, h1, h2, h3, h4⟩ := h a b hab
    exact ⟨x, h1, h2, h4, h3⟩
  · intro h a b hab
    obtain ⟨x, h1, h2, h3, h4⟩ := h a b hab
    exact ⟨x, h1, h2, h4, h3⟩

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · intro h a b hab
    obtain ⟨t, h1, h2, h3, h4⟩ := h a b hab
    exact ⟨t, h1, h2, h3.trans h4, h3, h4.ne'⟩
  · intro h a b hab
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := h a b hab
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · -- reflect `t` through the midpoint of `ab`
      have hC : Constructible {a, b} ((1 / 2 : ℝ) • (a + b) + ((1 / 2 : ℝ) • (a + b) - t)) :=
        C_reflect h1 (C_mid (.base (by simp)) (.base (by simp)))
      have he : (1 / 2 : ℝ) • (a + b) + ((1 / 2 : ℝ) • (a + b) - t) = a + b - t := by
        apply ext2 <;> simp <;> ring
      rw [he] at hC
      have da : dist a (a + b - t) = dist b t := by
        rw [dist_eq_norm, dist_eq_norm, show a - (a + b - t) = -(b - t) by abel, norm_neg]
      have db : dist b (a + b - t) = dist a t := by
        rw [dist_eq_norm, dist_eq_norm, show b - (a + b - t) = -(a - t) by abel, norm_neg]
      refine ⟨a + b - t, hC, ?_, ?_, ?_⟩
      · have := affInd_iff.1 h2
        refine affInd_iff.2 ?_
        have e : det2 (b - a) (a + b - t - a) = - det2 (b - a) (t - a) := by
          simp [det2]; ring
        rw [e, neg_ne_zero]; exact this
      · rw [db]; exact h3
      · rw [db, da]; exact h6
    · exact ⟨t, h1, h2, h4, h6⟩

theorem c36_equiv : c36 ↔ Blind.c36 := Iff.rfl

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h a b g d h1 h2 h3 h4; rw [dist_comm g a]; exact h a b g d h1 h2 h3 h4
  · intro h a b g d h1 h2 h3 h4; rw [← dist_comm g a]; exact h a b g d h1 h2 h3 h4

theorem c39_equiv : c39 ↔ Blind.c39 := Iff.rfl

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · rintro h a b g d e z ⟨h1, h2, h3, h4, h5⟩ hs; exact h a b g d e z h1 h2 h3 h4 h5 hs
  · intro h a b g d e z h1 h2 h3 h4 h5 hs; exact h a b g d e z ⟨h1, h2, h3, h4, h5⟩ hs

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · rintro h a b g d e z ⟨h1, h2, h3, h4, h5⟩ hs; exact h a b g d e z h1 h2 h3 h4 h5 hs
  · intro h a b g d e z h1 h2 h3 h4 h5 hs; exact h a b g d e z ⟨h1, h2, h3, h4, h5⟩ hs

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · rintro h a b g d e z ⟨h1, h2, h3, h4, h5⟩ hs; exact h a b g d e z h1 h2 h3 h4 h5 hs
  · intro h a b g d e z h1 h2 h3 h4 h5 hs; exact h a b g d e z ⟨h1, h2, h3, h4, h5⟩ hs

theorem c43_equiv : c43 ↔ Blind.c43 := Iff.rfl

lemma par_ne_iff {a b g d : Pt} (hp : (line[ℝ, a, b]).Parallel line[ℝ, g, d]) :
    g ∉ line[ℝ, a, b] ↔ line[ℝ, a, b] ≠ line[ℝ, g, d] := by
  constructor
  · intro hg heq; exact hg (heq ▸ left_mem_affineSpan_pair ℝ g d)
  · intro hne hg
    exact hne (AffineSubspace.ext_of_direction_eq hp.direction_eq ⟨g, hg, left_mem_affineSpan_pair ℝ g d⟩)

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h a b g d e z hh hab hgd hp hne h1 h2 h3 he hz
    exact h a b g d hh e z hab hgd hp ((par_ne_iff hp).2 hne) h1 h2 he hz h3
  · intro h a b g d hh e z hab hgd hp hg h1 h2 he hz h3
    exact h a b g d e z hh hab hgd hp ((par_ne_iff hp).1 hg) h1 h2 h3 he hz

theorem c47_equiv : c47 ↔ Blind.c47 := by
  open OldestOpen.Euclid.BookI.Prop47to48Aux in
  constructor
  · intro h a b g hT hs
    obtain ⟨D, E, hD⟩ := exists_square_on a g
    obtain ⟨F, G, hF⟩ := exists_square_on a b
    obtain ⟨H, K, hH⟩ := exists_square_on b g
    exact h a b g D E F G H K hT hD hF hH
      (by rw [area_square_on hD, area_square_on hF, area_square_on hH]; linarith)
  · intro h a b g D E F G H K hT hD hF hH ha
    rw [area_square_on hD, area_square_on hF, area_square_on hH] at ha
    exact h a b g hT (by linarith)

theorem c48_equiv : c48 ↔ Blind.c48 := Iff.rfl

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h a b g hs; rw [dist_comm b g]; exact h a b g hs
  · intro h a b g hs; have := h a b g hs; rwa [dist_comm b g] at this

theorem c50_equiv : c50 ↔ Blind.c50 := Iff.rfl

/-! ## c45, c46: coordinates -/

lemma sb_param {x y z : Pt} (h : Sbtw ℝ x y z) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ y = x + r • (z - x) := by
  obtain ⟨⟨r, ⟨h0, h1⟩, hr⟩, -⟩ := sbtw_iff_mem_image_Ioo_and_ne.1 h
  exact ⟨r, h0, h1, by rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

lemma sb_of {x y z : Pt} {r : ℝ} (hxz : x ≠ z) (h0 : 0 < r) (h1 : r < 1) (hy : y = x + r • (z - x)) :
    Sbtw ℝ x y z := by
  rw [sbtw_iff_mem_image_Ioo_and_ne]
  exact ⟨⟨r, ⟨h0, h1⟩, by rw [hy, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩, hxz⟩

lemma ne_of_det {p q v : Pt} (h : det2 (q - p) v ≠ 0) : p ≠ q := by
  rintro rfl; apply h; simp [det2]

lemma box_hull (a c c' : Pt) {s1 s2 t1 t2 : ℝ} (hs : s1 ≤ s2) (ht : t1 ≤ t2) :
    (fun x : ℝ × ℝ => a + x.1 • (c - a) + x.2 • (c' - a)) '' (Set.Icc s1 s2 ×ˢ Set.Icc t1 t2) =
      convexHull ℝ {a + s1 • (c - a) + t1 • (c' - a), a + s2 • (c - a) + t1 • (c' - a),
        a + s2 • (c - a) + t2 • (c' - a), a + s1 • (c - a) + t2 • (c' - a)} := by
  let L : ℝ × ℝ →ₗ[ℝ] Pt :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (c - a) + (LinearMap.snd ℝ ℝ ℝ).smulRight (c' - a)
  let F : ℝ × ℝ →ᵃ[ℝ] Pt := L.toAffineMap + AffineMap.const ℝ (ℝ × ℝ) a
  have hF : ⇑F = fun x : ℝ × ℝ => a + x.1 • (c - a) + x.2 • (c' - a) := by
    funext x; simp [F, L]; abel
  have hP : ({s1, s2} ×ˢ {t1, t2} : Set (ℝ × ℝ)) = {(s1, t1), (s2, t1), (s2, t2), (s1, t2)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  calc _ = F '' (Set.Icc s1 s2 ×ˢ Set.Icc t1 t2) := by rw [hF]
    _ = F '' convexHull ℝ ({s1, s2} ×ˢ {t1, t2}) := by
        rw [convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc hs, segment_eq_Icc ht]
    _ = convexHull ℝ (F '' ({s1, s2} ×ˢ {t1, t2})) := F.image_convexHull _
    _ = _ := by rw [hP]; simp only [Set.image_insert_eq, Set.image_singleton, hF]

theorem c45_equiv : c45 ↔ Blind.c45 := by
  constructor
  · intro H a c c' b h s t hT hb hs0 hs1 ht0 ht1 hh harea
    have hD := affInd_iff.1 hT
    rw [box_hull a c c' hs1.le ht0.le, box_hull a c c' hs0.le ht1.le] at harea
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at harea
    rw [← hh] at harea
    have hac : a ≠ c := ne_of_det hD
    have hac' : a ≠ c' := by
      refine ne_of_det (v := c - a) ?_
      have : det2 (c' - a) (c - a) = - det2 (c - a) (c' - a) := by simp [det2]; ring
      rw [this, neg_ne_zero]; exact hD
    have hcb : c ≠ b := by
      refine ne_of_det (v := c - a) ?_
      have : det2 (b - c) (c - a) = - det2 (c - a) (c' - a) := by
        rw [hb]; simp only [det2, PiLp.sub_apply, PiLp.add_apply]; ring
      rw [this, neg_ne_zero]; exact hD
    have hc'b : c' ≠ b := by
      refine ne_of_det (v := c' - a) ?_
      have : det2 (b - c') (c' - a) = det2 (c - a) (c' - a) := by
        rw [hb]; simp only [det2, PiLp.sub_apply, PiLp.add_apply]; ring
      rw [this]; exact hD
    have hm := H a c b c' (a + s • (c - a)) (a + t • (c' - a)) h (a + s • (c - a) + (c' - a))
      (c + t • (c' - a)) hT (by rw [hb]; abel) (sb_of hac hs0 hs1 rfl) (sb_of hac' ht0 ht1 rfl)
      (by rw [hh]; abel) (sb_of hc'b hs0 hs1 (by rw [hb]; module)) (sb_of hcb ht0 ht1 (by rw [hb]; module))
      (by rw [hh, hb]; module) harea.symm
    exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ _ _)
      (right_mem_affineSpan_pair ℝ _ _) hm
  · intro H a P b Q e d h z g hT hb hae had hhe hzb hgb hhz harea
    have hD := affInd_iff.1 hT
    obtain ⟨s, hs0, hs1, he⟩ := sb_param hae
    obtain ⟨t, ht0, ht1, hd⟩ := sb_param had
    obtain ⟨u, -, -, hz⟩ := sb_param hzb
    obtain ⟨v, -, -, hg⟩ := sb_param hgb
    have hh : h = a + s • (P - a) + t • (Q - a) := by
      have : h = d - a + e := by rw [← hhe]; abel
      rw [this, he, hd]; abel
    have k0 : (h - z) 0 = (g - b) 0 := by rw [hhz]
    have k1 : (h - z) 1 = (g - b) 1 := by rw [hhz]
    rw [hh, hz, hg, hb] at k0 k1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at k0 k1
    have hsu : (s - u) * det2 (P - a) (Q - a) = 0 := by
      simp only [det2, PiLp.sub_apply]
      linear_combination (Q 1 - a 1) * k0 - (Q 0 - a 0) * k1
    have htv : (t - v) * det2 (P - a) (Q - a) = 0 := by
      simp only [det2, PiLp.sub_apply]
      linear_combination (P 0 - a 0) * k1 - (P 1 - a 1) * k0
    have hu : u = s := by
      have := (mul_eq_zero.1 hsu).resolve_right hD; linarith
    have hv : v = t := by
      have := (mul_eq_zero.1 htv).resolve_right hD; linarith
    subst hu hv
    have hz' : z = a + u • (P - a) + (Q - a) := by rw [hz, hb]; module
    have hg' : g = P + v • (Q - a) := by rw [hg, hb]; module
    rw [hz', hg', he, hd, hh] at harea
    have hb' : b = P + Q - a := by rw [hb]; abel
    have hcol := H a P Q b h u v hT hb' hs0 hs1 ht0 ht1 hh
      (by rw [box_hull a P Q hs1.le ht0.le, box_hull a P Q hs0.le ht1.le]
          simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
          exact harea.symm)
    have hah : a ≠ h := by
      intro hah
      have k0 := congrArg (fun p : Pt => p 0) hh
      have k1 := congrArg (fun p : Pt => p 1) hh
      rw [← hah] at k0 k1
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at k0 k1
      have : u * det2 (P - a) (Q - a) = 0 := by
        simp only [det2, PiLp.sub_apply]
        linear_combination (Q 0 - a 0) * k1 - (Q 1 - a 1) * k0
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact hD h0
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hah

open OldestOpen.Euclid.BookI.Prop47to48Aux (angle_eq_pi_div_two_iff_coord) in
lemma opp_det {z g a b : Pt} (hab : a ≠ b) (h : line[ℝ, a, b].SOppSide z g) :
    det2 (b - a) (z - a) * det2 (b - a) (g - a) < 0 := by
  rw [AffineSubspace.sOppSide_iff_exists_left (left_mem_affineSpan_pair ℝ a b)] at h
  obtain ⟨hz, hg, p₂, hp₂, hray⟩ := h
  have hd : det2 (b - a) (g - a) ≠ 0 := fun e => hg ((mem_line_det hab).2 e)
  have hp := (mem_line_det hab).1 hp₂
  have hz0 : z -ᵥ a ≠ 0 := by
    intro h0; rw [vsub_eq_zero_iff_eq] at h0; subst h0; exact hz (left_mem_affineSpan_pair ℝ _ _)
  have hg0 : p₂ -ᵥ g ≠ 0 := by
    intro h0; rw [vsub_eq_zero_iff_eq] at h0; subst h0; exact hg hp₂
  obtain ⟨r₁, r₂, h1, h2, heq⟩ := hray.exists_pos hz0 hg0
  have e0 := congrArg (fun w : Pt => w 0) heq
  have e1 := congrArg (fun w : Pt => w 1) heq
  simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
  have key : r₁ * det2 (b - a) (z - a) = -(r₂ * det2 (b - a) (g - a)) := by
    simp only [det2, PiLp.sub_apply] at hp ⊢
    linear_combination (b 0 - a 0) * e1 - (b 1 - a 1) * e0 + r₂ * hp
  have hdd : 0 < det2 (b - a) (g - a) * det2 (b - a) (g - a) := mul_self_pos.mpr hd
  have h5 : r₁ * (det2 (b - a) (z - a) * det2 (b - a) (g - a)) < 0 := by
    rw [← mul_assoc, key]; nlinarith [mul_pos h2 hdd]
  by_contra hc
  push Not at hc
  have := mul_nonneg h1.le hc
  linarith

lemma mu_lemma (dv dw : ℝ) (hop : dv * dw < 0) :
    dv - dw ≠ 0 ∧ 0 < dv / (dv - dw) ∧ dv / (dv - dw) < 1 := by
  rcases lt_or_gt_of_ne (show dv ≠ 0 by rintro rfl; simp at hop) with h0 | h0
  · have : dw > 0 := by nlinarith
    exact ⟨by linarith, div_pos_of_neg_of_neg h0 (by linarith), (div_lt_one_of_neg (by linarith)).2 (by linarith)⟩
  · have : dw < 0 := by nlinarith
    exact ⟨by linarith, div_pos h0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

open OldestOpen.Euclid.BookI.Prop47to48Aux (angle_eq_pi_div_two_iff_coord) in
lemma sq_iff {a b g z e : Pt} (hT : AffineIndependent ℝ ![a, b, g]) (hR : ∠ b a g = π / 2) :
    ((dist a b = dist b e ∧ dist b e = dist e z ∧ dist e z = dist z a ∧
      ∠ z a b = π / 2 ∧ ∠ a b e = π / 2 ∧ ∠ b e z = π / 2 ∧ ∠ e z a = π / 2) ∧ Sbtw ℝ z a g) ↔
    (∠ z a b = π / 2 ∧ dist a z = dist a b ∧ e = b + (z - a) ∧ (line[ℝ, a, b]).SOppSide z g) := by
  have hD := affInd_iff.1 hT
  have hab : a ≠ b := ne_of_det hD
  have hR' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hR
  have hN : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    have := dist_pos.2 hab
    have h2 := dist_sq2 a b
    nlinarith
  constructor
  · rintro ⟨⟨h1, h2, h3, hA, hB, -, -⟩, hs⟩
    have hA' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hA
    have hB' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hB
    have hza : dist a z = dist a b := by rw [dist_comm]; exact (h1.trans (h2.trans h3)).symm
    have h1' : dist a b ^ 2 = dist e z ^ 2 := by rw [h1.trans h2]
    rw [dist_sq2, dist_sq2] at h1'
    have key : (e 0 - b 0 - z 0 + a 0) ^ 2 + (e 1 - b 1 - z 1 + a 1) ^ 2 = 0 := by
      linear_combination (-1 : ℝ) * h1' + 2 * hB' + 2 * hA'
    have k0 : e 0 - b 0 - z 0 + a 0 = 0 := by
      nlinarith [sq_nonneg (e 0 - b 0 - z 0 + a 0), sq_nonneg (e 1 - b 1 - z 1 + a 1)]
    have k1 : e 1 - b 1 - z 1 + a 1 = 0 := by
      nlinarith [sq_nonneg (e 0 - b 0 - z 0 + a 0), sq_nonneg (e 1 - b 1 - z 1 + a 1)]
    refine ⟨hA, hza, ext2 (by simp; linarith) (by simp; linarith), ?_⟩
    refine hs.sOppSide_of_notMem_of_mem ?_ (left_mem_affineSpan_pair ℝ a b)
    intro hz
    have hz' := (mem_line_det hab).1 hz
    have hza' : dist a z ^ 2 = dist a b ^ 2 := by rw [hza]
    rw [dist_sq2, dist_sq2] at hza'
    simp only [det2, PiLp.sub_apply] at hz'
    have : ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * ((z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2) = 0 := by
      linear_combination ((b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0)) * hz' +
        ((z 0 - a 0) * (b 0 - a 0) + (z 1 - a 1) * (b 1 - a 1)) * hA'
    have h2 : (z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      linear_combination hza'
    rw [h2] at this
    nlinarith
  · rintro ⟨hA, hd, rfl, hopp⟩
    have hA' := (angle_eq_pi_div_two_iff_coord _ _ _).1 hA
    have hd' : dist a z ^ 2 = dist a b ^ 2 := by rw [hd]
    rw [dist_sq2, dist_sq2] at hd'
    have hop := opp_det hab hopp
    refine ⟨⟨?_, ?_, ?_, hA, ?_, ?_, ?_⟩, ?_⟩
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]
      simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination -hd'
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]
      simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination hd'
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]
      simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination -hd'
    · rw [angle_eq_pi_div_two_iff_coord]
      simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination -hA'
    · rw [angle_eq_pi_div_two_iff_coord]
      simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination hA'
    · rw [angle_eq_pi_div_two_iff_coord]
      simp only [PiLp.add_apply, PiLp.sub_apply]; linear_combination -hA'
    · obtain ⟨dv, hdv⟩ : ∃ x, x = det2 (b - a) (z - a) := ⟨_, rfl⟩
      obtain ⟨dw, hdw⟩ : ∃ x, x = det2 (b - a) (g - a) := ⟨_, rfl⟩
      rw [← hdv, ← hdw] at hop
      simp only [det2, PiLp.sub_apply] at hdv hdw
      obtain ⟨N, hNd⟩ : ∃ x, x = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := ⟨_, rfl⟩
      rw [← hNd] at hN
      have nv0 : N * (z 0 - a 0) = -(b 1 - a 1) * dv := by
        rw [hdv, hNd]; linear_combination (b 0 - a 0) * hA'
      have nw0 : N * (g 0 - a 0) = -(b 1 - a 1) * dw := by
        rw [hdw, hNd]; linear_combination (b 0 - a 0) * hR'
      have nv1 : N * (z 1 - a 1) = (b 0 - a 0) * dv := by
        rw [hdv, hNd]; linear_combination (b 1 - a 1) * hA'
      have nw1 : N * (g 1 - a 1) = (b 0 - a 0) * dw := by
        rw [hdw, hNd]; linear_combination (b 1 - a 1) * hR'
      have q0 : (z 0 - a 0) * dw = (g 0 - a 0) * dv := by
        have h5 : N * ((z 0 - a 0) * dw - (g 0 - a 0) * dv) = 0 := by
          linear_combination dw * nv0 - dv * nw0
        exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hN.ne')
      have q1 : (z 1 - a 1) * dw = (g 1 - a 1) * dv := by
        have h5 : N * ((z 1 - a 1) * dw - (g 1 - a 1) * dv) = 0 := by
          linear_combination dw * nv1 - dv * nw1
        exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hN.ne')
      have hzg : z ≠ g := by
        intro hzg; rw [hzg] at hdv; rw [← hdv] at hdw; rw [hdw] at hop
        nlinarith [mul_self_nonneg dv]
      obtain ⟨hne, hμ⟩ := mu_lemma dv dw hop
      refine sb_of hzg hμ.1 hμ.2 (ext2 ?_ ?_)
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination q0
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp
        linear_combination q1

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro H a b g e z h t hT hR hza hzd he hzo hta htd hh hto
    have hT' : AffineIndependent ℝ ![a, g, b] := by
      have hT : AffineIndependent ℝ ![a, b, g] := hT
      rw [affInd_iff] at hT ⊢
      have : det2 (g - a) (b - a) = - det2 (b - a) (g - a) := by simp [det2]; ring
      rw [this, neg_ne_zero]; exact hT
    have hR' : ∠ g a b = π / 2 := by rw [angle_comm]; exact hR
    obtain ⟨s1, s2⟩ := (sq_iff hT hR).2 ⟨hza, hzd, he, hzo⟩
    obtain ⟨s3, s4⟩ := (sq_iff hT' hR').2 ⟨hta, htd, hh, hto⟩
    exact H a b g e z h t hT hR s1 s3 s2 s4
  · intro H a b g e z h t hT hR s1 s3 s2 s4
    have hT' : AffineIndependent ℝ ![a, g, b] := by
      have hT : AffineIndependent ℝ ![a, b, g] := hT
      rw [affInd_iff] at hT ⊢
      have : det2 (g - a) (b - a) = - det2 (b - a) (g - a) := by simp [det2]; ring
      rw [this, neg_ne_zero]; exact hT
    have hR' : ∠ g a b = π / 2 := by rw [angle_comm]; exact hR
    obtain ⟨hza, hzd, he, hzo⟩ := (sq_iff hT hR).1 ⟨s1, s2⟩
    obtain ⟨hta, htd, hh, hto⟩ := (sq_iff hT' hR').1 ⟨s3, s4⟩
    exact H a b g e z h t hT hR hza hzd he hzo hta htd hh hto

/-- Hero's isosceles triangle: the main statement now states Hero's construction, word for word as the blind one. -/
theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl

/-- Hero's perpendicular at an endpoint: the main statement now states Hero's construction, as the blind one. -/
theorem c37_equiv : c37 ↔ Blind.c37 := Iff.rfl

end OldestOpen.Fidelity.r4u05
