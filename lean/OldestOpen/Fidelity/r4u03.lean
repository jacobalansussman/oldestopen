import OldestOpen.Listed.r4u03a
import OldestOpen.Listed.r4u03b
import OldestOpen.Fidelity.r4u03Blind

/-! Fidelity check for unit r4u03 (Apollonius, *Cutting off of a Ratio*, Book II): main statements versus blind
statements. The main statements work in coordinates along the two given lines (`M + n • b`, `M + p • e`), the
blind statements with the points themselves; the lemmas below translate one description into the other. -/

namespace OldestOpen.Fidelity.r4u03

open OldestOpen.Listed.r4u03 EuclideanGeometry OldestOpen.Euclid
  OldestOpen.Euclid.BookI.Prop43to46Aux

/-! ### Points on a line -/

lemma pt_cancel {M w : Pt} (hw : w ≠ 0) {a c : ℝ} (h : M + a • w = M + c • w) : a = c :=
  smul_left_injective ℝ hw (add_left_cancel h)

lemma sbtw_back {X M Y : Pt} (h : Sbtw ℝ X M Y) : Y ≠ M ∧ ∃ c : ℝ, 0 < c ∧ X = M + (-c) • (Y - M) := by
  obtain ⟨⟨l, ⟨hl0, hl1⟩, hl⟩, hMX, hMY⟩ := h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hl
  have hl0' : l ≠ 0 := by rintro rfl; apply hMX; rw [← hl]; simp
  have hl1' : l ≠ 1 := by rintro rfl; apply hMY; rw [← hl]; simp
  have h1 : 0 < 1 - l := sub_pos.2 (lt_of_le_of_ne hl1 hl1')
  have h1' : 1 - l ≠ 0 := h1.ne'
  refine ⟨Ne.symm hMY, l / (1 - l), div_pos (lt_of_le_of_ne hl0 (Ne.symm hl0')) h1, ?_⟩
  rw [← hl, show Y - (l • (Y - X) + X) = (1 - l) • (Y - X) by module, smul_smul,
    show -(l / (1 - l)) * (1 - l) = -l by field_simp]
  module

lemma sbtw_fwd {M w X Y Z : Pt} (hw : w ≠ 0) {a c d : ℝ} (hX : X = M + a • w) (hY : Y = M + c • w)
    (hZ : Z = M + d • w) (h : Sbtw ℝ X Y Z) : (a < c ∧ c < d) ∨ (d < c ∧ c < a) := by
  subst hX hY hZ
  obtain ⟨⟨l, ⟨hl0, hl1⟩, hl⟩, hYX, hYZ⟩ := h
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    show M + d • w - (M + a • w) = (d - a) • w by module, smul_smul,
    show (l * (d - a)) • w + (M + a • w) = M + (a + l * (d - a)) • w by module] at hl
  have hc := pt_cancel hw hl
  have hca : c ≠ a := fun h => hYX (by rw [h])
  have hcd : c ≠ d := fun h => hYZ (by rw [h])
  rcases lt_trichotomy a d with had | had | had
  · left; constructor
    · exact lt_of_le_of_ne (by nlinarith [mul_nonneg hl0 (sub_nonneg.2 had.le)]) (Ne.symm hca)
    · exact lt_of_le_of_ne (by nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 had.le)]) hcd
  · exfalso; apply hca; rw [← hc, had]; ring
  · right; constructor
    · exact lt_of_le_of_ne (by nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 had.le)])
        (Ne.symm hcd)
    · exact lt_of_le_of_ne (by nlinarith [mul_nonneg hl0 (sub_nonneg.2 had.le)]) hca

lemma sbtw_of {M w : Pt} (hw : w ≠ 0) {a c d : ℝ} (h1 : a < c) (h2 : c < d) :
    Sbtw ℝ (M + a • w) (M + c • w) (M + d • w) := by
  refine ⟨⟨(c - a) / (d - a), ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩, ?_, ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show M + d • w - (M + a • w) = (d - a) • w by module, smul_smul,
      div_mul_cancel₀ _ (by linarith : (0 : ℝ) < d - a).ne']
    module
  · intro h; have := pt_cancel hw h; linarith
  · intro h; have := pt_cancel hw h; linarith

lemma line_iff {M w : Pt} {a d : ℝ} (had : a ≠ d) {P : Pt} :
    P ∈ line[ℝ, M + a • w, M + d • w] ↔ ∃ n : ℝ, P = M + n • w := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨a + r * (d - a), by module⟩
  · rintro ⟨n, rfl⟩
    refine ⟨(n - a) / (d - a), ?_⟩
    rw [show M + d • w - (M + a • w) = (d - a) • w by module, smul_smul,
      div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm had))]
    module

lemma segM_iff {M w : Pt} (hw : w ≠ 0) {a c : ℝ} (ha : a ≤ 0) :
    M + c • w ∈ segment ℝ (M + a • w) M ↔ a ≤ c ∧ c ≤ 0 := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨l, ⟨hl0, hl1⟩, hl⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, show M - (M + a • w) = (-a) • w by module,
      smul_smul, show (l * -a) • w + (M + a • w) = M + (a + l * -a) • w by module] at hl
    have := pt_cancel hw hl
    constructor
    · nlinarith [mul_nonneg hl0 (neg_nonneg.2 ha)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (neg_nonneg.2 ha)]
  · rintro ⟨h1, h2⟩
    by_cases ha0 : a = 0
    · subst ha0
      have hc : c = 0 := le_antisymm h2 h1
      subst hc
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · have ha' : 0 < -a := by
        rcases lt_or_eq_of_le ha with h | h
        · linarith
        · exact absurd h ha0
      refine ⟨(c - a) / (-a), ⟨div_nonneg (by linarith) ha'.le, (div_le_one ha').2 (by linarith)⟩, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, show M - (M + a • w) = (-a) • w by module,
        smul_smul, div_mul_cancel₀ _ ha'.ne']
      module

lemma cray_iff {M e : Pt} (he : e ≠ 0) {δ p : ℝ} (hδ : δ < 0) :
    M + p • e ∈ Blind.CRay M (M + δ • e - M) ↔ p ≤ 0 := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    rw [add_sub_cancel_left, smul_smul] at h
    rw [pt_cancel he h]; nlinarith
  · intro hp
    refine ⟨p / δ, div_nonneg_of_nonpos hp hδ.le, ?_⟩
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hδ.ne]

lemma dray_iff {M w : Pt} (hw : w ≠ 0) {a α n : ℝ} (hα : α < 0) :
    M + n • w ∈ Blind.DRay (M + a • w) (M + α • w - M) ↔ n < a := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    rw [add_sub_cancel_left, smul_smul, show M + a • w + (τ * α) • w = M + (a + τ * α) • w by module] at h
    rw [pt_cancel hw h]; nlinarith
  · intro hn
    refine ⟨(n - a) / α, div_pos_of_neg_of_neg (by linarith) hα, ?_⟩
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hα.ne]
    module

/-! ### Abstract counting -/

lemma abs_single {f : ℝ → Pt} (hf : Function.Injective f) {T : Set Pt} {Q : ℝ → Prop} {m : Pt}
    (hT : T = f '' {n | Q n}) (hm : f 0 = m) (hQ0 : Q 0) : T = {m} ↔ ∃! n, Q n := by
  subst hT hm
  constructor
  · intro h
    refine ⟨0, hQ0, fun n hn => ?_⟩
    have : f n ∈ f '' {n | Q n} := ⟨n, hn, rfl⟩
    rw [h] at this
    exact hf this
  · rintro ⟨x, -, hu⟩
    have hx0 : 0 = x := hu 0 hQ0
    ext P
    constructor
    · rintro ⟨n, hn, rfl⟩
      rw [hu n hn, ← hx0]; rfl
    · intro hP
      rw [Set.mem_singleton_iff] at hP
      exact ⟨0, hQ0, hP.symm⟩

lemma abs_empty {f : ℝ → Pt} {T : Set Pt} {Q : ℝ → Prop} (hT : T = f '' {n | Q n}) :
    T = ∅ ↔ ¬ ∃ n, Q n := by
  rw [hT, Set.image_eq_empty]
  constructor
  · rintro h ⟨n, hn⟩
    have : n ∈ {n | Q n} := hn
    rw [h] at this; exact this
  · intro h; ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hn => h ⟨n, hn⟩

lemma eu_iff {Q : ℝ → Prop} : (∃! n, Q n) ↔ ∃ x, {n | Q n} = {x} := by
  constructor
  · rintro ⟨x, hx, hu⟩
    exact ⟨x, Set.ext fun n => ⟨fun h => hu n h, fun h => by rw [Set.mem_singleton_iff.1 h]; exact hx⟩⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, (Set.ext_iff.1 hx x).2 rfl, fun n hn => (Set.ext_iff.1 hx n).1 hn⟩

lemma abs_one {f : ℝ → Pt} (hf : Function.Injective f) {T : Set Pt} {Q : ℝ → Prop}
    (hT : T = f '' {n | Q n}) : T.encard = 1 ↔ ∃! n, Q n := by
  rw [hT, Set.InjOn.encard_image (fun x _ y _ h => hf h), Set.encard_eq_one, eu_iff]

/-- A composition whose determination is a greatest ratio. -/
lemma comp_A {f : ℝ → Pt} (hf : Function.Injective f) {m : Pt} (hm : f 0 = m) {sol : ℝ → Set Pt}
    {Q : ℝ → ℝ → Prop} {r0 : ℝ} (hr0 : 0 < r0) (hT : ∀ r, 0 < r → sol r = f '' {n | Q r n})
    (hQ0 : Q r0 0) :
    (sol r0 = {m} ∧ (∀ r, r0 < r → sol r = ∅) ∧ (∀ r, 0 < r → r < r0 → (sol r).encard = 1)) ↔
      ((∃! n, Q r0 n) ∧ (∀ r, r0 < r → ¬ ∃ n, Q r n) ∧ ∀ r, 0 < r → r < r0 → ∃! n, Q r n) := by
  rw [abs_single hf (hT r0 hr0) hm hQ0]
  refine and_congr Iff.rfl (and_congr ⟨fun h r hr => (abs_empty (hT r (by linarith))).1 (h r hr),
    fun h r hr => (abs_empty (hT r (by linarith))).2 (h r hr)⟩
    ⟨fun h r hr hr' => (abs_one hf (hT r hr)).1 (h r hr hr'),
      fun h r hr hr' => (abs_one hf (hT r hr)).2 (h r hr hr')⟩)

/-- A composition whose determination is a least ratio. -/
lemma comp_B {f : ℝ → Pt} (hf : Function.Injective f) {m : Pt} (hm : f 0 = m) {sol : ℝ → Set Pt}
    {Q : ℝ → ℝ → Prop} {r0 : ℝ} (hr0 : 0 < r0) (hT : ∀ r, 0 < r → sol r = f '' {n | Q r n})
    (hQ0 : Q r0 0) (hpos : ∀ r, ∀ P ∈ sol r, 0 < r) :
    (sol r0 = {m} ∧ (∀ r, r < r0 → sol r = ∅) ∧ (∀ r, r0 < r → (sol r).encard = 1)) ↔
      ((∃! n, Q r0 n) ∧ (∀ r, 0 < r → r < r0 → ¬ ∃ n, Q r n) ∧ ∀ r, r0 < r → ∃! n, Q r n) := by
  rw [abs_single hf (hT r0 hr0) hm hQ0]
  refine and_congr Iff.rfl (and_congr ⟨fun h r hr hr' => (abs_empty (hT r hr)).1 (h r hr'), fun h r hr' => ?_⟩
    ⟨fun h r hr => (abs_one hf (hT r (by linarith))).1 (h r hr),
      fun h r hr => (abs_one hf (hT r (by linarith))).2 (h r hr)⟩)
  by_cases hr : 0 < r
  · exact (abs_empty (hT r hr)).2 (h r hr hr')
  · ext P
    exact ⟨fun hP => absurd (hpos r P hP) hr, fun h => h.elim⟩

/-! ### Half b: the frame `M, b, e` -/

lemma frame_real {A B D E M Γ Z H K : Pt} (hF : Blind.Frame A B D E M Γ Z)
    (hI : Blind.InAngle M E B H) (hP : Blind.Par D E M B H K) :
    ∃ (b e : Pt) (α β δ ε g z s t : ℝ), Hb.fr b e ∧ α < 0 ∧ 0 < β ∧ δ < 0 ∧ 0 < ε ∧ 0 < g ∧
      0 < z ∧ 0 < s ∧ 0 < t ∧ A = M + α • b ∧ B = M + β • b ∧ D = M + δ • e ∧ E = M + ε • e ∧
      Γ = M + (-g) • b ∧ Z = M + z • e ∧ H = M + s • b + t • e ∧ K = M + t • e := by
  obtain ⟨hAMB, hDME, hncol, hΓMB, hZMD⟩ := hF
  obtain ⟨hBM, c1, hc1, hA⟩ := sbtw_back hAMB
  obtain ⟨hEM, c2, hc2, hD⟩ := sbtw_back hDME
  obtain ⟨-, c3, hc3, hΓ⟩ := sbtw_back hΓMB
  obtain ⟨-, c4, hc4, hZ⟩ := sbtw_back hZMD
  obtain ⟨σ, τ, hσ, hτ, hH⟩ := hI
  obtain ⟨hK, t', hHK⟩ := hP
  obtain ⟨r, hr⟩ := mem_line_iff.1 hK
  have hdet : det2 (B - M) (E - M) ≠ 0 := by
    have h1 := affInd_iff.1 (affineIndependent_iff_not_collinear_set.2 hncol)
    intro h0; apply h1; rw [hA]
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination (1 + c1) * h0
  have hKc : K = M + (-c2 + r * (1 + c2)) • (E - M) := by rw [hr, hD]; module
  have hco := Ha.coord (M := M) hdet (a := t') (b := -c2 + r * (1 + c2)) (a' := τ) (b' := σ)
    (by rw [show M + t' • (B - M) + (-c2 + r * (1 + c2)) • (E - M) = H by rw [hHK, hKc]; module, hH]
        module)
  obtain ⟨nu, hnu_eq⟩ : ∃ nu : ℝ, ‖B - M‖ = nu := ⟨_, rfl⟩
  obtain ⟨nv, hnv_eq⟩ : ∃ nv : ℝ, ‖E - M‖ = nv := ⟨_, rfl⟩
  have hnu : 0 < nu := by rw [← hnu_eq]; exact norm_pos_iff.2 (sub_ne_zero.2 hBM)
  have hnv : 0 < nv := by rw [← hnv_eq]; exact norm_pos_iff.2 (sub_ne_zero.2 hEM)
  obtain ⟨b, hb⟩ : ∃ b : Pt, b = nu⁻¹ • (B - M) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Pt, e = nv⁻¹ • (E - M) := ⟨_, rfl⟩
  have hub : B - M = nu • b := by rw [hb, smul_smul, mul_inv_cancel₀ hnu.ne', one_smul]
  have hve : E - M = nv • e := by rw [he, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  have hfr : Hb.fr b e := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb, norm_smul, hnu_eq, norm_inv, Real.norm_eq_abs, abs_of_pos hnu, inv_mul_cancel₀ hnu.ne']
    · rw [he, norm_smul, hnv_eq, norm_inv, Real.norm_eq_abs, abs_of_pos hnv, inv_mul_cancel₀ hnv.ne']
    · rw [hb, he]; intro h0; apply hdet
      simp only [det2, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      have h2 : nu⁻¹ * nv⁻¹ * ((B - M) 0 * (E - M) 1 - (B - M) 1 * (E - M) 0) = 0 := by
        linear_combination h0
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h (mul_ne_zero (inv_ne_zero hnu.ne') (inv_ne_zero hnv.ne'))
      · exact h
  refine ⟨b, e, -c1 * nu, nu, -c2 * nv, nv, c3 * nu, c4 * c2 * nv, τ * nu, σ * nv, hfr,
    by nlinarith [mul_pos hc1 hnu], hnu, by nlinarith [mul_pos hc2 hnv], hnv, mul_pos hc3 hnu,
    mul_pos (mul_pos hc4 hc2) hnv, mul_pos hτ hnu, mul_pos hσ hnv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA, hub, smul_smul]
  · rw [← hub]; abel
  · rw [hD, hve, smul_smul]
  · rw [← hve]; abel
  · rw [hΓ, hub, smul_smul, neg_mul]
  · rw [hZ, hD, hve]; module
  · rw [hH, hub, hve]; module
  · rw [hKc, hco.2, hve]; module

lemma fr_ne {b e : Pt} (hfr : Hb.fr b e) : b ≠ 0 ∧ e ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hfr.1; rw [h, norm_zero] at this; exact zero_ne_one this
  · have := hfr.2.1; rw [h, norm_zero] at this; exact zero_ne_one this

lemma real5 {S : Set Pt} {A B D E M Γ Z H K X : Pt} (h : Blind.Loc5 S A B D E M Γ Z H K X) :
    ∃ (b e : Pt) (α β δ ε g z s t θ : ℝ), Hb.fr b e ∧ α < 0 ∧ 0 < β ∧ δ < 0 ∧ 0 < ε ∧ 0 < g ∧
      0 < z ∧ 0 < s ∧ z < t ∧ -g < θ ∧ θ < 0 ∧ θ * z = θ * t + s * z ∧
      A = M + α • b ∧ B = M + β • b ∧ D = M + δ • e ∧ E = M + ε • e ∧ Γ = M + (-g) • b ∧
      Z = M + z • e ∧ H = M + s • b + t • e ∧ K = M + t • e ∧ X = M + θ • b := by
  obtain ⟨hF, hI, hP, hMZK, ⟨hX, hcol⟩, hΓXM, -⟩ := h
  obtain ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, ht, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩ := frame_real hF hI hP
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  obtain ⟨θ, rfl⟩ := (line_iff (ne_of_lt (by linarith : α < β))).1 hX
  have hzt : z < t := by
    rcases sbtw_fwd he0 (a := 0) (c := z) (d := t) (by simp) rfl rfl hMZK with h | h
    · exact h.2
    · linarith [h.1]
  have hgθ : -g < θ ∧ θ < 0 := by
    rcases sbtw_fwd hb0 (a := -g) (c := θ) (d := 0) rfl rfl (by simp) hΓXM with h | h
    · exact h
    · linarith [h.1]
  rw [Set.pair_comm] at hcol
  exact ⟨b, e, α, β, δ, ε, g, z, s, t, θ, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hgθ.1, hgθ.2,
    (Hb.col_iff hfr.2.2 s t θ z).1 hcol, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma real6 {S : Set Pt} {A B D E M Γ Z H K : Pt} (h : Blind.Loc6 S A B D E M Γ Z H K) :
    ∃ (b e : Pt) (α β δ ε g z s t : ℝ), Hb.fr b e ∧ α < 0 ∧ 0 < β ∧ δ < 0 ∧ 0 < ε ∧ 0 < g ∧
      0 < z ∧ 0 < s ∧ z < t ∧ (-g) * z = (-g) * t + s * z ∧
      A = M + α • b ∧ B = M + β • b ∧ D = M + δ • e ∧ E = M + ε • e ∧ Γ = M + (-g) • b ∧
      Z = M + z • e ∧ H = M + s • b + t • e ∧ K = M + t • e := by
  obtain ⟨hF, hI, hP, hMZK, hcol, -⟩ := h
  obtain ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, ht, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩ := frame_real hF hI hP
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  have hzt : z < t := by
    rcases sbtw_fwd he0 (a := 0) (c := z) (d := t) (by simp) rfl rfl hMZK with h | h
    · exact h.2
    · linarith [h.1]
  rw [Set.pair_comm] at hcol
  exact ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt,
    (Hb.col_iff hfr.2.2 s t (-g) z).1 hcol, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma frame_of {M b e : Pt} {g z : ℝ} (hfr : Hb.fr b e) (hg : 0 < g) (hz : 0 < z) :
    Blind.Frame (M + (-1 : ℝ) • b) (M + (1 : ℝ) • b) (M + (-1 : ℝ) • e) (M + (1 : ℝ) • e) M
      (M + (-g) • b) (M + z • e) := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := sbtw_of (M := M) hb0 (a := -1) (c := 0) (d := 1) (by norm_num) (by norm_num)
    rwa [zero_smul, add_zero] at this
  · have := sbtw_of (M := M) he0 (a := -1) (c := 0) (d := 1) (by norm_num) (by norm_num)
    rwa [zero_smul, add_zero] at this
  · rw [← affineIndependent_iff_not_collinear_set, affInd_iff]
    intro h; apply hfr.2.2
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h / 2
  · have := sbtw_of (M := M) hb0 (a := -g) (c := 0) (d := 1) (by linarith) (by norm_num)
    rwa [zero_smul, add_zero] at this
  · have := (sbtw_of (M := M) he0 (a := -1) (c := 0) (d := z) (by norm_num) hz).symm
    rwa [zero_smul, add_zero] at this

lemma loc5_of {M b e : Pt} {g z s t θ : ℝ} (hfr : Hb.fr b e) (hg : 0 < g) (hz : 0 < z) (hs : 0 < s)
    (hzt : z < t) (hθ : θ * z = θ * t + s * z) (hgθ : -g < θ) (hθ0 : θ < 0) :
    Blind.Loc5 Set.univ (M + (-1 : ℝ) • b) (M + (1 : ℝ) • b) (M + (-1 : ℝ) • e) (M + (1 : ℝ) • e) M
      (M + (-g) • b) (M + z • e) (M + s • b + t • e) (M + t • e) (M + θ • b) := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  refine ⟨frame_of hfr hg hz, ⟨t, s, by linarith, hs, by module⟩,
    ⟨(line_iff (by norm_num)).2 ⟨t, rfl⟩, s, by module⟩, ?_, ⟨(line_iff (by norm_num)).2 ⟨θ, rfl⟩, ?_⟩,
    ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · have := sbtw_of (M := M) he0 (a := 0) (c := z) (d := t) hz hzt
    rwa [zero_smul, add_zero] at this
  · rw [Set.pair_comm]; exact (Hb.col_iff hfr.2.2 s t θ z).2 hθ
  · have := sbtw_of (M := M) hb0 (a := -g) (c := θ) (d := 0) hgθ hθ0
    rwa [zero_smul, add_zero] at this

lemma loc6_of {M b e : Pt} {g z s t : ℝ} (hfr : Hb.fr b e) (hg : 0 < g) (hz : 0 < z) (hs : 0 < s)
    (hzt : z < t) (hθ : (-g) * z = (-g) * t + s * z) :
    Blind.Loc6 Set.univ (M + (-1 : ℝ) • b) (M + (1 : ℝ) • b) (M + (-1 : ℝ) • e) (M + (1 : ℝ) • e) M
      (M + (-g) • b) (M + z • e) (M + s • b + t • e) (M + t • e) := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  refine ⟨frame_of hfr hg hz, ⟨t, s, by linarith, hs, by module⟩,
    ⟨(line_iff (by norm_num)).2 ⟨t, rfl⟩, s, by module⟩, ?_, ?_,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · have := sbtw_of (M := M) he0 (a := 0) (c := z) (d := t) hz hzt
    rwa [zero_smul, add_zero] at this
  · rw [Set.pair_comm]; exact (Hb.col_iff hfr.2.2 s t (-g) z).2 hθ

lemma cut_iff {M b e : Pt} (hfr : Hb.fr b e) {α β δ ε s t : ℝ} (hαβ : α ≠ β) (hδε : δ ≠ ε) {P N : Pt} :
    Blind.Cut (M + α • b) (M + β • b) (M + δ • e) (M + ε • e) (M + s • b + t • e) P N ↔
      ∃ n p : ℝ, P = M + n • b ∧ N = M + p • e ∧ n * p = n * t + s * p := by
  unfold Blind.Cut
  rw [line_iff hαβ, line_iff hδε]
  constructor
  · rintro ⟨⟨n, rfl⟩, ⟨p, rfl⟩, hc⟩
    exact ⟨n, p, rfl, rfl, (Hb.col_iff hfr.2.2 s t n p).1 hc⟩
  · rintro ⟨n, p, rfl, rfl, hc⟩
    exact ⟨⟨n, rfl⟩, ⟨p, rfl⟩, (Hb.col_iff hfr.2.2 s t n p).2 hc⟩

lemma foot_eq {M b e : Pt} (hfr : Hb.fr b e) {α β ε s t : ℝ} (hαβ : α ≠ β) {F : Pt}
    (h : Blind.Foot (M + α • b) (M + β • b) M (M + ε • e) (M + s • b + t • e) F) : F = M + s • b := by
  obtain ⟨hF, τ, hH⟩ := h
  obtain ⟨f, rfl⟩ := (line_iff hαβ).1 hF
  have := Ha.coord (M := M) hfr.2.2 (a := s) (b := t) (a' := f) (b' := τ * ε) (by rw [hH]; module)
  rw [this.1]

/-! ### Signs along the pencil through `H = M + s • b + t • e` -/

lemma F1 {s t n p : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : n * p = n * t + s * p) (hn : n ≤ 0) : 0 ≤ p := by
  by_contra hp
  push_neg at hp
  nlinarith [mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 hp.le), mul_nonneg (neg_nonneg.2 hn) ht.le,
    mul_pos hs (neg_pos.2 hp)]

lemma F3 {s t n p : ℝ} (hs : 0 < s) (ht : 0 < t) (hc : n * p = n * t + s * p) (hp : p ≤ 0) : 0 ≤ n := by
  by_contra hn
  push_neg at hn
  nlinarith [mul_nonneg (neg_nonneg.2 hn.le) (neg_nonneg.2 hp), mul_pos (neg_pos.2 hn) ht,
    mul_nonneg hs.le (neg_nonneg.2 hp)]

lemma key {s t z θ n p : ℝ} (hθ : θ * z = θ * t + s * z) (hc : n * p = n * t + s * p) :
    (p - z) * (n - s) = (n - θ) * (t - z) := by linear_combination hc - hθ

lemma F2 {s t z θ n p : ℝ} (hs : 0 < s) (hzt : z < t) (hθ : θ * z = θ * t + s * z)
    (hc : n * p = n * t + s * p) (hn : n ≤ 0) : p < z ↔ θ < n := by
  have k := key hθ hc
  constructor
  · intro hp
    by_contra h; push_neg at h
    nlinarith [mul_pos (sub_pos.2 hp) (by linarith : (0 : ℝ) < s - n),
      mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hzt.le)]
  · intro h
    by_contra hp; push_neg at hp
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0 : ℝ) ≤ s - n),
      mul_pos (sub_pos.2 h) (sub_pos.2 hzt)]

lemma F4 {s t z θ n p : ℝ} (hs : 0 < s) (hzt : z < t) (hθ : θ * z = θ * t + s * z)
    (hc : n * p = n * t + s * p) (hn : n < θ) (hθ0 : θ ≤ 0) : z < p := by
  have k := key hθ hc
  by_contra hp; push_neg at hp
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0 : ℝ) ≤ s - n),
    mul_pos (sub_pos.2 hn) (sub_pos.2 hzt)]

/-! ### Translating the solution sets -/

lemma r0pos {M b e : Pt} (hfr : Hb.fr b e) {g z : ℝ} (hg : 0 < g) (hz : 0 < z) :
    0 < dist (M + z • e) M / dist M (M + (-g) • b) := by
  rw [Hb.dM1 hfr.2.1, Hb.dM2 hfr.1, abs_of_pos hz, abs_neg, abs_of_pos hg]; exact div_pos hz hg

lemma ratio0 {M b e : Pt} {g z : ℝ} :
    dist (M + z • e) (M + (0 : ℝ) • e) / dist (M + (-g) • b) (M + (0 : ℝ) • b) =
      dist (M + z • e) M / dist M (M + (-g) • b) := by
  rw [zero_smul, add_zero, zero_smul, add_zero, dist_comm (M + (-g) • b) M]

lemma cutMM {M b e : Pt} (hfr : Hb.fr b e) {α β δ ε s t : ℝ} (hαβ : α ≠ β) (hδε : δ ≠ ε) :
    Blind.Cut (M + α • b) (M + β • b) (M + δ • e) (M + ε • e) (M + s • b + t • e) M M :=
  (cut_iff hfr hαβ hδε).2 ⟨0, 0, by simp, by simp, by ring⟩

lemma grt_seg {M b e : Pt} {α β δ ε g z s t θ : ℝ} (hfr : Hb.fr b e) (hg : 0 < g) (hz : 0 < z)
    (hs : 0 < s) (hzt : z < t) (hθ : θ * z = θ * t + s * z) (hgθ : -g ≤ θ) (hθ0 : θ < 0)
    (hαβ : α ≠ β) (hδε : δ ≠ ε) :
    Blind.Greatest (M + α • b) (M + β • b) (M + δ • e) (M + ε • e) (M + s • b + t • e)
        (segment ℝ (M + θ • b) M) Set.univ (Blind.rDE (M + (-g) • b) (M + z • e)) M M ↔
      (Hb.solZ M b e g z s t (Hb.rMM g z) 0 (dist (M + z • e) M / dist M (M + (-g) • b)) ∧
        ∀ n r : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n r → n ≠ 0 →
          r < dist (M + z • e) M / dist M (M + (-g) • b)) := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  have ht : 0 < t := by linarith
  have h0 : Hb.solZ M b e g z s t (Hb.rMM g z) 0 (dist (M + z • e) M / dist M (M + (-g) • b)) :=
    ⟨0, ⟨by linarith, le_rfl, le_rfl, hz⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩
  constructor
  · rintro ⟨-, hl⟩
    refine ⟨h0, fun n r ⟨p, ⟨h1, h2, h3, h4⟩, hc, hr⟩ hn0 => ?_⟩
    have hc' := (Hb.col_iff hfr.2.2 s t n p).1 hc
    have hθn : θ < n := (F2 hs hzt hθ hc' h2).1 h4
    have := hl (M + n • b) (M + p • e) ((segM_iff hb0 hθ0.le).2 ⟨hθn.le, h2⟩) trivial
      ((cut_iff hfr hαβ hδε).2 ⟨n, p, rfl, rfl, hc'⟩)
      (fun h => hn0 (pt_cancel hb0 (h.trans (by simp))))
    rw [← hr]; unfold Blind.rDE at this; rwa [dist_comm (M + (-g) • b) M] at this
  · rintro ⟨-, hl⟩
    refine ⟨cutMM hfr hαβ hδε, fun P N hP _ hC hPM => ?_⟩
    obtain ⟨n, p, rfl, rfl, hc⟩ := (cut_iff hfr hαβ hδε).1 hC
    obtain ⟨h1, h2⟩ := (segM_iff hb0 hθ0.le).1 hP
    have hn0 : n ≠ 0 := fun h => hPM (by rw [h]; simp)
    unfold Blind.rDE
    rw [dist_comm (M + (-g) • b) M]
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h] at hc
      have hpz : p = z := by
        have h3 : (θ - s) * (p - z) = 0 := by linear_combination hc - hθ
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exfalso; linarith
        · linarith
      rw [hpz, dist_self, zero_div]; exact r0pos hfr hg hz
    · exact hl n _ ⟨p, ⟨by linarith, h2, F1 hs ht hc h2, (F2 hs hzt hθ hc h2).2 h⟩,
        (Hb.col_iff hfr.2.2 s t n p).2 hc, rfl⟩ hn0

lemma lst_cray {M b e : Pt} {α β δ ε g z s t : ℝ} (hfr : Hb.fr b e) (hg : 0 < g) (hz : 0 < z)
    (hs : 0 < s) (ht : 0 < t) (hδ : δ < 0) (hαβ : α ≠ β) (hδε : δ ≠ ε) :
    Blind.Least (M + α • b) (M + β • b) (M + δ • e) (M + ε • e) (M + s • b + t • e)
        Set.univ (Blind.CRay M (M + δ • e - M)) (Blind.rDE (M + (-g) • b) (M + z • e)) M M ↔
      (Hb.solZ M b e g z s t Hb.rBD 0 (dist (M + z • e) M / dist M (M + (-g) • b)) ∧
        ∀ n r : ℝ, Hb.solZ M b e g z s t Hb.rBD n r → n ≠ 0 →
          dist (M + z • e) M / dist M (M + (-g) • b) < r) := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  have h0 : Hb.solZ M b e g z s t Hb.rBD 0 (dist (M + z • e) M / dist M (M + (-g) • b)) :=
    ⟨0, ⟨le_rfl, le_rfl⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩
  constructor
  · rintro ⟨-, hl⟩
    refine ⟨h0, fun n r ⟨p, ⟨hn, hp⟩, hc, hr⟩ hn0 => ?_⟩
    have := hl (M + n • b) (M + p • e) trivial ((cray_iff he0 hδ).2 hp)
      ((cut_iff hfr hαβ hδε).2 ⟨n, p, rfl, rfl, (Hb.col_iff hfr.2.2 s t n p).1 hc⟩)
      (fun h => hn0 (pt_cancel hb0 (h.trans (by simp))))
    rw [← hr]; unfold Blind.rDE at this; rwa [dist_comm (M + (-g) • b) M] at this
  · rintro ⟨-, hl⟩
    refine ⟨cutMM hfr hαβ hδε, fun P N _ hN hC hPM => ?_⟩
    obtain ⟨n, p, rfl, rfl, hc⟩ := (cut_iff hfr hαβ hδε).1 hC
    have hp := (cray_iff he0 hδ).1 hN
    have hn0 : n ≠ 0 := fun h => hPM (by rw [h]; simp)
    have := hl n _ ⟨p, ⟨F3 hs ht hc hp, hp⟩, (Hb.col_iff hfr.2.2 s t n p).2 hc, rfl⟩ hn0
    unfold Blind.rDE
    rwa [dist_comm (M + (-g) • b) M]

lemma solset_seg {M b e : Pt} {α β δ ε g z s t θ : ℝ} (hfr : Hb.fr b e) (hg : 0 < g) (hz : 0 < z)
    (hs : 0 < s) (hzt : z < t) (hθ : θ * z = θ * t + s * z) (hgθ : -g ≤ θ) (hθ0 : θ < 0)
    (hαβ : α ≠ β) (hδε : δ ≠ ε) (r : ℝ) (hr : 0 < r) :
    Blind.Sol (M + α • b) (M + β • b) (M + δ • e) (M + ε • e) (M + s • b + t • e)
        (segment ℝ (M + θ • b) M) Set.univ (Blind.rDE (M + (-g) • b) (M + z • e)) r =
      (fun n : ℝ => M + n • b) '' {n | Hb.solZ M b e g z s t (Hb.rMM g z) n r} := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  have ht : 0 < t := by linarith
  ext P
  constructor
  · rintro ⟨hP, N, -, hC, hr'⟩
    obtain ⟨n, p, rfl, rfl, hc⟩ := (cut_iff hfr hαβ hδε).1 hC
    obtain ⟨h1, h2⟩ := (segM_iff hb0 hθ0.le).1 hP
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h] at hc
      have hpz : p = z := by
        have h3 : (θ - s) * (p - z) = 0 := by linear_combination hc - hθ
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exfalso; linarith
        · linarith
      unfold Blind.rDE at hr'
      rw [hpz, dist_self, zero_div] at hr'; linarith
    · exact ⟨n, ⟨p, ⟨by linarith, h2, F1 hs ht hc h2, (F2 hs hzt hθ hc h2).2 h⟩,
        (Hb.col_iff hfr.2.2 s t n p).2 hc, hr'⟩, rfl⟩
  · rintro ⟨n, ⟨p, ⟨h1, h2, h3, h4⟩, hc, hr'⟩, rfl⟩
    have hc' := (Hb.col_iff hfr.2.2 s t n p).1 hc
    exact ⟨(segM_iff hb0 hθ0.le).2 ⟨((F2 hs hzt hθ hc' h2).1 h4).le, h2⟩, M + p • e, trivial,
      (cut_iff hfr hαβ hδε).2 ⟨n, p, rfl, rfl, hc'⟩, hr'⟩

lemma solset_cray {M b e : Pt} {α β δ ε g z s t : ℝ} (hfr : Hb.fr b e) (hs : 0 < s) (ht : 0 < t)
    (hδ : δ < 0) (hαβ : α ≠ β) (hδε : δ ≠ ε) (r : ℝ) :
    Blind.Sol (M + α • b) (M + β • b) (M + δ • e) (M + ε • e) (M + s • b + t • e)
        Set.univ (Blind.CRay M (M + δ • e - M)) (Blind.rDE (M + (-g) • b) (M + z • e)) r =
      (fun n : ℝ => M + n • b) '' {n | Hb.solZ M b e g z s t Hb.rBD n r} := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  ext P
  constructor
  · rintro ⟨-, N, hN, hC, hr'⟩
    obtain ⟨n, p, rfl, rfl, hc⟩ := (cut_iff hfr hαβ hδε).1 hC
    have hp := (cray_iff he0 hδ).1 hN
    exact ⟨n, ⟨p, ⟨F3 hs ht hc hp, hp⟩, (Hb.col_iff hfr.2.2 s t n p).2 hc, hr'⟩, rfl⟩
  · rintro ⟨n, ⟨p, ⟨h1, h2⟩, hc, hr'⟩, rfl⟩
    exact ⟨trivial, M + p • e, (cray_iff he0 hδ).2 h2,
      (cut_iff hfr hαβ hδε).2 ⟨n, p, rfl, rfl, (Hb.col_iff hfr.2.2 s t n p).1 hc⟩, hr'⟩

lemma pos_cray {M b e : Pt} {α β δ ε g z s t : ℝ} (hfr : Hb.fr b e) (hg : 0 < g) (hz : 0 < z)
    (hs : 0 < s) (ht : 0 < t) (hδ : δ < 0) (hαβ : α ≠ β) (hδε : δ ≠ ε) (r : ℝ) (P : Pt)
    (hP : P ∈ Blind.Sol (M + α • b) (M + β • b) (M + δ • e) (M + ε • e) (M + s • b + t • e)
        Set.univ (Blind.CRay M (M + δ • e - M)) (Blind.rDE (M + (-g) • b) (M + z • e)) r) : 0 < r := by
  obtain ⟨hb0, he0⟩ := fr_ne hfr
  obtain ⟨-, N, hN, hC, hr'⟩ := hP
  obtain ⟨n, p, rfl, rfl, hc⟩ := (cut_iff hfr hαβ hδε).1 hC
  have hp := (cray_iff he0 hδ).1 hN
  have hn := F3 hs ht hc hp
  rw [← hr']; unfold Blind.rDE
  rw [Hb.dl hfr.2.1, Hb.dl hfr.1]
  exact div_pos (abs_pos.2 (by linarith : (0 : ℝ) < z - p).ne') (abs_pos.2 (by linarith : -g - n < 0).ne)

lemma pinj {M b : Pt} (hb : b ≠ 0) : Function.Injective (fun n : ℝ => M + n • b) :=
  fun _ _ h => pt_cancel hb h

/-! ### Half b: the equivalences -/

theorem c34_equiv : OldestOpen.Listed.r4u03.c34 ↔ OldestOpen.Listed.r4u03.Blind.c34 := by
  constructor
  · intro hm S A B D E M Γ Z H K X hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, θ, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hgθ, hθ0, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := real5 hL
    rw [grt_seg hfr hg hz hs hzt hθ hgθ.le hθ0 (ne_of_lt (by linarith)) (ne_of_lt (by linarith))]
    exact hm M b e g z s t θ hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t θ z).2 hθ) hgθ
  · intro hb M b e g z s t θ hfr hg hz hs hzt hcol hgθ
    have hθ := (Hb.col_iff hfr.2.2 s t θ z).1 hcol
    have hθ0 := (Hb.pre hfr hs hz hzt hcol).2
    have := hb Set.univ _ _ _ _ _ _ _ _ _ _ (loc5_of (M := M) hfr hg hz hs hzt hθ hgθ hθ0)
    rwa [grt_seg hfr hg hz hs hzt hθ hgθ.le hθ0 (by norm_num) (by norm_num)] at this

theorem c43_equiv : OldestOpen.Listed.r4u03.c43 ↔ OldestOpen.Listed.r4u03.Blind.c43 := by
  constructor
  · intro hm S A B D E M Γ Z H K hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩ := real6 hL
    rw [grt_seg hfr hg hz hs hzt hθ le_rfl (by linarith) (ne_of_lt (by linarith)) (ne_of_lt (by linarith))]
    exact hm M b e g z s t hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t (-g) z).2 hθ)
  · intro hb M b e g z s t hfr hg hz hs hzt hcol
    have hθ := (Hb.col_iff hfr.2.2 s t (-g) z).1 hcol
    have := hb Set.univ _ _ _ _ _ _ _ _ _ (loc6_of (M := M) hfr hg hz hs hzt hθ)
    rwa [grt_seg hfr hg hz hs hzt hθ le_rfl (by linarith) (by norm_num) (by norm_num)] at this

theorem c37_equiv : OldestOpen.Listed.r4u03.c37 ↔ OldestOpen.Listed.r4u03.Blind.c37 := by
  constructor
  · intro hm S A B D E M Γ Z H K X hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, θ, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hgθ, hθ0, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := real5 hL
    rw [lst_cray hfr hg hz hs (by linarith) hδ (ne_of_lt (by linarith)) (ne_of_lt (by linarith))]
    exact hm M b e g z s t θ hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t θ z).2 hθ) hgθ
  · intro hb M b e g z s t θ hfr hg hz hs hzt hcol hgθ
    have hθ := (Hb.col_iff hfr.2.2 s t θ z).1 hcol
    have hθ0 := (Hb.pre hfr hs hz hzt hcol).2
    have := hb Set.univ _ _ _ _ _ _ _ _ _ _ (loc5_of (M := M) hfr hg hz hs hzt hθ hgθ hθ0)
    rwa [lst_cray hfr hg hz hs (by linarith) (by norm_num) (by norm_num) (by norm_num)] at this

theorem c46_equiv : OldestOpen.Listed.r4u03.c46 ↔ OldestOpen.Listed.r4u03.Blind.c46 := by
  constructor
  · intro hm S A B D E M Γ Z H K hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩ := real6 hL
    rw [lst_cray hfr hg hz hs (by linarith) hδ (ne_of_lt (by linarith)) (ne_of_lt (by linarith))]
    exact hm M b e g z s t hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t (-g) z).2 hθ)
  · intro hb M b e g z s t hfr hg hz hs hzt hcol
    have hθ := (Hb.col_iff hfr.2.2 s t (-g) z).1 hcol
    have := hb Set.univ _ _ _ _ _ _ _ _ _ (loc6_of (M := M) hfr hg hz hs hzt hθ)
    rwa [lst_cray hfr hg hz hs (by linarith) (by norm_num) (by norm_num) (by norm_num)] at this

theorem c41_equiv : OldestOpen.Listed.r4u03.c41 ↔ OldestOpen.Listed.r4u03.Blind.c41 := by
  constructor
  · intro hm S A B D E M Γ Z H K F hL hF P N hP hC
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩ := real6 hL
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    obtain rfl := foot_eq hfr (ne_of_lt (by linarith)) hF
    obtain ⟨n, p, rfl, rfl, hc⟩ := (cut_iff hfr (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    have hn := (dray_iff hb0 hα).1 hP
    exact hm M b e g z s t hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t (-g) z).2 hθ) n _
      ⟨p, ⟨hn, F4 hs hzt hθ hc hn (by linarith)⟩, (Hb.col_iff hfr.2.2 s t n p).2 hc, rfl⟩
  · intro hb M b e g z s t hfr hg hz hs hzt hcol n r ⟨p, ⟨hn, hp⟩, hc, hr⟩
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    have hθ := (Hb.col_iff hfr.2.2 s t (-g) z).1 hcol
    rw [← hr]
    exact hb Set.univ _ _ _ _ _ _ _ _ _ (M + s • b) (loc6_of (M := M) hfr hg hz hs hzt hθ)
      ⟨(line_iff (by norm_num)).2 ⟨s, rfl⟩, t, by module⟩ (M + n • b) (M + p • e)
      ((dray_iff hb0 (by norm_num)).2 hn)
      ((cut_iff hfr (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, (Hb.col_iff hfr.2.2 s t n p).1 hc⟩)

theorem c35_equiv : OldestOpen.Listed.r4u03.c35 ↔ OldestOpen.Listed.r4u03.Blind.c35 := by
  constructor
  · intro hm S A B D E M Γ Z H K X hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, θ, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hgθ, hθ0, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := real5 hL
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    dsimp only
    rw [dist_comm (M + (-g) • b) M]
    exact (comp_A (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r hr => solset_seg hfr hg hz hs hzt hθ hgθ.le hθ0 (ne_of_lt (by linarith))
        (ne_of_lt (by linarith)) r hr)
      ⟨0, ⟨by linarith, le_rfl, le_rfl, hz⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩).2
      (hm M b e g z s t θ hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t θ z).2 hθ) hgθ)
  · intro hb M b e g z s t θ hfr hg hz hs hzt hcol hgθ
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    have hθ := (Hb.col_iff hfr.2.2 s t θ z).1 hcol
    have hθ0 := (Hb.pre hfr hs hz hzt hcol).2
    have := hb Set.univ _ _ _ _ _ _ _ _ _ _ (loc5_of (M := M) hfr hg hz hs hzt hθ hgθ hθ0)
    dsimp only at this
    rw [dist_comm (M + (-g) • b) M] at this
    exact (comp_A (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r hr => solset_seg hfr hg hz hs hzt hθ hgθ.le hθ0 (by norm_num) (by norm_num) r hr)
      ⟨0, ⟨by linarith, le_rfl, le_rfl, hz⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩).1 this

theorem c44_equiv : OldestOpen.Listed.r4u03.c44 ↔ OldestOpen.Listed.r4u03.Blind.c44 := by
  constructor
  · intro hm S A B D E M Γ Z H K hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩ := real6 hL
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    dsimp only
    rw [dist_comm (M + (-g) • b) M]
    exact (comp_A (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r hr => solset_seg hfr hg hz hs hzt hθ le_rfl (by linarith) (ne_of_lt (by linarith))
        (ne_of_lt (by linarith)) r hr)
      ⟨0, ⟨by linarith, le_rfl, le_rfl, hz⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩).2
      (hm M b e g z s t hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t (-g) z).2 hθ))
  · intro hb M b e g z s t hfr hg hz hs hzt hcol
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    have hθ := (Hb.col_iff hfr.2.2 s t (-g) z).1 hcol
    have := hb Set.univ _ _ _ _ _ _ _ _ _ (loc6_of (M := M) hfr hg hz hs hzt hθ)
    dsimp only at this
    rw [dist_comm (M + (-g) • b) M] at this
    exact (comp_A (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r hr => solset_seg hfr hg hz hs hzt hθ le_rfl (by linarith) (by norm_num) (by norm_num) r hr)
      ⟨0, ⟨by linarith, le_rfl, le_rfl, hz⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩).1 this

theorem c38_equiv : OldestOpen.Listed.r4u03.c38 ↔ OldestOpen.Listed.r4u03.Blind.c38 := by
  constructor
  · intro hm S A B D E M Γ Z H K X hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, θ, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hgθ, hθ0, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := real5 hL
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    dsimp only
    rw [dist_comm (M + (-g) • b) M]
    exact (comp_B (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r _ => solset_cray hfr hs (by linarith) hδ (ne_of_lt (by linarith)) (ne_of_lt (by linarith)) r)
      ⟨0, ⟨le_rfl, le_rfl⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩
      (fun r P hP => pos_cray hfr hg hz hs (by linarith) hδ (ne_of_lt (by linarith))
        (ne_of_lt (by linarith)) r P hP)).2
      (hm M b e g z s t θ hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t θ z).2 hθ) hgθ)
  · intro hb M b e g z s t θ hfr hg hz hs hzt hcol hgθ
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    have hθ := (Hb.col_iff hfr.2.2 s t θ z).1 hcol
    have hθ0 := (Hb.pre hfr hs hz hzt hcol).2
    have := hb Set.univ _ _ _ _ _ _ _ _ _ _ (loc5_of (M := M) hfr hg hz hs hzt hθ hgθ hθ0)
    dsimp only at this
    rw [dist_comm (M + (-g) • b) M] at this
    exact (comp_B (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r _ => solset_cray hfr hs (by linarith) (by norm_num) (by norm_num) (by norm_num) r)
      ⟨0, ⟨le_rfl, le_rfl⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩
      (fun r P hP => pos_cray hfr hg hz hs (by linarith) (by norm_num) (by norm_num) (by norm_num)
        r P hP)).1 this

theorem c47_equiv : OldestOpen.Listed.r4u03.c47 ↔ OldestOpen.Listed.r4u03.Blind.c47 := by
  constructor
  · intro hm S A B D E M Γ Z H K hL
    obtain ⟨b, e, α, β, δ, ε, g, z, s, t, hfr, hα, hβ, hδ, hε, hg, hz, hs, hzt, hθ, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩ := real6 hL
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    dsimp only
    rw [dist_comm (M + (-g) • b) M]
    exact (comp_B (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r _ => solset_cray hfr hs (by linarith) hδ (ne_of_lt (by linarith)) (ne_of_lt (by linarith)) r)
      ⟨0, ⟨le_rfl, le_rfl⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩
      (fun r P hP => pos_cray hfr hg hz hs (by linarith) hδ (ne_of_lt (by linarith))
        (ne_of_lt (by linarith)) r P hP)).2
      (hm M b e g z s t hfr hg hz hs hzt ((Hb.col_iff hfr.2.2 s t (-g) z).2 hθ))
  · intro hb M b e g z s t hfr hg hz hs hzt hcol
    obtain ⟨hb0, he0⟩ := fr_ne hfr
    have hθ := (Hb.col_iff hfr.2.2 s t (-g) z).1 hcol
    have := hb Set.univ _ _ _ _ _ _ _ _ _ (loc6_of (M := M) hfr hg hz hs hzt hθ)
    dsimp only at this
    rw [dist_comm (M + (-g) • b) M] at this
    exact (comp_B (pinj hb0) (by simp) (r0pos hfr hg hz)
      (fun r _ => solset_cray hfr hs (by linarith) (by norm_num) (by norm_num) (by norm_num) r)
      ⟨0, ⟨le_rfl, le_rfl⟩, (Hb.col_iff hfr.2.2 s t 0 0).2 (by ring), ratio0⟩
      (fun r P hP => pos_cray hfr hg hz hs (by linarith) (by norm_num) (by norm_num) (by norm_num)
        r P hP)).1 this

/-! ### Half a: the frame `M, u = B - M, v = E - M`, and the data -/

lemma C_closure {S T : Set Pt} (hT : ∀ x ∈ T, Constructible S x) {p : Pt} (h : Constructible T p) :
    Constructible S p := by
  induction h with
  | base hp => exact hT _ hp
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

lemma segMp_iff {M w : Pt} (hw : w ≠ 0) {a c : ℝ} (ha : 0 ≤ a) :
    M + c • w ∈ segment ℝ (M + a • w) M ↔ 0 ≤ c ∧ c ≤ a := by
  have := segM_iff (M := M) (neg_ne_zero.2 hw) (a := -a) (c := -c) (by linarith)
  simp only [neg_smul_neg] at this
  rw [this]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma oseg_iff {M w : Pt} (hw : w ≠ 0) {a c d : ℝ} (had : a < d) :
    M + c • w ∈ openSegment ℝ (M + a • w) (M + d • w) ↔ a < c ∧ c < d := by
  rw [openSegment_eq_image_lineMap]
  constructor
  · rintro ⟨l, ⟨hl0, hl1⟩, hl⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show M + d • w - (M + a • w) = (d - a) • w by module, smul_smul,
      show (l * (d - a)) • w + (M + a • w) = M + (a + l * (d - a)) • w by module] at hl
    have := pt_cancel hw hl
    constructor <;> nlinarith [mul_pos hl0 (sub_pos.2 had), mul_pos (sub_pos.2 hl1) (sub_pos.2 had)]
  · rintro ⟨h1, h2⟩
    refine ⟨(c - a) / (d - a), ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show M + d • w - (M + a • w) = (d - a) • w by module, smul_smul,
      div_mul_cancel₀ _ (by linarith : (0 : ℝ) < d - a).ne']
    module

lemma cut_a {M u v H : Pt} {α β δ ε : ℝ} (hαβ : α ≠ β) (hδε : δ ≠ ε) {P N : Pt} :
    Blind.Cut (M + α • u) (M + β • u) (M + δ • v) (M + ε • v) H P N ↔
      ∃ n p : ℝ, P = M + n • u ∧ N = M + p • v ∧ Collinear ℝ {H, M + n • u, M + p • v} := by
  unfold Blind.Cut
  rw [line_iff hαβ, line_iff hδε]
  constructor
  · rintro ⟨⟨n, rfl⟩, ⟨p, rfl⟩, hc⟩; exact ⟨n, p, rfl, rfl, hc⟩
  · rintro ⟨n, p, rfl, rfl, hc⟩; exact ⟨⟨n, rfl⟩, ⟨p, rfl⟩, hc⟩

lemma frame_real_a {A B D E M Γ Z H : Pt} (hF : Blind.Frame A B D E M Γ Z) (hI : Blind.InAngle M E B H) :
    ∃ (u v : Pt) (α δ g z h k : ℝ), det2 u v ≠ 0 ∧ α < 0 ∧ δ < 0 ∧ g < 0 ∧ 0 < z ∧ 0 < h ∧ 0 < k ∧
      A = M + α • u ∧ B = M + (1 : ℝ) • u ∧ D = M + δ • v ∧ E = M + (1 : ℝ) • v ∧ Γ = M + g • u ∧
      Z = M + z • v ∧ H = M + h • u + k • v := by
  obtain ⟨hAMB, hDME, hncol, hΓMB, hZMD⟩ := hF
  obtain ⟨-, c1, hc1, hA⟩ := sbtw_back hAMB
  obtain ⟨-, c2, hc2, hD⟩ := sbtw_back hDME
  obtain ⟨-, c3, hc3, hΓ⟩ := sbtw_back hΓMB
  obtain ⟨-, c4, hc4, hZ⟩ := sbtw_back hZMD
  obtain ⟨σ, τ, hσ, hτ, hH⟩ := hI
  have hdet : det2 (B - M) (E - M) ≠ 0 := by
    have h1 := affInd_iff.1 (affineIndependent_iff_not_collinear_set.2 hncol)
    intro h0; apply h1; rw [hA]
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination (1 + c1) * h0
  refine ⟨B - M, E - M, -c1, -c2, -c3, c4 * c2, τ, σ, hdet, by linarith, by linarith, by linarith,
    mul_pos hc4 hc2, hτ, hσ, hA, by module, hD, by module, hΓ, ?_, ?_⟩
  · rw [hZ, hD]; module
  · rw [hH]; module

lemma loc2_real {S : Set Pt} {A B D E M Γ Z H : Pt} (hL : Blind.Loc2 S A B D E M Γ Z H) :
    ∃ (u v : Pt) (α δ g z h : ℝ), det2 u v ≠ 0 ∧ α < 0 ∧ δ < 0 ∧ g < 0 ∧ 0 < z ∧ 0 < h ∧
      A = M + α • u ∧ B = M + (1 : ℝ) • u ∧ D = M + δ • v ∧ E = M + (1 : ℝ) • v ∧ Γ = M + g • u ∧
      Z = M + z • v ∧ H = M + h • u + z • v ∧ Blind.Data S A B D E Γ Z H := by
  obtain ⟨hF, hI, ⟨t', hHZ⟩, hDat⟩ := hL
  obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    frame_real_a hF hI
  have hkz : k = z := (Ha.coord hD (a := h) (b := k) (a' := t') (b' := z) (by rw [hHZ]; module)).2
  exact ⟨u, v, α, δ, g, z, h, hD, hα, hδ, hg, hz, hh, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hkz], hDat⟩

lemma loc3_real {S : Set Pt} {A B D E M Γ Z H K : Pt} (hL : Blind.Loc3 S A B D E M Γ Z H K) :
    ∃ (u v : Pt) (α δ g z h k : ℝ), det2 u v ≠ 0 ∧ α < 0 ∧ δ < 0 ∧ g < 0 ∧ 0 < z ∧ 0 < h ∧ 0 < k ∧ k < z ∧
      A = M + α • u ∧ B = M + (1 : ℝ) • u ∧ D = M + δ • v ∧ E = M + (1 : ℝ) • v ∧ Γ = M + g • u ∧
      Z = M + z • v ∧ H = M + h • u + k • v ∧ K = M + k • v ∧ Blind.Data S A B D E Γ Z H := by
  obtain ⟨hF, hI, ⟨hKl, t', hHK⟩, hMKZ, hDat⟩ := hL
  obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    frame_real_a hF hI
  obtain ⟨κ, rfl⟩ := (line_iff (ne_of_lt (by linarith : δ < 1))).1 hKl
  have hκ : κ = k := (Ha.coord hD (a := h) (b := k) (a' := t') (b' := κ) (by rw [hHK]; module)).2.symm
  rw [hκ] at hMKZ
  have hkz : k < z := by
    rcases sbtw_fwd (Ha.v_ne hD) (a := 0) (c := k) (d := z) (by simp) rfl rfl hMKZ with h | h
    · exact h.2
    · linarith [h.1]
  exact ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, hkz, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [hκ], hDat⟩

lemma loc4_real {S : Set Pt} {A B D E M Γ Z H K X : Pt} (hL : Blind.Loc4 S A B D E M Γ Z H K X) :
    ∃ (u v : Pt) (α δ g z h k s : ℝ), det2 u v ≠ 0 ∧ α < 0 ∧ δ < 0 ∧ g < 0 ∧ 0 < z ∧ 0 < h ∧ z < k ∧
      M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] ∧ s < g ∧
      A = M + α • u ∧ B = M + (1 : ℝ) • u ∧ D = M + δ • v ∧ E = M + (1 : ℝ) • v ∧ Γ = M + g • u ∧
      Z = M + z • v ∧ H = M + h • u + k • v ∧ Blind.Data S A B D E Γ Z H := by
  obtain ⟨hF, hI, ⟨hKl, t', hHK⟩, hMZK, ⟨hXl, hcolX⟩, hXΓM, hDat⟩ := hL
  obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    frame_real_a hF hI
  obtain ⟨κ, rfl⟩ := (line_iff (ne_of_lt (by linarith : δ < 1))).1 hKl
  have hκ : κ = k := (Ha.coord hD (a := h) (b := k) (a' := t') (b' := κ) (by rw [hHK]; module)).2.symm
  rw [hκ] at hMZK
  have hzk : z < k := by
    rcases sbtw_fwd (Ha.v_ne hD) (a := 0) (c := z) (d := k) (by simp) rfl rfl hMZK with h | h
    · exact h.2
    · linarith [h.1]
  obtain ⟨s, rfl⟩ := (line_iff (ne_of_lt (by linarith : α < 1))).1 hXl
  have hsg : s < g := by
    rcases sbtw_fwd (Ha.u_ne hD) (a := s) (c := g) (d := 0) rfl rfl (by simp) hXΓM with h | h
    · exact h.1
    · linarith [h.1]
  have hHZ : M + h • u + k • v ≠ M + z • v := by
    intro heq
    have := Ha.coord (M := M) hD (a := h) (b := k) (a' := 0) (b' := z) (by rw [heq]; module)
    linarith [this.1]
  have hsl := hcolX.mem_affineSpan_of_mem_of_ne (p₁ := M + h • u + k • v) (p₂ := M + z • v)
    (p₃ := M + s • u) (by simp) (by simp) (by simp) hHZ
  exact ⟨u, v, α, δ, g, z, h, k, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hsg, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, hDat⟩

lemma frame_of_a {M u v : Pt} {g z : ℝ} (hD : det2 u v ≠ 0) (hg : g < 0) (hz : 0 < z) :
    Blind.Frame (M + (-1 : ℝ) • u) (M + (1 : ℝ) • u) (M + (-1 : ℝ) • v) (M + (1 : ℝ) • v) M
      (M + g • u) (M + z • v) := by
  have hu0 := Ha.u_ne hD
  have hv0 := Ha.v_ne hD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := sbtw_of (M := M) hu0 (a := -1) (c := 0) (d := 1) (by norm_num) (by norm_num)
    rwa [zero_smul, add_zero] at this
  · have := sbtw_of (M := M) hv0 (a := -1) (c := 0) (d := 1) (by norm_num) (by norm_num)
    rwa [zero_smul, add_zero] at this
  · rw [← affineIndependent_iff_not_collinear_set, affInd_iff]
    intro h; apply hD
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
    linear_combination h / 2
  · have := sbtw_of (M := M) hu0 (a := g) (c := 0) (d := 1) hg (by norm_num)
    rwa [zero_smul, add_zero] at this
  · have := (sbtw_of (M := M) hv0 (a := -1) (c := 0) (d := z) (by norm_num) hz).symm
    rwa [zero_smul, add_zero] at this

lemma dmem {M u v Γ Z H a₁ a₂ b₁ b₂ : Pt} :
    Blind.Data (Ha.data M u v Γ Z H a₁ a₂ b₁ b₂) (M + (-1 : ℝ) • u) (M + (1 : ℝ) • u) (M + (-1 : ℝ) • v)
      (M + (1 : ℝ) • v) Γ Z H := by
  rw [show M + (-1 : ℝ) • u = M - u by module, show M + (-1 : ℝ) • v = M - v by module, one_smul, one_smul]
  simp [Blind.Data, Ha.data]

lemma gr_data {M u v Γ Z H a₁ a₂ b₁ b₂ : Pt} (h12 : a₁ ≠ a₂) (h34 : b₁ ≠ b₂) :
    Blind.GivenRatio (Ha.data M u v Γ Z H a₁ a₂ b₁ b₂) (dist a₁ a₂ / dist b₁ b₂) :=
  ⟨a₁, a₂, b₁, b₂, by simp [Ha.data], by simp [Ha.data], by simp [Ha.data], by simp [Ha.data], h12, h34, rfl⟩

/-- The data of the main statements are constructible from any data containing the given points. -/
lemma data_C {S : Set Pt} {M u v Γ Z H a₁ a₂ b₁ b₂ : Pt} {α δ : ℝ} (hD : det2 u v ≠ 0) (hα : α < 0)
    (hδ : δ < 0)
    (hDat : Blind.Data S (M + α • u) (M + (1 : ℝ) • u) (M + δ • v) (M + (1 : ℝ) • v) Γ Z H)
    (h1 : a₁ ∈ S) (h2 : a₂ ∈ S) (h3 : b₁ ∈ S) (h4 : b₂ ∈ S) :
    ∀ x ∈ Ha.data M u v Γ Z H a₁ a₂ b₁ b₂, Constructible S x := by
  obtain ⟨hA, hB, hD', hE, hΓ, hZ, hH⟩ := hDat
  have hM : Constructible S M := by
    refine C_inter (.base hA) (.base hB) (.base hD') (.base hE) ?_ ?_ ?_
    · have : det2 (M + (1 : ℝ) • u - (M + α • u)) (M + (1 : ℝ) • v - (M + δ • v)) =
          (1 - α) * (1 - δ) * det2 u v := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero (by linarith : (0 : ℝ) < 1 - α).ne' (by linarith : (0 : ℝ) < 1 - δ).ne') hD
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hBu : Constructible S (M + u) := by have := Constructible.base hB; rwa [one_smul] at this
  have hEv : Constructible S (M + v) := by have := Constructible.base hE; rwa [one_smul] at this
  have hMu : Constructible S (M - u) := by
    have := C_reflect hBu hM; convert this using 1; abel
  have hMv : Constructible S (M - v) := by
    have := C_reflect hEv hM; convert this using 1; abel
  intro x hx
  simp only [Ha.data, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hMu, hBu, hMv, hEv, .base hΓ, .base hZ, .base hH, .base h1, .base h2, .base h3, .base h4]

/-- The point on `ΔE` of a line through `H` is constructible once its point on `AB` is. -/
lemma N_of_P {S : Set Pt} {M u v : Pt} {h k n p : ℝ} (hD : det2 u v ≠ 0) (hk : k ≠ 0) (hh : h ≠ 0)
    (hH : Constructible S (M + h • u + k • v)) (hDm : Constructible S (M - v))
    (hEp : Constructible S (M + v)) (hP : Constructible S (M + n • u))
    (hL : Ha.Ln M u v (M + h • u + k • v) n p) : Constructible S (M + p • v) := by
  have hcol := Ha.col_eq hD hL
  have hnh : n - h ≠ 0 := by
    intro h0
    have : k * n = 0 := by rw [← hcol, h0, zero_mul]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hk h1
    · exact hh (by linarith)
  refine C_inter hH hP hDm hEp ?_ ?_ ?_
  · have : det2 (M + n • u - (M + h • u + k • v)) (M + v - (M - v)) = 2 * (n - h) * det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_ne_zero (mul_ne_zero two_ne_zero hnh) hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u 0 * v 1 - u 1 * v 0) * hcol
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma rpos {a b c d : Pt} (hab : a ≠ b) (hcd : c ≠ d) : 0 < dist a b / dist c d :=
  div_pos (dist_pos.2 hab) (dist_pos.2 hcd)

/-! ### Half a: the equivalences (analyses: every line of the case cutting off a given ratio is given) -/

theorem c04_equiv : OldestOpen.Listed.r4u03.c04 ↔ OldestOpen.Listed.r4u03.Blind.c04 := by
  constructor
  · intro hm S A B D E M Γ Z H hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, hN, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, hD, hα, hδ, hg, hz, hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hDat⟩ :=
      loc2_real hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    obtain ⟨h1, h2⟩ := (segM_iff (Ha.u_ne hD) hg.le).1 hP
    obtain ⟨h3, h4⟩ := (segMp_iff (Ha.v_ne hD) hz.le).1 hN
    have hρ := rpos hab hcd
    have hng : g ≠ n := by
      rintro rfl; unfold Blind.rAB at hr; rw [dist_self, zero_div] at hr; linarith
    have hpz : p ≠ z := by
      rintro rfl; unfold Blind.rAB at hr; rw [dist_self, div_zero] at hr; linarith
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h hD hg hz hh hab hcd n p (lt_of_le_of_ne h1 hng) h2 h3 (lt_of_le_of_ne h4 hpz)
        hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h hD hg hz hh h12 h34 n p h1 h2 h3 h4 hL hR
    have hP := hb (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂) _ _ _ _ M _ _ _
      ⟨frame_of_a hD hg hz, ⟨z, h, hz, hh, by module⟩, ⟨h, by module⟩, dmem⟩ _ (gr_data h12 h34)
      (M + n • u) ⟨(segM_iff (Ha.u_ne hD) hg.le).2 ⟨h1.le, h2⟩, M + p • v,
        (segMp_iff (Ha.v_ne hD) hz.le).2 ⟨h3, h4.le⟩, (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩,
        hR⟩
    exact ⟨hP, N_of_P hD hz.ne' hh.ne' (.base (by simp [Ha.data])) (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) hP hL⟩

theorem c11_equiv : OldestOpen.Listed.r4u03.c11 ↔ OldestOpen.Listed.r4u03.Blind.c11 := by
  constructor
  · rintro hm S A B D E M Γ Z H K hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨-, N, hN, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, hkz, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, hDat⟩ := loc3_real hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    obtain ⟨h1, h2⟩ := (oseg_iff (Ha.v_ne hD) hkz).1 hN
    have hce := Ha.col_eq hD hcol
    have hn : 0 < n := by
      by_contra hn; push_neg at hn
      nlinarith [mul_nonneg (neg_nonneg.2 hn) (sub_nonneg.2 h1.le), mul_pos hh (by linarith : (0 : ℝ) < p)]
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k hD hg hz hh hk hkz hab hcd n p (by linarith) h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hk hkz h12 h34 n p h1 h2 h3 hL hR
    have hMKZ := sbtw_of (M := M) (Ha.v_ne hD) (a := 0) (c := k) (d := z) hk hkz
    rw [zero_smul, add_zero] at hMKZ
    have hP := hb (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) _ _ _ _ M _ _ _
      (M + k • v) ⟨frame_of_a hD hg hz, ⟨k, h, hk, hh, by module⟩,
        ⟨(line_iff (by norm_num)).2 ⟨k, rfl⟩, h, by module⟩, hMKZ, dmem⟩ _ (gr_data h12 h34)
      (M + n • u) ⟨trivial, M + p • v, (oseg_iff (Ha.v_ne hD) hkz).2 ⟨h2, h3⟩,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD hk.ne' hh.ne' (.base (by simp [Ha.data])) (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) hP hL⟩

theorem c15_equiv : OldestOpen.Listed.r4u03.c15 ↔ OldestOpen.Listed.r4u03.Blind.c15 := by
  constructor
  · rintro hm S A B D E M Γ Z H K hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, -, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, hkz, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, hDat⟩ := loc3_real hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    obtain ⟨h1, h2⟩ := (segM_iff (Ha.u_ne hD) hg.le).1 hP
    have hce := Ha.col_eq hD hcol
    have hρ := rpos hab hcd
    have hng : g ≠ n := by
      rintro rfl; unfold Blind.rAB at hr; rw [dist_self, zero_div] at hr; linarith
    have hp0 : 0 ≤ p := by
      by_contra hp; push_neg at hp
      nlinarith [mul_pos (by linarith : (0 : ℝ) < h - n) (neg_pos.2 hp), mul_nonneg hk.le (neg_nonneg.2 h2)]
    have hpk : p < k := by
      by_contra hp; push_neg at hp
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ h - n) (sub_nonneg.2 hp), mul_pos hk hh]
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k hD hg hz hh hk hkz hab hcd n p (lt_of_le_of_ne h1 hng) h2 hp0 (by linarith)
        hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hk hkz h12 h34 n p h1 h2 h3 h4 hL hR
    have hMKZ := sbtw_of (M := M) (Ha.v_ne hD) (a := 0) (c := k) (d := z) hk hkz
    rw [zero_smul, add_zero] at hMKZ
    have hP := hb (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) _ _ _ _ M _ _ _
      (M + k • v) ⟨frame_of_a hD hg hz, ⟨k, h, hk, hh, by module⟩,
        ⟨(line_iff (by norm_num)).2 ⟨k, rfl⟩, h, by module⟩, hMKZ, dmem⟩ _ (gr_data h12 h34)
      (M + n • u) ⟨(segM_iff (Ha.u_ne hD) hg.le).2 ⟨h1.le, h2⟩, M + p • v, trivial,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD hk.ne' hh.ne' (.base (by simp [Ha.data])) (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) hP hL⟩

lemma loc4_of {M u v : Pt} {g z h k s : ℝ} (hD : det2 u v ≠ 0) (hg : g < 0) (hz : 0 < z) (hh : 0 < h)
    (hzk : z < k) (hsl : M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v]) (hsg : s < g) {a₁ a₂ b₁ b₂ : Pt} :
    Blind.Loc4 (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂)
      (M + (-1 : ℝ) • u) (M + (1 : ℝ) • u) (M + (-1 : ℝ) • v) (M + (1 : ℝ) • v) M (M + g • u) (M + z • v)
      (M + h • u + k • v) (M + k • v) (M + s • u) := by
  have hMZK := sbtw_of (M := M) (Ha.v_ne hD) (a := 0) (c := z) (d := k) hz hzk
  rw [zero_smul, add_zero] at hMZK
  have hXΓM := sbtw_of (M := M) (Ha.u_ne hD) (a := s) (c := g) (d := 0) hsg hg
  rw [zero_smul, add_zero] at hXΓM
  have hcol := collinear_insert_of_mem_affineSpan_pair hsl
  rw [Set.insert_comm, Set.pair_comm] at hcol
  exact ⟨frame_of_a hD hg hz, ⟨k, h, by linarith, hh, by module⟩,
    ⟨(line_iff (by norm_num)).2 ⟨k, rfl⟩, h, by module⟩, hMZK, ⟨(line_iff (by norm_num)).2 ⟨s, rfl⟩, hcol⟩,
    hXΓM, dmem⟩

theorem c21_equiv : OldestOpen.Listed.r4u03.c21 ↔ OldestOpen.Listed.r4u03.Blind.c21 := by
  constructor
  · rintro hm S A B D E M Γ Z H K X hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨-, N, hN, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hsg, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, hDat⟩ := loc4_real hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    have hp := (cray_iff (Ha.v_ne hD) hδ).1 hN
    have hce := Ha.col_eq hD hcol
    have hn : 0 ≤ n := by
      by_contra hn; push_neg at hn
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ h - n) (neg_nonneg.2 hp),
        mul_pos (by linarith : (0 : ℝ) < k) (neg_pos.2 hn)]
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k s hD hg hz hh hzk hsl hsg hab hcd n p hn hp hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k s hD hg hz hh hzk hsl hsg h12 h34 n p h1 h2 hL hR
    have hP := hb _ _ _ _ _ M _ _ _ _ _ (loc4_of (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hsl hsg)
      _ (gr_data h12 h34) (M + n • u) ⟨trivial, M + p • v, (cray_iff (Ha.v_ne hD) (by norm_num)).2 h2,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩

theorem c24_equiv : OldestOpen.Listed.r4u03.c24 ↔ OldestOpen.Listed.r4u03.Blind.c24 := by
  constructor
  · rintro hm S A B D E M Γ Z H K X hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, -, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hsg, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, hDat⟩ := loc4_real hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    obtain ⟨h1, h2⟩ := (segM_iff (Ha.u_ne hD) hg.le).1 hP
    have hce := Ha.col_eq hD hcol
    have hs := Ha.sigma hD hsl
    have hρ := rpos hab hcd
    have hng : g ≠ n := by
      rintro rfl; unfold Blind.rAB at hr; rw [dist_self, zero_div] at hr; linarith
    have hgn := lt_of_le_of_ne h1 hng
    have hp0 : 0 ≤ p := by
      by_contra hp; push_neg at hp
      nlinarith [mul_pos (by linarith : (0 : ℝ) < h - n) (neg_pos.2 hp),
        mul_nonneg (by linarith : (0 : ℝ) ≤ k) (neg_nonneg.2 h2)]
    have k2 : (p - z) * (n - h) = (n - s) * (k - z) := by linear_combination hce + hs
    have hpz : p < z := by
      by_contra hp; push_neg at hp
      nlinarith [mul_nonneg (sub_nonneg.2 hp) (by linarith : (0 : ℝ) ≤ h - n),
        mul_pos (by linarith : (0 : ℝ) < n - s) (sub_pos.2 hzk)]
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k s hD hg hz hh hzk hsl hsg hab hcd n p hgn h2 hp0 hpz hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k s hD hg hz hh hzk hsl hsg h12 h34 n p h1 h2 h3 h4 hL hR
    have hP := hb _ _ _ _ _ M _ _ _ _ _ (loc4_of (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hsl hsg)
      _ (gr_data h12 h34) (M + n • u) ⟨(segM_iff (Ha.u_ne hD) hg.le).2 ⟨h1.le, h2⟩, M + p • v, trivial,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩

/-! ### Fixes (r4u03-fix): frames with `X`, `K`, Loci 5 and 6 in half a's frame -/

lemma loc4x_real {S : Set Pt} {A B D E M Γ Z H K X : Pt} (hL : Blind.Loc4 S A B D E M Γ Z H K X) :
    ∃ (u v : Pt) (α δ g z h k s : ℝ), det2 u v ≠ 0 ∧ α < 0 ∧ δ < 0 ∧ g < 0 ∧ 0 < z ∧ 0 < h ∧ z < k ∧
      M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] ∧ s < g ∧
      A = M + α • u ∧ B = M + (1 : ℝ) • u ∧ D = M + δ • v ∧ E = M + (1 : ℝ) • v ∧ Γ = M + g • u ∧
      Z = M + z • v ∧ H = M + h • u + k • v ∧ K = M + k • v ∧ X = M + s • u ∧ Blind.Data S A B D E Γ Z H := by
  obtain ⟨hF, hI, ⟨hKl, t', hHK⟩, hMZK, ⟨hXl, hcolX⟩, hXΓM, hDat⟩ := hL
  obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    frame_real_a hF hI
  obtain ⟨κ, rfl⟩ := (line_iff (ne_of_lt (by linarith : δ < 1))).1 hKl
  have hκ : κ = k := (Ha.coord hD (a := h) (b := k) (a' := t') (b' := κ) (by rw [hHK]; module)).2.symm
  subst hκ
  have hzk : z < κ := by
    rcases sbtw_fwd (Ha.v_ne hD) (a := 0) (c := z) (d := κ) (by simp) rfl rfl hMZK with h | h
    · exact h.2
    · linarith [h.1]
  obtain ⟨s, rfl⟩ := (line_iff (ne_of_lt (by linarith : α < 1))).1 hXl
  have hsg : s < g := by
    rcases sbtw_fwd (Ha.u_ne hD) (a := s) (c := g) (d := 0) rfl rfl (by simp) hXΓM with h | h
    · exact h.1
    · linarith [h.1]
  have hHZ : M + h • u + κ • v ≠ M + z • v := by
    intro heq
    have := Ha.coord (M := M) hD (a := h) (b := κ) (a' := 0) (b' := z) (by rw [heq]; module)
    linarith [this.1]
  have hsl := hcolX.mem_affineSpan_of_mem_of_ne (p₁ := M + h • u + κ • v) (p₂ := M + z • v)
    (p₃ := M + s • u) (by simp) (by simp) (by simp) hHZ
  exact ⟨u, v, α, δ, g, z, h, κ, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hsg, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hDat⟩

lemma loc5_real_a {S : Set Pt} {A B D E M Γ Z H K X : Pt} (hL : Blind.Loc5 S A B D E M Γ Z H K X) :
    ∃ (u v : Pt) (α δ g z h k s : ℝ), det2 u v ≠ 0 ∧ α < 0 ∧ δ < 0 ∧ g < 0 ∧ 0 < z ∧ 0 < h ∧ z < k ∧
      M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] ∧ g < s ∧ s < 0 ∧
      A = M + α • u ∧ B = M + (1 : ℝ) • u ∧ D = M + δ • v ∧ E = M + (1 : ℝ) • v ∧ Γ = M + g • u ∧
      Z = M + z • v ∧ H = M + h • u + k • v ∧ X = M + s • u ∧ Blind.Data S A B D E Γ Z H := by
  obtain ⟨hF, hI, ⟨hKl, t', hHK⟩, hMZK, ⟨hXl, hcolX⟩, hΓXM, hDat⟩ := hL
  obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    frame_real_a hF hI
  obtain ⟨κ, rfl⟩ := (line_iff (ne_of_lt (by linarith : δ < 1))).1 hKl
  have hκ : κ = k := (Ha.coord hD (a := h) (b := k) (a' := t') (b' := κ) (by rw [hHK]; module)).2.symm
  subst hκ
  have hzk : z < κ := by
    rcases sbtw_fwd (Ha.v_ne hD) (a := 0) (c := z) (d := κ) (by simp) rfl rfl hMZK with h | h
    · exact h.2
    · linarith [h.1]
  obtain ⟨s, rfl⟩ := (line_iff (ne_of_lt (by linarith : α < 1))).1 hXl
  have hgs : g < s ∧ s < 0 := by
    rcases sbtw_fwd (Ha.u_ne hD) (a := g) (c := s) (d := 0) rfl rfl (by simp) hΓXM with h | h
    · exact h
    · linarith [h.1]
  have hHZ : M + h • u + κ • v ≠ M + z • v := by
    intro heq
    have := Ha.coord (M := M) hD (a := h) (b := κ) (a' := 0) (b' := z) (by rw [heq]; module)
    linarith [this.1]
  have hsl := hcolX.mem_affineSpan_of_mem_of_ne (p₁ := M + h • u + κ • v) (p₂ := M + z • v)
    (p₃ := M + s • u) (by simp) (by simp) (by simp) hHZ
  exact ⟨u, v, α, δ, g, z, h, κ, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hgs.1, hgs.2, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hDat⟩

lemma loc6_real_a {S : Set Pt} {A B D E M Γ Z H K : Pt} (hL : Blind.Loc6 S A B D E M Γ Z H K) :
    ∃ (u v : Pt) (α δ g z h k : ℝ), det2 u v ≠ 0 ∧ α < 0 ∧ δ < 0 ∧ g < 0 ∧ 0 < z ∧ 0 < h ∧ z < k ∧
      M + g • u ∈ line[ℝ, M + h • u + k • v, M + z • v] ∧
      A = M + α • u ∧ B = M + (1 : ℝ) • u ∧ D = M + δ • v ∧ E = M + (1 : ℝ) • v ∧ Γ = M + g • u ∧
      Z = M + z • v ∧ H = M + h • u + k • v ∧ Blind.Data S A B D E Γ Z H := by
  obtain ⟨hF, hI, ⟨hKl, t', hHK⟩, hMZK, hcolΓ, hDat⟩ := hL
  obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    frame_real_a hF hI
  obtain ⟨κ, rfl⟩ := (line_iff (ne_of_lt (by linarith : δ < 1))).1 hKl
  have hκ : κ = k := (Ha.coord hD (a := h) (b := k) (a' := t') (b' := κ) (by rw [hHK]; module)).2.symm
  subst hκ
  have hzk : z < κ := by
    rcases sbtw_fwd (Ha.v_ne hD) (a := 0) (c := z) (d := κ) (by simp) rfl rfl hMZK with h | h
    · exact h.2
    · linarith [h.1]
  have hHZ : M + h • u + κ • v ≠ M + z • v := by
    intro heq
    have := Ha.coord (M := M) hD (a := h) (b := κ) (a' := 0) (b' := z) (by rw [heq]; module)
    linarith [this.1]
  have hgl := hcolΓ.mem_affineSpan_of_mem_of_ne (p₁ := M + h • u + κ • v) (p₂ := M + z • v)
    (p₃ := M + g • u) (by simp) (by simp) (by simp) hHZ
  exact ⟨u, v, α, δ, g, z, h, κ, hD, hα, hδ, hg, hz, hh, hzk, hgl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hDat⟩

lemma loc5_of_a {M u v : Pt} {g z h k s : ℝ} (hD : det2 u v ≠ 0) (hg : g < 0) (hz : 0 < z) (hh : 0 < h)
    (hzk : z < k) (hsl : M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v]) (hgs : g < s) (hs0 : s < 0)
    {a₁ a₂ b₁ b₂ : Pt} :
    Blind.Loc5 (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂)
      (M + (-1 : ℝ) • u) (M + (1 : ℝ) • u) (M + (-1 : ℝ) • v) (M + (1 : ℝ) • v) M (M + g • u) (M + z • v)
      (M + h • u + k • v) (M + k • v) (M + s • u) := by
  have hMZK := sbtw_of (M := M) (Ha.v_ne hD) (a := 0) (c := z) (d := k) hz hzk
  rw [zero_smul, add_zero] at hMZK
  have hΓXM := sbtw_of (M := M) (Ha.u_ne hD) (a := g) (c := s) (d := 0) hgs hs0
  rw [zero_smul, add_zero] at hΓXM
  have hcol := collinear_insert_of_mem_affineSpan_pair hsl
  rw [Set.insert_comm, Set.pair_comm] at hcol
  exact ⟨frame_of_a hD hg hz, ⟨k, h, by linarith, hh, by module⟩,
    ⟨(line_iff (by norm_num)).2 ⟨k, rfl⟩, h, by module⟩, hMZK, ⟨(line_iff (by norm_num)).2 ⟨s, rfl⟩, hcol⟩,
    hΓXM, dmem⟩

lemma loc6_of_a {M u v : Pt} {g z h k : ℝ} (hD : det2 u v ≠ 0) (hg : g < 0) (hz : 0 < z) (hh : 0 < h)
    (hzk : z < k) (hgl : M + g • u ∈ line[ℝ, M + h • u + k • v, M + z • v]) {a₁ a₂ b₁ b₂ : Pt} :
    Blind.Loc6 (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂)
      (M + (-1 : ℝ) • u) (M + (1 : ℝ) • u) (M + (-1 : ℝ) • v) (M + (1 : ℝ) • v) M (M + g • u) (M + z • v)
      (M + h • u + k • v) (M + k • v) := by
  have hMZK := sbtw_of (M := M) (Ha.v_ne hD) (a := 0) (c := z) (d := k) hz hzk
  rw [zero_smul, add_zero] at hMZK
  have hcol := collinear_insert_of_mem_affineSpan_pair hgl
  rw [Set.insert_comm, Set.pair_comm] at hcol
  exact ⟨frame_of_a hD hg hz, ⟨k, h, by linarith, hh, by module⟩,
    ⟨(line_iff (by norm_num)).2 ⟨k, rfl⟩, h, by module⟩, hMZK, hcol, dmem⟩

lemma dray_iff' {M w : Pt} (hw : w ≠ 0) {a α n : ℝ} (hα : 0 < α) :
    M + n • w ∈ Blind.DRay (M + a • w) (M + α • w - M) ↔ a < n := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    rw [add_sub_cancel_left, smul_smul, show M + a • w + (τ * α) • w = M + (a + τ * α) • w by module] at h
    rw [pt_cancel hw h]; nlinarith
  · intro hn
    refine ⟨(n - a) / α, div_pos (by linarith) hα, ?_⟩
    rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hα.ne']
    module

/-- Any positive ratio is the ratio of two distances. -/
lemma ratio_pts {M u : Pt} (hu : u ≠ 0) {r : ℝ} (hr : 0 < r) :
    M + r • u ≠ M ∧ M + (1 : ℝ) • u ≠ M ∧ dist (M + r • u) M / dist (M + (1 : ℝ) • u) M = r := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := pt_cancel (a := r) (c := 0) hu (by rw [h]; simp); linarith
  · have := pt_cancel (a := 1) (c := 0) hu (by rw [h]; simp); linarith
  · rw [Ha.dist_M, Ha.dist_M, abs_of_pos hr, _root_.abs_one, one_mul, mul_div_assoc, div_self hn.ne', mul_one]

/-! ### Fixes: half b analyses (Loci 4–6), stated in half a's frame -/

theorem c28_equiv : OldestOpen.Listed.r4u03.c28 ↔ OldestOpen.Listed.r4u03.Blind.c28 := by
  constructor
  · rintro hm S A B D E M Γ Z H K X hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, -, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hsg, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, hDat⟩ := loc4x_real hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    have hn := (dray_iff (Ha.u_ne hD) hα).1 hP
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k s hD hg hz hh hzk hsl hsg hab hcd n p hn hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k s hD hg hz hh hzk hsl hsg h12 h34 n p h1 hL hR
    have hP := hb _ _ _ _ _ M _ _ _ _ _ (loc4_of (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hsl hsg)
      _ (gr_data h12 h34) (M + n • u) ⟨(dray_iff (Ha.u_ne hD) (by norm_num)).2 h1, M + p • v, trivial,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩

theorem c33_equiv : OldestOpen.Listed.r4u03.c33 ↔ OldestOpen.Listed.r4u03.Blind.c33 := by
  constructor
  · rintro hm S A B D E M Γ Z H K X hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, -, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hgs, hs0, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, hDat⟩ := loc5_real_a hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    obtain ⟨h1, h2⟩ := (segM_iff (Ha.u_ne hD) hs0.le).1 hP
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k s hD hg hz hh hzk hsl hgs hs0 hab hcd n p h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k s hD hg hz hh hzk hsl hgs hs0 h12 h34 n p h1 h2 hL hR
    have hP := hb _ _ _ _ _ M _ _ _ _ _
      (loc5_of_a (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hsl hgs hs0)
      _ (gr_data h12 h34) (M + n • u) ⟨(segM_iff (Ha.u_ne hD) hs0.le).2 ⟨h1, h2⟩, M + p • v, trivial,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩

theorem c36_equiv : OldestOpen.Listed.r4u03.c36 ↔ OldestOpen.Listed.r4u03.Blind.c36 := by
  constructor
  · rintro hm S A B D E M Γ Z H K X hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨-, N, hN, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hgs, hs0, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, hDat⟩ := loc5_real_a hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    have hp := (cray_iff (Ha.v_ne hD) hδ).1 hN
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k s hD hg hz hh hzk hsl hgs hs0 hab hcd n p hp hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k s hD hg hz hh hzk hsl hgs hs0 h12 h34 n p h1 hL hR
    have hP := hb _ _ _ _ _ M _ _ _ _ _
      (loc5_of_a (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hsl hgs hs0)
      _ (gr_data h12 h34) (M + n • u) ⟨trivial, M + p • v, (cray_iff (Ha.v_ne hD) (by norm_num)).2 h1,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩

theorem c42_equiv : OldestOpen.Listed.r4u03.c42 ↔ OldestOpen.Listed.r4u03.Blind.c42 := by
  constructor
  · rintro hm S A B D E M Γ Z H K hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, -, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hzk, hgl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, hDat⟩ := loc6_real_a hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    obtain ⟨h1, h2⟩ := (segM_iff (Ha.u_ne hD) hg.le).1 hP
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k hD hg hz hh hzk hgl hab hcd n p h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hzk hgl h12 h34 n p h1 h2 hL hR
    have hP := hb _ _ _ _ _ M _ _ _ _
      (loc6_of_a (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hgl)
      _ (gr_data h12 h34) (M + n • u) ⟨(segM_iff (Ha.u_ne hD) hg.le).2 ⟨h1, h2⟩, M + p • v, trivial,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩

theorem c45_equiv : OldestOpen.Listed.r4u03.c45 ↔ OldestOpen.Listed.r4u03.Blind.c45 := by
  constructor
  · rintro hm S A B D E M Γ Z H K hL r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨-, N, hN, hC, hr⟩
    obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hzk, hgl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, hDat⟩ := loc6_real_a hL
    subst hr0
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
    have hp := (cray_iff (Ha.v_ne hD) hδ).1 hN
    exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
      (hm M u v a b c d g z h k hD hg hz hh hzk hgl hab hcd n p hp hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hzk hgl h12 h34 n p h1 hL hR
    have hP := hb _ _ _ _ _ M _ _ _ _
      (loc6_of_a (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hgl)
      _ (gr_data h12 h34) (M + n • u) ⟨trivial, M + p • v, (cray_iff (Ha.v_ne hD) (by norm_num)).2 h1,
        (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
    exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
      (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩

/-! ### Fixes: half a constructions with their analyses (`Always ∧ Given`) -/

lemma pen_e1 {h k n p : ℝ} (hce : (n - h) * p = k * n) : (p - k) * (n - h) = k * h := by
  linear_combination hce

/-- Locus 3, lines meeting `ΔE` beyond `Z`: they meet `AB` beyond `M` towards `B`. -/
lemma pen10 {g z h k n p : ℝ} (hg : g < 0) (hh : 0 < h) (hk : 0 < k) (hkz : k < z)
    (hce : (n - h) * p = k * n) (hp : z < p) : g < n := by
  have e1 := pen_e1 hce
  have : 0 < n - h := by
    by_contra H; push_neg at H
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨(by linarith : 0 ≤ p - k), H⟩), mul_pos hk hh]
  linarith

/-- Locus 3, lines meeting `AB` beyond `Γ` towards `A`: they meet `ΔE` between `M` and `K`. -/
lemma pen14 {g z h k n p : ℝ} (hg : g < 0) (hh : 0 < h) (hk : 0 < k) (hkz : k < z)
    (hce : (n - h) * p = k * n) (hn : n < g) : p < z := by
  have e1 := pen_e1 hce
  have : p - k < 0 := by
    by_contra H; push_neg at H
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨H, (by linarith : n - h ≤ 0)⟩), mul_pos hk hh]
  linarith

/-- Locus 4: the lines meeting `ΓB`, `ZE` are those meeting `ΔE` beyond `K`. -/
lemma pen20 {g z h k s n p : ℝ} (hg : g < 0) (hh : 0 < h) (hz : 0 < z) (hzk : z < k) (hsg : s < g)
    (hce : (n - h) * p = k * n) (hs : s * (k - z) = -z * h) : (g < n ∧ z < p) ↔ k < p := by
  have hk : 0 < k := by linarith
  have e1 := pen_e1 hce
  have k2 : (p - z) * (n - h) = (n - s) * (k - z) := by linear_combination hce + hs
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hp; push_neg at hp
    have hnh : n - h < 0 := by
      by_contra H; push_neg at H
      nlinarith [mul_nonpos_iff.2 (Or.inr ⟨(by linarith : p - k ≤ 0), H⟩), mul_pos hk hh]
    nlinarith [mul_pos (sub_pos.2 h2) (neg_pos.2 hnh), mul_pos (by linarith : (0 : ℝ) < n - s) (sub_pos.2 hzk)]
  · intro hp
    have hnh : 0 < n - h := by
      by_contra H; push_neg at H
      nlinarith [mul_nonpos_iff.2 (Or.inl ⟨(by linarith : 0 ≤ p - k), H⟩), mul_pos hk hh]
    exact ⟨by linarith, by linarith⟩

theorem c02_equiv : OldestOpen.Listed.r4u03.c02 ↔ OldestOpen.Listed.r4u03.Blind.c02 := by
  constructor
  · intro hm S A B D E M Γ Z H hL
    obtain ⟨u, v, α, δ, g, z, h, hD, hα, hδ, hg, hz, hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hDat⟩ :=
      loc2_real hL
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨h1', h2', hr'⟩ := ratio_pts (M := M) (Ha.u_ne hD) hr
      obtain ⟨⟨n, p, h1, h2, hcol, hR, -⟩, -⟩ := hm M u v _ _ _ _ g z h hD hg hz hh h1' h2'
      rw [hr'] at hR
      exact ⟨M + n • u, (dray_iff' (Ha.u_ne hD) one_pos).2 h1, M + p • v, (dray_iff' (Ha.v_ne hD) one_pos).2 h2,
        (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).2 ⟨n, p, rfl, rfl, hcol⟩, hR⟩
    · rintro r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, hN, hC, hr⟩
      subst hr0
      obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
      have h1 := (dray_iff' (Ha.u_ne hD) one_pos).1 hP
      have h2 := (dray_iff' (Ha.v_ne hD) one_pos).1 hN
      exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
        ((hm M u v a b c d g z h hD hg hz hh hab hcd).2 n p h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h hD hg hz hh h12 h34
    obtain ⟨hAl, hGv⟩ := hb (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂) _ _ _ _ M
      _ _ _ ⟨frame_of_a hD hg hz, ⟨z, h, hz, hh, by module⟩, ⟨h, by module⟩, dmem⟩
    have giv : ∀ n p : ℝ, g < n → z < p → Ha.Ln M u v (M + h • u + z • v) n p →
        Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p := by
      intro n p h1 h2 hL hR
      have hP := hGv _ (gr_data h12 h34) (M + n • u) ⟨(dray_iff' (Ha.u_ne hD) one_pos).2 h1, M + p • v,
        (dray_iff' (Ha.v_ne hD) one_pos).2 h2, (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
      exact ⟨hP, N_of_P hD hz.ne' hh.ne' (.base (by simp [Ha.data])) (.base (by simp [Ha.data]))
        (.base (by simp [Ha.data])) hP hL⟩
    refine ⟨?_, giv⟩
    obtain ⟨P, hP, N, hN, hC, hr⟩ := hAl _ (rpos h12 h34)
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (by norm_num) (by norm_num)).1 hC
    have h1 := (dray_iff' (Ha.u_ne hD) one_pos).1 hP
    have h2 := (dray_iff' (Ha.v_ne hD) one_pos).1 hN
    exact ⟨n, p, h1, h2, hcol, hr, giv n p h1 h2 hcol hr⟩

theorem c03_equiv : OldestOpen.Listed.r4u03.c03 ↔ OldestOpen.Listed.r4u03.Blind.c03 := by
  constructor
  · intro hm S A B D E M Γ Z H hL
    obtain ⟨u, v, α, δ, g, z, h, hD, hα, hδ, hg, hz, hh, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hDat⟩ :=
      loc2_real hL
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨h1', h2', hr'⟩ := ratio_pts (M := M) (Ha.u_ne hD) hr
      obtain ⟨⟨n, p, h1, h2, hcol, hR, -⟩, -⟩ := hm M u v _ _ _ _ g z h hD hg hz hh h1' h2'
      rw [hr'] at hR
      exact ⟨M + n • u, (dray_iff (Ha.u_ne hD) hα).2 h1, M + p • v, (dray_iff (Ha.v_ne hD) hδ).2 h2,
        (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).2 ⟨n, p, rfl, rfl, hcol⟩, hR⟩
    · rintro r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, hN, hC, hr⟩
      subst hr0
      obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
      have h1 := (dray_iff (Ha.u_ne hD) hα).1 hP
      have h2 := (dray_iff (Ha.v_ne hD) hδ).1 hN
      exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
        ((hm M u v a b c d g z h hD hg hz hh hab hcd).2 n p h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h hD hg hz hh h12 h34
    obtain ⟨hAl, hGv⟩ := hb (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂) _ _ _ _ M
      _ _ _ ⟨frame_of_a hD hg hz, ⟨z, h, hz, hh, by module⟩, ⟨h, by module⟩, dmem⟩
    have giv : ∀ n p : ℝ, n < g → p < z → Ha.Ln M u v (M + h • u + z • v) n p →
        Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + z • v) a₁ a₂ b₁ b₂ n p := by
      intro n p h1 h2 hL hR
      have hP := hGv _ (gr_data h12 h34) (M + n • u) ⟨(dray_iff (Ha.u_ne hD) (by norm_num)).2 h1, M + p • v,
        (dray_iff (Ha.v_ne hD) (by norm_num)).2 h2, (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
      exact ⟨hP, N_of_P hD hz.ne' hh.ne' (.base (by simp [Ha.data])) (.base (by simp [Ha.data]))
        (.base (by simp [Ha.data])) hP hL⟩
    refine ⟨?_, giv⟩
    obtain ⟨P, hP, N, hN, hC, hr⟩ := hAl _ (rpos h12 h34)
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (by norm_num) (by norm_num)).1 hC
    have h1 := (dray_iff (Ha.u_ne hD) (by norm_num)).1 hP
    have h2 := (dray_iff (Ha.v_ne hD) (by norm_num)).1 hN
    exact ⟨n, p, h1, h2, hcol, hr, giv n p h1 h2 hcol hr⟩

theorem c10_equiv : OldestOpen.Listed.r4u03.c10 ↔ OldestOpen.Listed.r4u03.Blind.c10 := by
  constructor
  · intro hm S A B D E M Γ Z H K hL
    obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, hkz, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, hDat⟩ := loc3_real hL
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨h1', h2', hr'⟩ := ratio_pts (M := M) (Ha.u_ne hD) hr
      obtain ⟨⟨n, p, h1, h2, hcol, hR, -⟩, -⟩ := hm M u v _ _ _ _ g z h k hD hg hz hh hk hkz h1' h2'
      rw [hr'] at hR
      exact ⟨M + n • u, trivial, M + p • v, (dray_iff' (Ha.v_ne hD) one_pos).2 h2,
        (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).2 ⟨n, p, rfl, rfl, hcol⟩, hR⟩
    · rintro r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨-, N, hN, hC, hr⟩
      subst hr0
      obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
      have h2 := (dray_iff' (Ha.v_ne hD) one_pos).1 hN
      have h1 := pen10 hg hh hk hkz (Ha.col_eq hD hcol) h2
      exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
        ((hm M u v a b c d g z h k hD hg hz hh hk hkz hab hcd).2 n p h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hk hkz h12 h34
    have hMKZ := sbtw_of (M := M) (Ha.v_ne hD) (a := 0) (c := k) (d := z) hk hkz
    rw [zero_smul, add_zero] at hMKZ
    obtain ⟨hAl, hGv⟩ := hb (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) _ _ _ _ M
      _ _ _ (M + k • v) ⟨frame_of_a hD hg hz, ⟨k, h, hk, hh, by module⟩,
        ⟨(line_iff (by norm_num)).2 ⟨k, rfl⟩, h, by module⟩, hMKZ, dmem⟩
    have giv : ∀ n p : ℝ, g < n → z < p → Ha.Ln M u v (M + h • u + k • v) n p →
        Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p := by
      intro n p _ h2 hL hR
      have hP := hGv _ (gr_data h12 h34) (M + n • u) ⟨trivial, M + p • v,
        (dray_iff' (Ha.v_ne hD) one_pos).2 h2, (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
      exact ⟨hP, N_of_P hD hk.ne' hh.ne' (.base (by simp [Ha.data])) (.base (by simp [Ha.data]))
        (.base (by simp [Ha.data])) hP hL⟩
    refine ⟨?_, giv⟩
    obtain ⟨P, -, N, hN, hC, hr⟩ := hAl _ (rpos h12 h34)
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (by norm_num) (by norm_num)).1 hC
    have h2 := (dray_iff' (Ha.v_ne hD) one_pos).1 hN
    have h1 := pen10 hg hh hk hkz (Ha.col_eq hD hcol) h2
    exact ⟨n, p, h1, h2, hcol, hr, giv n p h1 h2 hcol hr⟩

theorem c14_equiv : OldestOpen.Listed.r4u03.c14 ↔ OldestOpen.Listed.r4u03.Blind.c14 := by
  constructor
  · intro hm S A B D E M Γ Z H K hL
    obtain ⟨u, v, α, δ, g, z, h, k, hD, hα, hδ, hg, hz, hh, hk, hkz, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, hDat⟩ := loc3_real hL
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨h1', h2', hr'⟩ := ratio_pts (M := M) (Ha.u_ne hD) hr
      obtain ⟨⟨n, p, h1, h2, hcol, hR, -⟩, -⟩ := hm M u v _ _ _ _ g z h k hD hg hz hh hk hkz h1' h2'
      rw [hr'] at hR
      exact ⟨M + n • u, (dray_iff (Ha.u_ne hD) hα).2 h1, M + p • v, trivial,
        (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).2 ⟨n, p, rfl, rfl, hcol⟩, hR⟩
    · rintro r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨hP, N, -, hC, hr⟩
      subst hr0
      obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
      have h1 := (dray_iff (Ha.u_ne hD) hα).1 hP
      have h2 := pen14 hg hh hk hkz (Ha.col_eq hD hcol) h1
      exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
        ((hm M u v a b c d g z h k hD hg hz hh hk hkz hab hcd).2 n p h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k hD hg hz hh hk hkz h12 h34
    have hMKZ := sbtw_of (M := M) (Ha.v_ne hD) (a := 0) (c := k) (d := z) hk hkz
    rw [zero_smul, add_zero] at hMKZ
    obtain ⟨hAl, hGv⟩ := hb (Ha.data M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂) _ _ _ _ M
      _ _ _ (M + k • v) ⟨frame_of_a hD hg hz, ⟨k, h, hk, hh, by module⟩,
        ⟨(line_iff (by norm_num)).2 ⟨k, rfl⟩, h, by module⟩, hMKZ, dmem⟩
    have giv : ∀ n p : ℝ, n < g → p < z → Ha.Ln M u v (M + h • u + k • v) n p →
        Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p := by
      intro n p h1 _ hL hR
      have hP := hGv _ (gr_data h12 h34) (M + n • u) ⟨(dray_iff (Ha.u_ne hD) (by norm_num)).2 h1, M + p • v,
        trivial, (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
      exact ⟨hP, N_of_P hD hk.ne' hh.ne' (.base (by simp [Ha.data])) (.base (by simp [Ha.data]))
        (.base (by simp [Ha.data])) hP hL⟩
    refine ⟨?_, giv⟩
    obtain ⟨P, hP, N, -, hC, hr⟩ := hAl _ (rpos h12 h34)
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (by norm_num) (by norm_num)).1 hC
    have h1 := (dray_iff (Ha.u_ne hD) (by norm_num)).1 hP
    have h2 := pen14 hg hh hk hkz (Ha.col_eq hD hcol) h1
    exact ⟨n, p, h1, h2, hcol, hr, giv n p h1 h2 hcol hr⟩

theorem c20_equiv : OldestOpen.Listed.r4u03.c20 ↔ OldestOpen.Listed.r4u03.Blind.c20 := by
  constructor
  · intro hm S A B D E M Γ Z H K X hL
    obtain ⟨u, v, α, δ, g, z, h, k, s, hD, hα, hδ, hg, hz, hh, hzk, hsl, hsg, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, hDat⟩ := loc4x_real hL
    have hs := Ha.sigma hD hsl
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨h1', h2', hr'⟩ := ratio_pts (M := M) (Ha.u_ne hD) hr
      obtain ⟨⟨n, p, h1, h2, hcol, hR, -⟩, -⟩ := hm M u v _ _ _ _ g z h k s hD hg hz hh hzk hsl hsg h1' h2'
      rw [hr'] at hR
      have hp := (pen20 hg hh hz hzk hsg (Ha.col_eq hD hcol) hs).1 ⟨h1, h2⟩
      exact ⟨M + n • u, trivial, M + p • v, (dray_iff' (Ha.v_ne hD) one_pos).2 hp,
        (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).2 ⟨n, p, rfl, rfl, hcol⟩, hR⟩
    · rintro r ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, hr0⟩ P ⟨-, N, hN, hC, hr⟩
      subst hr0
      obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (ne_of_lt (by linarith)) (ne_of_lt (by linarith))).1 hC
      have hp := (dray_iff' (Ha.v_ne hD) one_pos).1 hN
      obtain ⟨h1, h2⟩ := (pen20 hg hh hz hzk hsg (Ha.col_eq hD hcol) hs).2 hp
      exact C_closure (data_C hD hα hδ hDat ha hb hc hd)
        ((hm M u v a b c d g z h k s hD hg hz hh hzk hsl hsg hab hcd).2 n p h1 h2 hcol hr).1
  · intro hb M u v a₁ a₂ b₁ b₂ g z h k s hD hg hz hh hzk hsl hsg h12 h34
    have hs := Ha.sigma hD hsl
    obtain ⟨hAl, hGv⟩ := hb _ _ _ _ _ M _ _ _ _ _
      (loc4_of (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) hD hg hz hh hzk hsl hsg)
    have giv : ∀ n p : ℝ, g < n → z < p → Ha.Ln M u v (M + h • u + k • v) n p →
        Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p := by
      intro n p h1 h2 hL hR
      have hp := (pen20 hg hh hz hzk hsg (Ha.col_eq hD hL) hs).1 ⟨h1, h2⟩
      have hP := hGv _ (gr_data h12 h34) (M + n • u) ⟨trivial, M + p • v,
        (dray_iff' (Ha.v_ne hD) one_pos).2 hp, (cut_a (by norm_num) (by norm_num)).2 ⟨n, p, rfl, rfl, hL⟩, hR⟩
      exact ⟨hP, N_of_P hD (by linarith : (0 : ℝ) < k).ne' hh.ne' (.base (by simp [Ha.data]))
        (.base (by simp [Ha.data])) (.base (by simp [Ha.data])) hP hL⟩
    refine ⟨?_, giv⟩
    obtain ⟨P, -, N, hN, hC, hr⟩ := hAl _ (rpos h12 h34)
    obtain ⟨n, p, rfl, rfl, hcol⟩ := (cut_a (by norm_num) (by norm_num)).1 hC
    have hp := (dray_iff' (Ha.v_ne hD) one_pos).1 hN
    obtain ⟨h1, h2⟩ := (pen20 hg hh hz hzk hsg (Ha.col_eq hD hcol) hs).2 hp
    exact ⟨n, p, h1, h2, hcol, hr, giv n p h1 h2 hcol hr⟩

end OldestOpen.Fidelity.r4u03
