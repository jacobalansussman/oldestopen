import OldestOpen.Listed.r3u18a
import OldestOpen.Listed.r3u18b
import OldestOpen.Fidelity.r3u18Blind

/-!
# Fidelity check, unit r3u18

For each shared name proved here, `<name>_equiv : OldestOpen.Listed.r3u18.<name> ↔
OldestOpen.Listed.r3u18.Blind.<name>`, each direction rewriting one statement into the other.
Where the two sides differ in content no equivalence is stated (see the unit's fidelity report).

The bridge between the two encodings of a plane section: the main side's `Ha.curve A d e p c` and the blind
side's `Blind.conic A d e p a σ` are the same set when `c = σ p / a`; the main side's `inside` (abscissa `> 0`)
is the blind side's `ins` (abscissa `≥ 0`, which forces `> 0` under a strict inequality); the main side's
coefficient conditions `ConicCoef`, `ParHypCoef` are the blind side's choices of `σ` with `a > 0`.
-/

namespace OldestOpen.Listed.r3u18

open OldestOpen.Euclid

namespace Fid

open Ha

lemma frame_iff {d e : Pt} {p : ℝ} : PConic d e p ↔ Blind.IsFrame d e ∧ 0 < p := by
  unfold PConic Blind.IsFrame
  rw [LinearIndependent.pair_iff]
  tauto

lemma curve_eq (A d e : Pt) (p a σ : ℝ) : curve A d e p (σ * p / a) = Blind.conic A d e p a σ := rfl

lemma inside_eq {A d e : Pt} {p c : ℝ} : inside A d e p c = Blind.ins A d e p c (Set.Ici 0) := by
  ext X
  constructor
  · rintro ⟨s, t, rfl, hs, ht⟩
    exact ⟨s, t, rfl, le_of_lt hs, ht⟩
  · rintro ⟨s, t, rfl, hs, ht⟩
    refine ⟨s, t, rfl, lt_of_le_of_ne hs ?_, ht⟩
    rintro rfl
    have := sq_nonneg t
    nlinarith

lemma outside_iff {A d e X : Pt} {p a σ : ℝ} :
    X ∈ outside A d e p (σ * p / a) ↔ X ∉ Blind.conic A d e p a σ ∧ X ∉ Blind.insc A d e p a σ := by
  rw [mem_outside, inside_eq]
  rfl

lemma coef_iff {p c : ℝ} :
    ConicCoef p c ↔ ∃ a σ : ℝ, 0 < a ∧ (σ = 0 ∨ σ = 1 ∨ σ = -1) ∧ c = σ * p / a := by
  constructor
  · rintro (rfl | ⟨a, ha, rfl | rfl⟩)
    · exact ⟨1, 0, one_pos, Or.inl rfl, by ring⟩
    · exact ⟨a, 1, ha, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨a, -1, ha, Or.inr (Or.inr rfl), by ring⟩
  · rintro ⟨a, σ, ha, hσ | hσ | hσ, rfl⟩ <;> subst hσ
    · left; ring
    · right; exact ⟨a, ha, Or.inl (by ring)⟩
    · right; exact ⟨a, ha, Or.inr (by ring)⟩

lemma parhyp_iff {p c : ℝ} :
    ParHypCoef p c ↔ ∃ a σ : ℝ, 0 < a ∧ (σ = 0 ∨ σ = 1) ∧ c = σ * p / a := by
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨1, 0, one_pos, Or.inl rfl, by ring⟩
    · exact ⟨a, 1, ha, Or.inr rfl, by ring⟩
  · rintro ⟨a, σ, ha, hσ | hσ, rfl⟩ <;> subst hσ
    · left; ring
    · right; exact ⟨a, ha, by ring⟩

lemma conic_neg (V d e : Pt) (p a : ℝ) : Blind.conic V d e p a (-1) = curve V d e p (-(p / a)) := by
  rw [← curve_eq]; congr 1; ring

lemma insc_neg (V d e : Pt) (p a : ℝ) :
    Blind.insc V d e p a (-1) = Blind.ins V d e p (-(p / a)) (Set.Ici 0) := by
  unfold Blind.insc; congr 1; ring

lemma centre_neg (V d : Pt) (a : ℝ) : Blind.centre V d a (-1) = V + (a / 2) • d := by
  unfold Blind.centre; congr 2; ring

lemma dist_ord {V d e : Pt} (he : ‖e‖ = 1) (x y : ℝ) : dist (V + x • d + y • e) (V + x • d) = |y| := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]

lemma dist_ab {V d : Pt} (hd : ‖d‖ = 1) (x : ℝ) : dist V (V + x • d) = |x| := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one, Real.norm_eq_abs]

lemma diam_outside {A d e : Pt} {p c s : ℝ} (hLI : LinearIndependent ℝ ![d, e]) (hp : 0 < p)
    (hc : 0 ≤ c) : A + s • d ∈ outside A d e p c ↔ s < 0 := by
  have hA : A + s • d = A + s • d + (0 : ℝ) • e := by simp
  rw [mem_outside, hA, mem_curve_iff hLI, mem_inside_iff hLI]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hs
    push Not at hs
    rcases hs.lt_or_eq with hs | hs
    · exact h2 ⟨hs, by nlinarith [mul_pos hp hs, mul_nonneg hc (sq_nonneg s)]⟩
    · subst hs; exact h1 ⟨le_rfl, by simp⟩
  · intro hs
    exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.1]⟩

lemma opp_eq (A d e : Pt) (p a : ℝ) (ha : 0 < a) :
    curve (A - a • d) (-d) e p (p / a) = Blind.opp A d e p a := by
  have ha' := ha.ne'
  ext X
  constructor
  · rintro ⟨s, t, rfl, hs, ht⟩
    refine ⟨-a - s, t, ?_, ?_, ?_⟩
    · simp only [Blind.pt]; module
    · show -a - s ≤ -a; linarith
    · rw [ht]; field_simp; ring
  · rintro ⟨x, y, rfl, hx, hy⟩
    have hx' : x ≤ -a := hx
    refine ⟨-a - x, y, ?_, by linarith, ?_⟩
    · simp only [Blind.pt]; module
    · rw [hy]; field_simp; ring

lemma no_cross {V d e X Y : Pt} {p a c : ℝ} (hLI : LinearIndependent ℝ ![d, e]) (ha : 0 < a)
    (hX : X ∈ curve V d e p (p / a)) (hY : Y ∈ curve (V - a • d) (-d) e p (p / a))
    (hc : Y - X = c • e) : False := by
  obtain ⟨s1, t1, rfl, hs1, -⟩ := hX
  obtain ⟨s2, t2, rfl, hs2, -⟩ := hY
  have h3 : V + (-a - s2) • d + t2 • e = V + s1 • d + (t1 + c) • e := by
    rw [show V + s1 • d + (t1 + c) • e = (V + s1 • d + t1 • e) + c • e by module, ← hc]; module
  have := (coord_eq hLI h3).1
  linarith

lemma std_frame : ∃ d e : Pt, Blind.IsFrame d e := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have h01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have h10 : inner ℝ (b 1) (b 0) = 0 := by rw [real_inner_comm]; exact h01
  refine ⟨b 0, b 1, hn 0, hn 1, fun α β h => ?_⟩
  have i0 := congrArg (fun z => inner ℝ (b 0) z) h
  have i1 := congrArg (fun z => inner ℝ (b 1) z) h
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, h01, h10,
    inner_zero_right] at i0 i1
  norm_num at i0 i1
  exact ⟨i0, i1⟩

end Fid

open Fid

theorem c15_equiv : c15 ↔ Blind.c15 := by
  have hcen : ∀ (V d : Pt) (a : ℝ), Blind.centre V d a 1 = V - (a / 2) • d := fun V d a => by
    unfold Blind.centre; module
  have hC : ∀ (V d e : Pt) (p a : ℝ), Blind.conic V d e p a 1 = Ha.curve V d e p (p / a) :=
    fun V d e p a => by rw [← curve_eq, one_mul]
  constructor
  · intro h V d e p a ⟨hf, hp, ha⟩
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨H1, H2⟩ := h V d e p a (frame_iff.2 ⟨hf, hp⟩) ha
    rw [hcen, hC, ← opp_eq V d e p a ha]
    refine ⟨fun X hX Y hY hXY => H1 X Y hX hY hXY, ?_⟩
    rintro X Y (hX | hX) (hY | hY) hne ⟨c, hc⟩
    · exact H2 X Y (Or.inl ⟨hX, hY⟩) hne ⟨c, hc⟩
    · exact (no_cross hLI ha hX hY hc).elim
    · exact (no_cross hLI ha hY hX (c := -c) (by rw [← neg_sub, hc, neg_smul])).elim
    · exact H2 X Y (Or.inr ⟨hX, hY⟩) hne ⟨c, hc⟩
  · intro h A d e p a hP ha
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    obtain ⟨H1, H2⟩ := h A d e p a ⟨hf, hp, ha⟩
    rw [hcen] at H1
    rw [hC, ← opp_eq A d e p a ha] at H1 H2
    refine ⟨fun X Y hX hY hXY => H1 X hX Y hY hXY, ?_⟩
    rintro X Y (⟨hX, hY⟩ | ⟨hX, hY⟩) hne hκ
    · exact H2 X Y (Or.inl hX) (Or.inl hY) hne hκ
    · exact H2 X Y (Or.inr hX) (Or.inr hY) hne hκ

theorem c16_equiv : c16 ↔ Blind.c16 := by
  constructor
  · intro h V d e p a σ ⟨hf, hp, ha⟩ hσ t ht
    exact outside_iff.1 (h V d e p (σ * p / a) (frame_iff.2 ⟨hf, hp⟩) (coef_iff.2 ⟨a, σ, ha, hσ, rfl⟩) t ht)
  · intro h A d e p c hP hc t ht
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    obtain ⟨a, σ, ha, hσ, rfl⟩ := coef_iff.1 hc
    exact outside_iff.2 (h A d e p a σ ⟨hf, hp, ha⟩ hσ t ht)

theorem c18_equiv : c18 ↔ Blind.c18 := by
  have key : ∀ (A d e : Pt) (p c s₀ : ℝ), LinearIndependent ℝ ![d, e] →
      (A + s₀ • d ∈ Ha.inside A d e p c ↔ 0 < s₀ ∧ 0 < p * s₀ + c * s₀ ^ 2) := by
    intro A d e p c s₀ hLI
    have hA : A + s₀ • d = A + s₀ • d + (0 : ℝ) • e := by simp
    rw [hA, Ha.mem_inside_iff hLI]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by nlinarith⟩
  have arith : ∀ p a σ x : ℝ, 0 < p → 0 < a → (σ = 0 ∨ σ = 1 ∨ σ = -1) → 0 < x →
      ((σ = -1 → x < a) ↔ 0 < p * x + σ * p / a * x ^ 2) := by
    intro p a σ x hp ha hσ hx
    have hpx := mul_pos hp hx
    rcases hσ with rfl | rfl | rfl
    · simp [hpx]
    · simp only [one_mul]
      constructor
      · intro _; positivity
      · intro _ h; norm_num at h
    · have e : (p * x + (-1) * p / a * x ^ 2) * a = p * x * (a - x) := by field_simp; ring
      constructor
      · intro h
        have h1 : 0 < p * x * (a - x) := mul_pos hpx (by linarith [h rfl])
        rw [← e] at h1
        exact pos_of_mul_pos_left h1 ha.le
      · intro h _
        by_contra hge
        push Not at hge
        have h1 : p * x * (a - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpx.le (by linarith)
        rw [← e] at h1
        have := mul_pos h ha
        linarith
  constructor
  · intro h V d e p a σ ⟨hf, hp, ha⟩ hσ x hx hxa
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    exact h V d e p (σ * p / a) (frame_iff.2 ⟨hf, hp⟩) (coef_iff.2 ⟨a, σ, ha, hσ, rfl⟩) x
      ((key V d e p _ x hLI).2 ⟨hx, (arith p a σ x hp ha hσ hx).1 hxa⟩)
  · intro h A d e p c hP hc s₀ hin
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    obtain ⟨a, σ, ha, hσ, rfl⟩ := coef_iff.1 hc
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨hs, hq⟩ := (key A d e p _ s₀ hLI).1 hin
    exact h A d e p a σ ⟨hf, hp, ha⟩ hσ s₀ hs ((arith p a σ s₀ hp ha hσ hs).2 hq)

theorem c19_equiv : c19 ↔ Blind.c19 := by
  constructor
  · intro h V d e p x₁ y₁ x₂ y₂ hf hp h1 h2
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    have hP : Ha.PConic d e p := frame_iff.2 ⟨hf, hp⟩
    obtain ⟨hx₁, hy₁⟩ := (Ha.mem_curve_iff hLI).1 h1
    obtain ⟨hx₂, hy₂⟩ := (Ha.mem_curve_iff hLI).1 h2
    simp only [Blind.pt]
    rw [dist_ord hf.2.1, dist_ord hf.2.1, dist_ab hf.1, dist_ab hf.1, sq_abs, sq_abs,
      abs_of_nonneg hx₁, abs_of_nonneg hx₂]
    rcases hx₂.lt_or_eq with hx₂ | hx₂
    · have hr := h V d e p hP x₁ y₁ x₂ y₂ h1 h2 hx₂
      have hy0 : y₂ ^ 2 ≠ 0 := by rw [hy₂]; positivity
      rw [div_eq_div_iff hy0 hx₂.ne'] at hr
      linarith
    · subst hx₂
      have : y₂ ^ 2 = 0 := by rw [hy₂]; ring
      rw [this]; ring
  · intro h A d e p hP s₁ t₁ s₂ t₂ h1 h2 hs₂
    obtain ⟨hn1, hn2, hLI, hp⟩ := hP
    have hf : Blind.IsFrame d e := ⟨hn1, hn2, LinearIndependent.pair_iff.1 hLI⟩
    obtain ⟨hx₁, hy₁⟩ := (Ha.mem_curve_iff hLI).1 h1
    obtain ⟨-, hy₂⟩ := (Ha.mem_curve_iff hLI).1 h2
    have hr := h A d e p s₁ t₁ s₂ t₂ hf hp h1 h2
    simp only [Blind.pt] at hr
    rw [dist_ord hn2, dist_ord hn2, dist_ab hn1, dist_ab hn1, sq_abs, sq_abs,
      abs_of_nonneg hx₁, abs_of_pos hs₂] at hr
    have hy0 : t₂ ^ 2 ≠ 0 := by rw [hy₂]; positivity
    rw [div_eq_div_iff hy0 hs₂.ne']
    linarith

theorem c21_equiv : c21 ↔ Blind.c21 := by
  constructor
  · intro h V d e p a σ X₁ X₂ ⟨hf, hp, ha⟩ hσ h1 h2 hne hno
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    have hpc : Ha.ParHypCoef p (σ * p / a) := parhyp_iff.2 ⟨a, σ, ha, hσ, rfl⟩
    have hc := hpc.nonneg hp
    obtain ⟨l, s, hls, hout⟩ := h V d e p (σ * p / a) (frame_iff.2 ⟨hf, hp⟩) hpc X₁ X₂ h1 h2 hne
      (fun l s hls => by
        rw [diam_outside hLI hp hc]
        by_contra hs
        push Not at hs
        exact hno s l hs hls.symm)
    exact ⟨s, l, (diam_outside hLI hp hc).1 hout, hls.symm⟩
  · intro h A d e p c hP hpc X₁ X₂ h1 h2 hne hyp
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    have hc := hpc.nonneg hp
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨a, σ, ha, hσ, rfl⟩ := parhyp_iff.1 hpc
    obtain ⟨x, t, hx, hxt⟩ := h A d e p a σ X₁ X₂ ⟨hf, hp, ha⟩ hσ h1 h2 hne
      (fun x t hx hxt => by
        have := (diam_outside hLI hp hc).1 (hyp t x hxt.symm)
        linarith)
    exact ⟨t, x, hxt.symm, (diam_outside hLI hp hc).2 hx⟩

theorem c22_equiv : c22 ↔ Blind.c22 := by
  unfold c22 Blind.c22
  simp only [conic_neg, insc_neg, centre_neg, Ha.mem_outside, inside_eq]
  constructor
  · intro h V d e p a x₁ y₁ x₂ y₂ ⟨hf, hp, ha⟩ h1 h2 hne hx hy
    obtain ⟨⟨l, s, e1, o1⟩, ⟨l', t', e2, o2⟩⟩ :=
      h V d e p a (frame_iff.2 ⟨hf, hp⟩) ha x₁ y₁ x₂ y₂ h1 h2 hne hx hy
    exact ⟨⟨s, l, e1.symm, o1⟩, ⟨t', l', e2.symm, o2⟩⟩
  · intro h A d e p a hP ha s₁ t₁ s₂ t₂ h1 h2 hne hx hy
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    obtain ⟨⟨x, l, e1, o1⟩, ⟨y, l', e2, o2⟩⟩ := h A d e p a s₁ t₁ s₂ t₂ ⟨hf, hp, ha⟩ h1 h2 hne hx hy
    exact ⟨⟨l, x, e1.symm, o1⟩, ⟨l', y, e2.symm, o2⟩⟩

theorem c23_equiv : c23 ↔ Blind.c23 := by
  constructor
  · intro h V d e p a σ T v ⟨hf, hp, ha⟩ hσ ⟨hT, hv, hout⟩
    obtain ⟨l, s, hls⟩ := h V d e p (σ * p / a) (frame_iff.2 ⟨hf, hp⟩)
      (parhyp_iff.2 ⟨a, σ, ha, hσ, rfl⟩) T v hT hv (fun l hl => outside_iff.2 (hout l hl))
    exact ⟨s, l, hls.symm⟩
  · intro h A d e p c hP hc X₀ v hX hv hout
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    obtain ⟨a, σ, ha, hσ, rfl⟩ := parhyp_iff.1 hc
    obtain ⟨x, t, hxt⟩ := h A d e p a σ X₀ v ⟨hf, hp, ha⟩ hσ
      ⟨hX, hv, fun l hl => outside_iff.1 (hout l hl)⟩
    exact ⟨t, x, hxt.symm⟩

theorem c24_equiv : c24 ↔ Blind.c24 := by
  unfold c24 Blind.c24 Blind.Touches
  simp only [conic_neg, insc_neg, centre_neg, Ha.mem_outside, inside_eq]
  constructor
  · intro h V d e p a x₀ y₀ v ⟨hf, hp, ha⟩ hx hy ⟨hT, hv, hout⟩
    obtain ⟨⟨l, s, e1⟩, ⟨l', t', e2⟩⟩ :=
      h V d e p a (frame_iff.2 ⟨hf, hp⟩) ha x₀ y₀ v hT hx hy hv hout
    exact ⟨⟨s, l, e1.symm⟩, ⟨t', l', e2.symm⟩⟩
  · intro h A d e p a hP ha s₀ t₀ v hT hx hy hv hout
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    obtain ⟨⟨x, l, e1⟩, ⟨y, l', e2⟩⟩ := h A d e p a s₀ t₀ v ⟨hf, hp, ha⟩ hx hy ⟨hT, hv, hout⟩
    exact ⟨⟨l, x, e1.symm⟩, ⟨l', y, e2.symm⟩⟩

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · intro h V d e p x₀ v hf hp hx₀ hv
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨α, β, rfl⟩ := Ha.span2 hLI v
    have hβ : β ≠ 0 := by rintro rfl; exact hv α (by simp)
    obtain ⟨s1, s2, hs1, hs2, h1, h2⟩ := h p x₀ α β hp hx₀ hβ
    have mem : ∀ s : ℝ, Hb.On 0 p (x₀ + s * α) (s * β) →
        V + x₀ • d + s • (α • d + β • e) ∈ Blind.parab V d e p := by
      rintro s ⟨hF, hx⟩
      refine ⟨x₀ + s * α, s * β, by simp only [Blind.pt]; module, hx, ?_⟩
      unfold Hb.F at hF; linarith
    exact ⟨⟨s1, hs1, mem s1 h1⟩, ⟨s2, hs2, mem s2 h2⟩⟩
  · intro h p x0 α β hp hx0 hβ
    obtain ⟨d, e, hf⟩ := std_frame
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    have hv : ∀ c : ℝ, α • d + β • e ≠ c • d := by
      intro c hc
      have : (α - c) • d + β • e = 0 := by rw [sub_smul, ← hc]; abel
      exact hβ (hf.2.2 _ _ this).2
    obtain ⟨⟨s1, hs1, h1⟩, ⟨s2, hs2, h2⟩⟩ := h 0 d e p x0 (α • d + β • e) hf hp hx0 hv
    have back : ∀ s : ℝ, (0 : Pt) + x0 • d + s • (α • d + β • e) ∈ Blind.parab 0 d e p →
        Hb.On 0 p (x0 + s * α) (s * β) := by
      rintro s ⟨x, y, hxy, hx, hy⟩
      have h3 : (0 : Pt) + (x0 + s * α) • d + (s * β) • e = 0 + x • d + y • e := by
        rw [show (0 : Pt) + x • d + y • e = Blind.pt 0 d e x y from rfl, ← hxy]; module
      obtain ⟨rfl, rfl⟩ := Ha.coord_eq hLI h3
      exact ⟨by unfold Hb.F; linarith, hx⟩
    exact ⟨s1, s2, hs1, hs2, back s1 h1, back s2 h2⟩

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro h V d e p a g ⟨hf, hp, ha⟩ hg1 hg2 X hX t ht
    obtain ⟨x, y, rfl, hx, hy⟩ := hX
    have hc : -(p / -a) = 1 * p / a := by rw [div_neg, neg_neg, one_mul]
    obtain ⟨hF, hpos⟩ := h (-a) p g x y (by linarith) hp (by rw [neg_neg]; exact hg1)
      (by rw [neg_neg]; exact hg2) ⟨by unfold Hb.F; rw [hc]; linarith, hx⟩ t ht
    refine ⟨-g + t * (x + g), t * y, by simp only [Blind.pt]; module, hpos.le, ?_⟩
    unfold Hb.F at hF; rw [hc] at hF; linarith
  · intro h A p g x1 y1 hA hp hg1 hg2 hOn s hs
    obtain ⟨d, e, hf⟩ := std_frame
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    have hc : 1 * p / -A = -(p / A) := by rw [one_mul, div_neg]
    obtain ⟨hF, hx1⟩ := hOn
    obtain ⟨x, y, hxy, hx, hy⟩ := h 0 d e p (-A) g ⟨hf, hp, by linarith⟩ hg1 hg2 (Blind.pt 0 d e x1 y1)
      ⟨x1, y1, rfl, hx1, by rw [hc]; unfold Hb.F at hF; linarith⟩ s hs
    have h3 : (0 : Pt) + (-g + s * (x1 + g)) • d + (s * y1) • e = 0 + x • d + y • e := by
      rw [show (0 : Pt) + x • d + y • e = Blind.pt 0 d e x y from rfl, ← hxy]
      simp only [Blind.pt]; module
    obtain ⟨rfl, rfl⟩ := Ha.coord_eq hLI h3
    rw [hc] at hy
    have hx' : (0 : ℝ) ≤ -g + s * (x1 + g) := hx
    refine ⟨by unfold Hb.F; linarith, lt_of_le_of_ne hx' ?_⟩
    intro h0
    rw [← h0] at hy
    nlinarith [sq_nonneg (s * y1)]

theorem c17_equiv : c17 ↔ Blind.c17 := by
  constructor
  · intro h V d e p a σ T v ⟨hf, hp, ha⟩ hσ ⟨hT, hv, hout⟩ P hP
    exact h V d e p (σ * p / a) (frame_iff.2 ⟨hf, hp⟩) (coef_iff.2 ⟨a, σ, ha, hσ, rfl⟩) T v hT hv
      (fun l hl => outside_iff.2 (hout l hl)) P (by rw [inside_eq]; exact hP)
  · intro h A d e p c hP hc X₀ v hX hv hout P hPin
    obtain ⟨hf, hp⟩ := frame_iff.1 hP
    obtain ⟨a, σ, ha, hσ, rfl⟩ := coef_iff.1 hc
    rw [inside_eq] at hPin
    exact h A d e p a σ X₀ v ⟨hf, hp, ha⟩ hσ ⟨hX, hv, fun l hl => outside_iff.1 (hout l hl)⟩ P hPin

namespace Fid

lemma sec_pt_iff {V d e : Pt} (hLI : LinearIndependent ℝ ![d, e]) {p k x y : ℝ} :
    Blind.pt V d e x y ∈ Blind.sec V d e p k (Set.Ici 0) ↔ 0 ≤ x ∧ y ^ 2 = p * x + k * x ^ 2 := by
  constructor
  · rintro ⟨x', y', hxy, hx, hy⟩
    obtain ⟨rfl, rfl⟩ := Ha.coord_eq hLI hxy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, y, rfl, hx, hy⟩

lemma ins_pt_iff {V d e : Pt} (hLI : LinearIndependent ℝ ![d, e]) {p k x y : ℝ} :
    Blind.pt V d e x y ∈ Blind.ins V d e p k (Set.Ici 0) ↔ 0 ≤ x ∧ y ^ 2 < p * x + k * x ^ 2 := by
  constructor
  · rintro ⟨x', y', hxy, hx, hy⟩
    obtain ⟨rfl, rfl⟩ := Ha.coord_eq hLI hxy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, y, rfl, hx, hy⟩

lemma pt_line (V d e : Pt) (x y α β s : ℝ) :
    Blind.pt V d e x y + s • (α • d + β • e) = Blind.pt V d e (x + s * α) (y + s * β) := by
  simp only [Blind.pt]; module

lemma touch_iff {V d e : Pt} (hf : Blind.IsFrame d e) {p c x y α β : ℝ} (hp : 0 < p) :
    Hb.Touches c p x y α β ↔ Blind.Touches (Blind.sec V d e p c (Set.Ici 0))
      (Blind.ins V d e p c (Set.Ici 0)) (Blind.pt V d e x y) (α • d + β • e) := by
  have hLI := LinearIndependent.pair_iff.2 hf.2.2
  constructor
  · intro hT
    have hL := Hb.L_of_touch hp hT
    have hQ := Hb.Q_pos hp hT.1.1 hL hT.2.1
    refine ⟨(sec_pt_iff hLI).2 ⟨hT.1.2, by have := hT.1.1; unfold Hb.F at this; linarith⟩, ?_, ?_⟩
    · intro h0
      obtain ⟨h1, h2⟩ := hf.2.2 α β h0
      rcases hT.2.1 with h | h <;> exact h (by assumption)
    · intro t ht
      have hF : 0 < Hb.F c p (x + t * α) (y + t * β) := by
        rw [Hb.F_line, hT.1.1, hL]
        have : 0 < t ^ 2 := by positivity
        nlinarith
      unfold Hb.F at hF
      rw [pt_line, sec_pt_iff hLI, ins_pt_iff hLI]
      constructor
      · rintro ⟨-, h⟩; linarith
      · rintro ⟨-, h⟩; linarith
  · rintro ⟨hT, hv, hno⟩
    obtain ⟨hx, hy⟩ := (sec_pt_iff hLI).1 hT
    have hO : Hb.On c p x y := ⟨by unfold Hb.F; linarith, hx⟩
    refine ⟨hO, ?_, fun s hs => ?_⟩
    · by_contra h0
      push Not at h0
      exact hv (by rw [h0.1, h0.2]; simp)
    · rcases eq_or_ne s 0 with rfl | hs0
      · have := hs.1; rw [zero_mul, zero_mul, add_zero, add_zero, hO.1] at this; exact lt_irrefl _ this
      · apply (hno s hs0).2
        rw [pt_line, ins_pt_iff hLI]
        have := hs.1; unfold Hb.F at this
        exact ⟨hs.2.le, by linarith⟩

lemma pt_span {V d e : Pt} (hLI : LinearIndependent ℝ ![d, e]) (X : Pt) :
    ∃ x y : ℝ, X = Blind.pt V d e x y := by
  obtain ⟨x, y, h⟩ := Ha.span2 hLI (X - V)
  exact ⟨x, y, by simp only [Blind.pt]; rw [add_assoc, ← h]; abel⟩

end Fid

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro h V d e p s t T v hf hp hT hmeet X Y hX hY hne ⟨c, hc⟩
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨x1, y1, rfl⟩ := Fid.pt_span (V := V) hLI T
    obtain ⟨α, β, rfl⟩ := Ha.span2 hLI v
    obtain ⟨x, y, rfl⟩ := Fid.pt_span (V := V) hLI X
    have hY' : Y = Blind.pt V d e (x + c * α) (y + c * β) := by
      rw [← Fid.pt_line, ← hc]; abel
    subst hY'
    have hT' := (Fid.touch_iff (V := V) hf hp).2 hT
    have hm : V + s • d + (0 : ℝ) • e = V + (x1 + t * α) • d + (y1 + t * β) • e := by
      rw [zero_smul, add_zero, hmeet, Fid.pt_line]; rfl
    have hy0 := (Ha.coord_eq hLI hm).2
    have hc0 : c ≠ 0 := by rintro rfl; apply hne; simp
    have hPx := (Fid.sec_pt_iff hLI).1 hX
    have hPy := (Fid.sec_pt_iff hLI).1 hY
    have key := h p x1 y1 α β x y c hp hT' ⟨t, hy0.symm⟩ hc0
      ⟨by unfold Hb.F; linarith [hPx.2], hPx.1⟩ ⟨by unfold Hb.F; linarith [hPy.2], hPy.1⟩
    refine ⟨x + c * α / 2 - x1, ?_⟩
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [Blind.pt]
    rw [← key]
    module
  · intro h p x1 y1 α β x y t hp hT ⟨s0, hs0⟩ ht hP hQ
    obtain ⟨d, e, hf⟩ := Fid.std_frame
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    have hT' := (Fid.touch_iff (V := 0) hf hp).1 hT
    have hmeet : (0 : Pt) + (x1 + s0 * α) • d = Blind.pt 0 d e x1 y1 + s0 • (α • d + β • e) := by
      rw [Fid.pt_line, hs0]; simp only [Blind.pt]; module
    have hX : Blind.pt 0 d e x y ∈ Blind.parab 0 d e p :=
      (Fid.sec_pt_iff hLI).2 ⟨hP.2, by have := hP.1; unfold Hb.F at this; linarith⟩
    have hY : Blind.pt 0 d e (x + t * α) (y + t * β) ∈ Blind.parab 0 d e p :=
      (Fid.sec_pt_iff hLI).2 ⟨hQ.2, by have := hQ.1; unfold Hb.F at this; linarith⟩
    have hne : Blind.pt 0 d e x y ≠ Blind.pt 0 d e (x + t * α) (y + t * β) := by
      intro h0
      have h1 := Ha.coord_eq hLI h0
      rcases hT.2.1 with hα | hβ
      · exact hα ((mul_eq_zero.1 (by linarith [h1.1] : t * α = 0)).resolve_left ht)
      · exact hβ ((mul_eq_zero.1 (by linarith [h1.2] : t * β = 0)).resolve_left ht)
    obtain ⟨u, hu⟩ := h 0 d e p (x1 + s0 * α) s0 (Blind.pt 0 d e x1 y1) (α • d + β • e) hf hp hT' hmeet
      _ _ hX hY hne ⟨t, by rw [← Fid.pt_line]; abel⟩
    rw [midpoint_eq_smul_add, invOf_eq_inv] at hu
    have h2 : (0 : Pt) + (x + t * α / 2) • d + (y + t * β / 2) • e = 0 + (x1 + u) • d + y1 • e := by
      calc (0 : Pt) + (x + t * α / 2) • d + (y + t * β / 2) • e
          = (2 : ℝ)⁻¹ • (Blind.pt 0 d e x y + Blind.pt 0 d e (x + t * α) (y + t * β)) := by
            simp only [Blind.pt]; module
        _ = Blind.pt 0 d e x1 y1 + u • d := hu
        _ = 0 + (x1 + u) • d + y1 • e := by simp only [Blind.pt]; module
    exact (Ha.coord_eq hLI h2).2

namespace Fid

lemma sig_k {σ a p : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) : σ * p / a = -(p / -(σ * a)) := by
  have ha' := ha.ne'
  rcases hσ with rfl | rfl <;> field_simp <;> ring_nf

lemma sig_ne {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) : -(σ * a) ≠ 0 := by
  rcases hσ with rfl | rfl <;> intro h0 <;> linarith

lemma cen_eq (V d e : Pt) (a σ : ℝ) : Blind.centre V d a σ = Blind.pt V d e (-(σ * a) / 2) 0 := by
  simp only [Blind.centre, Blind.pt]; module

end Fid

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h V d e p a σ s t T v ⟨hf, hp, ha⟩ hσ hT hmeet X Y hX hY hne ⟨c, hc⟩
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨x1, y1, rfl⟩ := Fid.pt_span (V := V) hLI T
    obtain ⟨α, β, rfl⟩ := Ha.span2 hLI v
    obtain ⟨x, y, rfl⟩ := Fid.pt_span (V := V) hLI X
    have hY' : Y = Blind.pt V d e (x + c * α) (y + c * β) := by
      rw [← Fid.pt_line, ← hc]; abel
    subst hY'
    have hk := Fid.sig_k (p := p) hσ ha
    have hA := Fid.sig_ne hσ ha
    set A := -(σ * a) with hAdef
    have hT' : Hb.Touches (-(p / A)) p x1 y1 α β := by
      rw [← hk]; exact (Fid.touch_iff (V := V) hf hp).2 hT
    have hm : V + s • d + (0 : ℝ) • e = V + (x1 + t * α) • d + (y1 + t * β) • e := by
      rw [zero_smul, add_zero, hmeet, Fid.pt_line]; rfl
    have hy0 := (Ha.coord_eq hLI hm).2
    have hc0 : c ≠ 0 := by rintro rfl; apply hne; simp
    have hPx := (Fid.sec_pt_iff hLI).1 hX
    have hPy := (Fid.sec_pt_iff hLI).1 hY
    rw [hk] at hPx hPy
    have key := h A p x1 y1 α β x y c hA hp hT' ⟨t, hy0.symm⟩ hc0
      ⟨by unfold Hb.F; linarith [hPx.2], hPx.1⟩ ⟨by unfold Hb.F; linarith [hPy.2], hPy.1⟩
    have fin : ∀ u : ℝ, x + c * α / 2 = A / 2 + u * (x1 - A / 2) → y + c * β / 2 = u * y1 →
        ∃ u : ℝ, midpoint ℝ (Blind.pt V d e x y) (Blind.pt V d e (x + c * α) (y + c * β)) =
          Blind.centre V d a σ + u • (Blind.pt V d e x1 y1 - Blind.centre V d a σ) := by
      intro u ex ey
      refine ⟨u, ?_⟩
      rw [midpoint_eq_smul_add, invOf_eq_inv, Fid.cen_eq V d e]
      calc (2 : ℝ)⁻¹ • (Blind.pt V d e x y + Blind.pt V d e (x + c * α) (y + c * β))
          = Blind.pt V d e (x + c * α / 2) (y + c * β / 2) := by simp only [Blind.pt]; module
        _ = Blind.pt V d e (A / 2 + u * (x1 - A / 2)) (u * y1) := by rw [ex, ey]
        _ = _ := by simp only [Blind.pt]; module
    by_cases hx1 : x1 - A / 2 = 0
    · have hy1 : y1 ≠ 0 := by
        intro h0
        have hF := hT'.1.1
        unfold Hb.F at hF
        rw [h0, show x1 = A / 2 by linarith] at hF
        have e0 : (0 : ℝ) ^ 2 - p * (A / 2) - -(p / A) * (A / 2) ^ 2 = -(p * A / 4) := by field_simp; ring
        have : p * A = 0 := by linarith
        exact mul_ne_zero hp.ne' hA this
      refine fin ((y + c * β / 2) / y1) ?_ (by field_simp)
      rw [hx1, mul_zero, add_zero]
      rw [hx1, mul_zero, sub_zero] at key
      have := (mul_eq_zero.1 key).resolve_right hy1
      linarith
    · refine fin ((x + c * α / 2 - A / 2) / (x1 - A / 2)) (by rw [div_mul_cancel₀ _ hx1]; ring) ?_
      rw [div_mul_eq_mul_div, eq_div_iff hx1]
      linarith
  · intro h A p x1 y1 α β x y t hA hp hT ⟨s0, hs0⟩ ht hP hQ
    obtain ⟨d, e, hf⟩ := Fid.std_frame
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨a, σ, ha, hσ, rfl⟩ : ∃ a σ : ℝ, 0 < a ∧ (σ = 1 ∨ σ = -1) ∧ A = -(σ * a) := by
      rcases lt_or_gt_of_ne hA with h' | h'
      · exact ⟨-A, 1, by linarith, Or.inl rfl, by ring⟩
      · exact ⟨A, -1, h', Or.inr rfl, by ring⟩
    have hk := Fid.sig_k (p := p) hσ ha
    have hT' : Blind.Touches (Blind.conic 0 d e p a σ) (Blind.insc 0 d e p a σ) (Blind.pt 0 d e x1 y1)
        (α • d + β • e) := by
      have := (Fid.touch_iff (V := 0) hf hp).1 hT
      rw [← hk] at this; exact this
    have hmeet : (0 : Pt) + (x1 + s0 * α) • d = Blind.pt 0 d e x1 y1 + s0 • (α • d + β • e) := by
      rw [Fid.pt_line, hs0]; simp only [Blind.pt]; module
    have hX : Blind.pt 0 d e x y ∈ Blind.conic 0 d e p a σ :=
      (Fid.sec_pt_iff hLI).2 ⟨hP.2, by have := hP.1; unfold Hb.F at this; rw [hk]; linarith⟩
    have hY : Blind.pt 0 d e (x + t * α) (y + t * β) ∈ Blind.conic 0 d e p a σ :=
      (Fid.sec_pt_iff hLI).2 ⟨hQ.2, by have := hQ.1; unfold Hb.F at this; rw [hk]; linarith⟩
    have hne : Blind.pt 0 d e x y ≠ Blind.pt 0 d e (x + t * α) (y + t * β) := by
      intro h0
      have h1 := Ha.coord_eq hLI h0
      rcases hT.2.1 with hα | hβ
      · exact hα ((mul_eq_zero.1 (by linarith [h1.1] : t * α = 0)).resolve_left ht)
      · exact hβ ((mul_eq_zero.1 (by linarith [h1.2] : t * β = 0)).resolve_left ht)
    obtain ⟨u, hu⟩ := h 0 d e p a σ (x1 + s0 * α) s0 (Blind.pt 0 d e x1 y1) (α • d + β • e)
      ⟨hf, hp, ha⟩ hσ hT' hmeet _ _ hX hY hne ⟨t, by rw [← Fid.pt_line]; abel⟩
    rw [midpoint_eq_smul_add, invOf_eq_inv, Fid.cen_eq 0 d e] at hu
    have h2 : (0 : Pt) + (x + t * α / 2) • d + (y + t * β / 2) • e =
        0 + (-(σ * a) / 2 + u * (x1 - -(σ * a) / 2)) • d + (u * y1) • e := by
      calc (0 : Pt) + (x + t * α / 2) • d + (y + t * β / 2) • e
          = (2 : ℝ)⁻¹ • (Blind.pt 0 d e x y + Blind.pt 0 d e (x + t * α) (y + t * β)) := by
            simp only [Blind.pt]; module
        _ = _ := hu
        _ = _ := by simp only [Blind.pt]; module
    obtain ⟨e1, e2⟩ := Ha.coord_eq hLI h2
    rw [e1, e2]; ring

namespace Fid

lemma abs_sig {σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) : |-(σ * a)| = a := by
  rcases hσ with rfl | rfl <;> simp [abs_of_pos ha]

lemma dist_cz {C e : Pt} (he : ‖e‖ = 1) (z : ℝ) : dist C (C + z • e) = |z| := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs]

end Fid

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h V d e p a σ b x₀ y₀ z t v ⟨hf, hp, ha⟩ hσ hb hb2 hT hZ
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨α, β, rfl⟩ := Ha.span2 hLI v
    have hk := Fid.sig_k (p := p) hσ ha
    have hA := Fid.sig_ne hσ ha
    have hT' : Hb.Touches (-(p / -(σ * a))) p x₀ y₀ α β := by
      rw [← hk]; exact (Fid.touch_iff (V := V) hf hp).2 hT
    have hm : V + (-(σ * a) / 2) • d + z • e = V + (x₀ + t * α) • d + (y₀ + t * β) • e := by
      have := hZ
      rw [Fid.cen_eq V d e, Fid.pt_line] at this
      simp only [Blind.pt] at this
      rw [← this]; module
    obtain ⟨e1, e2⟩ := Ha.coord_eq hLI hm
    have key := h (-(σ * a)) p x₀ y₀ α β t z (b / 2) hA hp hT' (by linarith) e2 (by positivity)
      (by rw [Fid.abs_sig hσ ha]; nlinarith)
    rw [Fid.dist_cz hf.2.1, Fid.dist_cz hf.2.1]
    exact key
  · intro h A p x1 y1 α β s yz g hA hp hT hx hyz hg hg2
    obtain ⟨d, e, hf⟩ := Fid.std_frame
    have hLI := LinearIndependent.pair_iff.2 hf.2.2
    obtain ⟨a, σ, ha, hσ, rfl⟩ : ∃ a σ : ℝ, 0 < a ∧ (σ = 1 ∨ σ = -1) ∧ A = -(σ * a) := by
      rcases lt_or_gt_of_ne hA with h' | h'
      · exact ⟨-A, 1, by linarith, Or.inl rfl, by ring⟩
      · exact ⟨A, -1, h', Or.inr rfl, by ring⟩
    have hk := Fid.sig_k (p := p) hσ ha
    have hT' : Blind.Touches (Blind.conic 0 d e p a σ) (Blind.insc 0 d e p a σ) (Blind.pt 0 d e x1 y1)
        (α • d + β • e) := by
      have := (Fid.touch_iff (V := 0) hf hp).1 hT
      rw [← hk] at this; exact this
    rw [Fid.abs_sig hσ ha] at hg2
    have key := h 0 d e p a σ (2 * g) x1 y1 yz s (α • d + β • e) ⟨hf, hp, ha⟩ hσ (by positivity)
      (by nlinarith) hT' (by rw [Fid.cen_eq 0 d e, Fid.pt_line, ← hx, ← hyz]; simp only [Blind.pt]; module)
    rw [Fid.dist_cz hf.2.1, Fid.dist_cz hf.2.1, show 2 * g / 2 = g by ring] at key
    exact key

end OldestOpen.Listed.r3u18
