import OldestOpen.Listed.r4u06a
import OldestOpen.Listed.r4u06b
import OldestOpen.Fidelity.r4u06Blind

/-! Fidelity check for unit r4u06: main statements versus blind statements. -/

namespace OldestOpen.Fidelity.r4u06

open OldestOpen.Listed.r4u06 EuclideanGeometry OldestOpen.Euclid
open scoped Real

/-- "Bisected at `g`" in the main form (strictly between, equal halves) is the blind form (midpoint, distinct ends). -/
lemma bisect_iff (a b g : Pt) : (Sbtw ℝ a g b ∧ dist a g = dist g b) ↔ (a ≠ b ∧ g = midpoint ℝ a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.left_ne_right, ?_⟩
    have hs := h1.wbtw.dist_add_dist
    exact eq_midpoint_of_dist_eq_half (by linarith) (by linarith)
  · rintro ⟨h1, rfl⟩
    exact ⟨sbtw_midpoint_of_ne ℝ h1, by simp [dist_left_midpoint, dist_midpoint_right]⟩

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h a b g d hab hg h3 h4
    obtain ⟨h1, h2⟩ := (bisect_iff a b g).2 ⟨hab, hg⟩
    exact h a b g d h1 h2 h3 h4
  · intro h a b g d h1 h2 h3 h4
    obtain ⟨hab, hg⟩ := (bisect_iff a b g).1 ⟨h1, h2⟩
    exact h a b g d hab hg h3 h4

theorem c02_equiv : c02 ↔ Blind.c02 := by
  constructor
  · intro h a b g d hab hg h3
    obtain ⟨h1, h2⟩ := (bisect_iff a b g).2 ⟨hab, hg⟩
    exact h a b g d h1 h2 h3
  · intro h a b g d h1 h2 h3
    obtain ⟨hab, hg⟩ := (bisect_iff a b g).1 ⟨h1, h2⟩
    exact h a b g d hab hg h3

theorem c03_equiv : c03 ↔ Blind.c03 := Iff.rfl

theorem c04_equiv : c04 ↔ Blind.c04 := Iff.rfl

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · intro h a b g d hab hg h3 h4
    obtain ⟨h1, h2⟩ := (bisect_iff a b g).2 ⟨hab, hg⟩
    exact h a b g d h1 h2 h3 h4
  · intro h a b g d h1 h2 h3 h4
    obtain ⟨hab, hg⟩ := (bisect_iff a b g).1 ⟨h1, h2⟩
    exact h a b g d hab hg h3 h4

theorem c06_equiv : c06 ↔ Blind.c06 := by
  constructor
  · intro h a b g d hab hg h3
    obtain ⟨h1, h2⟩ := (bisect_iff a b g).2 ⟨hab, hg⟩
    exact h a b g d h1 h2 h3
  · intro h a b g d h1 h2 h3
    obtain ⟨hab, hg⟩ := (bisect_iff a b g).1 ⟨h1, h2⟩
    exact h a b g d hab hg h3

theorem c08_equiv : c08 ↔ Blind.c08 :=
  ⟨fun h a b g h1 h2 => h a b g h1 (by rw [dist_comm b a]; exact h2),
    fun h a b g h1 h2 => h a b g h1 (by rw [dist_comm a b]; exact h2)⟩

theorem c09_equiv : c09 ↔ Blind.c09 :=
  ⟨fun h a b g h1 h2 => h a b g h1 (by rw [dist_comm b a]; exact h2),
    fun h a b g h1 h2 => h a b g h1 (by rw [dist_comm a b]; exact h2)⟩

theorem c17_equiv : c17 ↔ Blind.c17 :=
  ⟨fun h o p q r hr hpq ⟨x, y, z, h1, h2, h3, rest⟩ => h o r hr p q hpq ⟨x, y, z, h1, h3, h2, rest⟩,
    fun h e r hr u v huv ⟨x, y, w, h1, h2, h3, rest⟩ => h e u v r hr huv ⟨x, y, w, h1, h3, h2, rest⟩⟩

theorem c19_equiv : c19 ↔ Blind.c19 := by
  unfold c19 Blind.c19
  simp only [Set.disjoint_iff_inter_eq_empty]
  exact ⟨fun h o a b g d r hr => h o r hr a b g d, fun h o r hr a b g d => h o a b g d r hr⟩

theorem c24_equiv : c24 ↔ Blind.c24 :=
  ⟨fun h e g b r hr => h e r hr g b, fun h e r hr g b => h e g b r hr⟩

theorem c25_equiv : c25 ↔ Blind.c25 :=
  ⟨fun h o g b a a' r hr => h o r hr g b a a', fun h e r hr g b p q => h e g b p q r hr⟩

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · intro h o a b c d r hr h1 h2 h3 h4 h5 h6
    refine h o r hr a b c d h1 h2 h3 h4 ?_ ?_ h5 h6
    · rintro rfl; exact AffineSubspace.not_sOppSide_self _ _ h5
    · rintro rfl; exact AffineSubspace.not_sOppSide_self _ _ h6
  · intro h O r hr a b c d h1 h2 h3 h4 _ _ h5 h6
    exact h O a b c d r hr h1 h2 h3 h4 h5 h6

theorem c31_equiv : c31 ↔ Blind.c31 := Iff.rfl

theorem c33_equiv : c33 ↔ Blind.c33 := Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro h m n s t hm hn hs ht hr
    obtain ⟨p, q, p', q', hp, hq, hp', hq', h1, h2, h3⟩ :=
      h m n s t hm hn hs ht (by rw [hr]; ring)
    refine ⟨p, q, p', q', hp, hq, hp', hq', h1, h2, ?_⟩
    rw [div_eq_div_iff (by positivity) (by positivity)] at h3
    have : (p : ℚ) * q' = p' * q := by linarith
    exact_mod_cast this
  · intro h a b m n ha hb hm hn hr
    obtain ⟨p, q, p', q', hp, hq, hp', hq', h1, h2, h3⟩ :=
      h a b m n ha hb hm hn (by rw [hr]; ring)
    refine ⟨p, q, p', q', hp, hq, hp', hq', h1, h2, ?_⟩
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : (p : ℚ) * q' = p' * q := by exact_mod_cast h3
    linarith

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · intro h m n s t hm hn hs ht hr
    obtain ⟨p, q, u, p', q', u', hp, hq, hu, hp', hq', hu', h1, h2, h3, h4⟩ :=
      h m n s t hm hn hs ht (by rw [hr]; ring)
    refine ⟨p, q, u, p', q', u', hp, hq, hu, hp', hq', hu', h1, h2, ?_, ?_⟩
    · rw [div_eq_div_iff (by positivity) (by positivity)] at h3
      have : (p : ℚ) * q' = p' * q := by linarith
      exact_mod_cast this
    · rw [div_eq_div_iff (by positivity) (by positivity)] at h4
      have : (q : ℚ) * u' = q' * u := by linarith
      exact_mod_cast this
  · intro h a b m n ha hb hm hn hr
    obtain ⟨p, q, u, p', q', u', hp, hq, hu, hp', hq', hu', h1, h2, h3, h4⟩ :=
      h a b m n ha hb hm hn (by rw [hr]; ring)
    refine ⟨p, q, u, p', q', u', hp, hq, hu, hp', hq', hu', h1, h2, ?_, ?_⟩
    · rw [div_eq_div_iff (by positivity) (by positivity)]
      have : (p : ℚ) * q' = p' * q := by exact_mod_cast h3
      linarith
    · rw [div_eq_div_iff (by positivity) (by positivity)]
      have : (q : ℚ) * u' = q' * u := by exact_mod_cast h4
      linarith

/-! ### Menelaus: the main `Hb.sang A B C` (vertex first) is the blind `sang B A C` (vertex in the middle). -/

lemma arc_swap (x y : Hb.E3) : Hb.arc x y = Blind.arc y x := InnerProductGeometry.angle_comm x y

lemma ext_eq (A B C : Hb.E3) : Hb.sang C B (-A) = π - Blind.sang A C B := Hb.sang_ext A B C

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h a b t d e ha hb hab htde
    obtain ⟨z, hz, hz'⟩ := h a b d t e ha hb hab (Hb.tri_swap01 htde)
    refine ⟨z, hz.2.2.1, ?_, hz'⟩
    have := hz.2.2.2.comp ![0, 2] (by decide)
    convert this using 1
    funext i; fin_cases i <;> rfl
  · intro h A B D G E hA hB hAB hDGE
    obtain ⟨z, hz, hbz, hang⟩ := h A B G D E hA hB hAB (Hb.tri_swap01 hDGE)
    refine ⟨z, ⟨hB, hA, hz, ?_⟩, hang⟩
    have hb := (Hb.bounds hDGE).2.2.2.1
    have hang' : Blind.sang A B z = Hb.sang D G E := hang
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hg
    by_cases hw : g 2 = 0
    · rw [hw, zero_smul, add_zero] at hg
      obtain ⟨h1, h0⟩ := LinearIndependent.pair_iff.1 hAB (g 1) (g 0) (by rw [add_comm]; exact hg)
      intro i; fin_cases i <;> simp [h0, h1, hw]
    · exfalso
      have hzeq : z = (-(g 0) / g 2) • B + (-(g 1) / g 2) • A := by
        have h1 : g 2 • z = -(g 0 • B + g 1 • A) := eq_neg_of_add_eq_zero_right hg
        calc z = (g 2)⁻¹ • (g 2 • z) := by rw [smul_smul, inv_mul_cancel₀ hw, one_smul]
          _ = (g 2)⁻¹ • -(g 0 • B + g 1 • A) := by rw [h1]
          _ = _ := by module
      set α := -(g 1) / g 2
      set β := -(g 0) / g 2
      have hBB : inner ℝ B B = (1 : ℝ) := Hb.inner_one hB
      have htz : Blind.tang B z = α • Blind.tang B A := by
        unfold Blind.tang
        rw [hzeq]
        simp only [inner_add_right, inner_smul_right, hBB]
        module
      have hx : Blind.tang B A ≠ 0 := by
        intro h0
        unfold Blind.tang at h0
        have := LinearIndependent.pair_iff.1 hAB 1 (-(inner ℝ B A))
          (by rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact h0)
        exact one_ne_zero this.1
      have hS : Blind.sang A B z = InnerProductGeometry.angle (Blind.tang B A) (α • Blind.tang B A) := by
        unfold Blind.sang; rw [htz]
      rcases lt_trichotomy α 0 with hα | hα | hα
      · rw [InnerProductGeometry.angle_smul_right_of_neg _ _ hα, InnerProductGeometry.angle_neg_right,
          InnerProductGeometry.angle_self hx, sub_zero] at hS
        rw [hS] at hang'; linarith [hb.2]
      · have := LinearIndependent.pair_iff.1 hbz (-β) 1
          (by rw [hzeq, hα, zero_smul, add_zero, one_smul, neg_smul, neg_add_cancel])
        exact one_ne_zero this.2
      · rw [InnerProductGeometry.angle_smul_right_of_pos _ _ hα, InnerProductGeometry.angle_self hx] at hS
        rw [hS] at hang'; linarith [hb.1]

theorem c38_equiv : c38 ↔ Blind.c38 := Iff.rfl

theorem c39_equiv : c39 ↔ Blind.c39 := Iff.rfl

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro h a b c d e z h1 h2 h3 h4 h5
    exact h a b c d e z h1 h2 h3 (by rw [arc_swap, arc_swap]; exact h4) h5
  · intro h a b c d e z h1 h2 h3 h4 h5
    exact h a b c d e z h1 h2 h3 (by rw [← arc_swap, ← arc_swap]; exact h4) h5

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro h a b c d e z h1 h2 h3 h4 h5
    exact h a b c d e z h1 h2 (by rw [arc_swap, arc_swap]; exact h3) h4 h5
  · intro h a b c d e z h1 h2 h3 h4 h5
    exact h a b c d e z h1 h2 (by rw [← arc_swap, ← arc_swap]; exact h3) h4 h5

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro h a b c habc
    obtain ⟨h1, h2, h3⟩ := h a b c habc
    have e := Hb.arc_comm a c
    change Hb.arc a c < Hb.arc a b + Hb.arc b c ∧ Hb.arc a b < Hb.arc b c + Hb.arc c a ∧
      Hb.arc b c < Hb.arc c a + Hb.arc a b
    exact ⟨h1, by linarith, by linarith⟩
  · intro h a b c habc
    obtain ⟨h1, h2, h3⟩ := h a b c habc
    change Hb.arc a b < Hb.arc b c + Hb.arc c a at h2
    change Hb.arc b c < Hb.arc c a + Hb.arc a b at h3
    have e := Hb.arc_comm a c
    exact ⟨h1, by linarith, by linarith⟩

theorem c43_equiv : c43 ↔ Blind.c43 := Iff.rfl

theorem c44_equiv : c44 ↔ Blind.c44 := Iff.rfl

theorem c45_equiv : c45 ↔ Blind.c45 := Iff.rfl

theorem c46_equiv : c46 ↔ Blind.c46 := Iff.rfl

theorem c47_equiv : c47 ↔ Blind.c47 := by
  unfold c47 Blind.c47
  simp only [ext_eq, gt_iff_lt]
  rfl

theorem c48_equiv : c48 ↔ Blind.c48 := by
  unfold c48 Blind.c48
  simp only [ext_eq, gt_iff_lt]
  rfl

theorem c49_equiv : c49 ↔ Blind.c49 := by
  unfold c49 Blind.c49
  simp only [ext_eq, gt_iff_lt]
  rfl

theorem c50_equiv : c50 ↔ Blind.c50 := Iff.rfl

/-! ### Equivalences added when settling the mismatches -/

private lemma diam_pair (c : Pt) {r : ℝ} (hr : 0 < r) : ∃ p q : Pt, dist p c = r ∧ dist q c = r ∧ Wbtw ℝ p c q := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := c) (r := r)).2 hr.le
  rw [Metric.mem_sphere] at hx
  refine ⟨x, c + (c - x), hx, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, ← dist_eq_norm, dist_comm, hx]
  · have : c = midpoint ℝ x (c + (c - x)) := by
      rw [midpoint_eq_smul_add, show x + (c + (c - x)) = (2 : ℝ) • c by rw [two_smul]; abel, smul_smul,
        invOf_eq_inv]
      norm_num
    conv => enter [3]; rw [this]
    exact wbtw_midpoint ℝ _ _

private lemma chord_len {p c q : Pt} {r : ℝ} (hp : dist p c = r) (hq : dist q c = r) (hw : Wbtw ℝ p c q) :
    dist p q = 2 * r := by
  rw [← hw.dist_add_dist, hp, dist_comm, hq]; ring

theorem c10_equiv : c10 ↔ Blind.c10 := by
  constructor
  · intro h c₁ c₂ r₁ r₂ h1 h2
    obtain ⟨hA, hB⟩ := h c₁ c₂ r₁ r₂ h1 h2
    refine ⟨fun hd => ?_, hB⟩
    obtain ⟨p₁, q₁, hp₁, hq₁, hw₁⟩ := diam_pair c₁ h1
    obtain ⟨p₂, q₂, hp₂, hq₂, hw₂⟩ := diam_pair c₂ h2
    rw [Metric.diam_sphere_eq c₁ h1.le, Metric.diam_sphere_eq c₂ h2.le] at hd
    exact hA p₁ q₁ p₂ q₂ hp₁ hq₁ hw₁ hp₂ hq₂ hw₂ (by rw [chord_len hp₁ hq₁ hw₁, chord_len hp₂ hq₂ hw₂, hd])
  · intro h c₁ c₂ r₁ r₂ h1 h2
    obtain ⟨hA, hB⟩ := h c₁ c₂ r₁ r₂ h1 h2
    refine ⟨fun p₁ q₁ p₂ q₂ hp₁ hq₁ hw₁ hp₂ hq₂ hw₂ he => hA ?_, hB⟩
    rw [Metric.diam_sphere_eq c₁ h1.le, Metric.diam_sphere_eq c₂ h2.le, ← chord_len hp₁ hq₁ hw₁,
      ← chord_len hp₂ hq₂ hw₂, he]

theorem c11_equiv : c11 ↔ Blind.c11 := Iff.rfl

theorem c16_equiv : c16 ↔ Blind.c16 := by
  constructor
  · intro h c₁ c₂ g r₁ r₂ h1 h2 hS hB
    have hg : g ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ := hS ▸ rfl
    exact h c₁ r₁ c₂ r₂ h1 h2 ⟨⟨g, hg.1, hg.2⟩, Set.disjoint_iff_inter_eq_empty.2 hB⟩ g hg.1 hg.2
  · rintro h z r₁ k r₂ h1 h2 ⟨-, hdisj⟩ g hg1 hg2
    refine h z k g r₁ r₂ h1 h2 ?_ (Set.disjoint_iff_inter_eq_empty.1 hdisj)
    have hge := Ha.touchOut_ge h1 h2 hdisj
    have hzk : z ≠ k := fun e => by rw [e, dist_self] at hge; linarith
    have key : ∀ x, dist x z = r₁ → dist x k = r₂ → x = AffineMap.lineMap z k (r₁ / dist z k) := by
      intro x hx1 hx2
      have htri : dist z k ≤ dist z x + dist x k := dist_triangle _ _ _
      have hW : Wbtw ℝ z x k := by
        apply dist_add_dist_eq_iff.1
        rw [dist_comm z x] at htri ⊢
        linarith
      rw [Ha.wbtw_eq_lineMap hW hzk, dist_comm, hx1]
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_sphere, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx2⟩
      rw [key x hx1 hx2, key g hg1 hg2]
    · rintro rfl
      exact ⟨hg1, hg2⟩

/-- For a line through a point `t` of the circle, touching (meeting, no point inside) is meeting the circle in `t`
alone. -/
private lemma touch_iff_single {o t : Pt} {r : ℝ} (hr : 0 < r) (l : AffineSubspace ℝ Pt) (htl : t ∈ l)
    (ht : dist t o = r) : Ha.TouchLine o r l ↔ (l : Set Pt) ∩ Metric.sphere o r = {t} := by
  constructor
  · intro hT
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxl, hx⟩
      have hperp := Ha.perp_of_touch hr hT htl ht hxl
      have h := Ha.ray_sq t o x 1
      rw [AffineMap.lineMap_apply_one, hperp, hx, ht] at h
      have : dist x t ^ 2 = 0 := by nlinarith
      exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    · rintro rfl
      exact ⟨htl, ht⟩
  · intro hS
    refine ⟨⟨t, htl, ht⟩, fun x hxl => ?_⟩
    have hperp : inner ℝ (x - t) (o - t) = 0 := by
      by_contra hk
      have hxt : x ≠ t := by rintro rfl; simp at hk
      have hD : 0 < dist x t ^ 2 := by have := dist_pos.2 hxt; positivity
      set k := inner ℝ (x - t) (o - t)
      set s := 2 * k / dist x t ^ 2
      have hs : s ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hk) hD.ne'
      have hmem : AffineMap.lineMap t x s ∈ (l : Set Pt) ∩ Metric.sphere o r := by
        refine ⟨AffineMap.lineMap_mem _ htl hxl, ?_⟩
        rw [Metric.mem_sphere]
        have h := Ha.ray_sq t o x s
        rw [ht] at h
        have e : 2 * s * k - s ^ 2 * dist x t ^ 2 = 0 := by
          simp only [s]; field_simp; ring
        refine (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 ?_
        linarith
      rw [hS, Set.mem_singleton_iff] at hmem
      have h0 := congrArg (fun y => dist y t) hmem
      simp only [dist_lineMap_left, dist_self, Real.norm_eq_abs] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact hs (abs_eq_zero.1 h)
      · exact hxt (dist_eq_zero.1 (by rw [dist_comm]; exact h))
    have h := Ha.ray_sq t o x 1
    rw [AffineMap.lineMap_apply_one, hperp, ht] at h
    refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
    nlinarith [sq_nonneg (dist x t)]

theorem c22_equiv : c22 ↔ Blind.c22 := by
  constructor
  · intro h o c r hr hc
    obtain ⟨hA, hB, hC, hD⟩ := h o r hr
    refine ⟨fun p hp q hqp ⟨x, hx⟩ => ?_, fun p q hp hqp hang => ?_, fun p hp => ⟨?_, ?_⟩⟩
    · have hxm : x ∈ (line[ℝ, p, q] : Set Pt) ∩ Metric.sphere o r := hx ▸ rfl
      exact hA p hp p q hqp.symm (left_mem_affineSpan_pair ℝ p q)
        ((touch_iff_single hr _ hxm.1 hxm.2).2 hx)
    · have hi : inner ℝ (q - p) (o - p) = 0 := by
        rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hang
        rw [real_inner_comm]; exact hang
      exact (touch_iff_single hr _ (left_mem_affineSpan_pair ℝ p q) hp).1 (hB p q hp hqp hi)
    · obtain ⟨t₁, t₂, hne, hc₁, hc₂, h1, h2, ht1, ht2⟩ := hC c p hc hp
      exact ⟨t₁, t₂, hne, hc₁, hc₂, (touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₁) h1).1 ht1,
        (touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₂) h2).1 ht2⟩
    · intro t₁ t₂ h1 h2 hs1 hs2
      exact hD p hp t₁ t₂ h1 h2 ((touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₁) h1).2 hs1)
        ((touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₂) h2).2 hs2)
  · intro h o r hr
    obtain ⟨c, hc⟩ := (NormedSpace.sphere_nonempty (x := o) (r := r)).2 hr.le
    rw [Metric.mem_sphere] at hc
    obtain ⟨hA, hB, hCD⟩ := h o c r hr hc
    refine ⟨fun p hp u v huv hpl hT => ?_, fun t q ht hqt hi => ?_, fun c' p hc' hp => ?_, ?_⟩
    · obtain ⟨⟨t, htl, ht⟩, -⟩ := id hT
      have hS := (touch_iff_single hr _ htl ht).1 hT
      have hpt : t ≠ p := fun e => by rw [e] at ht; linarith
      refine hA p hp t hpt ⟨t, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, hxo⟩
        have hle : line[ℝ, p, t] ≤ line[ℝ, u, v] := affineSpan_pair_le_of_mem_of_mem hpl htl
        have : x ∈ (line[ℝ, u, v] : Set Pt) ∩ Metric.sphere o r := ⟨hle hx, hxo⟩
        rw [hS] at this
        exact this
      · rintro rfl
        exact ⟨right_mem_affineSpan_pair ℝ p x, ht⟩
    · have hang : ∠ o t q = π / 2 := by
        rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
        rw [real_inner_comm]; exact hi
      exact (touch_iff_single hr _ (left_mem_affineSpan_pair ℝ t q) ht).2 (hB t q ht hqt hang)
    · obtain ⟨t₁, t₂, hne, hc₁, hc₂, hs1, hs2⟩ := (h o c' r hr hc').2.2 p hp |>.1
      have m1 : t₁ ∈ (line[ℝ, p, t₁] : Set Pt) ∩ Metric.sphere o r := by
        rw [hs1]; exact Set.mem_singleton _
      have m2 : t₂ ∈ (line[ℝ, p, t₂] : Set Pt) ∩ Metric.sphere o r := by
        rw [hs2]; exact Set.mem_singleton _
      exact ⟨t₁, t₂, hne, hc₁, hc₂, m1.2, m2.2,
        (touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₁) m1.2).2 hs1,
        (touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₂) m2.2).2 hs2⟩
    · intro p hp t₁ t₂ h1 h2 ht1 ht2
      exact (hCD p hp).2 t₁ t₂ h1 h2 ((touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₁) h1).1 ht1)
        ((touch_iff_single hr _ (right_mem_affineSpan_pair ℝ p t₂) h2).1 ht2)

theorem c27_equiv : c27 ↔ Blind.c27 := Iff.rfl

end OldestOpen.Fidelity.r4u06
