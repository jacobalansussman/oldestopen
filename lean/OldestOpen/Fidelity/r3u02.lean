import OldestOpen.Listed.r3u02a
import OldestOpen.Listed.r3u02b
import OldestOpen.Fidelity.r3u02Blind

/-!
# Fidelity check for unit r3u02 (Euclid, *Elements* XI.20 – XIII.3)

Equivalences `cNN_equiv : OldestOpen.Listed.r3u02.cNN ↔ OldestOpen.Listed.r3u02.Blind.cNN`. Each proof rewrites
one statement into the other: three lines not in one surface (`Ha.NC`) are linearly independent vectors,
four points are affinely independent exactly when their differences from the first are, the parallelepiped
`Ha.ppd` and its base and height are the blind `par`, `face` and `height`, and the two definitions of similar
parallelepipeds agree.
-/

namespace OldestOpen.Listed.r3u02.Fid

open EuclideanGeometry OldestOpen.Euclid
open OldestOpen.Listed.r3u02

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Matching the notions -/

lemma nc_iff (x y z : E3) : Ha.NC x y z ↔ LinearIndependent ℝ ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    have := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    intro i; fin_cases i <;> simp [this]
  · intro h a b c habc
    have := h ![a, b, c] (by simpa [Fin.sum_univ_three] using habc)
    exact ⟨by simpa using this 0, by simpa using this 1, by simpa using this 2⟩

lemma ai4 (V A B C : E3) :
    AffineIndependent ℝ ![V, A, B, C] ↔ Ha.NC (A - V) (B - V) (C - V) := by
  rw [nc_iff, affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4),
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 4))]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> simp [finSuccAboveEquiv]

lemma ppd_eq (A u v w : E3) : Ha.ppd A u v w = Blind.par A u v w := by
  ext p
  simp only [Ha.ppd, Blind.par, Set.mem_vadd_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_parallelepiped_iff] at hy
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hy
    refine ⟨t 0, ⟨h0 0, h1 0⟩, t 1, ⟨h0 1, h1 1⟩, t 2, ⟨h0 2, h1 2⟩, ?_⟩
    simp [Fin.sum_univ_three, vadd_eq_add]
    abel
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    refine ⟨a • u + b • v + c • w, ?_, by rw [vadd_eq_add]; abel⟩
    rw [mem_parallelepiped_iff]
    refine ⟨![a, b, c], ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [ha.1, hb.1, hc.1]
    · intro i; fin_cases i <;> simp [ha.2, hb.2, hc.2]
    · simp [Fin.sum_univ_three]

lemma base_eq (A u v : E3) : Ha.base A u v = Blind.face A u v := by
  ext p
  simp only [Ha.base, Blind.face, Set.mem_vadd_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_parallelepiped_iff] at hy
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hy
    refine ⟨t 0, ⟨h0 0, h1 0⟩, t 1, ⟨h0 1, h1 1⟩, ?_⟩
    simp [Fin.sum_univ_two, vadd_eq_add]
    abel
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a • u + b • v, ?_, by rw [vadd_eq_add]; abel⟩
    rw [mem_parallelepiped_iff]
    refine ⟨![a, b], ⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp [ha.1, hb.1]
    · intro i; fin_cases i <;> simp [ha.2, hb.2]
    · simp [Fin.sum_univ_two]

lemma height_eq (A u v w : E3) : Ha.height A u v w = Blind.height u v w := by
  have hs : Ha.plane3 A (A + u) (A + v) = (fun x => A + x) '' (Submodule.span ℝ {u, v} : Set E3) := by
    ext x
    simp only [Ha.plane3, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, Submodule.mem_span_pair,
      add_sub_cancel_left]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨a • u + b • v, ⟨a, b, rfl⟩, by abel⟩
    · rintro ⟨y, ⟨a, b, rfl⟩, rfl⟩
      exact ⟨a, b, by abel⟩
  unfold Ha.height Blind.height
  rw [hs]
  exact Metric.infDist_image (IsometryEquiv.addLeft A).isometry

lemma sim_iff (u v w u' v' w' : E3) : Ha.SimPpd u v w u' v' w' ↔ Blind.SimilarPar u v w u' v' w' := by
  unfold Ha.SimPpd Blind.SimilarPar
  constructor <;> rintro ⟨k, hk, h1, h2, h3, a1, a2, a3⟩ <;> exact ⟨k, hk, h1, h2, h3, a1.symm, a2.symm, a3.symm⟩

lemma i3 (u v w : E3) : Blind.Indep3 u v w ↔ Ha.NC u v w := (nc_iff u v w).symm

lemma volsame (s : Set E3) : Blind.vol s = Ha.vol s := rfl
lemma areasame (s : Set E3) : Blind.ar2 s = Ha.sarea s := rfl

lemma par_swap (O u v w : E3) : Blind.par O u v w = Blind.par O v u w := by
  ext p
  simp only [Blind.par, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨a, ha, b, hb, c, hc, rfl⟩ <;> exact ⟨b, hb, a, ha, c, hc, by abel⟩

lemma constr_trans {S T : Set Pt} (hT : ∀ p ∈ T, Constructible S p) {q : Pt} (h : Constructible T q) :
    Constructible S q := by
  induction h with
  | base hp => exact hT _ hp
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

/-! ## The equivalences -/

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h V A B C hai
    obtain ⟨h1, h2, h3⟩ := h V A B C ((ai4 _ _ _ _).1 hai)
    have e1 := angle_comm C V A
    have e2 := angle_comm B V A
    have e3 := angle_comm C V B
    exact ⟨h1, by linarith, by linarith⟩
  · intro h D A B C hnc
    obtain ⟨h1, h2, h3⟩ := h D A B C ((ai4 _ _ _ _).2 hnc)
    have e1 := angle_comm C D A
    have e2 := angle_comm B D A
    have e3 := angle_comm C D B
    exact ⟨h1, by linarith, by linarith⟩

theorem c04_equiv : c04 ↔ Blind.c04 := by
  constructor
  · intro h α β γ a0 a1 b0 b1 g0 g1 t1 t2 t3 t4
    obtain ⟨D, A, B, C, hn, e1, e2, e3⟩ := h α β γ a0 a1 b0 b1 g0 g1 (by linarith) (by linarith)
      (by linarith) t4
    exact ⟨D, A, B, C, (ai4 _ _ _ _).2 hn, e1, e2, by rw [angle_comm]; exact e3⟩
  · intro h α β γ a0 a1 b0 b1 g0 g1 t1 t2 t3 t4
    obtain ⟨D, A, B, C, hn, e1, e2, e3⟩ := h α β γ a0 a1 b0 b1 g0 g1 (by linarith) (by linarith)
      (by linarith) t4
    exact ⟨D, A, B, C, (ai4 _ _ _ _).1 hn, e1, e2, by rw [angle_comm]; exact e3⟩

theorem c05_equiv : c05 ↔ Blind.c05 := by
  constructor
  · intro h A B L X hLX hlt
    exact h {A, B, L, X} A B L X (.base (by simp)) (.base (by simp)) (.base (by simp)) (.base (by simp))
      hLX hlt
  · intro h S A B L X hA hB hL hX hLX hlt
    obtain ⟨R, hR, hd⟩ := h A B L X hLX hlt
    refine ⟨R, constr_trans ?_ hR, hd⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption

theorem c07_equiv : c07 ↔ Blind.c07 := by
  unfold c07 Blind.c07
  simp only [ppd_eq, base_eq, i3, volsame, areasame]
  constructor <;> intro h O u v w t h1 h2 h3 <;> exact (h O u v w t h1 h2 h3).symm

theorem c08_equiv : c08 ↔ Blind.c08 := by
  constructor
  · intro h A B V P Q R hAB hai
    obtain ⟨K, L, hn, h1, h2, h3⟩ := h A B V P Q R hAB ((ai4 _ _ _ _).1 hai)
    refine ⟨K, L, (ai4 _ _ _ _).2 hn, h1, h3, ?_⟩
    rw [angle_comm L A B, angle_comm R V P]; exact h2
  · intro h A B D E F C hAB hn
    obtain ⟨K, L, hai, h1, h2, h3⟩ := h A B D E F C hAB ((ai4 _ _ _ _).2 hn)
    refine ⟨K, L, (ai4 _ _ _ _).1 hai, h1, ?_, h2⟩
    rw [angle_comm B A L, angle_comm E D C]; exact h3

theorem c09_equiv : c09 ↔ Blind.c09 := by
  unfold c09 Blind.c09
  simp only [i3, sim_iff]
  constructor
  · intro h A B O u v w hAB hi
    exact h A B u v w hAB hi
  · intro h A B u v w hAB hi
    exact h A B A u v w hAB hi

theorem c11_equiv : c11 ↔ Blind.c11 := by
  unfold c11 Blind.c11
  simp only [ppd_eq, i3, volsame]
  constructor
  · intro h O u v w w' hi _ _ ⟨t, ht⟩
    rcases ht with rfl | rfl
    · exact h O u v w t hi
    · rw [par_swap O u v w, par_swap O u v (w + t • v)]
      exact h O v u w t hi.swap12
  · intro h A u v w s hi
    refine h A u v w (w + s • u) hi ?_ ?_ ⟨s, Or.inl rfl⟩
    · intro a b c habc
      obtain ⟨h1, h2, h3⟩ := hi (a + c * s) b c (by rw [← habc]; module)
      refine ⟨?_, h2, h3⟩
      rw [h3] at h1; simpa using h1
    · unfold Blind.height
      have hm : s • u ∈ Submodule.span ℝ {u, v} :=
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      have himg : (fun x => x + s • u) '' (Submodule.span ℝ {u, v} : Set E3) =
          (Submodule.span ℝ {u, v} : Set E3) := by
        ext y
        simp only [Set.mem_image, SetLike.mem_coe]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact Submodule.add_mem _ hx hm
        · intro hy; exact ⟨y - s • u, Submodule.sub_mem _ hy hm, by abel⟩
      conv_rhs => rw [← himg]
      exact (Metric.infDist_image (IsometryEquiv.addRight (s • u)).isometry).symm

theorem c13_equiv : c13 ↔ Blind.c13 := by
  unfold c13 Blind.c13
  simp only [ppd_eq, base_eq, height_eq, i3, volsame, areasame]

theorem c14_equiv : c14 ↔ Blind.c14 := by
  unfold c14 Blind.c14
  simp only [ppd_eq, base_eq, height_eq, i3, volsame, areasame]

theorem c15_equiv : c15 ↔ Blind.c15 := by
  unfold c15 Blind.c15
  simp only [ppd_eq, i3, volsame, sim_iff]

theorem c16_equiv : c16 ↔ Blind.c16 := by
  unfold c16 Blind.c16
  simp only [ppd_eq, i3, volsame, sim_iff]
  constructor
  · intro h a b c d O u v w O' u' v' w' ha hb hc hd h1 h2 hi hi' hu hu' hs
    exact (h a b c d ha hb hc hd h1 h2 O u v w O' u' v' w' hi hi' hs hu hu').2
  · intro h a b c d ha hb hc hd h1 h2 O u v w O' u' v' w' hi hi' hs hu hu'
    refine ⟨?_, h a b c d O u v w O' u' v' w' ha hb hc hd h1 h2 hi hi' hu hu' hs⟩
    rw [show a / d = a / b * (b / c) * (c / d) by field_simp, ← h2, ← h1]
    ring

theorem c17_equiv : c17 ↔ Blind.c17 := by
  unfold c17 Blind.c17
  simp only [ppd_eq, base_eq, height_eq, i3, volsame, areasame]

theorem c20_equiv : c20 ↔ Blind.c20 := by
  unfold c20 Blind.c20
  simp only [ppd_eq, i3, volsame]
  constructor
  · intro h O u v w O' u' v' w' hi hi' hr h1 h2 h3 a1 a2 a3
    exact h O u v w O' u' v' w' hi hi' hr h1 h2 h3 a1.symm a2.symm a3.symm
  · intro h O u v w O' u' v' w' hi hi' hr h1 h2 h3 a1 a2 a3
    exact h O u v w O' u' v' w' hi hi' hr h1 h2 h3 a1.symm a2.symm a3.symm

theorem c21_equiv : c21 ↔ Blind.c21 := by
  unfold c21 Blind.c21
  simp only [ppd_eq, i3, volsame, sim_iff]

theorem c25_equiv : c25 ↔ Blind.c25 := Iff.rfl

theorem c26_equiv : c26 ↔ Blind.c26 := by
  have hB : ∀ (c : Pt) (r : ℝ), 0 ≤ r →
      area (Metric.closedBall c r) = r ^ 2 * area (Metric.ball (0 : Pt) 1) := by
    intro c r hr
    unfold area
    rw [MeasureTheory.Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hpos : 0 < area (Metric.ball (0 : Pt) 1) := by
    unfold area
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' MeasureTheory.measure_ball_lt_top.ne
  have hset : ∀ x : ℝ, 0 ≤ x →
      area (Metric.closedBall (0 : Pt) (Real.sqrt (x / area (Metric.ball (0 : Pt) 1)))) = x := by
    intro x hx
    rw [hB _ _ (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hx hpos.le)]
    field_simp
  have hnn : ∀ s : Set Pt, 0 ≤ area s := fun s => ENNReal.toReal_nonneg
  constructor
  · intro h c c' r r' S hr hr' hS
    have hS0 : 0 ≤ S := le_trans (hnn _) hS.le
    obtain ⟨T, hT1, hT2⟩ := h (Metric.closedBall 0 (Real.sqrt (S / area (Metric.ball (0 : Pt) 1)))) c c' r r'
      hr hr' (by rw [hset S hS0]; exact hS)
    rw [hset S hS0] at hT2
    refine ⟨area T, ?_, hT1, hT2⟩
    rcases (hnn T).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      rw [← h0, div_zero] at hT2
      have hc : 0 < area (Metric.closedBall c r) := by rw [hB c r hr.le]; positivity
      have hc' : 0 < area (Metric.closedBall c' r') := by rw [hB c' r' hr'.le]; positivity
      have : 0 < S / area (Metric.closedBall c r) := div_pos (by linarith) hc
      linarith
  · intro h S a e r₁ r₂ h₁ h₂ hS
    obtain ⟨T, hT0, hT1, hT2⟩ := h a e r₁ r₂ (area S) h₁ h₂ hS
    refine ⟨Metric.closedBall 0 (Real.sqrt (T / area (Metric.ball (0 : Pt) 1))), ?_, ?_⟩ <;>
      rw [hset T hT0.le]
    · exact hT1
    · exact hT2

theorem c30_equiv : c30 ↔ Blind.c30 := Iff.rfl

theorem c34_equiv : c34 ↔ Blind.c34 := Iff.rfl

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h v w hv hw
    exact ⟨(h v w hv hw).1, (h v w hv hw).2⟩
  · intro h v w hv hw
    exact ⟨(h v w hv hw).1, (h v w hv hw).2⟩

theorem c46_equiv : c46 ↔ Blind.c46 := Iff.rfl

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · rintro h a b ⟨hb, hba, he⟩
    exact h (a + b) a b ⟨hb, hba, rfl, he⟩
  · rintro h w g l ⟨hl, hlg, rfl, he⟩
    exact h g l ⟨hl, hlg, he⟩

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · rintro h L s g hs hsL hL ⟨hl, hlg, he⟩
    have := h s (L - s) hs (by linarith) (by rw [show s + (L - s) = L by ring]; exact hL) g (2 * s - g)
      ⟨hl, hlg, by ring, by rw [show g + (2 * s - g) = 2 * s by ring] at he; exact he⟩
    exact this
  · rintro h a b ha hb hab g l ⟨hl, hlg, hw, he⟩
    have hl' : l = 2 * a - g := by linarith
    subst hl'
    have := h (a + b) a g ha (by linarith) hab
      ⟨hl, hlg, by rw [show g + (2 * a - g) = 2 * a by ring]; exact he⟩
    linarith

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h L s hs hsL hL
    have := h s (L - s) hs (by linarith) (by rw [show s + (L - s) = L by ring]; exact hL)
    linarith
  · intro h a b ha hb hab
    have := h (a + b) a ha (by linarith) hab
    linarith

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · rintro h a b ⟨hb, hba, he⟩
    exact h (a + b) a b ⟨hb, hba, rfl, he⟩
  · rintro h w g l ⟨hl, hlg, rfl, he⟩
    exact h g l ⟨hl, hlg, he⟩

theorem c03_equiv : c03 ↔ Blind.c03 := Iff.rfl

theorem c12_equiv : c12 ↔ Blind.c12 := by
  unfold c12 Blind.c12
  simp only [ppd_eq, height_eq, i3, volsame]

theorem c27_equiv : c27 ↔ Blind.c27 := Iff.rfl

theorem c32_equiv : c32 ↔ Blind.c32 := Iff.rfl

theorem c44_equiv : c44 ↔ Blind.c44 := Iff.rfl

/-! ## Cones and cylinders: apex/centre form versus centre, unit axis, height -/

section cc

private lemma cc_dst {c n : E3} {h : ℝ} (hn : ‖n‖ = 1) (hh : 0 ≤ h) : dist (c + h • n) c = h := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_of_nonneg hh]

private lemma cc_dst' {c n : E3} {h : ℝ} (hn : ‖n‖ = 1) (hh : 0 ≤ h) : dist c (c + h • n) = h := by
  rw [dist_comm]; exact cc_dst hn hh

private lemma cc_ne {c n : E3} {h : ℝ} (hn : ‖n‖ = 1) (hh : 0 < h) : c + h • n ≠ c := by
  intro e; have := cc_dst (c := c) hn hh.le; rw [e, dist_self] at this; linarith

private lemma cc_decomp (v o : E3) (hv : v ≠ o) :
    ∃ (n : E3) (h : ℝ), ‖n‖ = 1 ∧ 0 < h ∧ v = o + h • n := by
  have h0 : ‖v - o‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hv)
  refine ⟨‖v - o‖⁻¹ • (v - o), ‖v - o‖, ?_, norm_pos_iff.2 (sub_ne_zero.2 hv), ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]; abel

private lemma cc_disc (c n : E3) (r h : ℝ) (hh : 0 < h) : Hb.disc c (h • n) r = Blind.disk c n r := by
  ext q
  simp only [Hb.disc, Blind.disk, Set.mem_setOf_eq, inner_smul_right, mul_eq_zero, hh.ne', false_or]

private lemma cc_cone (c n : E3) (r h : ℝ) (hh : 0 < h) (hr : 0 ≤ r) :
    Hb.cone (c + h • n) c r = Blind.cone c n r h := by
  have hconv : Convex ℝ (Blind.disk c n r) := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · have e : a • x + b • y - c = a • (x - c) + b • (y - c) := by
        calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
          _ = _ := by module
      rw [e, inner_add_left, inner_smul_left, inner_smul_left, hx.1, hy.1]; simp
    · exact (convex_closedBall c r) hx.2 hy.2 ha hb hab
  unfold Hb.cone Blind.cone Blind.pyramid
  rw [add_sub_cancel_left, cc_disc c n r h hh,
    convexHull_insert ⟨c, by simp [Blind.disk, hr]⟩, hconv.convexHull_eq, convexJoin_singleton_left]

private lemma cc_cyl (c n : E3) (r h : ℝ) (hh : 0 < h) : Hb.cyl c (c + h • n) r = Blind.cyl c n r h := by
  ext p
  simp only [Hb.cyl, Blind.cyl, Blind.disk, Set.mem_setOf_eq, add_sub_cancel_left, Set.mem_Icc]
  constructor
  · rintro ⟨x, s, hx, hxr, ⟨hs0, hs1⟩, rfl⟩
    refine ⟨c + x, ⟨?_, ?_⟩, s * h, ⟨by positivity, by nlinarith⟩, ?_⟩
    · rw [add_sub_cancel_left]; rw [inner_smul_right] at hx
      exact (mul_eq_zero.1 hx).resolve_left hh.ne'
    · rw [dist_eq_norm, add_sub_cancel_left]; exact hxr
    · rw [mul_smul]
  · rintro ⟨x, ⟨hx, hxr⟩, t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨x - c, t / h, ?_, ?_, ⟨by positivity, (div_le_one hh).2 ht1⟩, ?_⟩
    · rw [inner_smul_right, hx, mul_zero]
    · rwa [← dist_eq_norm]
    · rw [smul_smul, div_mul_cancel₀ _ hh.ne']; abel

end cc

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · rintro ⟨hc, hy⟩ c n c' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ rfl
    have e1 := hc (c + h • n) c (c' + h • n') c' r r' (cc_ne hn hh) (cc_ne hn' hh) hr hr'
      (by rw [cc_dst hn hh.le, cc_dst hn' hh.le])
    have e2 := hy c (c + h • n) c' (c' + h • n') r r' (cc_ne hn hh).symm (cc_ne hn' hh).symm hr hr'
      (by rw [cc_dst' hn hh.le, cc_dst' hn' hh.le])
    simp only [add_sub_cancel_left] at e1 e2
    rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh hr'.le, cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh] at e1
    rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh, cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh] at e2
    exact ⟨e1, e2⟩
  · intro hb
    refine ⟨?_, ?_⟩
    · intro v o v' o' r r' hv hv' hr hr' hd
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp v o hv
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp v' o' hv'
      rw [cc_dst hn hh.le, cc_dst hn' hh'.le] at hd
      simp only [add_sub_cancel_left]
      rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh' hr'.le, cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh']
      exact (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ hd).1
    · intro o p o' p' r r' hp hp' hr hr' hd
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp p o (Ne.symm hp)
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp p' o' (Ne.symm hp')
      rw [cc_dst' hn hh.le, cc_dst' hn' hh'.le] at hd
      simp only [add_sub_cancel_left]
      rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh', cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh']
      exact (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ hd).2

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · rintro ⟨hc, hy⟩ c n c' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ hd
    have e1 := hc (c + h • n) c (c' + h' • n') c' r r' (cc_ne hn hh) (cc_ne hn' hh') hr hr'
      (by rw [cc_dst hn hh.le, cc_dst hn' hh'.le, hd])
    have e2 := hy c (c + h • n) c' (c' + h' • n') r r' (cc_ne hn hh).symm (cc_ne hn' hh').symm hr hr'
      (by rw [cc_dst' hn hh.le, cc_dst' hn' hh'.le, hd])
    rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh' hr'.le] at e1
    rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh'] at e2
    exact ⟨e1, e2⟩
  · intro hb
    refine ⟨?_, ?_⟩
    · intro v o v' o' r r' hv hv' hr hr' hd
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp v o hv
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp v' o' hv'
      rw [cc_dst hn hh.le, cc_dst hn' hh'.le] at hd
      rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh' hr'.le]
      exact (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ hd).1
    · intro o p o' p' r r' hp hp' hr hr' hd
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp p o (Ne.symm hp)
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp p' o' (Ne.symm hp')
      rw [cc_dst' hn hh.le, cc_dst' hn' hh'.le] at hd
      rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh']
      exact (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ hd).2

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · rintro ⟨hc, hy⟩ c n c' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ ha
    have e1 := hc (c + h • n) c (c' + h' • n') c' r r' (cc_ne hn hh) (cc_ne hn' hh') hr hr'
      (by simp only [add_sub_cancel_left]; rw [cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh']; exact ha)
    have e2 := hy c (c + h • n) c' (c' + h' • n') r r' (cc_ne hn hh).symm (cc_ne hn' hh').symm hr hr'
      (by simp only [add_sub_cancel_left]; rw [cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh']; exact ha)
    rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh' hr'.le, cc_dst hn hh.le, cc_dst hn' hh'.le] at e1
    rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh', cc_dst' hn hh.le, cc_dst' hn' hh'.le] at e2
    exact ⟨e1, e2⟩
  · intro hb
    refine ⟨?_, ?_⟩
    · intro v o v' o' r r' hv hv' hr hr' ha
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp v o hv
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp v' o' hv'
      simp only [add_sub_cancel_left] at ha
      rw [cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh'] at ha
      rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh' hr'.le, cc_dst hn hh.le, cc_dst hn' hh'.le]
      exact (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ ha).1
    · intro o p o' p' r r' hp hp' hr hr' ha
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp p o (Ne.symm hp)
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp p' o' (Ne.symm hp')
      simp only [add_sub_cancel_left] at ha
      rw [cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh'] at ha
      rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh', cc_dst' hn hh.le, cc_dst' hn' hh'.le]
      exact (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩ ha).2

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · rintro ⟨hc, hy⟩ c n c' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩
    have e1 := hc (c + h • n) c (c' + h' • n') c' r r' (cc_ne hn hh) (cc_ne hn' hh') hr hr'
    have e2 := hy c (c + h • n) c' (c' + h' • n') r r' (cc_ne hn hh).symm (cc_ne hn' hh').symm hr hr'
    simp only [add_sub_cancel_left] at e1 e2
    rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh' hr'.le, cc_dst hn hh.le, cc_dst hn' hh'.le,
      cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh'] at e1
    rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh', cc_dst' hn hh.le, cc_dst' hn' hh'.le,
      cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh'] at e2
    exact ⟨⟨e1.1, e1.2⟩, ⟨e2.1, e2.2⟩⟩
  · intro hb
    refine ⟨?_, ?_⟩
    · intro v o v' o' r r' hv hv' hr hr'
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp v o hv
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp v' o' hv'
      simp only [add_sub_cancel_left]
      rw [cc_cone _ _ _ _ hh hr.le, cc_cone _ _ _ _ hh' hr'.le, cc_dst hn hh.le, cc_dst hn' hh'.le,
        cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh']
      have := (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩).1
      exact ⟨this.1, this.2⟩
    · intro o p o' p' r r' hp hp' hr hr'
      obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp p o (Ne.symm hp)
      obtain ⟨n', h', hn', hh', rfl⟩ := cc_decomp p' o' (Ne.symm hp')
      simp only [add_sub_cancel_left]
      rw [cc_cyl _ _ _ _ hh, cc_cyl _ _ _ _ hh', cc_dst' hn hh.le, cc_dst' hn' hh'.le,
        cc_disc _ _ _ _ hh, cc_disc _ _ _ _ hh']
      have := (hb o n o' n' r h r' h' ⟨hn, hr, hh⟩ ⟨hn', hr', hh'⟩).2
      exact ⟨this.1, this.2⟩

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro hm c n r h t ⟨hn, hr, hh⟩ ht0 hth
    have ehm : c + h • n = (c + t • n) + (h - t) • n := by module
    have hs : Sbtw ℝ c (c + t • n) (c + h • n) := by
      refine ⟨⟨t / h, ⟨by positivity, (div_le_one hh).2 hth.le⟩, ?_⟩, cc_ne hn ht0, ?_⟩
      · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
          div_mul_cancel₀ _ hh.ne']; abel
      · intro e
        have := congrArg (dist c) e
        rw [cc_dst' hn ht0.le, cc_dst' hn hh.le] at this; linarith
    have e := hm c (c + h • n) (c + t • n) r hr hs
    rw [ehm, cc_cyl _ _ _ _ ht0, cc_cyl _ _ _ _ (by linarith), cc_dst' hn ht0.le,
      cc_dst' hn (by linarith)] at e
    exact e
  · intro hb o o' m r hr hs
    have hoo : o' ≠ o := hs.left_ne_right.symm
    obtain ⟨n, h, hn, hh, rfl⟩ := cc_decomp o' o hoo
    obtain ⟨⟨l, ⟨hl0, hl1⟩, hlm⟩, hmo, hmo'⟩ := hs
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul] at hlm
    subst hlm
    have hl0' : l ≠ 0 := by rintro rfl; apply hmo; simp
    have hl1' : l ≠ 1 := by rintro rfl; apply hmo'; simp; abel
    have ht0 : 0 < l * h := mul_pos (lt_of_le_of_ne hl0 (Ne.symm hl0')) hh
    have hth : l * h < h := by
      have : l < 1 := lt_of_le_of_ne hl1 hl1'
      nlinarith
    have em : (l * h) • n + o = o + (l * h) • n := add_comm _ _
    have ehm : o + h • n = (o + (l * h) • n) + (h - l * h) • n := by module
    rw [em, ehm, cc_cyl _ _ _ _ ht0, cc_cyl _ _ _ _ (by linarith), cc_dst' hn ht0.le,
      cc_dst' hn (by linarith)]
    exact hb o n r h (l * h) ⟨hn, hr, hh⟩ ht0 hth

end OldestOpen.Listed.r3u02.Fid
