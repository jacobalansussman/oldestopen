import OldestOpen.Listed.r3u11a
import OldestOpen.Listed.r3u11b
import OldestOpen.Fidelity.r3u11Blind

/-!
# Fidelity check for unit r3u11 (Archimedes, *Sphere and Cylinder* I.33 – II.9, *Cattle Problem*, *Method*)

Equivalences `cNN_equiv : OldestOpen.Listed.r3u11.cNN ↔ OldestOpen.Listed.r3u11.Blind.cNN`. Each proof rewrites
one statement into the other: a segment cut at signed height `t` is the segment of half-angle `arccos (t / r)`,
an orthonormal frame `e₁ e₂ e₃` is the image of the standard basis under a linear isometry, ratios of finite
positive measures are moved between `ℝ≥0∞` and `ℝ`, and points on a line are matched with their distances.

Not proved here: c01 – c23, c27 – c29, c36, c40, c45, c48, c50 (same content, but the two sides build the
surfaces, solids, measures or parabolas differently, and matching them needs finiteness of `μH[2]` or set
identities not done here; c12 now also states that the perpendicular from the centre to the side equals the
radius, and c36 allows the prism on either side of the base); c49 differs (the main statement also asserts the
"since" clause that ΓΔ is drawn ordinatewise, which the blind side takes as the definition of Δ);
c35 has no blind statement.
-/

namespace OldestOpen.Listed.r3u11.Fid

open OldestOpen.Listed.r3u11 MeasureTheory Real
open OldestOpen.Euclid (Pt)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Shared lemmas -/

lemma mag_iff (μ : Measure E3) : Hb.Mag μ ↔ Blind.Mag μ := by
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a, by simpa [Measure.measure_univ_eq_zero] using b, c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, by simpa [Measure.measure_univ_eq_zero] using b, c⟩

lemma cos_bounds {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : -1 < cos θ ∧ cos θ < 1 :=
  ⟨by have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1; rwa [Real.cos_pi] at this,
   by have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0; rwa [Real.cos_zero] at this⟩

lemma cos_ne_zero' {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (h2 : θ ≠ π / 2) : cos θ ≠ 0 := by
  intro h
  apply h2
  apply Real.injOn_cos ⟨h0.le, h1.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [h, Real.cos_pi_div_two]

lemma arccos_param {r t : ℝ} (hr : 0 < r) (h1 : -r < t) (h2 : t < r) :
    0 < arccos (t / r) ∧ arccos (t / r) < π ∧ r * cos (arccos (t / r)) = t := by
  have a1 : -1 < t / r := by rw [lt_div_iff₀ hr]; linarith
  have a2 : t / r < 1 := by rw [div_lt_one hr]; exact h2
  refine ⟨Real.arccos_pos.2 a2, ?_, ?_⟩
  · exact lt_of_le_of_ne (Real.arccos_le_pi _) (fun h => by rw [Real.arccos_eq_pi] at h; linarith)
  · rw [Real.cos_arccos a1.le a2.le]; field_simp

lemma capB (O a : E3) (r θ : ℝ) : Blind.cap O a r θ = Hb.cap O r a (r * cos θ) := rfl
lemma segB (O a : E3) (r θ : ℝ) : Blind.seg O a r θ = Hb.seg O r a (r * cos θ) := rfl
lemma segH (O a : E3) (r θ : ℝ) : Blind.seg O a r θ = Ha.seg O a r (r * cos θ) := rfl

lemma ratio_ennreal {a b : ENNReal} {q : ℝ} (ha : a ≠ ⊤) (hb0 : b ≠ 0) (hb : b ≠ ⊤) (hq : 0 ≤ q) :
    a = ENNReal.ofReal q * b ↔ a.toReal / b.toReal = q := by
  have hbr : 0 < b.toReal := ENNReal.toReal_pos hb0 hb
  rw [div_eq_iff hbr.ne', ← ENNReal.toReal_ofReal hq, ← ENNReal.toReal_mul,
    ENNReal.toReal_eq_toReal_iff' ha (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb), ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

lemma join_eq (a : E3) (B : Set E3) : Hb.join a B = Blind.join a B := by
  ext x
  simp only [Hb.join, Blind.join, Set.mem_iUnion, segment_eq_image_lineMap, Set.mem_image,
    Set.mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨b, hb, τ, hτ, rfl⟩
    exact ⟨b, hb, τ, hτ, by rw [AffineMap.lineMap_apply_module]; module⟩
  · rintro ⟨b, hb, τ, hτ, rfl⟩
    exact ⟨b, hb, τ, hτ, by rw [AffineMap.lineMap_apply_module]; module⟩

lemma disc_eq (c u : E3) (r : ℝ) : Hb.disc c u r = Blind.disk c u r := by
  ext x; simp only [Hb.disc, Blind.disk, Set.mem_setOf_eq]; exact and_comm

lemma apex_ne (c u : E3) (h : ℝ) (hu : ‖u‖ = 1) (hh : 0 < h) : c + h • u ≠ c := by
  intro e
  have : ‖h • u‖ = 0 := by rw [show h • u = (c + h • u) - c by abel, e, sub_self, norm_zero]
  rw [norm_smul, hu, mul_one, Real.norm_eq_abs] at this
  exact hh.ne' (abs_eq_zero.1 this)

lemma cyl_eq (c u : E3) (r h : ℝ) (hu : ‖u‖ = 1) : Hb.cyl c u r h = Blind.cyl c u r h := by
  ext x
  simp only [Hb.cyl, Blind.cyl, Blind.disk, Set.mem_setOf_eq, Set.mem_Icc, dist_eq_norm]
  have key : ∀ t : ℝ, inner ℝ (x - t • u - c) u = inner ℝ (x - c) u - t := by
    intro t
    rw [show x - t • u - c = (x - c) - t • u by abel, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu]; ring
  have e : ∀ t : ℝ, x - t • u - c = x - c - t • u := fun t => by abel
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨inner ℝ (x - c) u, ⟨h0, h1⟩, ?_, ?_⟩
    · rwa [e]
    · rw [key]; ring
  · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩
    rw [key] at h3
    have ht : t = inner ℝ (x - c) u := by linarith
    subst ht
    exact ⟨h0, h1, by rwa [e] at h2⟩

/-- Coordinates in the frame of a linear isometry. -/
lemma coord_eq (O x : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (i : Fin 3) :
    Hb.coord O L x i = inner ℝ (x - O) (L (EuclideanSpace.single i 1)) := by
  have : inner ℝ (L (EuclideanSpace.single i 1)) (x - O) =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (L.symm (x - O)) := by
    rw [← L.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (L.symm (x - O)), L.apply_symm_apply]
  rw [real_inner_comm, this, EuclideanSpace.inner_single_left]
  simp [Hb.coord]

lemma onf_of_L (L : E3 ≃ₗᵢ[ℝ] E3) :
    Blind.ONF (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) (L (EuclideanSpace.single 2 1)) := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.comp_linearIsometryEquiv L
  have e : ∀ i, (L ∘ ⇑(EuclideanSpace.basisFun (Fin 3) ℝ)) i = L (EuclideanSpace.single i 1) := by
    intro i; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e]; exact h.1 0
  · rw [← e]; exact h.1 1
  · rw [← e]; exact h.1 2
  · rw [← e, ← e]; exact h.2 (show (0 : Fin 3) ≠ 1 by decide)
  · rw [← e, ← e]; exact h.2 (show (0 : Fin 3) ≠ 2 by decide)
  · rw [← e, ← e]; exact h.2 (show (1 : Fin 3) ≠ 2 by decide)

lemma L_of_onf (e₁ e₂ e₃ : E3) (h : Blind.ONF e₁ e₂ e₃) :
    ∃ L : E3 ≃ₗᵢ[ℝ] E3, L (EuclideanSpace.single 0 1) = e₁ ∧ L (EuclideanSpace.single 1 1) = e₂ ∧
      L (EuclideanSpace.single 2 1) = e₃ := by
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h
  have hon : Orthonormal ℝ ![e₁, e₂, e₃] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [real_inner_self_eq_norm_sq, h1, h2, h3, h12, h13, h23, real_inner_comm e₁ e₂,
        real_inner_comm e₁ e₃, real_inner_comm e₂ e₃]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![e₁, e₂, e₃]) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  refine ⟨(OrthonormalBasis.mk hon hsp).repr.symm, ?_, ?_, ?_⟩ <;>
    simp [OrthonormalBasis.coe_mk]

lemma cube_eq (O : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (r : ℝ) : Hb.cube O L r =
    {X | |inner ℝ (X - O) (L (EuclideanSpace.single 0 1))| ≤ r ∧
      |inner ℝ (X - O) (L (EuclideanSpace.single 1 1))| ≤ r ∧
      |inner ℝ (X - O) (L (EuclideanSpace.single 2 1))| ≤ r} := by
  ext X
  simp only [Hb.cube, Set.mem_setOf_eq, ← coord_eq]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i; fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Removing a magnitude: the two forms of the conclusion of *Method* lemma 2. -/
lemma ratio_iff (g G q : E3) (k : ℝ) (hk : 0 < k) (hne : G ≠ g) :
    (Sbtw ℝ g G q ∧ dist G q / dist g G = k) ↔ q = G + k • (G - g) := by
  constructor
  · rintro ⟨⟨⟨s, ⟨hs0, hs1⟩, hG⟩, -, hGq⟩, hr⟩
    have hGd : G = g + s • (q - g) := by rw [← hG, AffineMap.lineMap_apply_module]; module
    have hn : 0 < ‖q - g‖ := norm_pos_iff.2 (fun h0 => hne (by rw [hGd, h0, smul_zero, add_zero]))
    have hs0' : s ≠ 0 := by rintro rfl; apply hne; rw [hGd, zero_smul, add_zero]
    have hs1' : s ≠ 1 := by rintro rfl; apply hGq; rw [hGd, one_smul]; abel
    have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0')
    have e1 : dist g G = s * ‖q - g‖ := by
      rw [dist_eq_norm, hGd, show g - (g + s • (q - g)) = -(s • (q - g)) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hs0]
    have e2 : dist G q = (1 - s) * ‖q - g‖ := by
      rw [dist_eq_norm, hGd, show g + s • (q - g) - q = -((1 - s) • (q - g)) by module, norm_neg,
        norm_smul, Real.norm_of_nonneg (by linarith)]
    rw [e1, e2] at hr
    have hk' : (1 - s) * ‖q - g‖ / (s * ‖q - g‖) * s = 1 - s := by field_simp
    rw [← hr, hGd, add_sub_cancel_left, smul_smul, hk']
    module
  · intro hq
    have hGg : 0 < dist g G := dist_pos.2 (Ne.symm hne)
    have hk1 : k + 1 ≠ 0 := by linarith
    have hc : 1 / (k + 1) + 1 / (k + 1) * k = 1 := by field_simp; try ring
    refine ⟨⟨⟨1 / (k + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, ?_⟩, hne, ?_⟩, ?_⟩
    · rw [AffineMap.lineMap_apply_module, hq]
      calc (1 - 1 / (k + 1)) • g + (1 / (k + 1)) • (G + k • (G - g))
          = (1 - (1 / (k + 1) + 1 / (k + 1) * k)) • g + (1 / (k + 1) + 1 / (k + 1) * k) • G := by module
        _ = G := by rw [hc]; simp
    · intro h
      have : k • (G - g) = 0 := by
        have := congrArg (fun v => v - G) hq
        simp only [sub_self, add_sub_cancel_left] at this
        rw [← this, h, sub_self]
      rcases smul_eq_zero.1 this with h1 | h1
      · exact hk.ne' h1
      · exact hne (sub_eq_zero.1 h1)
    · have : dist G q = k * dist g G := by
        rw [hq, dist_eq_norm, dist_comm, dist_eq_norm,
          show G - (G + k • (G - g)) = -(k • (G - g)) by abel, norm_neg, norm_smul, Real.norm_of_nonneg hk.le]
      rw [this, mul_div_assoc, div_self hGg.ne', mul_one]

/-- The centre of gravity of a cone: the two forms of *Method* lemma 10. -/
lemma quarter_iff (V G c : E3) (hne : V ≠ c) :
    (Wbtw ℝ V G c ∧ dist V G = 3 * dist G c) ↔ G = V + (3 / 4 : ℝ) • (c - V) := by
  have hd : 0 < dist V c := dist_pos.2 hne
  have hl : ∀ s : ℝ, AffineMap.lineMap V c s = V + s • (c - V) := by
    intro s; rw [AffineMap.lineMap_apply_module]; module
  constructor
  · rintro ⟨⟨s, ⟨hs0, hs1⟩, hG⟩, hdist⟩
    rw [← hG, dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hs0, abs_of_nonneg (by linarith)] at hdist
    have h4 : (4 * s - 3) * dist V c = 0 := by linarith
    have hs : s = 3 / 4 := by rcases mul_eq_zero.1 h4 with h | h <;> linarith
    rw [← hG, hl, hs]
  · intro hG
    rw [← hl] at hG
    subst hG
    refine ⟨⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
    rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
    try ring

/-! ## Plane points on a line -/

lemma lm_xy (a b s : ℝ) : AffineMap.lineMap (Hb.xy a 0) (Hb.xy b 0) s = Hb.xy (a + s * (b - a)) 0 := by
  apply Hb.pt_ext <;> simp [AffineMap.lineMap_apply_module] <;> ring

lemma dist_xy (s t : ℝ) : dist (Hb.xy s 0) (Hb.xy t 0) = |s - t| := by
  rw [Hb.dist_eq2]; simp [Real.sqrt_sq_eq_abs]

/-! ## The equivalences -/

theorem c24_equiv : c24 ↔ Blind.c24 := by
  have hv : ∀ (O u : E3) (r d : ℝ), ‖u‖ = 1 → 0 < r → -r < d → d < r →
      volume (Ha.seg O u r d) ≠ 0 ∧ volume (Ha.seg O u r d) ≠ ⊤ := by
    intro O u r d hu hr h1 h2
    obtain ⟨p, q⟩ := Hb.seg_vol (c := O) (r := r) (u := u) (t := d) ⟨hu, hr, h1, h2⟩
    exact ⟨p.ne', q.ne⟩
  constructor
  · intro H O r k hr hk
    obtain ⟨u, d, hu, h1, h2, he⟩ := H O r k hr hk
    obtain ⟨p0, p1, p2⟩ := arccos_param hr h1 h2
    refine ⟨u, arccos (d / r), hu, p0, p1, ?_⟩
    rw [segH, segH, Real.cos_pi_sub, mul_neg, p2]
    have hb := hv O (-u) r (-d) (by rw [norm_neg, hu]) hr (by linarith) (by linarith)
    exact (ratio_ennreal (hv O u r d hu hr h1 h2).2 hb.1 hb.2 hk.le).1 he
  · intro H O r q hr hq
    obtain ⟨a, θ, ha, h0, h1, he⟩ := H O r q hr hq
    have hc := cos_bounds h0 h1
    have l1 : -r < r * cos θ := by nlinarith
    have l2 : r * cos θ < r := by nlinarith
    refine ⟨a, r * cos θ, ha, l1, l2, ?_⟩
    rw [segH, segH, Real.cos_pi_sub, mul_neg] at he
    have hb := hv O (-a) r (-(r * cos θ)) (by rw [norm_neg, ha]) hr (by linarith) (by linarith)
    exact (ratio_ennreal (hv O a r (r * cos θ) ha hr l1 l2).2 hb.1 hb.2 hq.le).2 he

theorem c25_equiv : c25 ↔ Blind.c25 := by
  constructor
  · rintro ⟨⟨L, θ, A, hL, hθ, hA, hno⟩, H⟩
    refine ⟨⟨Hb.xy 0 0, Hb.xy L 0, θ, A, ?_, hθ, hA, ?_⟩, ?_⟩
    · intro h; have := dist_xy 0 L; rw [h, dist_self] at this
      rw [zero_sub, abs_neg, abs_of_pos hL] at this; linarith
    · rintro ⟨X, hX, hr⟩
      apply hno
      have hDZ : dist (Hb.xy 0 0) (Hb.xy L 0) = L := by rw [dist_xy, zero_sub, abs_neg, abs_of_pos hL]
      have hs := hX.wbtw.dist_add_dist
      refine ⟨dist (Hb.xy 0 0) X, dist_pos.2 hX.ne_left.symm, ?_, ?_⟩
      · have := dist_pos.2 hX.ne_right; linarith
      · rw [show L - dist (Hb.xy 0 0) X = dist X (Hb.xy L 0) by linarith]; exact hr
    · intro D B Z Θ hDBZ hDB hBΘZ hΘZ hlt
      set b := dist B Z with hb_def
      have hb : 0 < b := dist_pos.2 hDBZ.ne_right
      have hθ : 0 < dist Z Θ := dist_pos.2 (Ne.symm hΘZ)
      have hθb : dist Z Θ < b := by rw [hb_def, dist_comm B Z]; exact hlt
      obtain ⟨x, hx0, hx1, hx⟩ := H b (dist Z Θ) hb hθ hθb
      have hs0 : 0 < x / (2 * b) := by positivity
      have hs1 : x / (2 * b) < 1 := by rw [div_lt_one (by linarith)]; exact hx1
      set X := AffineMap.lineMap D B (x / (2 * b)) with hX
      have hDXB : Sbtw ℝ D X B := sbtw_lineMap_iff.2 ⟨hDBZ.ne_left.symm, hs0, hs1⟩
      refine ⟨X, hDXB, ?_⟩
      have e1 : dist D X = x := by
        rw [hX, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos hs0, hDB]; field_simp
      have e2 : dist X B = 2 * b - x := by
        rw [hX, dist_lineMap_right, Real.norm_eq_abs, abs_of_pos (by linarith), hDB]; field_simp
      have hXBZ : Wbtw ℝ X B Z := hDBZ.wbtw.trans_left_right hDXB.wbtw
      have e3 : dist X Z = 3 * b - x := by rw [← hXBZ.dist_add_dist, e2]; ring
      rw [dist_comm B D, hDB, e1, e3]; exact hx.symm
  · rintro ⟨⟨D, Z, c, A, hDZ, hc, hA, hno⟩, H⟩
    refine ⟨⟨dist D Z, c, A, dist_pos.2 hDZ, hc, hA, ?_⟩, ?_⟩
    · rintro ⟨x, hx0, hx1, hx⟩
      apply hno
      have hL : 0 < dist D Z := dist_pos.2 hDZ
      have hs0 : 0 < x / dist D Z := by positivity
      have hs1 : x / dist D Z < 1 := by rw [div_lt_one hL]; exact hx1
      refine ⟨AffineMap.lineMap D Z (x / dist D Z), sbtw_lineMap_iff.2 ⟨hDZ, hs0, hs1⟩, ?_⟩
      rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0,
        abs_of_pos (by linarith)]
      have e1 : x / dist D Z * dist D Z = x := by field_simp
      have e2 : (1 - x / dist D Z) * dist D Z = dist D Z - x := by field_simp
      rw [e1, e2]; exact hx
    · intro b θ hb hθ hθb
      have hDBZ : Sbtw ℝ (Hb.xy 0 0) (Hb.xy (2 * b) 0) (Hb.xy (3 * b) 0) := by
        have : Hb.xy (2 * b) 0 = AffineMap.lineMap (Hb.xy 0 0) (Hb.xy (3 * b) 0) (2 / 3 : ℝ) := by
          rw [lm_xy]; congr 1; ring
        rw [this, sbtw_lineMap_iff]
        refine ⟨?_, by norm_num, by norm_num⟩
        intro h; have := dist_xy 0 (3 * b); rw [h, dist_self] at this
        rw [zero_sub, abs_neg, abs_of_pos (by linarith)] at this; linarith
      have hBΘZ : Wbtw ℝ (Hb.xy (2 * b) 0) (Hb.xy (3 * b - θ) 0) (Hb.xy (3 * b) 0) := by
        refine ⟨(b - θ) / b, ⟨div_nonneg (by linarith) hb.le, (div_le_one hb).2 (by linarith)⟩, ?_⟩
        rw [lm_xy]; congr 1; field_simp; ring
      have hΘZ : Hb.xy (3 * b - θ) 0 ≠ Hb.xy (3 * b) 0 := by
        intro h; have := dist_xy (3 * b - θ) (3 * b); rw [h, dist_self] at this
        rw [show 3 * b - θ - 3 * b = -θ by ring, abs_neg, abs_of_pos hθ] at this; linarith
      have hlt : dist (Hb.xy (3 * b) 0) (Hb.xy (3 * b - θ) 0) < dist (Hb.xy (3 * b) 0) (Hb.xy (2 * b) 0) := by
        rw [dist_xy, dist_xy, show 3 * b - (3 * b - θ) = θ by ring, show 3 * b - 2 * b = b by ring,
          abs_of_pos hθ, abs_of_pos hb]; exact hθb
      have hDB : dist (Hb.xy 0 0) (Hb.xy (2 * b) 0) = 2 * dist (Hb.xy (2 * b) 0) (Hb.xy (3 * b) 0) := by
        rw [dist_xy, dist_xy, show (0 : ℝ) - 2 * b = -(2 * b) by ring, show 2 * b - 3 * b = -b by ring,
          abs_neg, abs_neg, abs_of_pos hb, abs_of_pos (by linarith)]
      obtain ⟨X, hDXB, hr⟩ := H _ _ _ _ hDBZ hDB hBΘZ hΘZ hlt
      have dB : dist (Hb.xy 0 0) (Hb.xy (2 * b) 0) = 2 * b := by
        rw [dist_xy, show (0 : ℝ) - 2 * b = -(2 * b) by ring, abs_neg, abs_of_pos (by linarith)]
      have dZ : dist (Hb.xy (2 * b) 0) (Hb.xy (3 * b) 0) = b := by
        rw [dist_xy, show 2 * b - 3 * b = -b by ring, abs_neg, abs_of_pos hb]
      have dΘ : dist (Hb.xy (3 * b) 0) (Hb.xy (3 * b - θ) 0) = θ := by
        rw [dist_xy, show 3 * b - (3 * b - θ) = θ by ring, abs_of_pos hθ]
      have s1 := hDXB.wbtw.dist_add_dist
      have hXBZ : Wbtw ℝ X (Hb.xy (2 * b) 0) (Hb.xy (3 * b) 0) := hDBZ.wbtw.trans_left_right hDXB.wbtw
      have s2 := hXBZ.dist_add_dist
      have p0 := dist_pos.2 hDXB.ne_left.symm
      have p1 := dist_pos.2 hDXB.ne_right
      refine ⟨dist (Hb.xy 0 0) X, p0, by linarith, ?_⟩
      rw [dist_comm, dB, dΘ, show dist X (Hb.xy (3 * b) 0) = 3 * b - dist (Hb.xy 0 0) X by linarith] at hr
      exact hr.symm

theorem c26_equiv : c26 ↔ Blind.c26 := by
  constructor
  · intro h D B Z Θ h1 h2 h3; exact h D B Z Θ h1 (by rw [dist_comm]; exact h2) h3
  · intro h D B Z Θ h1 h2 h3; exact h D B Z Θ h1 (by rw [dist_comm]; exact h2) h3

theorem c30_equiv : c30 ↔ Blind.c30 := by
  constructor
  · intro H O a r θ ha hr h0 h1
    have hc := cos_bounds h0 (by linarith [Real.pi_pos])
    have hpos : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have := H O a r (r * cos θ) ha (mul_pos hr hpos) (by nlinarith)
    rw [segB, segB, capB, capB, Real.cos_pi_sub, mul_neg]
    exact this
  · intro H c u r t hu ht htr
    have hr : 0 < r := by linarith
    obtain ⟨p0, -, p2⟩ := arccos_param hr (by linarith) htr
    have hlt : arccos (t / r) < π / 2 := Real.arccos_lt_pi_div_two.2 (div_pos ht hr)
    have := H c u r (arccos (t / r)) hu hr p0 hlt
    rw [segB, segB, capB, capB, Real.cos_pi_sub, mul_neg, p2] at this
    exact this

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · intro H O a O' a' r θ r' ha ha' hr hr' h0 h1 h2 he
    have hc := cos_bounds h0 h1
    rw [capB, capB, Real.cos_pi_div_two, mul_zero] at he
    rw [segB, segB, Real.cos_pi_div_two, mul_zero]
    exact H O a O' a' r (r * cos θ) r' ⟨ha, hr, by nlinarith, by nlinarith⟩ ⟨ha', hr', by linarith, hr'⟩
      (mul_ne_zero hr.ne' (cos_ne_zero' h0 h1 h2)) he
  · rintro H c u c' u' r t r' ⟨hu, hr, h1, h2⟩ ⟨hu', hr', -, -⟩ ht he
    obtain ⟨p0, p1, p2⟩ := arccos_param hr h1 h2
    have := H c u c' u' r (arccos (t / r)) r' hu hu' hr hr' p0 p1
      (fun h => ht (by rw [← p2, h, Real.cos_pi_div_two, mul_zero]))
      (by rw [capB, capB, p2, Real.cos_pi_div_two, mul_zero]; exact he)
    rw [segB, segB, p2, Real.cos_pi_div_two, mul_zero] at this
    exact this

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · rintro ⟨W, B, D, Y, w, b, d, y, hW, hB, hD, hY, hw, hb, hd, hy, e1, e2, e3, e4, e5, e6, e7,
      ⟨n, -, hn⟩, ⟨m, hm, hm'⟩⟩
    exact ⟨W, B, Y, D, w, b, y, d, ⟨hW, hB, hY, hD, hw, hb, hy, hd, e1, e2, e3, e4, e5, e6, e7⟩,
      ⟨n, by rw [hn, sq]⟩, m, by omega, hm'⟩
  · rintro ⟨W, B, Y, D, w, b, y, d, ⟨hW, hB, hY, hD, hw, hb, hy, hd, e1, e2, e3, e4, e5, e6, e7⟩,
      ⟨s, hs⟩, t, ht, ht'⟩
    have hs0 : 0 < s := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hs; norm_num at hs; omega)
    exact ⟨W, B, D, Y, w, b, d, y, hW, hB, hD, hY, hw, hb, hd, hy, e1, e2, e3, e4, e5, e6, e7,
      ⟨s, hs0, by rw [hs, sq]⟩, ⟨t, by omega, ht'⟩⟩

theorem c33_equiv : c33 ↔ Blind.c33 := by
  constructor
  · intro H O e₁ e₂ e₃ s h hon hs hh
    obtain ⟨L, h1, h2, h3⟩ := L_of_onf e₁ e₂ e₃ hon
    have := H O L s h hs hh
    simp only [Hb.hoof, Hb.sqPrism, coord_eq, h1, h2, h3] at this
    exact this
  · intro H O L r h hr hh
    have := H O _ _ _ r h (onf_of_L L) hr hh
    simp only [Hb.hoof, Hb.sqPrism, coord_eq]
    exact this

theorem c34_equiv : c34 ↔ Blind.c34 := by
  constructor
  · intro H O e₁ e₂ e₃ s hon hs
    obtain ⟨L, h1, h2, h3⟩ := L_of_onf e₁ e₂ e₃ hon
    have := H O L s hs
    simp only [Hb.bicyl, cube_eq, coord_eq, h1, h2, h3] at this
    simp only [Set.inter_def, Set.mem_setOf_eq]
    exact this
  · intro H O L r hr
    have := H O _ _ _ r (onf_of_L L) hr
    simp only [Set.inter_def, Set.mem_setOf_eq] at this
    simp only [Hb.bicyl, cube_eq, coord_eq]
    exact this

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h μ₁ μ₂ h1 h2 h3; exact h μ₁ μ₂ ((mag_iff _).2 h1) ((mag_iff _).2 h2) h3
  · intro h μ₁ μ₂ h1 h2 h3; exact h μ₁ μ₂ ((mag_iff _).1 h1) ((mag_iff _).1 h2) h3

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h μ₁ μ₂ h1 h2 h3
    have h1' := (mag_iff _).2 h1
    have h2' := (mag_iff _).2 h2
    exact (ratio_iff _ _ _ _ (div_pos (Hb.wt_pos h1') (Hb.wt_pos h2')) h3).1 (h μ₁ μ₂ h1' h2' h3)
  · intro h ν ρ h1 h2 h3
    exact (ratio_iff _ _ _ _ (div_pos (Hb.wt_pos h1) (Hb.wt_pos h2)) h3).2
      (h ν ρ ((mag_iff _).1 h1) ((mag_iff _).1 h2) h3)

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · intro h n μ P Q hn hPQ hm hl
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · rw [Fin.sum_univ_one]; exact hl 0
    · exact h n μ P Q hn2 (fun i => (mag_iff _).2 (hm i)) hPQ hl
  · intro h n μ p q hn hm hpq hl
    exact h n μ p q (by omega) hpq (fun i => (mag_iff _).1 (hm i)) hl

theorem c41_equiv : c41 ↔ Blind.c41 := by
  constructor
  · intro h A B C hA; exact h A B C (affineIndependent_iff_not_collinear_set.1 hA)
  · intro h A B C hA; exact h A B C (affineIndependent_iff_not_collinear_set.2 hA)

lemma col_par (A B C D : Pt) (h : C = B + D - A) : Collinear ℝ {A, B, C} ↔ Collinear ℝ {A, B, D} := by
  rw [collinear_iff_of_mem (p₀ := A) (by simp), collinear_iff_of_mem (p₀ := A) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨rB, hB⟩ := hv B (by simp)
    obtain ⟨rC, hC⟩ := hv C (by simp)
    refine ⟨v, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [vadd_eq_add] at hB hC
    rcases hp with hp | hp | hp
    · exact ⟨0, by rw [hp]; simp⟩
    · exact ⟨rB, by rw [hp, vadd_eq_add]; exact hB⟩
    · refine ⟨rC - rB, ?_⟩
      rw [vadd_eq_add, hp, show D = C - B + A by rw [h]; abel, hC, hB, sub_smul]; abel
  · rintro ⟨v, hv⟩
    obtain ⟨rB, hB⟩ := hv B (by simp)
    obtain ⟨rD, hD⟩ := hv D (by simp)
    refine ⟨v, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rw [vadd_eq_add] at hB hD
    rcases hp with hp | hp | hp
    · exact ⟨0, by rw [hp]; simp⟩
    · exact ⟨rB, by rw [hp, vadd_eq_add]; exact hB⟩
    · refine ⟨rB + rD, ?_⟩
      rw [vadd_eq_add, hp, h, hD, hB, add_smul]; abel

theorem c42_equiv : c42 ↔ Blind.c42 := by
  constructor
  · intro h A B C D hA hp
    have hC : C = B + D - A := by rw [show C = C - B + B by abel, ← hp]; abel
    refine h A B C D ?_ (by rw [vsub_eq_sub, vsub_eq_sub, hC]; abel)
    rw [← col_par A B C D hC]; exact affineIndependent_iff_not_collinear_set.1 hA
  · intro h A B C D hA hp
    rw [vsub_eq_sub, vsub_eq_sub] at hp
    have hC : C = B + D - A := by rw [show C = C - D + D by abel, ← hp]; abel
    refine h A B C D ?_ (by rw [hC]; abel)
    rw [affineIndependent_iff_not_collinear_set, col_par A B C D hC]; exact hA

theorem c43_equiv : c43 ↔ Blind.c43 := ⟨fun h => h, fun h => h⟩

theorem c44_equiv : c44 ↔ Blind.c44 := by
  have hm : ∀ (c u : E3) (h : ℝ), midpoint ℝ c (c + h • u) = c + (h / 2) • u := by
    intro c u h; rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  constructor
  · intro H c m ρ h hm1 hρ hh
    have := H c m ρ h hm1 hρ hh
    rw [cyl_eq c m ρ h hm1, hm] at this
    exact this
  · intro H c u r h hu hr hh
    rw [cyl_eq c u r h hu, hm]
    exact H c u r h hu hr hh

theorem c46_equiv : c46 ↔ Blind.c46 := by
  constructor
  · intro H c m ρ h hm hρ hh
    have := H c m ρ h hm hρ hh
    rw [join_eq, disc_eq] at this
    unfold Blind.cone
    exact (quarter_iff _ _ _ (apex_ne c m h hm hh)).1 this
  · intro H c u r h hu hr hh
    have := H c u r h hu hr hh
    unfold Blind.cone at this
    rw [join_eq, disc_eq]
    exact (quarter_iff _ _ _ (apex_ne c u h hu hh)).2 this

theorem c47_equiv : c47 ↔ Blind.c47 := by
  constructor
  · intro H n a b c d I hn hI hpos hr hr2
    let A : ℕ → ℝ := fun k => if h : k < n then a ⟨k, h⟩ else 1
    let B : ℕ → ℝ := fun k => if h : k < n then b ⟨k, h⟩ else 1
    let C : ℕ → ℝ := fun k => if h : k < n then c ⟨k, h⟩ else 1
    let D : ℕ → ℝ := fun k => if h : k < n then d ⟨k, h⟩ else 1
    have hA : ∀ i : Fin n, A i = a i := fun i => by simp [A]
    have hB : ∀ i : Fin n, B i = b i := fun i => by simp [B]
    have hC : ∀ i : Fin n, C i = c i := fun i => by simp [C]
    have hD : ∀ i : Fin n, D i = d i := fun i => by simp [D]
    have key := H n A B C D (I.map Fin.valEmbedding) hn
      (fun i hi => by
        have := hpos ⟨i, hi⟩
        rw [← hA, ← hB] at this; exact ⟨this.1, this.2.1⟩)
      (fun k hk => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
        have := hpos j
        rw [← hC, ← hD] at this; exact ⟨this.2.2.1, this.2.2.2⟩)
      (hI.map) (fun k hk => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hk
        exact Finset.mem_range.2 j.isLt)
      (fun i hi => by
        have := hr ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
        rw [← hA, ← hA, ← hB, ← hB] at this; exact this)
      (fun k hk => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
        have := hr2 j hj
        rw [← hA, ← hB, ← hC, ← hD] at this; exact this)
    have sA : ∑ k ∈ Finset.range n, A k = ∑ i, a i := by
      rw [← Fin.sum_univ_eq_sum_range A n]; exact Finset.sum_congr rfl (fun i _ => hA i)
    have sB : ∑ k ∈ Finset.range n, B k = ∑ i, b i := by
      rw [← Fin.sum_univ_eq_sum_range B n]; exact Finset.sum_congr rfl (fun i _ => hB i)
    have sC : ∑ k ∈ I.map Fin.valEmbedding, C k = ∑ i ∈ I, c i := by
      simp only [Finset.sum_map, Fin.valEmbedding_apply]; exact Finset.sum_congr rfl (fun i _ => hC i)
    have sD : ∑ k ∈ I.map Fin.valEmbedding, D k = ∑ i ∈ I, d i := by
      simp only [Finset.sum_map, Fin.valEmbedding_apply]; exact Finset.sum_congr rfl (fun i _ => hD i)
    rw [sA, sB, sC, sD] at key
    exact key
  · intro H n A B C D S hn hAB hCD hS hSn hr hr2
    obtain ⟨I, hIdef⟩ : ∃ I : Finset (Fin n), I = Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ S) :=
      ⟨_, rfl⟩
    have memI : ∀ i : Fin n, i ∈ I ↔ (i : ℕ) ∈ S := by intro i; simp [hIdef]
    have hI : S = I.map Fin.valEmbedding := by
      ext k
      simp only [Finset.mem_map, Fin.valEmbedding_apply, memI]
      constructor
      · intro hk; exact ⟨⟨k, Finset.mem_range.1 (hSn hk)⟩, hk, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    have hne : I.Nonempty := by
      obtain ⟨k, hk⟩ := hS
      exact ⟨⟨k, Finset.mem_range.1 (hSn hk)⟩, (memI _).2 hk⟩
    have key := H n (fun i => A i) (fun i => B i) (fun i => if (i : ℕ) ∈ S then C i else 1)
      (fun i => if (i : ℕ) ∈ S then D i else 1) I hn hne
      (fun i => by
        refine ⟨(hAB i i.isLt).1, (hAB i i.isLt).2, ?_, ?_⟩
        · show 0 < (if (i : ℕ) ∈ S then C i else 1)
          split_ifs with h
          · exact (hCD _ h).1
          · norm_num
        · show 0 < (if (i : ℕ) ∈ S then D i else 1)
          split_ifs with h
          · exact (hCD _ h).2
          · norm_num)
      (fun i j hij => by
        show A i / A j = B i / B j
        rw [hij]; exact hr i (by have := j.isLt; omega))
      (fun i hi => by
        have hiS := (memI i).1 hi
        show A i / (if (i : ℕ) ∈ S then C i else 1) = B i / (if (i : ℕ) ∈ S then D i else 1)
        rw [if_pos hiS, if_pos hiS]; exact hr2 _ hiS)
    beta_reduce at key
    have sC : ∑ i ∈ I, (if (i : ℕ) ∈ S then C i else 1) = ∑ k ∈ S, C k := by
      rw [Finset.sum_congr rfl (fun i hi => if_pos ((memI i).1 hi))]
      conv_rhs => rw [hI]
      rw [Finset.sum_map]; rfl
    have sD : ∑ i ∈ I, (if (i : ℕ) ∈ S then D i else 1) = ∑ k ∈ S, D k := by
      rw [Finset.sum_congr rfl (fun i hi => if_pos ((memI i).1 hi))]
      conv_rhs => rw [hI]
      rw [Finset.sum_map]; rfl
    rw [Fin.sum_univ_eq_sum_range A n, Fin.sum_univ_eq_sum_range B n, sC, sD] at key
    exact key

end OldestOpen.Listed.r3u11.Fid
