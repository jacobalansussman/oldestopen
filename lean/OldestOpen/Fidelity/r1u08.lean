import OldestOpen.Listed.r1u08a
import OldestOpen.Listed.r1u08b
import OldestOpen.Fidelity.r1u08Blind

/-!
# Fidelity check, unit r1u08

Equivalences between the main statements (`OldestOpen.Listed.r1u08`) and the blind statements
(`OldestOpen.Listed.r1u08.Blind`). Left out because the contents differ: c24, c44 (main states
more of the source's steps), c41 (blind also allows equal squares; the source says "different"),
c50 (main reads "third-maker" in the sense of 1.11). c22, c31, c33, c43, c45, c46 were rewritten in
the main file to the faithful statement, which is the blind one.
-/

namespace OldestOpen.Listed.r1u08

open EuclideanGeometry Real OldestOpen.Euclid Filter Topology MeasureTheory Set

/-! ## Helpers -/

private lemma fq_ang (A B C : Pt) : ∠ A B C = π / 2 ↔ inner ℝ (A - B) (C - B) = 0 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  rfl

/-- In the parallelogram `a b (b + d - a) d` with a right angle at `a`, the angle at `b` is right. -/
private lemma fq_ang_b (a b d : Pt) (h : inner ℝ (b - a) (d - a) = 0) :
    ∠ a b (b + d - a) = π / 2 := by
  rw [fq_ang, show b + d - a - b = d - a by abel, show a - b = -(b - a) by abel, inner_neg_left, h,
    neg_zero]

private lemma fq_dist_b (a b d : Pt) : dist b (b + d - a) = dist a d := by
  rw [dist_eq_norm, dist_eq_norm, show b - (b + d - a) = -(d - a) by abel, norm_neg, norm_sub_rev]

/-- From a right angle at `B`, the parallelogram `A B C (A + C - B)` has a right angle at `A`. -/
private lemma fq_inner_A (A B C : Pt) (h : ∠ A B C = π / 2) :
    inner ℝ (B - A) (A + C - B - A) = 0 := by
  rw [fq_ang] at h
  rw [show A + C - B - A = C - B by abel, show B - A = -(A - B) by abel, inner_neg_left, h, neg_zero]

private lemma fq_dist_d (A B C : Pt) : dist A (A + C - B) = dist B C := by
  rw [dist_eq_norm, dist_eq_norm, show A - (A + C - B) = B - C by abel]

private lemma fq_ne_d {A B C : Pt} (h : C ≠ B) : A ≠ A + C - B := by
  intro heq; apply h
  exact sub_eq_zero.mp (by rw [show C - B = (A + C - B) - A by abel, ← heq, sub_self])

/-! ## Aristotle -/

private def fqE (p : Pt) : ℝ × ℝ := (p 0, p 1)

private lemma fq_mpE : MeasurePreserving fqE volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma fq_box_vol (α β : ℝ) :
    volume {x : Pt | x 0 ∈ Icc α β ∧ x 1 ∈ Icc (0 : ℝ) 1} = ENNReal.ofReal (β - α) := by
  have : {x : Pt | x 0 ∈ Icc α β ∧ x 1 ∈ Icc (0 : ℝ) 1} = fqE ⁻¹' (Icc α β ×ˢ Icc 0 1) := by
    ext x; simp [fqE]; tauto
  rw [this, fq_mpE.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp

private def fqL (u v : Pt) : Pt →ₗ[ℝ] Pt where
  toFun x := x 0 • u + x 1 • v
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by simp [smul_add, smul_smul]

private lemma fqL_apply (u v x : Pt) : fqL u v x = x 0 • u + x 1 • v := rfl

private lemma fqL_inj {u v : Pt} (h : LinearIndependent ℝ ![u, v]) :
    Function.Injective (fqL u v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' : x 0 • u + x 1 • v = 0 := hx
  obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.mp h _ _ hx'
  ext i; fin_cases i <;> simp [h0, h1]

private lemma fq_part_area (A u v : Pt) (α β : ℝ) (hab : α ≤ β) :
    area {p | ∃ s ∈ Icc α β, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} =
      |LinearMap.det (fqL u v)| * (β - α) := by
  have hset : {p | ∃ s ∈ Icc α β, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} =
      (fun y => y + A) '' (fqL u v '' {x : Pt | x 0 ∈ Icc α β ∧ x 1 ∈ Icc (0 : ℝ) 1}) := by
    ext p
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨s • u + t • v, ⟨!₂[s, t], ⟨by simpa using hs, by simpa using ht⟩, ?_⟩, by abel⟩
      simp [fqL_apply]
    · rintro ⟨y, ⟨x, ⟨hx0, hx1⟩, rfl⟩, rfl⟩
      exact ⟨x 0, hx0, x 1, hx1, by rw [fqL_apply]; abel⟩
  rw [hset, area, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, fq_box_vol]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (by linarith)]

/-- The convex hull of the four corners of a parallelogram strip is the strip. -/
private lemma fq_hull (A u v p1 p2 p3 p4 : Pt) (α β : ℝ) (hαβ : α < β) (h1 : p1 = A + α • u)
    (h2 : p2 = A + β • u) (h3 : p3 = A + β • u + v) (h4 : p4 = A + α • u + v) :
    convexHull ℝ {p1, p2, p3, p4} =
      {p | ∃ s ∈ Icc α β, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} := by
  apply Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨α, ⟨le_rfl, hαβ.le⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [h1]; simp⟩
      · exact ⟨β, ⟨hαβ.le, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [h2]; simp⟩
      · exact ⟨β, ⟨hαβ.le, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [h3]; simp⟩
      · exact ⟨α, ⟨le_rfl, hαβ.le⟩, 1, ⟨zero_le_one, le_rfl⟩, by rw [h4]; simp⟩
    · intro x hx y hy a b ha hb hab
      obtain ⟨s1, hs1, t1, ht1, rfl⟩ := hx
      obtain ⟨s2, hs2, t2, ht2, rfl⟩ := hy
      refine ⟨a * s1 + b * s2, ?_, a * t1 + b * t2, ?_, ?_⟩
      · simpa [smul_eq_mul] using (convex_Icc α β) hs1 hs2 ha hb hab
      · simpa [smul_eq_mul] using (convex_Icc (0 : ℝ) 1) ht1 ht2 ha hb hab
      · obtain rfl : b = 1 - a := by linarith
        module
  · rintro p ⟨s, ⟨hs1, hs2⟩, t, ⟨ht1, ht2⟩, rfl⟩
    have hd : 0 < β - α := by linarith
    have hd' : β - α ≠ 0 := hd.ne'
    have hP1 : A + s • u ∈ convexHull ℝ {p1, p2, p3, p4} := by
      refine segment_subset_convexHull (x := p1) (y := p2) (by simp) (by simp) ?_
      refine ⟨(β - s) / (β - α), (s - α) / (β - α), div_nonneg (by linarith) hd.le,
        div_nonneg (by linarith) hd.le, by rw [← add_div, div_eq_one_iff_eq hd']; ring, ?_⟩
      rw [h1, h2]
      match_scalars <;> field_simp <;> ring
    have hP2 : A + s • u + v ∈ convexHull ℝ {p1, p2, p3, p4} := by
      refine segment_subset_convexHull (x := p4) (y := p3) (by simp) (by simp) ?_
      refine ⟨(β - s) / (β - α), (s - α) / (β - α), div_nonneg (by linarith) hd.le,
        div_nonneg (by linarith) hd.le, by rw [← add_div, div_eq_one_iff_eq hd']; ring, ?_⟩
      rw [h3, h4]
      match_scalars <;> field_simp <;> ring
    refine (convex_convexHull ℝ _).segment_subset hP1 hP2 ⟨1 - t, t, by linarith, ht1, by ring, ?_⟩
    module

private lemma fq_ai (a b d : Pt) :
    AffineIndependent ℝ ![a, b, d] ↔ LinearIndependent ℝ ![b - a, d - a] := by
  rw [affineIndependent_iff_not_collinear_set, LinearIndependent.pair_iff,
    collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · intro hc s t hst
    by_contra hne
    apply hc
    by_cases hs : s = 0
    · have ht : t ≠ 0 := fun ht => hne ⟨hs, ht⟩
      rw [hs, zero_smul, zero_add, smul_eq_zero] at hst
      have hda : d = a := sub_eq_zero.mp (hst.resolve_left ht)
      refine ⟨b - a, fun p hp => ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hda]⟩
    · have hb : b - a = (-t / s) • (d - a) := by
        have h2 : s • (b - a) = -(t • (d - a)) := eq_neg_of_add_eq_zero_left hst
        rw [div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← h2, smul_smul, inv_mul_cancel₀ hs,
          one_smul]
      refine ⟨d - a, fun p hp => ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · refine ⟨-t / s, ?_⟩
        rw [vadd_eq_add, ← hb]; abel
      · exact ⟨1, by simp⟩
  · rintro h ⟨w, hw⟩
    obtain ⟨rb, hb⟩ := hw b (by simp)
    obtain ⟨rd, hd⟩ := hw d (by simp)
    rw [vadd_eq_add] at hb hd
    have eb : b - a = rb • w := by rw [hb]; abel
    have ed : d - a = rd • w := by rw [hd]; abel
    have h1 := h rd (-rb) (by rw [eb, ed]; module)
    have hrb : rb = 0 := by linarith [h1.2]
    have hrd : rd = 0 := h1.1
    have := h 1 0 (by rw [eb, hrb]; simp)
    exact one_ne_zero this.1

private lemma fq_d1 (A u : Pt) (r : ℝ) (hr : 0 ≤ r) : dist A (A + r • u) = r * ‖u‖ := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr]

private lemma fq_d2 (A u : Pt) (r : ℝ) (hr : r < 1) :
    dist (A + r • u) (A + u) = (1 - r) * ‖u‖ := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, show r • u - u = (r - 1) • u by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
  ring

theorem c18_equiv : OldestOpen.Listed.r1u08.c18 ↔ Blind.c18 := by
  constructor
  · intro h a b d r hai hr0 hr1
    dsimp only
    have hli := (fq_ai a b d).1 hai
    have hu : b - a ≠ 0 := hli.ne_zero 0
    have key := h a (b - a) (d - a) hli r hr0 hr1
    have eb : a + (b - a) = b := by abel
    rw [eb] at key
    rw [← fq_hull a (b - a) (d - a) a (a + r • (b - a)) (d + r • (b - a)) d 0 r hr0 (by simp) rfl
      (by abel) (by simp),
      ← fq_hull a (b - a) (d - a) (a + r • (b - a)) b (b + d - a) (d + r • (b - a)) r 1 hr1 rfl
      (by simp) (by rw [one_smul]; abel) (by abel)] at key
    have hd1 : 0 < dist a (a + r • (b - a)) := by
      rw [fq_d1 a (b - a) r hr0.le]; exact mul_pos hr0 (norm_pos_iff.mpr hu)
    have hd2 : 0 < dist (a + r • (b - a)) b := by
      have := fq_d2 a (b - a) r hr1
      rw [eb] at this
      rw [this]; exact mul_pos (by linarith) (norm_pos_iff.mpr hu)
    by_cases hz : area (convexHull ℝ {a + r • (b - a), b, b + d - a, d + r • (b - a)}) = 0
    · rw [hz, div_zero] at key
      exact absurd key.symm (div_pos hd1 hd2).ne'
    · rw [div_eq_div_iff hz hd2.ne'] at key
      linear_combination key
  · intro h A u v hli r hr0 hr1
    have hai : AffineIndependent ℝ ![A, A + u, A + v] := by
      rw [fq_ai]; simp only [add_sub_cancel_left]; exact hli
    have key := h A (A + u) (A + v) r hai hr0 hr1
    dsimp only at key
    rw [add_sub_cancel_left] at key
    rw [fq_hull A u v A (A + r • u) (A + v + r • u) (A + v) 0 r hr0 (by simp) rfl (by abel)
      (by simp),
      fq_hull A u v (A + r • u) (A + u) (A + u + (A + v) - A) (A + v + r • u) r 1 hr1 rfl
      (by simp) (by rw [one_smul]; abel) (by abel)] at key
    have hu : u ≠ 0 := hli.ne_zero 0
    have hdet : LinearMap.det (fqL u v) ≠ 0 :=
      (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (fqL u v) (fqL_inj hli))).ne_zero
    have hpos : 0 < area {p | ∃ s ∈ Icc r 1, ∃ t ∈ Icc (0 : ℝ) 1, p = A + s • u + t • v} := by
      rw [fq_part_area A u v r 1 hr1.le]
      exact mul_pos (abs_pos.mpr hdet) (by linarith)
    have hd2 : 0 < dist (A + r • u) (A + u) := by
      rw [fq_d2 A u r hr1]; exact mul_pos (by linarith) (norm_pos_iff.mpr hu)
    rw [div_eq_div_iff hpos.ne' hd2.ne']
    linear_combination key

theorem c20_equiv : OldestOpen.Listed.r1u08.c20 ↔ Blind.c20 := Iff.rfl

theorem c21_equiv : OldestOpen.Listed.r1u08.c21 ↔ Blind.c21 := Iff.rfl

theorem c23_equiv : OldestOpen.Listed.r1u08.c23 ↔ Blind.c23 := by
  constructor
  · intro h x y _ hxy; exact h x y hxy
  · intro h x y hxy
    have := h (x + (|y| + 1)) (y + (|y| + 1)) (by linarith [neg_abs_le y]) (by linarith)
    linear_combination this

theorem c25_equiv : OldestOpen.Listed.r1u08.c25 ↔ Blind.c25 := by
  constructor
  · intro h l p hp hpl
    have key := h l p hp hpl
    dsimp only at key ⊢
    exact ⟨by linear_combination key.1, by linear_combination key.2⟩
  · intro h l p hp hpl
    have key := h l p hp hpl
    dsimp only at key ⊢
    exact ⟨by linear_combination key.1, by linear_combination key.2⟩

/-! ## Quadratrix -/

theorem c27_equiv : OldestOpen.Listed.r1u08.c27 ↔ Blind.c27 := by
  have hp := Real.pi_pos
  constructor
  · intro h a t r Z ha ht0 ht1 hr φ hZ hZ2
    rw [hZ2]
    have h1t : 0 < 1 - t := by linarith
    have hφ0 : 0 < φ := by show 0 < π / 2 * (1 - t); positivity
    have hφ1 : φ ≤ π / 2 := by show π / 2 * (1 - t) ≤ π / 2; nlinarith
    have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
    have e : (1 - t) * π / 2 = φ := by show (1 - t) * π / 2 = π / 2 * (1 - t); ring
    exact h a ha (1 - t) ⟨by linarith, by linarith⟩ φ ⟨hφ0, hφ1⟩
      (by unfold quadX; rw [e, div_mul_cancel₀ _ hs.ne'])
  · intro h a ha t ht φ hφ hline
    obtain ⟨ht0, ht1⟩ := ht
    obtain ⟨hφ0, hφ1⟩ := hφ
    have hu0 : 0 < t * π / 2 := by positivity
    have hu1 : t * π / 2 ≤ π / 2 := by nlinarith
    have hs : 0 < Real.sin (t * π / 2) := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
    unfold quadX at hline
    have hc : Real.sin (t * π / 2) * (a * t * Real.cos (t * π / 2) / Real.sin (t * π / 2)
        * Real.sin φ) = a * t * Real.cos (t * π / 2) * Real.sin φ := by
      field_simp
    have hz : (a * t) * Real.sin (t * π / 2 - φ) = 0 := by
      rw [Real.sin_sub]
      have : (a * t) * (Real.sin (t * π / 2) * Real.cos φ - Real.cos (t * π / 2) * Real.sin φ)
          = Real.sin (t * π / 2) * ((a * t) * Real.cos φ)
            - a * t * Real.cos (t * π / 2) * Real.sin φ := by ring
      rw [this, hline, hc, sub_self]
    have hφe : φ = t * π / 2 := by
      rcases mul_eq_zero.1 hz with h0 | h0
      · exfalso; have : 0 < a * t := by positivity
        linarith
      · have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h0
        linarith
    have hsφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
    obtain ⟨r, hr⟩ : ∃ r, r = a * t / Real.sin φ := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; positivity
    have e1 : π / 2 * (1 - (1 - t)) = φ := by rw [hφe]; ring
    have e3 : r * Real.sin φ = a * t := by rw [hr]; field_simp
    have key := h a (1 - t) r (r * Real.cos φ, r * Real.sin φ) ha (by linarith) (by linarith) hr0
      (by rw [e1]) (by show r * Real.sin φ = a * (1 - (1 - t)); rw [e3]; ring)
    rw [e1] at key
    simpa only [e3] using key

private lemma fq_tendsto_mul (c : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => t * c) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have : Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 (0 * c)) := (Continuous.tendsto (by fun_prop) 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ht hc

/-- The two parametrisations of the quadratrix give the same end point. -/
private lemma fq_quad_lim (a θ : ℝ) :
    Tendsto (fun t : ℝ => quadX a t) (𝓝[>] 0) (𝓝 θ) ↔
      Tendsto (Blind.quadX a) (𝓝[>] 0) (𝓝 θ) := by
  have hp := Real.pi_pos
  have e1 : (fun t : ℝ => quadX a t) = Blind.quadX a ∘ (fun t : ℝ => t * (π / 2)) := by
    funext t
    simp only [Function.comp, quadX, Blind.quadX]
    rw [show a * (t * (π / 2)) / (π / 2) = a * t by field_simp, show t * (π / 2) = t * π / 2 by ring]
    ring
  have e2 : Blind.quadX a = (fun t : ℝ => quadX a t) ∘ (fun φ : ℝ => φ * (2 / π)) := by
    funext φ
    simp only [Function.comp, quadX, Blind.quadX]
    rw [show φ * (2 / π) * π / 2 = φ by field_simp]
    ring
  constructor
  · intro h; rw [e2]; exact h.comp (fq_tendsto_mul _ (by positivity))
  · intro h; rw [e1]; exact h.comp (fq_tendsto_mul _ (by positivity))

theorem c28_equiv : OldestOpen.Listed.r1u08.c28 ↔ Blind.c28 := by
  constructor
  · intro h a θ ha hθ
    have := h a ha θ ((fq_quad_lim a θ).2 hθ)
    rwa [mul_div_assoc] at this
  · intro h a ha θ hθ
    have := h a θ ha ((fq_quad_lim a θ).1 hθ)
    rwa [← mul_div_assoc] at this

private lemma fq_area_ball (c : Pt) (a : ℝ) (ha : 0 ≤ a) : area (Metric.ball c a) = π * a ^ 2 := by
  rw [area, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem c29_equiv : OldestOpen.Listed.r1u08.c29 ↔ Blind.c29 := by
  constructor
  · intro h a θ ha hθ
    obtain ⟨h1, h2, h3, -⟩ := h a ha θ ((fq_quad_lim a θ).2 hθ)
    refine ⟨by rw [h1, mul_div_assoc], h2, fun c => ?_⟩
    rw [fq_area_ball c a ha.le]; exact h3
  · intro h a ha θ hθ
    obtain ⟨h1, h2, h3⟩ := h a θ ha ((fq_quad_lim a θ).1 hθ)
    have h3' := h3 0
    rw [fq_area_ball 0 a ha.le] at h3'
    refine ⟨by rw [h1, mul_div_assoc], h2, h3', ?_⟩
    rw [h2, Real.sq_sqrt (by positivity)]
    ring

/-! ## Baudhayana -/

theorem c32_equiv : OldestOpen.Listed.r1u08.c32 ↔ Blind.c32 := by
  constructor
  · intro h W E P s hs h1 h2 h3
    have := h s hs E W P (by rw [dist_comm]; exact h1) (by rw [h2]; ring) (by rw [h3]; ring)
    rwa [angle_comm] at this
  · intro h m hm A B P h1 h2 h3
    have := h B A P m hm (by rw [dist_comm]; exact h1) (by rw [h2]; ring) (by rw [h3]; ring)
    rwa [angle_comm] at this

theorem c35_equiv : OldestOpen.Listed.r1u08.c35 ↔ Blind.c35 := by
  constructor
  · intro h W E P s hs h1 h2 h3
    have := h s hs E W P (by rw [dist_comm]; exact h1) (by rw [h2]; ring) (by rw [h3]; ring)
    rwa [angle_comm] at this
  · intro h m hm A B P h1 h2 h3
    have := h B A P m hm (by rw [dist_comm]; exact h1) (by rw [h2]; ring) (by rw [h3]; ring)
    rwa [angle_comm] at this

theorem c36_equiv : OldestOpen.Listed.r1u08.c36 ↔ Blind.c36 := by
  constructor
  · rintro h a b c d ⟨-, hin, hn, rfl⟩
    exact h a b (b + d - a) (fq_ang_b a b d hin)
      (by rw [fq_dist_b, dist_eq_norm, dist_eq_norm, norm_sub_rev a b, norm_sub_rev a d]; exact hn)
  · intro h A B C hang hAB
    by_cases hA : A = B
    · subst hA
      have hC : C = A := (dist_eq_zero.mp (by rw [← hAB, dist_self])).symm
      subst hC; simp
    · refine h A B C (A + C - B) ⟨hA, fq_inner_A A B C hang, ?_, by abel⟩
      rw [← dist_eq_norm', ← dist_eq_norm', fq_dist_d]; exact hAB

theorem c37_equiv : OldestOpen.Listed.r1u08.c37 ↔ Blind.c37 := by
  constructor
  · rintro h a b c d ⟨hab, had, hin, rfl⟩ hd
    have hm : 0 < dist a b := dist_pos.mpr hab
    have hdpos : 0 < dist a d := dist_pos.mpr had
    obtain ⟨R, hR⟩ : ∃ R, R = a + (dist a b / dist a d) • (d - a) := ⟨_, rfl⟩
    have hQR : dist a R = dist a b := by
      rw [hR, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
        (by positivity), ← dist_eq_norm', div_mul_cancel₀ _ hdpos.ne']
    have hang : ∠ b a R = π / 2 := by
      rw [fq_ang, hR, add_sub_cancel_left, inner_smul_right, hin, mul_zero]
    have hPR : dist b R = dist b (b + d - a) := by
      have e := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two b a R).2
        hang
      rw [dist_comm R a, hQR] at e
      rw [fq_dist_b]
      refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [sq, sq, e, dist_comm b a]
      linear_combination -hd
    exact h (dist a b) hm b a R a b (b + d - a) hang (dist_comm b a) hQR (fq_ang_b a b d hin)
      rfl hPR.symm
  · intro h m hm P Q R A B C h1 hPQ hQR h2 hAB hBC
    have e1 := (EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two P Q R).2 h1
    rw [dist_comm R Q, hPQ, hQR] at e1
    have hCB : C ≠ B := by
      intro hc; rw [hc, dist_self] at hBC
      rw [← hBC] at e1; nlinarith
    have := h A B C (A + C - B) ⟨by intro e; rw [e, dist_self] at hAB; linarith,
      fq_ne_d hCB, fq_inner_A A B C h2, by abel⟩
      (by rw [fq_dist_d, hBC, hAB, sq, e1]; ring)
    rw [this, hAB]

theorem c38_equiv : OldestOpen.Listed.r1u08.c38 ↔ Blind.c38 := by
  constructor
  · intro h s T t hs hT _ hT3 ht3
    obtain ⟨h1, h2⟩ := h s T hs hT hT3
    rw [ht3, ← h2, h1]
  · intro h m T hm hT hT3
    have h3 : (T / 3) ^ 2 = m ^ 2 / 3 := by rw [div_pow, hT3]; ring
    exact ⟨h m T (T / 3) hm hT (by positivity) hT3 h3, h3⟩

theorem c39_equiv : OldestOpen.Listed.r1u08.c39 ↔ Blind.c39 := by
  constructor
  · rintro h a b c d ⟨-, -, hin, rfl⟩
    rw [h a b (b + d - a) (fq_ang_b a b d hin), fq_dist_b]
  · intro h A B C hang
    by_cases hA : A = B
    · subst hA; simp
    by_cases hC : C = B
    · subst hC; simp
    have := h A B C (A + C - B) ⟨hA, fq_ne_d hC, fq_inner_A A B C hang, by abel⟩
    rw [this, fq_dist_d]

theorem c40_equiv : OldestOpen.Listed.r1u08.c40 ↔ Blind.c40 := Iff.rfl

theorem c42_equiv : OldestOpen.Listed.r1u08.c42 ↔ Blind.c42 := by
  constructor
  · intro h b q x l L hl hlL hbq hin hbx
    exact h L l hl hlL b q x (by rw [fq_ang, real_inner_comm]; exact hin) hbq hbx
  · intro h a b hb hba O X P hang hOX hOP
    exact h O X P b a hb hba hOX (by rw [fq_ang, real_inner_comm] at hang; exact hang) hOP

theorem c47_equiv : OldestOpen.Listed.r1u08.c47 ↔ Blind.c47 := Iff.rfl

theorem c48_equiv : OldestOpen.Listed.r1u08.c48 ↔ Blind.c48 := by
  have e : ∀ d : ℝ, d - 28 * (d / 8 / 29) - (d / 8 / 29 / 6 - d / 8 / 29 / 6 / 8) =
      d * (1 - 28 / (8 * 29) - 1 / (8 * 29 * 6) + 1 / (8 * 29 * 6 * 8)) := fun d => by ring
  simp only [OldestOpen.Listed.r1u08.c48, Blind.c48, e]

theorem c49_equiv : OldestOpen.Listed.r1u08.c49 ↔ Blind.c49 := by
  have e : ∀ d : ℝ, d - 2 * (d / 15) = 13 / 15 * d := fun d => by ring
  simp only [OldestOpen.Listed.r1u08.c49, Blind.c49, e]

theorem c22_equiv : OldestOpen.Listed.r1u08.c22 ↔ OldestOpen.Listed.r1u08.Blind.c22 := Iff.rfl

theorem c31_equiv : OldestOpen.Listed.r1u08.c31 ↔ OldestOpen.Listed.r1u08.Blind.c31 := Iff.rfl

theorem c33_equiv : OldestOpen.Listed.r1u08.c33 ↔ OldestOpen.Listed.r1u08.Blind.c33 := Iff.rfl

theorem c43_equiv : OldestOpen.Listed.r1u08.c43 ↔ OldestOpen.Listed.r1u08.Blind.c43 := Iff.rfl

theorem c45_equiv : OldestOpen.Listed.r1u08.c45 ↔ OldestOpen.Listed.r1u08.Blind.c45 := Iff.rfl

theorem c46_equiv : OldestOpen.Listed.r1u08.c46 ↔ OldestOpen.Listed.r1u08.Blind.c46 := Iff.rfl

end OldestOpen.Listed.r1u08
