import OldestOpen.Listed.r3u13a
import OldestOpen.Listed.r3u13b
import OldestOpen.Fidelity.r3u13Blind

/-!
# r3u13: fidelity (main statements against the independently written ones)
-/

namespace OldestOpen.Listed.r3u13

open OldestOpen.Euclid

namespace Fid

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma L1 (O : E3) (r : ℝ) (n : E3) (t : ℝ) :
    Hb.seg O r n t = Blind.seg O r (-n) (-(inner ℝ O n + t)) := by
  ext x
  simp only [Hb.seg, Blind.seg, Blind.cutLE, Hb.ht, Metric.mem_closedBall, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma L2 (O : E3) (r : ℝ) (n : E3) (t : ℝ) :
    Hb.seg O r (-n) (-t) = Blind.seg O r n (inner ℝ O n + t) := by
  ext x
  simp only [Hb.seg, Blind.seg, Blind.cutLE, Hb.ht, Metric.mem_closedBall, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma L3 (O : E3) (r : ℝ) (n : E3) (c : ℝ) :
    Blind.seg O r n c = Hb.seg O r (-n) (inner ℝ O n - c) := by
  ext x
  simp only [Hb.seg, Blind.seg, Blind.cutLE, Hb.ht, Metric.mem_closedBall, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma L4 (O : E3) (r : ℝ) (n : E3) (c : ℝ) :
    Blind.seg O r (-n) (-c) = Hb.seg O r n (c - inner ℝ O n) := by
  ext x
  simp only [Hb.seg, Blind.seg, Blind.cutLE, Hb.ht, Metric.mem_closedBall, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma S1 (O : E3) (r : ℝ) (n : E3) (t : ℝ) :
    Hb.segSurf O r n t = Blind.capS O r (-n) (-(inner ℝ O n + t)) := by
  ext x
  simp only [Hb.segSurf, Blind.capS, Hb.ht, Metric.mem_sphere, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma S2 (O : E3) (r : ℝ) (n : E3) (t : ℝ) :
    Hb.segSurf O r (-n) (-t) = Blind.capS O r n (inner ℝ O n + t) := by
  ext x
  simp only [Hb.segSurf, Blind.capS, Hb.ht, Metric.mem_sphere, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma S3 (O : E3) (r : ℝ) (n : E3) (c : ℝ) :
    Blind.capS O r n c = Hb.segSurf O r (-n) (inner ℝ O n - c) := by
  ext x
  simp only [Hb.segSurf, Blind.capS, Hb.ht, Metric.mem_sphere, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma S4 (O : E3) (r : ℝ) (n : E3) (c : ℝ) :
    Blind.capS O r (-n) (-c) = Hb.segSurf O r n (c - inner ℝ O n) := by
  ext x
  simp only [Hb.segSurf, Blind.capS, Hb.ht, Metric.mem_sphere, Set.mem_ofPred_eq,
    inner_neg_right, inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma D1 {O : E3} {r : ℝ} {n : E3} {t : ℝ} (h : Hb.SegData r n t) :
    Blind.SegData O r (-n) (-(inner ℝ O n + t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by rw [norm_neg, h2], ?_⟩
  rw [inner_neg_right, abs_lt]; constructor <;> linarith

lemma D3 {O : E3} {r : ℝ} {n : E3} {c : ℝ} (h : Blind.SegData O r n c) :
    Hb.SegData r (-n) (inner ℝ O n - c) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_lt] at h3
  exact ⟨h1, by rw [norm_neg, h2], by linarith [h3.1, h3.2], by linarith [h3.1, h3.2]⟩

lemma coneOn_eq (V : E3) (D : Set E3) : Hb.coneOn V D = Blind.coneOver V D := by
  ext x
  simp only [Hb.coneOn, Blind.coneOver, segment_eq_image', Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, θ, hθ, rfl⟩; exact ⟨y, hy, θ, hθ, rfl⟩
  · rintro ⟨y, hy, θ, hθ, rfl⟩; exact ⟨y, hy, θ, hθ, rfl⟩

lemma cone_eq (O V : E3) (ρ : ℝ) :
    Hb.coneOn V {x | inner ℝ (x - O) (V - O) = 0 ∧ dist x O ≤ ρ} = Blind.rcone V O ρ := by
  rw [coneOn_eq]
  unfold Blind.rcone
  congr 1
  ext x
  simp only [Blind.disk, Set.mem_ofPred_eq]
  rw [← neg_sub V O, inner_neg_right, neg_eq_zero]

lemma cyl_eq (O V : E3) (ρ : ℝ) :
    {x | ∃ y ∈ {x : E3 | inner ℝ (x - O) (V - O) = 0 ∧ dist x O ≤ ρ}, x ∈ segment ℝ y (y + (V - O))} =
      Blind.rcyl O (V - O) ρ := by
  ext x
  simp only [Blind.rcyl, Blind.disk, segment_eq_image', Set.mem_image, Set.mem_ofPred_eq,
    add_sub_cancel_left]
  constructor
  · rintro ⟨y, hy, θ, hθ, rfl⟩; exact ⟨y, hy, θ, hθ, rfl⟩
  · rintro ⟨y, hy, θ, hθ, rfl⟩; exact ⟨y, hy, θ, hθ, rfl⟩

lemma isLow_ball {O n W : E3} {r : ℝ} (hn : ‖n‖ = 1) (hr : 0 < r) :
    Blind.IsLow (Metric.closedBall O r) n W ↔ W = O - r • n := by
  constructor
  · rintro ⟨hW, hmin⟩
    have h1 := hmin (O - r • n) (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn,
        Real.norm_eq_abs, abs_of_pos hr, mul_one])
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn] at h1
    rw [Metric.mem_closedBall, dist_eq_norm] at hW
    have h2 : ‖W - O + r • n‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn,
        inner_sub_left]
      nlinarith [norm_nonneg (W - O)]
    have h3 : W - O + r • n = 0 := by
      apply norm_eq_zero.1
      nlinarith [norm_nonneg (W - O + r • n)]
    rw [← sub_eq_zero, show W - (O - r • n) = W - O + r • n by abel]
    exact h3
  · rintro rfl
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn,
        Real.norm_eq_abs, abs_of_pos hr, mul_one]
    · rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      have := real_inner_le_norm (O - x) n
      rw [hn, mul_one, inner_sub_left, norm_sub_rev] at this
      linarith

lemma secA (O : E3) (r : ℝ) (n : E3) (t : ℝ) :
    {x | dist x O ≤ r ∧ Hb.ht O n x = t} =
      Blind.sec (Metric.closedBall O r) (-n) (-(inner ℝ O n + t)) := by
  ext x
  simp only [Blind.sec, Hb.ht, Metric.mem_closedBall, Set.mem_ofPred_eq, inner_neg_right,
    inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma secB (O : E3) (r : ℝ) (n : E3) (c : ℝ) :
    Blind.sec (Metric.closedBall O r) n c =
      {x | dist x O ≤ r ∧ Hb.ht O (-n) x = inner ℝ O n - c} := by
  ext x
  simp only [Blind.sec, Hb.ht, Metric.mem_closedBall, Set.mem_ofPred_eq, inner_neg_right,
    inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma dist_line (O n : E3) (hn : ‖n‖ = 1) (a b : ℝ) : dist (O + a • n) (O + b • n) = |a - b| := by
  rw [dist_eq_norm, show O + a • n - (O + b • n) = (a - b) • n by rw [sub_smul]; abel, norm_smul, hn,
    mul_one, Real.norm_eq_abs]

lemma dist_motion' (w : Pt) (a b : ℝ) (h : a < b) : dist (0 + a • w) (0 + b • w) = (b - a) * ‖w‖ :=
  Hb.dist_motion 0 w a b h

lemma rad2_eq {e : E3} (he : ‖e‖ = 1) (V p : E3) : Ha.rad2 V e p = Blind.rad2 V e p := by
  unfold Ha.rad2 Blind.rad2 Ha.ax
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he]
  ring

lemma par_solid {V e : E3} (he : ‖e‖ = 1) (ℓ : ℝ) : Ha.solidPar V e ℓ = Blind.paraboloid V e ℓ := by
  ext x; simp only [Ha.solidPar, Blind.paraboloid, Set.mem_ofPred_eq, rad2_eq he, Ha.ax, Blind.ax]

lemma par_surf {V e : E3} (he : ‖e‖ = 1) (ℓ : ℝ) : Ha.surfPar V e ℓ = Blind.parSurf V e ℓ := by
  ext x; simp only [Ha.surfPar, Blind.parSurf, Set.mem_ofPred_eq, rad2_eq he, Ha.ax, Blind.ax]

lemma sph_solid {C e : E3} (he : ‖e‖ = 1) (α β : ℝ) : Ha.solidSph C e α β = Blind.spheroid C e α β := by
  ext x; simp only [Ha.solidSph, Blind.spheroid, Set.mem_ofPred_eq, rad2_eq he, Ha.ax, Blind.ax]

lemma sph_surf {C e : E3} (he : ‖e‖ = 1) (α β : ℝ) : Ha.surfSph C e α β = Blind.spSurf C e α β := by
  ext x; simp only [Ha.surfSph, Blind.spSurf, Set.mem_ofPred_eq, rad2_eq he, Ha.ax, Blind.ax]

lemma ax_shift {O u : E3} (hu : ‖u‖ = 1) (a : ℝ) (x : E3) :
    inner ℝ (x - (O + a • u)) u = inner ℝ (x - O) u - a := by
  rw [show x - (O + a • u) = (x - O) - a • u by abel, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu]; ring

lemma rad2_shift {O u : E3} (hu : ‖u‖ = 1) (a : ℝ) (x : E3) :
    Blind.rad2 (O + a • u) u x = Blind.rad2 O u x := by
  unfold Blind.rad2
  rw [ax_shift hu, show x - (O + a • u) = (x - O) - a • u by abel, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu]
  ring

lemma hyp_solid {O u : E3} (hu : ‖u‖ = 1) (a k : ℝ) :
    Ha.solidHyp (O + a • u) u a k = Blind.hyperboloid O u a k := by
  ext x
  simp only [Ha.solidHyp, Blind.hyperboloid, Set.mem_ofPred_eq, rad2_eq hu, rad2_shift hu, Ha.ax, Blind.ax,
    ax_shift hu]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, ?_⟩ <;> convert h2 using 1 <;> ring

lemma hyp_surf {O u : E3} (hu : ‖u‖ = 1) (a k : ℝ) :
    Ha.surfHyp (O + a • u) u a k = Blind.hypSurf O u a k := by
  ext x
  simp only [Ha.surfHyp, Blind.hypSurf, Set.mem_ofPred_eq, rad2_eq hu, rad2_shift hu, Ha.ax, Blind.ax,
    ax_shift hu]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, ?_⟩ <;> rw [h2] <;> ring

lemma sph_iff {C e : E3} {S F : Set E3} : Ha.IsSpheroid C e S F ↔ Blind.Spheroid S F C e := by
  constructor
  · rintro (⟨he, α, β, hβ, hβα, rfl, rfl⟩ | ⟨he, α, β, hα, hαβ, rfl, rfl⟩)
    · exact ⟨α, β, ⟨he, by linarith, hβ, ne_of_gt hβα⟩, sph_solid he α β, sph_surf he α β⟩
    · exact ⟨α, β, ⟨he, hα, by linarith, ne_of_lt hαβ⟩, sph_solid he α β, sph_surf he α β⟩
  · rintro ⟨a, b, ⟨hu, ha, hb, hab⟩, rfl, rfl⟩
    rcases lt_or_gt_of_ne hab with h | h
    · exact Or.inr ⟨hu, a, b, ha, h, (sph_solid hu a b).symm, (sph_surf hu a b).symm⟩
    · exact Or.inl ⟨hu, a, b, hb, h, (sph_solid hu a b).symm, (sph_surf hu a b).symm⟩

lemma conoid_of_blind {K Sf : Set E3} {O u : E3} (h : Blind.Conoid K Sf O u) :
    ∃ s : ℝ, Ha.IsConoid (O + s • u) u K Sf := by
  obtain ⟨hu, ⟨p, hp, rfl, rfl⟩ | ⟨a, k, ha, hk, rfl, rfl⟩⟩ := h
  · refine ⟨0, Or.inl ⟨hu, p, hp, ?_, ?_⟩⟩
    · rw [zero_smul, add_zero, par_solid hu]
    · rw [zero_smul, add_zero, par_surf hu]
  · exact ⟨a, Or.inr ⟨a, k, hu, ha, hk, (hyp_solid hu a k).symm, (hyp_surf hu a k).symm⟩⟩

lemma blind_of_conoid {S F : Set E3} {V e : E3} (h : Ha.IsConoid V e S F) :
    ∃ s : ℝ, Blind.Conoid S F (V - s • e) e := by
  rcases h with ⟨he, ℓ, hℓ, rfl, rfl⟩ | ⟨a, k, he, ha, hk, rfl, rfl⟩
  · refine ⟨0, he, Or.inl ⟨ℓ, hℓ, ?_, ?_⟩⟩
    · rw [zero_smul, sub_zero, par_solid he]
    · rw [zero_smul, sub_zero, par_surf he]
  · refine ⟨a, he, Or.inr ⟨a, k, ha, hk, ?_, ?_⟩⟩
    · rw [← hyp_solid he, sub_add_cancel]
    · rw [← hyp_surf he, sub_add_cancel]

lemma fig_of_blind {K Sf : Set E3} {O u : E3} (h : Blind.Fig K Sf O u) :
    ∃ s : ℝ, Ha.IsFig (O + s • u) u K Sf := by
  rcases h with h | h
  · obtain ⟨s, hs⟩ := conoid_of_blind h; exact ⟨s, Or.inl hs⟩
  · exact ⟨0, Or.inr (by rw [zero_smul, add_zero]; exact sph_iff.2 h)⟩

lemma blind_of_fig {S F : Set E3} {V e : E3} (h : Ha.IsFig V e S F) :
    ∃ s : ℝ, Blind.Fig S F (V - s • e) e := by
  rcases h with h | h
  · obtain ⟨s, hs⟩ := blind_of_conoid h; exact ⟨s, Or.inl hs⟩
  · exact ⟨0, Or.inr (by rw [zero_smul, sub_zero]; exact sph_iff.1 h)⟩

lemma inner_shift (T O u m : E3) (s : ℝ) (hmu : inner ℝ m u = 0) :
    inner ℝ (T - (O + s • u)) m = inner ℝ (T - O) m := by
  have : inner ℝ u m = 0 := by rw [real_inner_comm]; exact hmu
  rw [show T - (O + s • u) = (T - O) - s • u by abel, inner_sub_left, real_inner_smul_left, this,
    mul_zero, sub_zero]

lemma inner_shift' (T O u m : E3) (s : ℝ) (hmu : inner ℝ m u = 0) :
    inner ℝ (T - (O - s • u)) m = inner ℝ (T - O) m := by
  have : inner ℝ u m = 0 := by rw [real_inner_comm]; exact hmu
  rw [show T - (O - s • u) = (T - O) + s • u by abel, inner_add_left, real_inner_smul_left, this,
    mul_zero, add_zero]

lemma tan_iff {K : Set E3} {P n : E3} (hn : n ≠ 0) :
    Blind.TanPlane K P n ↔ Ha.Touches K n (inner ℝ P n) := by
  constructor
  · rintro ⟨-, ⟨x, hx, h0⟩, hside⟩
    refine ⟨⟨x, hx, by rw [inner_sub_left] at h0; linarith⟩, ?_⟩
    rintro ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩
    rcases hside with h | h
    · have := h p hp; rw [inner_sub_left] at this; linarith
    · have := h q hq; rw [inner_sub_left] at this; linarith
  · rintro ⟨⟨x, hx, h0⟩, hnc⟩
    refine ⟨hn, ⟨x, hx, by rw [inner_sub_left]; linarith⟩, ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    push Not at h1 h2
    obtain ⟨p, hp, hp'⟩ := h1
    obtain ⟨q, hq, hq'⟩ := h2
    rw [inner_sub_left] at hp' hq'
    exact hnc ⟨⟨p, hp, by linarith⟩, ⟨q, hq, by linarith⟩⟩

lemma exists_pt {n : E3} (hn : n ≠ 0) (c : ℝ) : ∃ P : E3, inner ℝ P n = c :=
  ⟨(c / ‖n‖ ^ 2) • n, by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ c (pow_ne_zero 2 (norm_ne_zero_iff.2 hn))]⟩

lemma pl {T P n : E3} : inner ℝ (T - P) n = 0 ↔ inner ℝ T n = inner ℝ P n := by
  rw [inner_sub_left, sub_eq_zero]

lemma of_plane_singleton {K : Set E3} {P n T : E3} (h : K ∩ Ha.Plane n (inner ℝ P n) = {T}) (x : E3) :
    (x ∈ K ∧ inner ℝ (x - P) n = 0) ↔ x = T := by
  have := Set.ext_iff.1 h x
  rw [Set.mem_singleton_iff] at this
  rw [← this, pl]; rfl

lemma plane_singleton {K : Set E3} {P n T : E3} (h : ∀ x, (x ∈ K ∧ inner ℝ (x - P) n = 0) ↔ x = T) :
    K ∩ Ha.Plane n (inner ℝ P n) = {T} := by
  ext x; rw [Set.mem_singleton_iff, ← h, pl]; rfl

end Fid

open Fid

theorem c01_equiv : c01 ↔ Blind.c01 := by
  constructor
  · intro h K Sf O u hf m hm hmu X hX hXm
    obtain ⟨s, hs⟩ := fig_of_blind hf
    have hm2 : ‖m‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hm)
    have hum : inner ℝ u m = 0 := by rw [real_inner_comm]; exact hmu
    have hV : inner ℝ (O + s • u) m = inner ℝ O m := by
      rw [inner_add_left, real_inner_smul_left, hum, mul_zero, add_zero]
    refine h (O + s • u) u K Sf hs m (inner ℝ O m) hm hV hum X hX ?_ (Blind.foot O m X)
      (inner ℝ (X - O) m / ‖m‖ ^ 2) ?_ ?_
    · intro hc; apply hXm; rw [inner_sub_left, hc, sub_self]
    · unfold Blind.foot
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hm2,
        inner_sub_left]; ring
    · unfold Blind.foot; rw [sub_sub_cancel]
  · intro h V e S F hf n c hn hVn hen p hp hpc f r hfn hpf
    obtain ⟨s, hs⟩ := blind_of_fig hf
    have hn2 : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
    have hne : inner ℝ n e = 0 := by rw [real_inner_comm]; exact hen
    have hpo : inner ℝ (p - (V - s • e)) n = inner ℝ p n - c := by
      rw [inner_shift' p V e n s hne, inner_sub_left, hVn]
    have := h S F (V - s • e) e hs n hn hne p hp (by rw [hpo]; intro h0; apply hpc; linarith)
    have hf' : f = p - r • n := by rw [← hpf, sub_sub_cancel]
    have hr : r = (inner ℝ p n - c) / ‖n‖ ^ 2 := by
      rw [hf', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hfn
      field_simp; linarith
    have hfoot : Blind.foot (V - s • e) n p = f := by
      unfold Blind.foot; rw [hpo, hf', hr]
    rw [hfoot] at this; exact this

theorem c07_equiv : c07 ↔ Blind.c07 := by
  constructor
  · intro h V u p hu hp X hX t ht
    have := h V u _ _ ⟨hu, p, hp, rfl, rfl⟩ X (by rw [par_surf hu]; exact hX) t ht
    rw [par_solid hu, par_surf hu] at this
    obtain ⟨h1, h2, h3⟩ := this
    exact ⟨h1, lt_of_le_of_ne h2 h3⟩
  · rintro h V e S F ⟨he, ℓ, hℓ, rfl, rfl⟩ P hP s hs
    rw [par_solid he, par_surf he] at *
    obtain ⟨h1, h2⟩ := h V e ℓ he hℓ P hP s hs
    exact ⟨h1, h2.le, h2.ne⟩

theorem c09_equiv : c09 ↔ Blind.c09 := by
  constructor
  · intro h K Sf O u hc P n htan
    obtain ⟨s, hs⟩ := conoid_of_blind hc
    have hn := htan.1
    obtain ⟨T, hT, hperp⟩ := h (O + s • u) u K Sf hs n (inner ℝ P n) hn ((tan_iff hn).1 htan)
    have key := of_plane_singleton hT
    refine ⟨⟨T, (key T).2 rfl, fun y hy => (key y).1 hy⟩, fun T' hT' hT'P m hm hmu hTm => ?_⟩
    obtain rfl := (key T').1 ⟨hT', hT'P⟩
    exact hperp m hm hmu (by rw [inner_shift _ _ _ _ _ hmu]; exact hTm)
  · intro h V e S F hc n c hn htouch
    obtain ⟨s, hs⟩ := blind_of_conoid hc
    obtain ⟨P, rfl⟩ := exists_pt hn c
    obtain ⟨⟨T, hT, huniq⟩, hperp⟩ := h S F (V - s • e) e hs P n ((tan_iff hn).2 htouch)
    refine ⟨T, plane_singleton fun x => ⟨fun hx => huniq x hx, by rintro rfl; exact hT⟩,
      fun m hm hme hTm => hperp T hT.1 hT.2 m hm hme (by rw [inner_shift' _ _ _ _ _ hme]; exact hTm)⟩

theorem c10_equiv : c10 ↔ Blind.c10 := by
  constructor
  · intro h K Sf O u hc P n htan
    have hn := htan.1
    obtain ⟨T, hT, hperp⟩ := h O u K Sf (sph_iff.2 hc) n (inner ℝ P n) hn ((tan_iff hn).1 htan)
    have key := of_plane_singleton hT
    refine ⟨⟨T, (key T).2 rfl, fun y hy => (key y).1 hy⟩, fun T' hT' hT'P m hm hmu hTm => ?_⟩
    obtain rfl := (key T').1 ⟨hT', hT'P⟩
    exact hperp m hm hmu hTm
  · intro h V e S F hc n c hn htouch
    obtain ⟨P, rfl⟩ := exists_pt hn c
    obtain ⟨⟨T, hT, huniq⟩, hperp⟩ := h S F V e (sph_iff.1 hc) P n ((tan_iff hn).2 htouch)
    exact ⟨T, plane_singleton fun x => ⟨fun hx => huniq x hx, by rintro rfl; exact hT⟩,
      fun m hm hme hTm => hperp T hT.1 hT.2 m hm hme hTm⟩

theorem c12_equiv : c12 ↔ Blind.c12 := by
  constructor
  · intro h K Sf O u hc P P' n T T' h1 h2 hne hT hTP hT' hT'P
    have hn := h1.1
    obtain ⟨t, ht⟩ := h O u K Sf (sph_iff.2 hc) n (inner ℝ P n) (inner ℝ P' n) T T' hn
      (by intro e; apply hne; rw [inner_sub_left, e, sub_self]) ((tan_iff hn).1 h1) ((tan_iff hn).1 h2)
      ⟨hT, pl.1 hTP⟩ ⟨hT', pl.1 hT'P⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ht, add_comm]⟩
  · intro h C e S F hc n c₁ c₂ P Q hn hne h1 h2 hP hQ
    obtain ⟨P₁, rfl⟩ := exists_pt hn c₁
    obtain ⟨P₂, rfl⟩ := exists_pt hn c₂
    have := h S F C e (sph_iff.1 hc) P₁ P₂ n P Q ((tan_iff hn).2 h1) ((tan_iff hn).2 h2)
      (by rw [inner_sub_left]; exact sub_ne_zero.2 (Ne.symm hne)) hP.1 (pl.2 hP.2) hQ.1 (pl.2 hQ.2)
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 this
    exact ⟨t, by rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩

theorem c13_equiv : c13 ↔ Blind.c13 := by
  constructor
  · intro h K Sf O u hc P P' n T T' h1 h2 hne hT hTP hT' hT'P X hX hXO t ht
    have hn := h1.1
    exact h O u K Sf (sph_iff.2 hc) n (inner ℝ P n) (inner ℝ P' n) T T' hn
      (by intro e; apply hne; rw [inner_sub_left, e, sub_self]) ((tan_iff hn).1 h1) ((tan_iff hn).1 h2)
      ⟨hT, pl.1 hTP⟩ ⟨hT', pl.1 hT'P⟩ X ⟨hX, pl.1 hXO⟩ t ht
  · intro h C e S F hc n c₁ c₂ P Q hn hne h1 h2 hP hQ X hX s hs
    obtain ⟨P₁, rfl⟩ := exists_pt hn c₁
    obtain ⟨P₂, rfl⟩ := exists_pt hn c₂
    exact h S F C e (sph_iff.1 hc) P₁ P₂ n P Q ((tan_iff hn).2 h1) ((tan_iff hn).2 h2)
      (by rw [inner_sub_left]; exact sub_ne_zero.2 (Ne.symm hne)) hP.1 (pl.2 hP.2) hQ.1 (pl.2 hQ.2)
      X hX.1 (pl.2 hX.2) s hs

theorem c31_equiv : c31 ↔ Blind.c31 := by
  constructor
  · intro h G hG
    rcases hG with ⟨V, C, r, hVC, hr, rfl⟩ | ⟨C, v, r, hv, hr, rfl⟩
    · have := h C V r (Ne.symm hVC) hr
      dsimp only at this
      obtain ⟨⟨c, R, hR, hc⟩, -⟩ := this
      rw [cone_eq] at hc
      exact ⟨c, R, hR, hc⟩
    · have := h C (C + v) r (by intro h; apply hv; simpa using h) hr
      dsimp only at this
      obtain ⟨-, c, R, hR, hc⟩ := this
      rw [cyl_eq, add_sub_cancel_left] at hc
      exact ⟨c, R, hR, hc⟩
  · intro h O V ρ hOV hρ
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [cone_eq]; exact h _ (Or.inl ⟨V, O, ρ, hOV.symm, hρ, rfl⟩)
    · rw [cyl_eq]; exact h _ (Or.inr ⟨O, V - O, ρ, sub_ne_zero.2 hOV.symm, hρ, rfl⟩)

theorem c32_equiv : c32 ↔ Blind.c32 := by
  constructor
  · intro h O r l hr hl
    obtain ⟨n, t, hd, hk⟩ := h O r l hr hl
    refine ⟨-n, -(inner ℝ O n + t), D1 hd, ?_⟩
    simp only [neg_neg]
    rw [← L1, ← L2]; exact hk
  · intro h c r k hr hk
    obtain ⟨n, c', hd, hl⟩ := h c r k hr hk
    refine ⟨-n, inner ℝ c n - c', D3 hd, ?_⟩
    simp only [neg_neg, neg_sub]
    rw [← L3, ← L4]; exact hl

theorem c33_equiv : c33 ↔ Blind.c33 := by
  constructor
  · intro h O r l hr hl
    obtain ⟨n, t, hd, hk⟩ := h O r l hr hl
    refine ⟨-n, -(inner ℝ O n + t), D1 hd, ?_⟩
    simp only [neg_neg]
    rw [← S1, ← S2]; exact hk
  · intro h c r k hr hk
    obtain ⟨n, c', hd, hl⟩ := h c r k hr hk
    refine ⟨-n, inner ℝ c n - c', D3 hd, ?_⟩
    simp only [neg_neg, neg_sub]
    rw [← S3, ← S4]; exact hl

theorem c35_equiv : c35 ↔ Blind.c35 := by
  constructor
  · intro h O₁ n₁ O₂ n₂ r₁ c₁ r₂ c₂ d1 d2
    obtain ⟨c, n, r, t, hd, hs, ha⟩ := h O₁ (-n₁) O₂ (-n₂) r₁ (inner ℝ O₁ n₁ - c₁) r₂
      (inner ℝ O₂ n₂ - c₂) (D3 d1) (D3 d2)
    refine ⟨c, -n, r, -(inner ℝ c n + t), D1 hd, ?_, ?_⟩
    · rw [L3 O₁ r₁ n₁ c₁, ← L1 c r n t]; exact hs
    · rw [S3 O₂ r₂ n₂ c₂, ← S1 c r n t]; exact ha
  · intro h c₁ n₁ c₂ n₂ r₁ t₁ r₂ t₂ d1 d2
    obtain ⟨O, n, r, c, hd, hs, ha⟩ := h c₁ (-n₁) c₂ (-n₂) r₁ (-(inner ℝ c₁ n₁ + t₁)) r₂
      (-(inner ℝ c₂ n₂ + t₂)) (D1 d1) (D1 d2)
    refine ⟨O, -n, r, inner ℝ O n - c, D3 hd, ?_, ?_⟩
    · rw [L1 c₁ r₁ n₁ t₁, ← L3 O r n c]; exact hs
    · rw [S1 c₂ r₂ n₂ t₂, ← S3 O r n c]; exact ha

theorem c36_equiv : c36 ↔ Blind.c36 := by
  constructor
  · intro h O r l hr hl
    obtain ⟨n, t, hd, hk⟩ := h O r l hr hl
    refine ⟨-n, O + r • n, -(inner ℝ O n + t), D1 hd, ?_, ?_⟩
    · rw [isLow_ball (by rw [norm_neg]; exact hd.2.1) hr, smul_neg, sub_neg_eq_add]
    · rw [← L1, ← secA, ← coneOn_eq]; exact hk
  · intro h c r k hr hk
    obtain ⟨n, W, c', hd, hW, hl⟩ := h c r k hr hk
    rw [isLow_ball hd.2.1 hr] at hW
    subst hW
    refine ⟨-n, inner ℝ c n - c', D3 hd, ?_⟩
    rw [← L3, ← secB, coneOn_eq, smul_neg, ← sub_eq_add_neg]; exact hl

theorem c37_equiv : c37 ↔ Blind.c37 := by
  constructor
  · intro h O n r c hd hc
    obtain ⟨hr, hn, habs⟩ := hd
    rw [abs_lt] at habs
    have := h O (-n) r (inner ℝ O n - c) (by rw [norm_neg]; exact hn) (by linarith) (by linarith)
    simp only [neg_neg, neg_sub] at this
    rw [L4 O r n c, L3 O r n c, S4 O r n c, S3 O r n c]; exact this
  · intro h c n r t hn ht htr
    have := h c (-n) r (-(inner ℝ c n + t))
      ⟨by linarith, by rw [norm_neg]; exact hn, by rw [inner_neg_right, abs_lt]; constructor <;> linarith⟩
      (by rw [inner_neg_right]; linarith)
    simp only [neg_neg] at this
    rw [L1 c r n t, L2 c r n t, S1 c r n t, S2 c r n t]; exact this

theorem c38_equiv : c38 ↔ Blind.c38 := by
  constructor
  · intro h O n r c hd hc
    obtain ⟨hr, hn, habs⟩ := hd
    rw [abs_lt] at habs
    have := h O (-n) r (inner ℝ O n - c) (by rw [norm_neg]; exact hn) (by linarith) (by linarith)
    simp only [neg_neg, neg_sub] at this
    obtain ⟨h1, h2, h3⟩ := this
    dsimp only
    rw [L4 O r n c, L3 O r n c, S4 O r n c, S3 O r n c]
    refine ⟨h1.trans ?_, h2, h3⟩
    rw [show O - r • n = O + (-r) • n by rw [neg_smul, sub_eq_add_neg], dist_line O n hn,
      dist_line O n hn, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    congr 1 <;> ring
  · intro h c n r t hn ht htr
    have := h c (-n) r (-(inner ℝ c n + t))
      ⟨by linarith, by rw [norm_neg]; exact hn, by rw [inner_neg_right, abs_lt]; constructor <;> linarith⟩
      (by rw [inner_neg_right]; linarith)
    simp only [neg_neg] at this
    obtain ⟨h1, h2, h3⟩ := this
    dsimp only
    rw [L1 c r n t, L2 c r n t, S1 c r n t, S2 c r n t]
    refine ⟨h1.trans ?_, h2, h3⟩
    have hM : (-(inner ℝ c n + t) - inner ℝ c (-n)) • -n = t • n := by
      rw [inner_neg_right, smul_neg, ← neg_smul]; congr 1; ring
    rw [hM, show c + r • -n = c + (-r) • n by rw [smul_neg, neg_smul],
      show c - r • -n = c + r • n by rw [smul_neg, sub_neg_eq_add], dist_line c n hn,
      dist_line c n hn, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    congr 1 <;> ring

theorem c39_equiv : c39 ↔ Blind.c39 := by
  constructor
  · intro h O n r c hd hc heq O' n' r' c' hd' ha
    obtain ⟨hr, hn, habs⟩ := hd
    rw [abs_lt] at habs
    have := h O (-n) r (inner ℝ O n - c) (by rw [norm_neg]; exact hn) (by linarith) (by linarith)
      (by linear_combination heq) O' (-n') r' (inner ℝ O' n' - c') (D3 hd')
      (by simp only [neg_neg, neg_sub]; rw [S3, S4] at ha; exact ha)
    rw [L3 O' r' n' c', L4 O r n c]
    simp only [neg_neg, neg_sub] at this
    exact this
  · intro h c n r t hn ht htr heq c' n' r' t' hd' ha
    have hd : Blind.SegData c r (-n) (-(inner ℝ c n + t)) :=
      ⟨by linarith, by rw [norm_neg]; exact hn, by rw [inner_neg_right, abs_lt]; constructor <;> linarith⟩
    have := h c (-n) r (-(inner ℝ c n + t)) hd (by rw [inner_neg_right]; linarith)
      (by rw [inner_neg_right]; linear_combination heq) c' (-n') r' (-(inner ℝ c' n' + t')) (D1 hd')
      (by simp only [neg_neg]; rw [← S1 c' r' n' t', ← S2 c r n t]; exact ha)
    rw [L1 c' r' n' t', L2 c r n t]
    simp only [neg_neg] at this
    exact this

theorem c40_equiv : c40 ↔ Blind.c40 := by
  constructor
  · intro h O n r hr hn O' n' r' c' hd' ha
    rw [S3 O' r' n' c', S3 O r n (inner ℝ O n), sub_self] at ha
    have := h O (-n) r hr (by rw [norm_neg]; exact hn) O' (-n') r' (inner ℝ O' n' - c') (D3 hd') ha
    rw [L3 O' r' n' c', L3 O r n (inner ℝ O n), sub_self]; exact this
  · intro h c n r hr hn c' n' r' t' hd' ha
    have k1 : Blind.capS c r (-n) (inner ℝ c (-n)) = Hb.segSurf c r n 0 := by
      rw [S1, inner_neg_right, add_zero]
    have k2 : Blind.seg c r (-n) (inner ℝ c (-n)) = Hb.seg c r n 0 := by
      rw [L1, inner_neg_right, add_zero]
    have := h c (-n) r hr (by rw [norm_neg]; exact hn) c' (-n') r' (-(inner ℝ c' n' + t')) (D1 hd')
      (by rw [← S1 c' r' n' t', k1]; exact ha)
    rw [L1 c' r' n' t', ← k2]; exact this

theorem c43_equiv : c43 ↔ Blind.c43 := by
  constructor
  · intro h a b x hb hab hx
    obtain ⟨n, -, hn⟩ := h a b x hb hab hx
    exact ⟨n, hn⟩
  · intro h a b m hb hab hm
    obtain ⟨n, hn⟩ := h a b m hb hab hm
    refine ⟨n, ?_, hn⟩
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp at hn; linarith
    · exact h0

theorem c44_equiv : c44 ↔ Blind.c44 := by
  constructor
  · intro h f ⟨v, hv, hf⟩ t₁ t₂ t₃ t₄ h1 h2
    set w : Pt := v • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hwdef
    have hw : ‖w‖ = v := by
      simp [hwdef, norm_smul, abs_of_pos hv]
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact hv)
    have := h 0 w hw0 t₁ t₂ t₃ t₄ h1 h2
    rw [dist_motion' _ _ _ h1, dist_motion' _ _ _ h2, mul_div_mul_right _ _ (norm_pos_iff.2 hw0).ne'] at this
    rw [hf t₁ t₂, hf t₃ t₄, mul_div_mul_left _ _ hv.ne']
  · intro h P₀ w hw τ₁ τ₁' τ₂ τ₂' h1 h2
    rw [Hb.dist_motion _ _ _ _ h1, Hb.dist_motion _ _ _ _ h2]
    have := h (fun τ => τ * ‖w‖) ⟨‖w‖, norm_pos_iff.2 hw, fun s t => by ring⟩ τ₁ τ₁' τ₂ τ₂' h1 h2
    rw [← sub_mul, ← sub_mul] at this
    exact this

theorem c45_equiv : c45 ↔ Blind.c45 := by
  constructor
  · intro h f g ⟨v₁, hv₁, hf⟩ ⟨v₂, hv₂, hg⟩ t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ h1 h2 h3 h4 e1 e2
    set w : Pt := v₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hwdef
    set v : Pt := v₂ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) with hvdef
    set Q₀ : Pt := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with hQdef
    have hw0 : w ≠ 0 := by
      rw [hwdef]; exact smul_ne_zero hv₁.ne' (by simp)
    have hv0 : v ≠ 0 := by
      rw [hvdef]; exact smul_ne_zero hv₂.ne' (by simp)
    have hne : line[ℝ, (0 : Pt), 0 + w] ≠ line[ℝ, Q₀, Q₀ + v] := by
      intro heq
      have hm : Q₀ ∈ line[ℝ, (0 : Pt), 0 + w] := heq ▸ left_mem_affineSpan_pair ℝ _ _
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hm
      have := congrArg (fun x : Pt => x 1) hr
      simp [AffineMap.lineMap_apply_module, hwdef, hQdef] at this
    have := h 0 w Q₀ v hw0 hv0 hne t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ h1 h2 h3 h4 e1 e2
    rw [dist_motion' _ _ _ h1, dist_motion' _ _ _ h2, Hb.dist_motion _ _ _ _ h3, Hb.dist_motion _ _ _ _ h4,
      mul_div_mul_right _ _ (norm_pos_iff.2 hw0).ne', mul_div_mul_right _ _ (norm_pos_iff.2 hv0).ne'] at this
    rw [hf t₁ t₂, hf t₃ t₄, hg s₁ s₂, hg s₃ s₄, mul_div_mul_left _ _ hv₁.ne',
      mul_div_mul_left _ _ hv₂.ne']
    exact this
  · intro h P₀ w Q₀ v hw hv _ σ₁ σ₁' σ₂ σ₂' ρ₁ ρ₁' ρ₂ ρ₂' h1 h2 h3 h4 e1 e2
    rw [Hb.dist_motion _ _ _ _ h1, Hb.dist_motion _ _ _ _ h2, Hb.dist_motion _ _ _ _ h3,
      Hb.dist_motion _ _ _ _ h4]
    have := h (fun τ => τ * ‖w‖) (fun τ => τ * ‖v‖) ⟨‖w‖, norm_pos_iff.2 hw, fun s t => by ring⟩
      ⟨‖v‖, norm_pos_iff.2 hv, fun s t => by ring⟩ σ₁ σ₁' σ₂ σ₂' ρ₁ ρ₁' ρ₂ ρ₂' h1 h2 h3 h4 e1 e2
    rw [← sub_mul, ← sub_mul, ← sub_mul, ← sub_mul] at this
    exact this

theorem c49_equiv : c49 ↔ Blind.c49 := by
  constructor
  · intro h K A B l h1 h2 h3 h4 h5
    obtain ⟨X, F, hX, h6, h7, hk⟩ := h K A B l h1 (by rw [dist_comm A K, dist_comm B K]; exact h2)
      (by rw [dist_comm A K]; exact h3) h4 h5
    exact ⟨F, X, by rw [dist_comm K X, dist_comm K A]; exact hX, h6, h7, hk⟩
  · intro h O A B k h1 h2 h3 h4 h5
    obtain ⟨F, P, hP, h6, h7, hk⟩ := h O A B k h1 (by rw [dist_comm O A, dist_comm O B]; exact h2)
      (by rw [dist_comm O A]; exact h3) h4 h5
    exact ⟨P, F, by rw [dist_comm P O, dist_comm A O]; exact hP, h6, h7, hk⟩

theorem c50_equiv : c50 ↔ Blind.c50 := by
  constructor
  · intro h K A B l h1 h2 h3 h4
    obtain ⟨X, F, hX, h6, h7, hk⟩ := h K A B l h1 (by rw [dist_comm A K, dist_comm B K]; exact h2)
      (by rw [dist_comm A K]; exact h3) h4
    exact ⟨F, X, by rw [dist_comm K X, dist_comm K A]; exact hX, h6, h7, by rw [dist_comm F X]; exact hk⟩
  · intro h O A B k h1 h2 h3 h4
    obtain ⟨R, P, hP, h6, h7, hk⟩ := h O A B k h1 (by rw [dist_comm O A, dist_comm O B]; exact h2)
      (by rw [dist_comm O A]; exact h3) h4
    exact ⟨P, R, by rw [dist_comm P O, dist_comm A O]; exact hP, h6, h7, by rw [dist_comm P R]; exact hk⟩

theorem c11_equiv : c11 ↔ Blind.c11 := by
  constructor
  · intro h K Sf O u hf m hm hmu T hT hTm v hv hvm hline n hn hnv hnm
    obtain ⟨s, hs⟩ := fig_of_blind hf
    obtain ⟨htouch, hsing⟩ := h (O + s • u) u K Sf hs m hm hmu T v hT
      (by rw [inner_shift T O u m s hmu]; exact hTm) hv hvm
      (fun t ht => by by_contra h0; exact hline t h0 ht) n hn hnv hnm
    exact ⟨(tan_iff hn).2 htouch, fun x hx hx0 => (of_plane_singleton hsing x).1 ⟨hx, hx0⟩⟩
  · intro h V e S F hf m hm hme T u hT hTm hu hum hline n hn hnu hnm
    obtain ⟨s, hs⟩ := blind_of_fig hf
    obtain ⟨htan, huniq⟩ := h S F (V - s • e) e hs m hm hme T hT
      (by rw [inner_shift' T V e m s hme]; exact hTm) u hu hum (fun t ht hin => ht (hline t hin))
      n hn hnu hnm
    have hTS : T ∈ S := by
      obtain ⟨-, ⟨x, hx, hx0⟩, -⟩ := htan
      rw [← huniq x hx hx0]; exact hx
    exact ⟨(tan_iff hn).1 htan, plane_singleton fun x =>
      ⟨fun hx => huniq x hx.1 hx.2, by rintro rfl; exact ⟨hTS, by simp⟩⟩⟩

private lemma c48_aux {K A X : Pt} (hKA : K ≠ A) (hperp : inner ℝ (X - A) (K - A) = 0) :
    Wbtw ℝ K (K + (dist K A / dist K X) • (X - K)) X ∧
      dist (K + (dist K A / dist K X) • (X - K)) K = dist A K ∧
      ∀ X', Wbtw ℝ K X' X → dist X' K = dist A K → X' = K + (dist K A / dist K X) • (X - K) := by
  have hpy : ‖X - K‖ ^ 2 = ‖X - A‖ ^ 2 + ‖K - A‖ ^ 2 := by
    rw [show X - K = (X - A) - (K - A) by abel, norm_sub_sq_real, hperp]; ring
  have hKA' : 0 < ‖K - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hKA)
  have hle : ‖K - A‖ ≤ ‖X - K‖ := by nlinarith [norm_nonneg (X - A), norm_nonneg (X - K)]
  have hXK : 0 < ‖X - K‖ := lt_of_lt_of_le hKA' hle
  rw [dist_eq_norm K A, dist_comm K X, dist_eq_norm X K, dist_eq_norm A K, norm_sub_rev A K]
  refine ⟨show _ ∈ AffineMap.lineMap K X '' Set.Icc (0 : ℝ) 1 from
    ⟨‖K - A‖ / ‖X - K‖, ⟨by positivity, (div_le_one hXK).2 hle⟩,
      by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hXK.ne']
  · rintro X' ⟨s, ⟨hs0, -⟩, rfl⟩ hd
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hd ⊢
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at hd
    have : s = ‖K - A‖ / ‖X - K‖ := by rw [eq_div_iff hXK.ne']; exact hd
    rw [this, add_comm]

theorem c48_equiv : c48 ↔ Blind.c48 := by
  constructor
  · intro h K A ℓ hKA hℓ
    obtain ⟨Z, hZ, hZA, hall⟩ := h K A ℓ (Ne.symm hKA) hℓ
    have hperp : inner ℝ (Z - A) (K - A) = 0 := by
      rw [show K - A = -(A - K) by abel, inner_neg_right, hZ, neg_zero]
    obtain ⟨hw, hd, -⟩ := c48_aux hKA hperp
    refine ⟨Z, hZA, hperp, ?_⟩
    have := hall _ hw hd
    rw [dist_comm A K] at this
    exact this
  · intro h O A s hAO hs
    obtain ⟨X, hXA, hperp, hlt⟩ := h O A s (Ne.symm hAO) hs
    have hperp' : inner ℝ (X - A) (A - O) = 0 := by
      rw [show A - O = -(O - A) by abel, inner_neg_right, hperp, neg_zero]
    obtain ⟨-, -, huniq⟩ := c48_aux (Ne.symm hAO) hperp
    refine ⟨X, hperp', hXA, fun X' hw hd => ?_⟩
    rw [huniq X' hw hd, dist_comm A O]
    exact hlt

end OldestOpen.Listed.r3u13
