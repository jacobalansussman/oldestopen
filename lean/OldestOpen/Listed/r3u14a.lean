import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u14, half a: Archimedes, On Spirals, Props. 8-28

Conventions (beyond the shared rules).
* The plane is `Pt`; areas are `area` (Lebesgue measure). The spiral (Archimedes' definition: a line turns
  uniformly about a fixed end `K` while a point moves uniformly along it from `K`) is placed anywhere: origin `K`,
  orthonormal pair `e₁, e₂` (`Ha.Frame`; `e₁` is the starting direction, either orientation), speed `c > 0`.
  After turning through `t ≥ 0` the point is at `Ha.sp K e₁ e₂ c t = K + (c t) (cos t e₁ + sin t e₂)`.
  The `k`-th turn is `t ∈ [2π(k-1), 2πk]`; the `k`-th circle has centre `K` and radius `2πkc`.
  "Forward" (`ἐπὶ τὰ προαγούμενα`) is the direction of the motion (increasing `t`).
* A line touching the spiral at the point with parameter `θ` (Props. 13-20) is read as the tangent line through that
  point in the direction of the motion's velocity (`Ha.tangent`); this is also how the tangent at the end of a turn is
  meant (R8).
* "Equal angles" between lines from the origin (Prop. 12) are equal angles swept by the turning line (R8: with
  unoriented angles at most `π` the claim fails on a technicality inside one turn).
* The arc of a circle with centre `K` and radius `r` from the starting line forward to a point `Q` (`Ha.fwdArc`) has
  length `r t`, `t ∈ (0, 2π]` the turning that brings the starting direction to `Q` (the whole circle when `Q` is on
  the starting line). Props. 14-15 take points strictly inside the first (second) turn, where the text's arcs
  between distinct points exist (not the ends of the turn).
* Prop. 10 and its corollary take at least two lines ("exceeding one another").
* Regions are polar regions about `K` (`Ha.polarReg`): directions `t ∈ [α, β]` and radii between `f t` and `g t`.
  The area bounded by the spiral of the `k`-th turn and the `k`-th line is `t ∈ [0, 2π]`, `0 ≤ ρ ≤ c (t + 2π(k-1))`.
  The areas of Prop. 27 are those added by each turn (the first area, then the rings between successive turns).
* A figure "of similar sectors" (Props. 21-23) is a union of sectors about `K` over consecutive equal angles; a
  circumscribed (inscribed) one contains (is contained in) the region, and each of its sectors touches the spiral:
  its arc passes through a point of the spiral.
* "Similar figures on the lines" (Prop. 10, cor.) are images of one figure `G` of positive finite area under
  `p ↦ b + x • U p`, `x` the line and `U` a linear isometry.
* Props. 8, 9 are verging (neusis) constructions: stated as existence only (R6).
-/

namespace OldestOpen.Listed.r3u14

open OldestOpen.Euclid MeasureTheory Set Real EuclideanGeometry
open scoped Pointwise

namespace Ha

/-- An orthonormal pair of directions. -/
def Frame (e₁ e₂ : Pt) : Prop := ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = (0 : ℝ)

/-- The unit direction at angle `t` from `e₁`. -/
noncomputable def dir (e₁ e₂ : Pt) (t : ℝ) : Pt := Real.cos t • e₁ + Real.sin t • e₂

/-- The derivative of `dir`. -/
noncomputable def dirD (e₁ e₂ : Pt) (t : ℝ) : Pt := (-Real.sin t) • e₁ + Real.cos t • e₂

/-- The point of the spiral after the line has turned through `t`. -/
noncomputable def sp (K e₁ e₂ : Pt) (c t : ℝ) : Pt := K + (c * t) • dir e₁ e₂ t

/-- The line touching the spiral at the point with parameter `θ`. -/
def tangent (K e₁ e₂ : Pt) (c θ : ℝ) : Set Pt :=
  {X | ∃ s : ℝ, X = sp K e₁ e₂ c θ + s • deriv (sp K e₁ e₂ c) θ}

/-- `ℓ` is the length of the arc of the circle (centre `K`, radius `r`) from the starting line forward to `Q`. -/
def fwdArc (K e₁ e₂ : Pt) (r : ℝ) (Q : Pt) (ℓ : ℝ) : Prop :=
  ∃ t ∈ Ioc 0 (2 * π), Q = K + r • dir e₁ e₂ t ∧ ℓ = r * t

/-- The polar region: directions `t ∈ [α, β]`, radii from `f t` to `g t`. -/
def polarReg (K e₁ e₂ : Pt) (α β : ℝ) (f g : ℝ → ℝ) : Set Pt :=
  {X | ∃ t ∈ Icc α β, ∃ ρ : ℝ, f t ≤ ρ ∧ ρ ≤ g t ∧ X = K + ρ • dir e₁ e₂ t}

/-- The `j`-th of `m` equal division angles of `[α, β]`. -/
noncomputable def ang (α β : ℝ) (m j : ℕ) : ℝ := α + j * ((β - α) / m)

/-- A figure of similar sectors: the sectors over the `j`-th equal angles, `j ∈ J`, with radii `r j`. -/
noncomputable def sectorFig (K e₁ e₂ : Pt) (α β : ℝ) (m : ℕ) (J : Finset ℕ) (r : ℕ → ℝ) : Set Pt :=
  ⋃ j ∈ J, polarReg K e₁ e₂ (ang α β m j) (ang α β m (j + 1)) (fun _ => 0) (fun _ => r j)

/-- About the region `t ∈ [α, β]`, `0 ≤ ρ ≤ f t`, a figure of similar sectors can be circumscribed and another
inscribed, the circumscribed exceeding the inscribed by less than any given area. -/
def SectorApprox (K e₁ e₂ : Pt) (α β : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ m : ℕ, 1 ≤ m ∧ ∃ (Jc Ji : Finset ℕ) (rc ri : ℕ → ℝ),
    Jc ⊆ Finset.range m ∧ Ji ⊆ Finset.range m ∧
    (∀ j ∈ Jc, 0 < rc j ∧ ∃ t ∈ Icc (ang α β m j) (ang α β m (j + 1)), f t = rc j) ∧
    (∀ j ∈ Ji, 0 < ri j ∧ ∃ t ∈ Icc (ang α β m j) (ang α β m (j + 1)), f t = ri j) ∧
    polarReg K e₁ e₂ α β (fun _ => 0) f ⊆ sectorFig K e₁ e₂ α β m Jc rc ∧
    sectorFig K e₁ e₂ α β m Ji ri ⊆ polarReg K e₁ e₂ α β (fun _ => 0) f ∧
    area (sectorFig K e₁ e₂ α β m Jc rc) - area (sectorFig K e₁ e₂ α β m Ji ri) < ε

/-- The figure similar to `G` described on a line of length `x`. -/
def simFig (G : Set Pt) (b : Pt) (U : Pt ≃ₗᵢ[ℝ] Pt) (x : ℝ) : Set Pt := (fun p => b + x • U p) '' G

variable {e₁ e₂ : Pt}

lemma inner_comb (h : Frame e₁ e₂) (u v u' v' : ℝ) :
    inner ℝ (u • e₁ + v • e₂) (u' • e₁ + v' • e₂) = u * u' + v * v' := by
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm]; exact h.2.2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h.1, h.2.1, h.2.2, h21]
  ring

lemma norm_comb (h : Frame e₁ e₂) (u v : ℝ) : ‖u • e₁ + v • e₂‖ = √(u ^ 2 + v ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_comb h]; ring_nf

lemma inner_e₁ (h : Frame e₁ e₂) (u v : ℝ) : inner ℝ (u • e₁ + v • e₂) e₁ = u := by
  have := inner_comb h u v 1 0; simpa using this

lemma inner_e₂ (h : Frame e₁ e₂) (u v : ℝ) : inner ℝ (u • e₁ + v • e₂) e₂ = v := by
  have := inner_comb h u v 0 1; simpa using this

lemma frame_dir (h : Frame e₁ e₂) (t : ℝ) : Frame (dir e₁ e₂ t) (dirD e₁ e₂ t) :=
  ⟨by rw [dir, norm_comb h, Real.cos_sq_add_sin_sq, Real.sqrt_one],
   by rw [dirD, norm_comb h, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one],
   by rw [dir, dirD, inner_comb h]; ring⟩

lemma hasDerivAt_sp (K : Pt) (c t : ℝ) :
    HasDerivAt (sp K e₁ e₂ c) (c • dir e₁ e₂ t + (c * t) • dirD e₁ e₂ t) t := by
  have h1 : HasDerivAt (fun y => Real.cos y • e₁ + Real.sin y • e₂)
      ((-Real.sin t) • e₁ + Real.cos t • e₂) t :=
    ((Real.hasDerivAt_cos t).smul_const e₁).add ((Real.hasDerivAt_sin t).smul_const e₂)
  have h2 : HasDerivAt (fun y => c * y) c t := by simpa using (hasDerivAt_id t).const_mul c
  have h3 := (h2.smul h1).const_add K
  have e : sp K e₁ e₂ c = fun y => K + (c * y) • (Real.cos y • e₁ + Real.sin y • e₂) := rfl
  rw [e]
  convert h3 using 1
  simp only [dir, dirD]
  abel

lemma deriv_sp (K : Pt) (c t : ℝ) :
    deriv (sp K e₁ e₂ c) t = c • dir e₁ e₂ t + (c * t) • dirD e₁ e₂ t :=
  (hasDerivAt_sp K c t).deriv

lemma dist_sp (h : Frame e₁ e₂) (K : Pt) (c θ : ℝ) : dist K (sp K e₁ e₂ c θ) = |c * θ| := by
  rw [dist_comm, dist_eq_norm, sp, add_sub_cancel_left, norm_smul, (frame_dir h θ).1, mul_one,
    Real.norm_eq_abs]

lemma ang_inj {a b : ℝ} (ha : a ∈ Ioc 0 (2 * π)) (hb : b ∈ Ioc 0 (2 * π))
    (hc : Real.cos a = Real.cos b) (hs : Real.sin a = Real.sin b) : a = b := by
  have h1 : Real.cos (a - b) = 1 := by
    rw [Real.cos_sub, hc, hs]; linear_combination Real.cos_sq_add_sin_sq b
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (a - b)).1 h1
  have hpi := Real.pi_pos
  have h4 : (n : ℝ) < 1 := by
    by_contra hh; push_neg at hh; nlinarith [ha.1, ha.2, hb.1, hb.2]
  have h5 : (-1 : ℝ) < n := by
    by_contra hh; push_neg at hh; nlinarith [ha.1, ha.2, hb.1, hb.2]
  have h6 : n < 1 := by exact_mod_cast h4
  have h7 : -1 < n := by exact_mod_cast h5
  have : n = 0 := by omega
  subst this
  simp at hn
  linarith

lemma arc_val (h : Frame e₁ e₂) {K Q : Pt} {R ℓ θ' θ : ℝ} (hR : R ≠ 0) (hθ' : θ' ∈ Ioc 0 (2 * π))
    (hQ : Q = K + R • dir e₁ e₂ θ) (hc : Real.cos θ' = Real.cos θ) (hs : Real.sin θ' = Real.sin θ)
    (ha : fwdArc K e₁ e₂ R Q ℓ) : ℓ = R * θ' := by
  obtain ⟨t, ht, hQt, hℓ⟩ := ha
  rw [hQ] at hQt
  have h1 : R • dir e₁ e₂ t = R • dir e₁ e₂ θ := (add_left_cancel hQt).symm
  have h2 : dir e₁ e₂ t = dir e₁ e₂ θ := smul_right_injective Pt hR h1
  have hct : Real.cos t = Real.cos θ := by
    have := congrArg (fun x => inner ℝ x e₁) h2
    simpa only [dir, inner_e₁ h] using this
  have hst : Real.sin t = Real.sin θ := by
    have := congrArg (fun x => inner ℝ x e₂) h2
    simpa only [dir, inner_e₂ h] using this
  have : t = θ' := ang_inj ht hθ' (hct.trans hc.symm) (hst.trans hs.symm)
  rw [hℓ, this]

lemma ray_circle (h : Frame e₁ e₂) {K Q : Pt} {c θ s R : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hs : 0 < s)
    (hQ : Q - K = s • (sp K e₁ e₂ c θ - K)) (hd : dist K Q = R) : Q = K + R • dir e₁ e₂ θ := by
  have e : Q - K = (s * (c * θ)) • dir e₁ e₂ θ := by rw [hQ, sp, add_sub_cancel_left, smul_smul]
  have hn : dist K Q = s * (c * θ) := by
    rw [dist_comm, dist_eq_norm, e, norm_smul, (frame_dir h θ).1, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  rw [← hd, hn, ← e]; abel

lemma perp_foot (h : Frame e₁ e₂) {K Z : Pt} {c θ : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ)
    (hZ : Z ∈ tangent K e₁ e₂ c θ) (hp : inner ℝ (Z - K) (dir e₁ e₂ θ) = (0 : ℝ)) :
    dist K Z = c * θ ^ 2 := by
  obtain ⟨s, hs⟩ := hZ
  rw [deriv_sp] at hs
  have hZK : Z - K = (c * θ + s * c) • dir e₁ e₂ θ + (s * (c * θ)) • dirD e₁ e₂ θ := by
    rw [hs, sp]; module
  have hF := frame_dir h θ
  rw [hZK, inner_e₁ hF] at hp
  have hs' : s = -θ := mul_left_cancel₀ hc.ne' (by linarith)
  rw [dist_comm, dist_eq_norm, hZK, hs', norm_comb hF,
    show (c * θ + -θ * c) ^ 2 + (-θ * (c * θ)) ^ 2 = (c * θ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

lemma perp_exists (h : Frame e₁ e₂) (K : Pt) (c θ : ℝ) :
    ∃ Z ∈ tangent K e₁ e₂ c θ, inner ℝ (Z - K) (dir e₁ e₂ θ) = (0 : ℝ) := by
  refine ⟨sp K e₁ e₂ c θ + (-θ) • deriv (sp K e₁ e₂ c) θ, ⟨-θ, rfl⟩, ?_⟩
  have hF := frame_dir h θ
  rw [deriv_sp, show sp K e₁ e₂ c θ + (-θ) • (c • dir e₁ e₂ θ + (c * θ) • dirD e₁ e₂ θ) - K
      = (c * θ + (-θ) * c) • dir e₁ e₂ θ + ((-θ) * (c * θ)) • dirD e₁ e₂ θ by rw [sp]; module,
    inner_e₁ hF]
  ring

lemma dir_nat (n : ℕ) : dir e₁ e₂ (2 * π * n) = e₁ := by
  have hc : Real.cos (2 * π * n) = 1 := by
    rw [show 2 * π * (n : ℝ) = n * (2 * π) by ring]; exact Real.cos_nat_mul_two_pi n
  have hs : Real.sin (2 * π * n) = 0 := by
    rw [show 2 * π * (n : ℝ) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]; exact Real.sin_nat_mul_pi _
  rw [dir, hc, hs]; simp

lemma tangent_end (h : Frame e₁ e₂) (K : Pt) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (∃ Z ∈ tangent K e₁ e₂ c (2 * π * n), inner ℝ (Z - K) e₁ = (0 : ℝ)) ∧
    ∀ Z ∈ tangent K e₁ e₂ c (2 * π * n), inner ℝ (Z - K) e₁ = (0 : ℝ) →
      dist K Z = c * (2 * π * n) ^ 2 := by
  have hd := dir_nat (e₁ := e₁) (e₂ := e₂) n
  refine ⟨?_, fun Z hZ hp => perp_foot h hc (by positivity) hZ (by rw [hd]; exact hp)⟩
  obtain ⟨Z, hZ, hp⟩ := perp_exists h K c (2 * π * n)
  exact ⟨Z, hZ, by rw [hd] at hp; exact hp⟩

lemma obtuse (h : Frame e₁ e₂) (K : Pt) {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    π / 2 < ∠ K (sp K e₁ e₂ c θ) (sp K e₁ e₂ c θ + deriv (sp K e₁ e₂ c) θ) ∧
    ∠ K (sp K e₁ e₂ c θ) (sp K e₁ e₂ c θ - deriv (sp K e₁ e₂ c) θ) < π / 2 ∧
    ∠ K (sp K e₁ e₂ c θ) (sp K e₁ e₂ c θ + deriv (sp K e₁ e₂ c) θ) ≠
      ∠ K (sp K e₁ e₂ c θ) (sp K e₁ e₂ c θ - deriv (sp K e₁ e₂ c) θ) := by
  have hF := frame_dir h θ
  have eK : K - sp K e₁ e₂ c θ = (-(c * θ)) • dir e₁ e₂ θ + (0 : ℝ) • dirD e₁ e₂ θ := by
    rw [sp]; module
  have hin : inner ℝ (K - sp K e₁ e₂ c θ) (deriv (sp K e₁ e₂ c) θ) < (0 : ℝ) := by
    rw [eK, deriv_sp, inner_comb hF]; nlinarith [mul_pos (mul_pos hc hθ) hc]
  have a1 : π / 2 < ∠ K (sp K e₁ e₂ c θ) (sp K e₁ e₂ c θ + deriv (sp K e₁ e₂ c) θ) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left]
    exact InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.1 hin
  have a2 : ∠ K (sp K e₁ e₂ c θ) (sp K e₁ e₂ c θ - deriv (sp K e₁ e₂ c) θ) =
      π - ∠ K (sp K e₁ e₂ c θ) (sp K e₁ e₂ c θ + deriv (sp K e₁ e₂ c) θ) := by
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
      add_sub_cancel_left, sub_sub_cancel_left, InnerProductGeometry.angle_neg_right]
  refine ⟨a1, by rw [a2]; linarith, fun heq => ?_⟩
  rw [a2] at heq; linarith

lemma sum_lin (n : ℕ) (a : ℝ) : ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * a = a * n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_sq (n : ℕ) (a : ℝ) :
    ∑ i ∈ Finset.range n, (((i : ℝ) + 1) * a) ^ 2 = a ^ 2 * n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sumA (k : ℕ) (m d : ℝ) : ∑ i ∈ Finset.range k, (m + ((i : ℝ) + 1) * d) ^ 2 =
    k * m ^ 2 + m * d * k * (k + 1) + d ^ 2 * k * (k + 1) * (2 * k + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sumB (k : ℕ) (m d : ℝ) : ∑ i ∈ Finset.range k, (m + (i : ℝ) * d) ^ 2 =
    k * m ^ 2 + m * d * k * (k - 1) + d ^ 2 * (k - 1) * k * (2 * k - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sim_area (G : Set Pt) (b : Pt) (U : Pt ≃ₗᵢ[ℝ] Pt) (x : ℝ) :
    area (simFig G b U x) = x ^ 2 * area G := by
  have hU : volume (U '' G) = volume G := by
    rw [show U '' G = U.symm ⁻¹' G from Set.ext fun y =>
      ⟨fun ⟨z, hz, hzy⟩ => by rw [Set.mem_preimage, ← hzy, U.symm_apply_apply]; exact hz,
        fun hy => ⟨U.symm y, hy, U.apply_symm_apply y⟩⟩]
    have hmp := (U.symm).measurePreserving
    have := MeasurableEquiv.map_apply (U.symm.toHomeomorph.toMeasurableEquiv)
      (μ := (volume : Measure Pt)) G
    change Measure.map (⇑U.symm) volume G = _ at this
    rw [hmp.map_eq] at this
    exact this.symm
  have e1 : simFig G b U x = (fun y => y + b) '' (x • (U '' G)) := by
    rw [simFig, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr (fun p _ => add_comm _ _)
  rw [area, e1, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_smul, hU,
    finrank_euclideanSpace_fin, area, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_of_nonneg (sq_nonneg x)]

end Ha

/-- `archimedes-on-spirals-p8`: Given a circle, a chord shorter than the diameter and the tangent at its end, for a ratio less than half-chord : distance of chord from centre, a line from the centre exists whose part between chord and circle is to the tangent part in that ratio. -/
def c01 : Prop :=
  ∀ (K Γ A : Pt) (r : ℝ), 0 < r → dist Γ K = r → dist A K = r → Γ ≠ A → dist Γ A < 2 * r →
    ∀ ρ : ℝ, 0 < ρ → ρ < (dist Γ A / 2) / dist K (midpoint ℝ Γ A) →
      ∃ E B I : Pt, E ∈ segment ℝ Γ A ∧ dist B K = r ∧ inner ℝ (I - Γ) (K - Γ) = (0 : ℝ) ∧
        Wbtw ℝ K E B ∧ Wbtw ℝ K B I ∧ I ≠ Γ ∧ dist E B = ρ * dist Γ I

/-- `archimedes-on-spirals-p9`: As c01 with the chord produced beyond its end, for a ratio greater than half-chord : distance from centre. -/
def c02 : Prop :=
  ∀ (K Γ A : Pt) (r : ℝ), 0 < r → dist Γ K = r → dist A K = r → Γ ≠ A → dist Γ A < 2 * r →
    ∀ ρ : ℝ, (dist Γ A / 2) / dist K (midpoint ℝ Γ A) < ρ →
      ∃ E B I : Pt, Wbtw ℝ E Γ A ∧ E ≠ Γ ∧ dist B K = r ∧ inner ℝ (I - Γ) (K - Γ) = (0 : ℝ) ∧
        Wbtw ℝ K B E ∧ Wbtw ℝ K B I ∧ I ≠ Γ ∧ dist B E = ρ * dist Γ I

/-- `archimedes-on-spirals-p10`: For every n >= 2 and a > 0, with lines a, 2a, ..., na: n(na)^2 + (na)^2 + a(a+2a+...+na) = 3(a^2+(2a)^2+...+(na)^2). -/
def c03 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a →
    (n : ℝ) * ((n : ℝ) * a) ^ 2 + ((n : ℝ) * a) ^ 2 + a * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) * a =
      3 * ∑ i ∈ Finset.range n, (((i : ℝ) + 1) * a) ^ 2

theorem c03_true : c03 := by
  intro n _ a _
  rw [Ha.sum_lin, Ha.sum_sq]; ring

/-- `archimedes-on-spirals-p10c`: For n >= 2 lines a, 2a, ..., na: n(na)^2 < 3 sum (ia)^2 and 3 sum_{i<n} (ia)^2 < n(na)^2; and the same strict inequalities for areas of figures similar to one figure G (0 < area < infinity) on those lines (images p -> b + x U p). -/
def c04 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a →
    ((n : ℝ) * ((n : ℝ) * a) ^ 2 < 3 * ∑ i ∈ Finset.range n, (((i : ℝ) + 1) * a) ^ 2 ∧
      3 * ∑ i ∈ Finset.range (n - 1), (((i : ℝ) + 1) * a) ^ 2 < (n : ℝ) * ((n : ℝ) * a) ^ 2) ∧
    ∀ G : Set Pt, 0 < volume G → volume G < ⊤ →
      ∀ (b b' : ℕ → Pt) (U U' : ℕ → (Pt ≃ₗᵢ[ℝ] Pt)),
        (∑ i ∈ Finset.range n, area (Ha.simFig G (b' i) (U' i) ((n : ℝ) * a)) <
            3 * ∑ i ∈ Finset.range n, area (Ha.simFig G (b i) (U i) (((i : ℝ) + 1) * a))) ∧
        3 * ∑ i ∈ Finset.range (n - 1), area (Ha.simFig G (b i) (U i) (((i : ℝ) + 1) * a)) <
            ∑ i ∈ Finset.range n, area (Ha.simFig G (b' i) (U' i) ((n : ℝ) * a))

theorem c04_true : c04 := by
  intro n hn a ha
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 3 * (∑ i ∈ Finset.range (k + 1), (((i : ℝ) + 1) * a) ^ 2) -
      ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * a) ^ 2 = a ^ 2 * ((k : ℝ) + 1) * (3 * k + 4) / 2 := by
    rw [Ha.sum_sq]; push_cast; ring
  have h2 : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * a) ^ 2 -
      3 * (∑ i ∈ Finset.range k, (((i : ℝ) + 1) * a) ^ 2) = a ^ 2 * ((k : ℝ) + 1) * (3 * k + 2) / 2 := by
    rw [Ha.sum_sq]; push_cast; ring
  have p1 : 0 < a ^ 2 * ((k : ℝ) + 1) * (3 * k + 4) / 2 := by positivity
  have p2 : 0 < a ^ 2 * ((k : ℝ) + 1) * (3 * k + 2) / 2 := by positivity
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  intro G hG0 hGt b b' U U'
  have hA : 0 < area G := ENNReal.toReal_pos hG0.ne' hGt.ne
  simp only [Ha.sim_area]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  constructor <;> nlinarith [mul_pos p1 hA, mul_pos p2 hA]

/-- `archimedes-on-spirals-p11`: For n ≥ 2, m, d > 0 and lines m + i·d (i < n), greatest L = m + (n−1)d: (n−1)L² / Σ_{i=1}^{n−1}(m+id)² < L² / (L·m + (L−m)²/3) < (n−1)L² / Σ_{i=0}^{n−2}(m+id)². -/
def c05 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ m d : ℝ, 0 < m → 0 < d →
    ((n : ℝ) - 1) * (m + ((n : ℝ) - 1) * d) ^ 2 /
        (∑ i ∈ Finset.range (n - 1), (m + ((i : ℝ) + 1) * d) ^ 2) <
      (m + ((n : ℝ) - 1) * d) ^ 2 /
        ((m + ((n : ℝ) - 1) * d) * m + ((m + ((n : ℝ) - 1) * d) - m) ^ 2 / 3) ∧
    (m + ((n : ℝ) - 1) * d) ^ 2 /
        ((m + ((n : ℝ) - 1) * d) * m + ((m + ((n : ℝ) - 1) * d) - m) ^ 2 / 3) <
      ((n : ℝ) - 1) * (m + ((n : ℝ) - 1) * d) ^ 2 /
        (∑ i ∈ Finset.range (n - 1), (m + (i : ℝ) * d) ^ 2)

theorem c05_true : c05 := by
  intro n hn m d hm hd
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Ha.sumA, Ha.sumB]
  push_cast
  have e : ((k : ℝ) + 1) - 1 = k := by ring
  rw [e]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk' : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) ≤ k - 1 := by linarith
  have hL : 0 < m + k * d := by positivity
  have hD : 0 < (m + k * d) * m + ((m + k * d) - m) ^ 2 / 3 := by positivity
  have hB : 0 < k * m ^ 2 + m * d * k * (k + 1) + d ^ 2 * k * (k + 1) * (2 * k + 1) / 6 := by
    have h1 : 0 < (k : ℝ) * m ^ 2 := mul_pos hk' (by positivity)
    have h2 : 0 ≤ m * d * k * (k + 1) + d ^ 2 * k * (k + 1) * (2 * k + 1) / 6 := by positivity
    linarith
  have hB' : 0 < k * m ^ 2 + m * d * k * (k - 1) + d ^ 2 * (k - 1) * k * (2 * k - 1) / 6 := by
    have h1 : 0 < (k : ℝ) * m ^ 2 := mul_pos hk' (by positivity)
    have h2 : 0 ≤ m * d * k * (k - 1) := mul_nonneg (by positivity) hk1
    have h3 : 0 ≤ d ^ 2 * (k - 1) * k * (2 * k - 1) / 6 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg d) hk1) hk'.le) (by linarith)) (by norm_num)
    linarith
  constructor
  · rw [div_lt_div_iff₀ hB hD, ← sub_pos]
    have hp : 0 < (m + k * d) ^ 2 * (m * d * k + d ^ 2 * k * (3 * k + 1) / 6) := by positivity
    convert hp using 1; ring
  · rw [div_lt_div_iff₀ hD hB', ← sub_pos]
    have hq : 0 < m * d * k + d ^ 2 * k * (3 * k - 1) / 6 :=
      add_pos_of_pos_of_nonneg (by positivity)
        (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg d) hk'.le) (by linarith)) (by norm_num))
    have hp : 0 < (m + k * d) ^ 2 * (m * d * k + d ^ 2 * k * (3 * k - 1) / 6) := mul_pos (by positivity) hq
    convert hp using 1; ring

/-- `archimedes-on-spirals-p12`: For the Archimedean spiral (origin K, starting direction e1, point at distance c·t after the line has turned through t), in any turn k, if points of that turn are at turning angles θ0 < θ1 < ... < θm (m ≥ 2) increasing by a common step, the distances from K to consecutive points differ by the same amount. -/
def c06 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 2 ≤ m →
    ∀ (θ : ℕ → ℝ) (δ : ℝ), 0 < δ → (∀ i ≤ m, θ i ∈ Icc (2 * π * ((k : ℝ) - 1)) (2 * π * k)) →
      (∀ i < m, θ (i + 1) = θ i + δ) →
      ∀ i < m, dist K (Ha.sp K e₁ e₂ c (θ (i + 1))) - dist K (Ha.sp K e₁ e₂ c (θ i)) =
        dist K (Ha.sp K e₁ e₂ c (θ 1)) - dist K (Ha.sp K e₁ e₂ c (θ 0))

theorem c06_true : c06 := by
  intro K e₁ e₂ h c hc k hk m hm θ δ _ hθ hstep i hi
  have h0 : 0 ≤ 2 * π * ((k : ℝ) - 1) :=
    mul_nonneg (by positivity) (by have : (1 : ℝ) ≤ k := (by exact_mod_cast hk); linarith)
  have hd : ∀ j ≤ m, dist K (Ha.sp K e₁ e₂ c (θ j)) = c * θ j := fun j hj => by
    rw [Ha.dist_sp h, abs_of_nonneg (mul_nonneg hc.le (le_trans h0 (hθ j hj).1))]
  rw [hd (i + 1) (by omega), hd i (by omega), hd 1 (by omega), hd 0 (by omega), hstep i hi,
    hstep 0 (by omega)]
  ring

/-- `archimedes-on-spirals-p13`: A tangent line to the spiral (velocity direction) meets the spiral at one point only. -/
def c07 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ N : ℕ,
    ∀ θ₁ ∈ Icc 0 (2 * π * N), ∀ θ₂ ∈ Icc 0 (2 * π * N),
      Ha.tangent K e₁ e₂ c θ₁ = Ha.tangent K e₁ e₂ c θ₂ → Ha.sp K e₁ e₂ c θ₁ = Ha.sp K e₁ e₂ c θ₂

theorem c07_true : c07 := by
  intro K e₁ e₂ h c hc N θ₁ hθ₁ θ₂ hθ₂ hT
  have h11 : inner ℝ e₁ e₁ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h.1]; norm_num
  have h22 : inner ℝ e₂ e₂ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h.2.1]; norm_num
  have h12 : inner ℝ e₁ e₂ = (0 : ℝ) := h.2.2
  have h21 : inner ℝ e₂ e₁ = (0 : ℝ) := by rw [real_inner_comm]; exact h.2.2
  have dP : ∀ θ, Ha.sp K e₁ e₂ c θ - K =
      (c * θ * Real.cos θ) • e₁ + (c * θ * Real.sin θ) • e₂ := fun θ => by
    rw [Ha.sp, Ha.dir]; module
  have dV : ∀ θ, deriv (Ha.sp K e₁ e₂ c) θ =
      (c * Real.cos θ - c * θ * Real.sin θ) • e₁ + (c * Real.sin θ + c * θ * Real.cos θ) • e₂ :=
    fun θ => by rw [Ha.deriv_sp, Ha.dir, Ha.dirD]; module
  have m2 : Ha.sp K e₁ e₂ c θ₂ ∈ Ha.tangent K e₁ e₂ c θ₁ := by rw [hT]; exact ⟨0, by simp⟩
  have m3 : Ha.sp K e₁ e₂ c θ₂ + deriv (Ha.sp K e₁ e₂ c) θ₂ ∈ Ha.tangent K e₁ e₂ c θ₁ := by
    rw [hT]; exact ⟨1, by simp⟩
  obtain ⟨s, hs⟩ := m2
  obtain ⟨s', hs'⟩ := m3
  have hv : deriv (Ha.sp K e₁ e₂ c) θ₂ = (s' - s) • deriv (Ha.sp K e₁ e₂ c) θ₁ := by
    have h3 := hs'
    rw [hs] at h3
    rw [eq_sub_of_add_eq' h3]; module
  have hP : Ha.sp K e₁ e₂ c θ₂ - K = (Ha.sp K e₁ e₂ c θ₁ - K) + s • deriv (Ha.sp K e₁ e₂ c) θ₁ := by
    rw [hs]; abel
  rw [dP, dP, dV] at hP
  rw [dV, dV] at hv
  have E1 := congrArg (fun x => inner ℝ x e₁) hP
  have E2 := congrArg (fun x => inner ℝ x e₂) hP
  have E3 := congrArg (fun x => inner ℝ x e₁) hv
  have E4 := congrArg (fun x => inner ℝ x e₂) hv
  simp only [inner_add_left, real_inner_smul_left, h11, h12, h21, h22, mul_one, mul_zero, add_zero,
    zero_add] at E1 E2 E3 E4
  have p1 := Real.cos_sq_add_sin_sq θ₁
  have p2 := Real.cos_sq_add_sin_sq θ₂
  set l := s' - s
  have F1 : c ^ 2 * θ₂ ^ 2 = l * (c ^ 2 * θ₁ ^ 2) := by
    linear_combination (c * Real.sin θ₂ + c * θ₂ * Real.cos θ₂) * E1
      + (c * θ₁ * Real.cos θ₁ + s * (c * Real.cos θ₁ - c * θ₁ * Real.sin θ₁)) * E4
      - (c * Real.cos θ₂ - c * θ₂ * Real.sin θ₂) * E2
      - (c * θ₁ * Real.sin θ₁ + s * (c * Real.sin θ₁ + c * θ₁ * Real.cos θ₁)) * E3
      - c ^ 2 * θ₂ ^ 2 * p2 + l * c ^ 2 * θ₁ ^ 2 * p1
  have F2 : c ^ 2 * (1 + θ₂ ^ 2) = l ^ 2 * (c ^ 2 * (1 + θ₁ ^ 2)) := by
    linear_combination
      ((c * Real.cos θ₂ - c * θ₂ * Real.sin θ₂) + l * (c * Real.cos θ₁ - c * θ₁ * Real.sin θ₁)) * E3
      + ((c * Real.sin θ₂ + c * θ₂ * Real.cos θ₂) + l * (c * Real.sin θ₁ + c * θ₁ * Real.cos θ₁)) * E4
      - c ^ 2 * (1 + θ₂ ^ 2) * p2 + l ^ 2 * c ^ 2 * (1 + θ₁ ^ 2) * p1
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have G1 : θ₂ ^ 2 = l * θ₁ ^ 2 := mul_left_cancel₀ hc2 (by linear_combination F1)
  have G2 : 1 + θ₂ ^ 2 = l ^ 2 * (1 + θ₁ ^ 2) := mul_left_cancel₀ hc2 (by linear_combination F2)
  have H : θ₁ ^ 4 * (1 + θ₂ ^ 2) = θ₂ ^ 4 * (1 + θ₁ ^ 2) := by
    linear_combination θ₁ ^ 4 * G2 - (θ₂ ^ 2 + l * θ₁ ^ 2) * (1 + θ₁ ^ 2) * G1
  have key : ∀ x y : ℝ, 0 ≤ x → x < y → x ^ 4 * (1 + y ^ 2) ≠ y ^ 4 * (1 + x ^ 2) := by
    intro x y hx hxy hh
    have a1 : x ^ 2 < y ^ 2 := by nlinarith
    have a2 : 0 < x ^ 2 + y ^ 2 + x ^ 2 * y ^ 2 := by
      have := mul_nonneg (sq_nonneg x) (sq_nonneg y); nlinarith [sq_nonneg x]
    have := mul_pos (sub_pos.2 a1) a2
    nlinarith
  have heq : θ₁ = θ₂ := by
    rcases lt_trichotomy θ₁ θ₂ with hlt | heq | hgt
    · exact absurd H (key _ _ hθ₁.1 hlt)
    · exact heq
    · exact absurd H.symm (key _ _ hθ₂.1 hgt)
  rw [heq]

/-- `archimedes-on-spirals-p14`: For a spiral rho = c t (any origin, frame, c > 0) and two points with turning 0 < t1, t2 < 2pi, the radii to them are as the forward arcs of the first circle from the spiral's end to where the produced radii meet it. -/
def c08 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    ∀ θ₁ ∈ Ioo 0 (2 * π), ∀ θ₂ ∈ Ioo 0 (2 * π), ∀ (Q₁ Q₂ : Pt) (s₁ s₂ : ℝ), 0 < s₁ → 0 < s₂ →
      Q₁ - K = s₁ • (Ha.sp K e₁ e₂ c θ₁ - K) → Q₂ - K = s₂ • (Ha.sp K e₁ e₂ c θ₂ - K) →
      dist K Q₁ = 2 * π * c → dist K Q₂ = 2 * π * c →
      ∀ ℓ₁ ℓ₂ : ℝ, Ha.fwdArc K e₁ e₂ (2 * π * c) Q₁ ℓ₁ → Ha.fwdArc K e₁ e₂ (2 * π * c) Q₂ ℓ₂ →
        dist K (Ha.sp K e₁ e₂ c θ₁) / dist K (Ha.sp K e₁ e₂ c θ₂) = ℓ₁ / ℓ₂

theorem c08_true : c08 := by
  intro K e₁ e₂ h c hc θ₁ hθ₁ θ₂ hθ₂ Q₁ Q₂ s₁ s₂ hs₁ hs₂ hQ₁ hQ₂ hd₁ hd₂ ℓ₁ ℓ₂ ha₁ ha₂
  have q1 := Ha.ray_circle h hc hθ₁.1 hs₁ hQ₁ hd₁
  have q2 := Ha.ray_circle h hc hθ₂.1 hs₂ hQ₂ hd₂
  have l1 := Ha.arc_val h (by positivity) ⟨hθ₁.1, hθ₁.2.le⟩ q1 rfl rfl ha₁
  have l2 := Ha.arc_val h (by positivity) ⟨hθ₂.1, hθ₂.2.le⟩ q2 rfl rfl ha₂
  rw [l1, l2, Ha.dist_sp h, Ha.dist_sp h, abs_of_pos (mul_pos hc hθ₁.1), abs_of_pos (mul_pos hc hθ₂.1),
    div_eq_div_iff (mul_pos hc hθ₂.1).ne' (mul_pos (by positivity) hθ₂.1).ne']
  ring

/-- `archimedes-on-spirals-p15`: For points of the second turn, 2pi < t1, t2 < 4pi, the radii are as the forward arcs of the first circle plus the whole circumference. -/
def c09 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    ∀ θ₁ ∈ Ioo (2 * π) (4 * π), ∀ θ₂ ∈ Ioo (2 * π) (4 * π), ∀ (Q₁ Q₂ : Pt) (s₁ s₂ : ℝ), 0 < s₁ → 0 < s₂ →
      Q₁ - K = s₁ • (Ha.sp K e₁ e₂ c θ₁ - K) → Q₂ - K = s₂ • (Ha.sp K e₁ e₂ c θ₂ - K) →
      dist K Q₁ = 2 * π * c → dist K Q₂ = 2 * π * c →
      ∀ ℓ₁ ℓ₂ : ℝ, Ha.fwdArc K e₁ e₂ (2 * π * c) Q₁ ℓ₁ → Ha.fwdArc K e₁ e₂ (2 * π * c) Q₂ ℓ₂ →
        dist K (Ha.sp K e₁ e₂ c θ₁) / dist K (Ha.sp K e₁ e₂ c θ₂) =
          (ℓ₁ + 2 * π * (2 * π * c)) / (ℓ₂ + 2 * π * (2 * π * c))

theorem c09_true : c09 := by
  intro K e₁ e₂ h c hc θ₁ hθ₁ θ₂ hθ₂ Q₁ Q₂ s₁ s₂ hs₁ hs₂ hQ₁ hQ₂ hd₁ hd₂ ℓ₁ ℓ₂ ha₁ ha₂
  have hpi := Real.pi_pos
  have t1 : θ₁ - 2 * π ∈ Ioc 0 (2 * π) := ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  have t2 : θ₂ - 2 * π ∈ Ioc 0 (2 * π) := ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  have q1 := Ha.ray_circle h hc (by linarith [hθ₁.1]) hs₁ hQ₁ hd₁
  have q2 := Ha.ray_circle h hc (by linarith [hθ₂.1]) hs₂ hQ₂ hd₂
  have l1 := Ha.arc_val h (by positivity) t1 q1 (Real.cos_periodic.sub_eq θ₁)
    (Real.sin_periodic.sub_eq θ₁) ha₁
  have l2 := Ha.arc_val h (by positivity) t2 q2 (Real.cos_periodic.sub_eq θ₂)
    (Real.sin_periodic.sub_eq θ₂) ha₂
  rw [l1, l2, Ha.dist_sp h, Ha.dist_sp h, abs_of_pos (mul_pos hc (by linarith [hθ₁.1])),
    abs_of_pos (mul_pos hc (by linarith [hθ₂.1])),
    show 2 * π * c * (θ₁ - 2 * π) + 2 * π * (2 * π * c) = (2 * π) * (c * θ₁) by ring,
    show 2 * π * c * (θ₂ - 2 * π) + 2 * π * (2 * π * c) = (2 * π) * (c * θ₂) by ring,
    div_eq_div_iff (mul_pos hc (by linarith [hθ₂.1])).ne'
      (mul_pos (by positivity) (mul_pos hc (by linarith [hθ₂.1]))).ne']
  ring

/-- `archimedes-on-spirals-p16`: At a point of the first turn the tangent makes an obtuse angle with the radius on the forward side and an acute one behind. -/
def c10 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ θ ∈ Ioc 0 (2 * π),
    π / 2 < ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ + deriv (Ha.sp K e₁ e₂ c) θ) ∧
    ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ - deriv (Ha.sp K e₁ e₂ c) θ) < π / 2 ∧
    ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ + deriv (Ha.sp K e₁ e₂ c) θ) ≠
      ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ - deriv (Ha.sp K e₁ e₂ c) θ)

theorem c10_true : c10 := fun K _ _ h _ hc θ hθ => Ha.obtuse h K hc hθ.1

/-- `archimedes-on-spirals-p17`: As c10 for the second turn. -/
def c11 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ θ ∈ Icc (2 * π) (4 * π),
    π / 2 < ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ + deriv (Ha.sp K e₁ e₂ c) θ) ∧
    ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ - deriv (Ha.sp K e₁ e₂ c) θ) < π / 2 ∧
    ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ + deriv (Ha.sp K e₁ e₂ c) θ) ≠
      ∠ K (Ha.sp K e₁ e₂ c θ) (Ha.sp K e₁ e₂ c θ - deriv (Ha.sp K e₁ e₂ c) θ)

theorem c11_true : c11 := fun K _ _ h _ hc θ hθ =>
  Ha.obtuse h K hc (lt_of_lt_of_le (by positivity) hθ.1)

/-- `archimedes-on-spirals-p18`: The tangent at the end of the first turn cuts off on the perpendicular at the origin a length equal to the first circle's circumference. -/
def c12 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    (∃ Z ∈ Ha.tangent K e₁ e₂ c (2 * π), inner ℝ (Z - K) e₁ = (0 : ℝ)) ∧
    ∀ Z ∈ Ha.tangent K e₁ e₂ c (2 * π), inner ℝ (Z - K) e₁ = (0 : ℝ) →
      dist K Z = 2 * π * (2 * π * c)

theorem c12_true : c12 := by
  intro K e₁ e₂ h c hc
  have := Ha.tangent_end h K hc 1
  rw [show (2 : ℝ) * π * ((1 : ℕ) : ℝ) = 2 * π by push_cast; ring] at this
  exact ⟨this.1, fun Z hZ hp => by rw [this.2 Z hZ hp]; ring⟩

/-- `archimedes-on-spirals-p19`: The tangent at the end of the second turn cuts off twice the second circle's circumference. -/
def c13 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    (∃ Z ∈ Ha.tangent K e₁ e₂ c (4 * π), inner ℝ (Z - K) e₁ = (0 : ℝ)) ∧
    ∀ Z ∈ Ha.tangent K e₁ e₂ c (4 * π), inner ℝ (Z - K) e₁ = (0 : ℝ) →
      dist K Z = 2 * (2 * π * (4 * π * c))

theorem c13_true : c13 := by
  intro K e₁ e₂ h c hc
  have := Ha.tangent_end h K hc 2
  rw [show (2 : ℝ) * π * ((2 : ℕ) : ℝ) = 4 * π by push_cast; ring] at this
  exact ⟨this.1, fun Z hZ hp => by rw [this.2 Z hZ hp]; ring⟩

/-- `archimedes-on-spirals-p19c`: The tangent at the end of the n-th turn cuts off n times the n-th circle's circumference. -/
def c14 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ n : ℕ, 1 ≤ n →
    ∀ Z ∈ Ha.tangent K e₁ e₂ c (2 * π * n), inner ℝ (Z - K) e₁ = (0 : ℝ) →
      dist K Z = n * (2 * π * (2 * π * n * c))

theorem c14_true : c14 := by
  intro K e₁ e₂ h c hc n _ Z hZ hp
  rw [(Ha.tangent_end h K hc n).2 Z hZ hp]; ring

/-- `archimedes-on-spirals-p20`: For a tangent at a point inside the first turn, the perpendicular at the origin meets it, and the intercept equals the forward arc of the circle through the point. -/
def c15 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ θ ∈ Ioo 0 (2 * π),
    (∃ Z ∈ Ha.tangent K e₁ e₂ c θ, inner ℝ (Z - K) (Ha.sp K e₁ e₂ c θ - K) = (0 : ℝ)) ∧
    ∀ Z ∈ Ha.tangent K e₁ e₂ c θ, inner ℝ (Z - K) (Ha.sp K e₁ e₂ c θ - K) = (0 : ℝ) →
      ∀ ℓ : ℝ, Ha.fwdArc K e₁ e₂ (dist K (Ha.sp K e₁ e₂ c θ)) (Ha.sp K e₁ e₂ c θ) ℓ → dist K Z = ℓ

/-- `archimedes-on-spirals-p20c`: For a tangent at a non-end point of the k-th turn (k >= 2), the perpendicular to the radius at the origin meets the tangent, and the intercept equals (k-1) full circumferences of the circle through the point plus the forward arc. -/
def c16 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ k : ℕ, 2 ≤ k →
    ∀ θ ∈ Ioo (2 * π * ((k : ℝ) - 1)) (2 * π * k),
    (∃ Z ∈ Ha.tangent K e₁ e₂ c θ, inner ℝ (Z - K) (Ha.sp K e₁ e₂ c θ - K) = (0 : ℝ)) ∧
    ∀ Z ∈ Ha.tangent K e₁ e₂ c θ, inner ℝ (Z - K) (Ha.sp K e₁ e₂ c θ - K) = (0 : ℝ) →
      ∀ ℓ : ℝ, Ha.fwdArc K e₁ e₂ (dist K (Ha.sp K e₁ e₂ c θ)) (Ha.sp K e₁ e₂ c θ) ℓ →
        dist K Z = ((k : ℝ) - 1) * (2 * π * dist K (Ha.sp K e₁ e₂ c θ)) + ℓ

namespace Ha

variable {e₁ e₂ : Pt}

lemma tangent_mid (h : Frame e₁ e₂) (K : Pt) {c θ θ' : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hθ' : θ' ∈ Ioc 0 (2 * π)) (hcos : Real.cos θ' = Real.cos θ) (hsin : Real.sin θ' = Real.sin θ) :
    (∃ Z ∈ tangent K e₁ e₂ c θ, inner ℝ (Z - K) (sp K e₁ e₂ c θ - K) = (0 : ℝ)) ∧
    ∀ Z ∈ tangent K e₁ e₂ c θ, inner ℝ (Z - K) (sp K e₁ e₂ c θ - K) = (0 : ℝ) →
      ∀ ℓ : ℝ, fwdArc K e₁ e₂ (dist K (sp K e₁ e₂ c θ)) (sp K e₁ e₂ c θ) ℓ →
        dist K Z = c * θ ^ 2 ∧ ℓ = c * θ * θ' := by
  have hsp : sp K e₁ e₂ c θ - K = (c * θ) • dir e₁ e₂ θ := by rw [sp, add_sub_cancel_left]
  have hiff : ∀ Z : Pt, inner ℝ (Z - K) (sp K e₁ e₂ c θ - K) = (0 : ℝ) ↔
      inner ℝ (Z - K) (dir e₁ e₂ θ) = (0 : ℝ) := fun Z => by
    rw [hsp, real_inner_smul_right]
    constructor
    · intro h'; exact (mul_eq_zero.1 h').resolve_left (by positivity)
    · intro h'; rw [h', mul_zero]
  refine ⟨?_, ?_⟩
  · obtain ⟨Z, hZ, hp⟩ := perp_exists h K c θ
    exact ⟨Z, hZ, (hiff Z).2 hp⟩
  · intro Z hZ hp ℓ hℓ
    refine ⟨perp_foot h hc hθ.le hZ ((hiff Z).1 hp), ?_⟩
    have hdist : dist K (sp K e₁ e₂ c θ) = c * θ := by rw [dist_sp h, abs_of_pos (by positivity)]
    rw [hdist] at hℓ
    exact arc_val h (by positivity) hθ' rfl hcos hsin hℓ

end Ha

theorem c15_true : c15 := by
  intro K e₁ e₂ h c hc θ hθ
  have := Ha.tangent_mid h K hc hθ.1 ⟨hθ.1, hθ.2.le⟩ rfl rfl
  refine ⟨this.1, fun Z hZ hp ℓ hℓ => ?_⟩
  obtain ⟨a, b⟩ := this.2 Z hZ hp ℓ hℓ
  rw [a, b]; ring

theorem c16_true : c16 := by
  intro K e₁ e₂ h c hc k hk θ hθ
  have hpi := Real.pi_pos
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hθ0 : 0 < θ := lt_of_le_of_lt (by positivity) hθ.1
  have e : θ - 2 * π * ((k : ℝ) - 1) = θ - ((k - 1 : ℕ) : ℝ) * (2 * π) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ht : θ - 2 * π * ((k : ℝ) - 1) ∈ Ioc 0 (2 * π) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos : Real.cos (θ - 2 * π * ((k : ℝ) - 1)) = Real.cos θ := by
    rw [e]; exact (Real.cos_periodic.nat_mul (k - 1)).sub_eq θ
  have hsin : Real.sin (θ - 2 * π * ((k : ℝ) - 1)) = Real.sin θ := by
    rw [e]; exact (Real.sin_periodic.nat_mul (k - 1)).sub_eq θ
  have := Ha.tangent_mid h K hc hθ0 ht hcos hsin
  refine ⟨this.1, fun Z hZ hp ℓ hℓ => ?_⟩
  obtain ⟨a, b⟩ := this.2 Z hZ hp ℓ hℓ
  rw [a, b, Ha.dist_sp h, abs_of_pos (by positivity)]; ring

/-- `archimedes-on-spirals-p21`: For the area bounded by the spiral of first turn and its radii, for every e > 0 there are figures of similar sectors over equal consecutive angles, one containing and one contained in the area, each sector's radius attained by the spiral on its angle, differing in area by less than e. -/
def c17 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → Ha.SectorApprox K e₁ e₂ 0 (2 * π) (fun t => c * t)

/-- `archimedes-on-spirals-p22`: For the area bounded by the spiral of second turn and its radii, for every e > 0 there are figures of similar sectors over equal consecutive angles, one containing and one contained in the area, each sector's radius attained by the spiral on its angle, differing in area by less than e. -/
def c18 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    Ha.SectorApprox K e₁ e₂ 0 (2 * π) (fun t => c * (t + 2 * π))

/-- `archimedes-on-spirals-p23`: For the area bounded by the spiral of a part of one turn not starting at the origin and its radii, for every e > 0 there are figures of similar sectors over equal consecutive angles, one containing and one contained in the area, each sector's radius attained by the spiral on its angle, differing in area by less than e. -/
def c19 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ α β : ℝ, 0 < α → α < β → β - α < 2 * π →
    Ha.SectorApprox K e₁ e₂ α β (fun t => c * t)

/-- `archimedes-on-spirals-p24`: For the Archimedean spiral (origin K, starting direction e1, point at distance c·t after the line has turned through t), the area of the region bounded by the first turn and the first line equals one third of the area of the disc with centre K and radius 2πc. -/
def c20 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    area (Ha.polarReg K e₁ e₂ 0 (2 * π) (fun _ => 0) (fun t => c * t)) =
      area (Metric.closedBall K (2 * π * c)) / 3

/-- `archimedes-on-spirals-p25`: For the Archimedean spiral (origin K, starting direction e1, point at distance c·t after the line has turned through t), the area of the region bounded by the second turn and the second line is to the disc of radius 4πc as 7 : 12, and 7/12 = ((4πc)(2πc) + (2πc)²/3)/(4πc)². -/
def c21 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    area (Ha.polarReg K e₁ e₂ 0 (2 * π) (fun _ => 0) (fun t => c * (t + 2 * π))) /
        area (Metric.closedBall K (4 * π * c)) = 7 / 12 ∧
      (7 : ℝ) / 12 = ((4 * π * c) * (2 * π * c) + (4 * π * c - 2 * π * c) ^ 2 / 3) / (4 * π * c) ^ 2

/-- `archimedes-on-spirals-p25c`: For the Archimedean spiral (origin K, starting direction e1, point at distance c·t after the line has turned through t) and k ≥ 2, the area of the region bounded by the k-th turn and the k-th line is to the disc of radius 2πkc as (r_k·r_(k−1) + (r_k − r_(k−1))²/3) : r_k², with r_j = 2πjc. -/
def c22 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ k : ℕ, 2 ≤ k →
    area (Ha.polarReg K e₁ e₂ 0 (2 * π) (fun _ => 0) (fun t => c * (t + 2 * π * ((k : ℝ) - 1)))) /
        area (Metric.closedBall K (2 * π * k * c)) =
      ((2 * π * k * c) * (2 * π * ((k : ℝ) - 1) * c) +
          (2 * π * k * c - 2 * π * ((k : ℝ) - 1) * c) ^ 2 / 3) / (2 * π * k * c) ^ 2

/-- `archimedes-on-spirals-p26`: For the Archimedean spiral (origin K, starting direction e1, point at distance c·t after the line has turned through t) and 0 < α < β, β − α < 2π: area(directions [α,β], radii ≤ ct) / area(sector of radius cβ over [α,β]) = (cα·cβ + (cβ − cα)²/3)/(cβ)². -/
def c23 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ α β : ℝ, 0 < α → α < β → β - α < 2 * π →
    area (Ha.polarReg K e₁ e₂ α β (fun _ => 0) (fun t => c * t)) /
        area (Ha.polarReg K e₁ e₂ α β (fun _ => 0) (fun _ => c * β)) =
      ((c * α) * (c * β) + (c * β - c * α) ^ 2 / 3) / (c * β) ^ 2

/-- `archimedes-on-spirals-p27`: The areas added by successive turns are in the stated ratios (first area, then the rings between turns). -/
def c24 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c →
    (∀ k : ℕ, 3 ≤ k →
      area (Ha.polarReg K e₁ e₂ 0 (2 * π) (fun t => c * (t + 2 * π * ((k : ℝ) - 2)))
          (fun t => c * (t + 2 * π * ((k : ℝ) - 1)))) =
        ((k : ℝ) - 1) * area (Ha.polarReg K e₁ e₂ 0 (2 * π) (fun t => c * t) (fun t => c * (t + 2 * π)))) ∧
    area (Ha.polarReg K e₁ e₂ 0 (2 * π) (fun _ => 0) (fun t => c * t)) =
      area (Ha.polarReg K e₁ e₂ 0 (2 * π) (fun t => c * t) (fun t => c * (t + 2 * π))) / 6

/-- `archimedes-on-spirals-p28`: For the Archimedean spiral (origin K, starting direction e1, point at distance c·t after the line has turned through t), a turn k and points at angles 2π(k−1) < θ1 < θ2 < 2πk with r_i = cθ_i: area(directions [θ1,θ2], radii from ct to r2) / area(directions [θ1,θ2], radii from r1 to ct) = (r1 + ⅔(r2 − r1)) / (r1 + ⅓(r2 − r1)). -/
def c25 : Prop :=
  ∀ K e₁ e₂ : Pt, Ha.Frame e₁ e₂ → ∀ c : ℝ, 0 < c → ∀ k : ℕ, 1 ≤ k →
    ∀ θ₁ θ₂ : ℝ, 2 * π * ((k : ℝ) - 1) < θ₁ → θ₁ < θ₂ → θ₂ < 2 * π * k →
      area (Ha.polarReg K e₁ e₂ θ₁ θ₂ (fun t => c * t) (fun _ => c * θ₂)) /
          area (Ha.polarReg K e₁ e₂ θ₁ θ₂ (fun _ => c * θ₁) (fun t => c * t)) =
        (c * θ₁ + 2 / 3 * (c * θ₂ - c * θ₁)) / (c * θ₁ + 1 / 3 * (c * θ₂ - c * θ₁))

end OldestOpen.Listed.r3u14
