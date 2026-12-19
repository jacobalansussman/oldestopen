import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Hero of Alexandria, *Mechanica* (Arabic, ed. Nix), I.9 - II.7 (unit r3u34, half b)

Conventions (beyond the shared rules):
- The plane is `Pt` (Euclid/Basic); space is `EuclideanSpace ℝ (Fin 3)`; area and volume are Lebesgue measure.
- A figure "similar and similarly described" on a second line is the image of the first figure under a similarity
  (a map multiplying all distances by `k > 0`; such a map is a bijection, `Hb.SimMap`) whose ratio `k` is the ratio
  of the lines. A figure (plane or solid) is a bounded measurable set of positive area or volume.
- Hero's own definition of similar figures (I.12): rectilinear figures inscribed in the one have similar ones in the
  other.  `Hb.FigSim C D`: for every finite family of points of `C` there are points of `D` whose mutual distances
  are all `k` times those of the family, and conversely with `k⁻¹`.
- I.14 "a similar figure in a given ratio": the ratio of the figures (their areas), as in I.9-I.12.
- II.5 (helix): the side moves and turns uniformly; the triangle's leg equal to the side is laid along the side
  through the angle 0, the other leg along the base circle; `Hb.wrap` rolls the plane onto the cylinder of radius `r`.
- Statics claims (weights, forces, balances, instruments) are claims about the physical world and are not stated.
-/

namespace OldestOpen.Listed.r3u34

open EuclideanGeometry MeasureTheory OldestOpen.Euclid

namespace Hb

/-- A similarity of `ℝⁿ` with ratio `k`. -/
def SimMap {n : ℕ} (k : ℝ) (f : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < k ∧ ∀ x y, dist (f x) (f y) = k * dist x y

/-- Every finite family of points of `C` has a counterpart in `D` with all distances multiplied by `k`. -/
def PolySim {n : ℕ} (C D : Set (EuclideanSpace ℝ (Fin n))) (k : ℝ) : Prop :=
  ∀ (m : ℕ) (p : Fin m → EuclideanSpace ℝ (Fin n)), (∀ i, p i ∈ C) →
    ∃ q : Fin m → EuclideanSpace ℝ (Fin n), (∀ i, q i ∈ D) ∧ ∀ i j, dist (q i) (q j) = k * dist (p i) (p j)

/-- Hero's similar figures (I.12): rectilinear figures in each have similar ones in the other. -/
def FigSim {n : ℕ} (C D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ k : ℝ, 0 < k ∧ PolySim C D k ∧ PolySim D C k⁻¹

/-- Volume in space. -/
noncomputable def vol3 (s : Set (EuclideanSpace ℝ (Fin 3))) : ℝ := (volume s).toReal

/-- I.11: `ξ`, `ε` a position of the ruler: `ξ` on `δα` produced beyond `α`, `ε` on `δγ` produced beyond `γ`, the
ruler `ξε` through `β`, and `ηξ = ηε` for the centre `η`; `δ` completes the rectangle `αβγδ`. -/
def Pos28 (α β γ ξ ε : Pt) : Prop :=
  (∃ l : ℝ, 1 < l ∧ ξ = AffineMap.lineMap (α + γ - β) α l) ∧
  (∃ m : ℝ, 1 < m ∧ ε = AffineMap.lineMap (α + γ - β) γ m) ∧
  β ∈ line[ℝ, ξ, ε] ∧ dist (midpoint ℝ α γ) ξ = dist (midpoint ℝ α γ) ε

/-- II.5: rolling the plane onto the cylinder of radius `r` about the vertical axis. -/
noncomputable def wrap (r : ℝ) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.cos (x.1 / r), r * Real.sin (x.1 / r), x.2)

/-- II.5: the path of a point running uniformly down the side of height `h` (from the top end) while the side turns
uniformly once round the cylinder of radius `r`. -/
noncomputable def helix (r h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  (fun t : ℝ => (r * Real.cos (2 * Real.pi * t), r * Real.sin (2 * Real.pi * t), h * (1 - t))) '' Set.Icc 0 1

lemma vol_iso {n : ℕ} (g : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : volume (g '' S) = volume S := by
  set h := g.toRealAffineIsometryEquiv with hh
  set L := h.linearIsometryEquiv
  have hfx : ∀ x, g x = L x + h 0 := by
    intro x
    have e := h.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at e
    rw [← e, hh, IsometryEquiv.coeFn_toRealAffineIsometryEquiv]
  have himg : g '' S = (fun y => y + h 0) '' (L '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hfx x
  have hL : volume (L '' S) = volume S := by
    have hpre : L '' S = L.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨L.symm x, hx, by simp⟩
    rw [hpre]
    have hmp : MeasurePreserving L.symm.toHomeomorph.toMeasurableEquiv volume volume :=
      L.symm.measurePreserving
    exact hmp.measure_preimage_equiv S
  rw [himg, Set.image_add_right, measure_preimage_add_right, hL]

lemma vol_sim {n : ℕ} {k : ℝ} {f : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)} (hf : SimMap k f)
    (S : Set (EuclideanSpace ℝ (Fin n))) : volume (f '' S) = ENNReal.ofReal (k ^ n) * volume S := by
  obtain ⟨hk, hd⟩ := hf
  let g : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => k⁻¹ • f x
      invFun := fun y => f.symm (k • y)
      left_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hk.ne']
      right_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hk.ne']
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        show dist (k⁻¹ • f x) (k⁻¹ • f y) = dist x y
        rw [dist_smul₀, hd, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), ← mul_assoc,
          inv_mul_cancel₀ hk.ne', one_mul] }
  have himg : f '' S = (fun v => k • v) '' (g '' S) := by
    rw [Set.image_image]
    refine Set.image_congr fun x _ => ?_
    show f x = k • (k⁻¹ • f x)
    rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  rw [himg, Set.image_smul, Measure.addHaar_smul, vol_iso, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hk n)]

lemma toReal_sim {n : ℕ} {k : ℝ} {f : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n)} (hf : SimMap k f)
    (S : Set (EuclideanSpace ℝ (Fin n))) : (volume (f '' S)).toReal = k ^ n * (volume S).toReal := by
  rw [vol_sim hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hf.1.le _)]

/-- The scaling `x ↦ k • x` as a similarity. -/
noncomputable def scale {n : ℕ} (k : ℝ) (hk : 0 < k) : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n) where
  toFun x := k • x
  invFun x := k⁻¹ • x
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ hk.ne']
  right_inv x := by simp [smul_smul, mul_inv_cancel₀ hk.ne']

lemma scale_sim {n : ℕ} (k : ℝ) (hk : 0 < k) : SimMap (n := n) k (scale k hk) := by
  refine ⟨hk, fun x y => ?_⟩
  show dist (k • x) (k • y) = k * dist x y
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]

lemma dist_hom {n : ℕ} (O : EuclideanSpace ℝ (Fin n)) {k : ℝ} (hk : 0 < k) (x y : EuclideanSpace ℝ (Fin n)) :
    dist (O + k • (x - O)) (O + k • (y - O)) = k * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, show O + k • (x - O) - (O + k • (y - O)) = k • (x - y) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos hk]

lemma figSim_hom {n : ℕ} (O : EuclideanSpace ℝ (Fin n)) {k : ℝ} (hk : 0 < k) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    FigSim (Set.range γ) (Set.range fun t => O + k • (γ t - O)) := by
  refine ⟨k, hk, ?_, ?_⟩
  · intro m p hp
    refine ⟨fun i => O + k • (p i - O), fun i => ?_, fun i j => dist_hom O hk _ _⟩
    obtain ⟨t, ht⟩ := hp i
    exact ⟨t, by simp [ht]⟩
  · intro m q hq
    choose t ht using hq
    refine ⟨fun i => γ (t i), fun i => ⟨t i, rfl⟩, fun i j => ?_⟩
    rw [← ht i, ← ht j, dist_hom O hk, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

lemma nsq {u w : Pt} (huw : inner ℝ u w = 0) (c d : ℝ) :
    ‖c • u + d • w‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 + d ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, huw,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

end Hb

/-- A self-map of `ℝⁿ` multiplying all distances by `k > 0` is a bijection (Mazur-Ulam), hence a `Hb.SimMap`. -/
private lemma sim_equiv {n : ℕ} {k : ℝ} (hk : 0 < k)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ∀ x y, dist (f x) (f y) = k * dist x y) :
    ∃ e : EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n), Hb.SimMap k e ∧ ⇑e = f := by
  have hi : Isometry (fun x => k⁻¹ • f x) := Isometry.of_dist_eq fun x y => by
    rw [dist_smul₀, hf, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), ← mul_assoc,
      inv_mul_cancel₀ hk.ne', one_mul]
  set A := hi.affineIsometryOfStrictConvexSpace
  have hL : Function.Surjective A.linearIsometry :=
    LinearMap.injective_iff_surjective.1 A.linearIsometry.injective
  have hA : Function.Surjective A := by
    intro y
    obtain ⟨z, hz⟩ := hL (y - A 0)
    refine ⟨z, ?_⟩
    have := A.map_vsub z 0
    rw [vsub_eq_sub, sub_zero, hz, vsub_eq_sub] at this
    exact (sub_left_inj.1 this).symm
  have hinj : Function.Injective f := fun x y hxy => by
    have := hf x y
    rw [hxy, dist_self] at this
    exact dist_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hk.ne')
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := hA (k⁻¹ • y)
    refine ⟨x, ?_⟩
    have h' : k⁻¹ • f x = k⁻¹ • y := hx
    exact smul_right_injective _ (inv_ne_zero hk.ne') h'
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ⟨hk, hf⟩, rfl⟩


/-- `hero-mechanica-i-9` (I.9). "Let a line be given, and let it stand to another in a known ratio; if we take the
mean proportional between the two known lines, this is the line sought: for when lines are proportional, the ratio
of the first to the third equals the ratio of the similar figures described similarly on the first and the
second." -/
def c26 : Prop :=
  ∀ a b x : ℝ, 0 < a → 0 < b → 0 < x → a / x = x / b →
    ∀ (F : Set Pt) (f : Pt → Pt), (MeasurableSet F ∧ Bornology.IsBounded F ∧ 0 < area F) →
      (∀ p q, dist (f p) (f q) = x / a * dist p q) → area F / area (f '' F) = a / b

theorem c26_true : c26 := by
  intro a b x ha hb hx hprop F f hF hfd
  have hF0 := hF.2.2
  obtain ⟨e, he, rfl⟩ := sim_equiv (div_pos hx ha) hfd
  have hx2 : x ^ 2 = a * b := by
    rw [div_eq_div_iff hx.ne' hb.ne'] at hprop; nlinarith
  have harea : area (e '' F) = (x / a) ^ 2 * area F := Hb.toReal_sim he F
  rw [harea, div_pow, hx2]
  field_simp

/-- `hero-mechanica-i-10` (I.10). "Let a line be given which forms a given ratio with another line. If we take
between the two lines two other lines in continued proportion, the ratio of the first to the fourth equals the ratio
of any solid figure constructed on the first to the similar solid described similarly on the second." -/
def c27 : Prop :=
  ∀ a b x y : ℝ, 0 < a → 0 < b → 0 < x → 0 < y → a / x = x / y → x / y = y / b →
    ∀ (F : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (MeasurableSet F ∧ Bornology.IsBounded F ∧ 0 < (volume F).toReal) →
      (∀ p q, dist (f p) (f q) = x / a * dist p q) →
      (volume F).toReal / (volume (f '' F)).toReal = a / b

theorem c27_true : c27 := by
  intro a b x y ha hb hx hy h1 h2 F f hF hfd
  have hF0 := hF.2.2
  obtain ⟨e, he, rfl⟩ := sim_equiv (div_pos hx ha) hfd
  rw [div_eq_div_iff hx.ne' hy.ne'] at h1
  rw [div_eq_div_iff hy.ne' hb.ne'] at h2
  have hx3 : x ^ 3 = a ^ 2 * b := by
    have h4 : x * (x ^ 3 - a ^ 2 * b) = 0 := by linear_combination (-(x * x + a * y)) * h1 - a ^ 2 * h2
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h hx.ne'
    · linarith
  have hv : (volume (e '' F)).toReal = (x / a) ^ 3 * (volume F).toReal := Hb.toReal_sim he F
  rw [hv, div_pow, hx3]
  field_simp

/-- `hero-mechanica-i-11` (I.11). "Let the two given lines be αβ and βγ, the one perpendicular to the other.
Complete the rectangle αβγδ, join βδ and γα, lay a ruler at β cutting δγ and δα produced, and turn it until the line
from η to the cut on δγ equals the line from η to the cut on δα. Let the ruler lie at εβξ with ηε, ηξ equal; I say
that αξ and γε are the two mean proportionals to αβ and βγ, αβ the first, αξ the second, γε the third, βγ the
fourth." (Mechanical construction: such a position exists, and every such position gives the proportion.) -/
def c28 : Prop :=
  ∀ α β γ : Pt, α ≠ β → γ ≠ β → ∠ α β γ = Real.pi / 2 →
    (∃ ξ ε : Pt, Hb.Pos28 α β γ ξ ε) ∧
    ∀ ξ ε : Pt, Hb.Pos28 α β γ ξ ε →
      dist α β / dist α ξ = dist α ξ / dist γ ε ∧ dist α ξ / dist γ ε = dist γ ε / dist γ β

theorem c28_true : c28 := by
  intro α β γ hαβ hγβ hang
  have h0 : inner ℝ (α - β) (γ - β) = 0 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hang
    simpa using hang
  set u : Pt := β - γ with hu
  set w : Pt := β - α with hw
  have huw : inner ℝ u w = 0 := by
    rw [hu, hw, show β - γ = -(γ - β) by abel, show β - α = -(α - β) by abel, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_comm, h0]
  set p := ‖u‖ with hp
  set q := ‖w‖ with hq
  have hp0 : 0 < p := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hγβ))
  have hq0 : 0 < q := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hαβ))
  have hη : midpoint ℝ α γ = β - (2⁻¹ : ℝ) • u - (2⁻¹ : ℝ) • w := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, hu, hw]; module
  have hlξ : ∀ l : ℝ, AffineMap.lineMap (α + γ - β) α l = β + (l - 1) • u - w := by
    intro l; rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hu, hw]; module
  have hmε : ∀ m : ℝ, AffineMap.lineMap (α + γ - β) γ m = β - u + (m - 1) • w := by
    intro m; rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hu, hw]; module
  have dξ : ∀ a : ℝ, dist (midpoint ℝ α γ) (β + a • u - w) ^ 2 = (a + 2⁻¹) ^ 2 * p ^ 2 + (-2⁻¹) ^ 2 * q ^ 2 := by
    intro a
    rw [dist_comm, dist_eq_norm, hη, show β + a • u - w - (β - (2⁻¹ : ℝ) • u - (2⁻¹ : ℝ) • w)
      = (a + 2⁻¹) • u + (-2⁻¹ : ℝ) • w by module, Hb.nsq huw]
  have dε : ∀ b : ℝ, dist (midpoint ℝ α γ) (β - u + b • w) ^ 2 = (-2⁻¹) ^ 2 * p ^ 2 + (b + 2⁻¹) ^ 2 * q ^ 2 := by
    intro b
    rw [dist_comm, dist_eq_norm, hη, show β - u + b • w - (β - (2⁻¹ : ℝ) • u - (2⁻¹ : ℝ) • w)
      = (-2⁻¹ : ℝ) • u + (b + 2⁻¹) • w by module, Hb.nsq huw]
  constructor
  · -- existence of the position of the ruler
    set a : ℝ := (q ^ 2 / p ^ 2) ^ ((3 : ℕ)⁻¹ : ℝ) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos (by positivity) _
    have ha3 : a ^ 3 = q ^ 2 / p ^ 2 := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
    have hq2 : q ^ 2 = a ^ 3 * p ^ 2 := by rw [ha3]; field_simp
    refine ⟨β + a • u - w, β - u + a⁻¹ • w, ⟨a + 1, by linarith, by rw [hlξ]; ring_nf⟩,
      ⟨a⁻¹ + 1, by linarith [inv_pos.2 ha0], by rw [hmε]; ring_nf⟩, ?_, ?_⟩
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨a / (1 + a), ?_⟩
      have e : AffineMap.lineMap (β + a • u - w) (β - u + a⁻¹ • w) (a / (1 + a))
          = β + ((1 - a / (1 + a)) * a - a / (1 + a)) • u + (-(1 - a / (1 + a)) + a / (1 + a) * a⁻¹) • w := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
      have c1 : (1 - a / (1 + a)) * a - a / (1 + a) = 0 := by field_simp; ring
      have c2 : -(1 - a / (1 + a)) + a / (1 + a) * a⁻¹ = 0 := by field_simp; ring
      rw [e, c1, c2]; simp
    · refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 ?_
      rw [dξ, dε, hq2]
      field_simp
      ring
  · rintro ξ ε ⟨⟨l, hl, rfl⟩, ⟨m, hm, rfl⟩, hβ, hd⟩
    rw [hlξ] at hβ hd ⊢
    rw [hmε] at hβ hd ⊢
    set a := l - 1 with ha
    set b := m - 1 with hb
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hβ
    have e : ((1 - t) * a - t) • u + (-(1 - t) + t * b) • w = 0 := by
      have : AffineMap.lineMap (β + a • u - w) (β - u + b • w) t - β
          = ((1 - t) * a - t) • u + (-(1 - t) + t * b) • w := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; module
      rw [← this, ht, sub_self]
    have e2 := congrArg (fun v : Pt => ‖v‖ ^ 2) e
    simp only [Hb.nsq huw, norm_zero] at e2
    have X0 := mul_nonneg (sq_nonneg ((1 - t) * a - t)) (sq_nonneg ‖u‖)
    have Y0 := mul_nonneg (sq_nonneg (-(1 - t) + t * b)) (sq_nonneg ‖w‖)
    have c1 : (1 - t) * a - t = 0 := by
      have : ((1 - t) * a - t) ^ 2 * ‖u‖ ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact (pow_eq_zero_iff two_ne_zero).1 h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) hp0.ne'
    have c2 : -(1 - t) + t * b = 0 := by
      have : (-(1 - t) + t * b) ^ 2 * ‖w‖ ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact (pow_eq_zero_iff two_ne_zero).1 h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) hq0.ne'
    have ht0 : t ≠ 0 := by rintro rfl; simp at c1; linarith
    have hab : a * b = 1 := by
      have : t * (a * b - 1) = 0 := by linear_combination a * c2 + c1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht0
      · linarith
    have hd2 := congrArg (· ^ 2) hd
    simp only [dξ, dε] at hd2
    have key : (1 + b) * (a ^ 2 * p ^ 2 - b * q ^ 2) = 0 := by linear_combination hd2 + a * p ^ 2 * hab
    have h2 : a ^ 2 * p ^ 2 = b * q ^ 2 := by
      rcases mul_eq_zero.1 key with h | h
      · linarith
      · linarith
    have dαβ : dist α β = q := by rw [dist_comm, dist_eq_norm]
    have dγβ : dist γ β = p := by rw [dist_comm, dist_eq_norm]
    have dαξ : dist α (β + a • u - w) = a * p := by
      rw [dist_comm, dist_eq_norm, show β + a • u - w - α = a • u by rw [hw]; module, norm_smul,
        Real.norm_eq_abs, abs_of_pos ha0]
    have dγε : dist γ (β - u + b • w) = b * q := by
      rw [dist_comm, dist_eq_norm, show β - u + b • w - γ = b • w by rw [hu]; module, norm_smul,
        Real.norm_eq_abs, abs_of_pos hb0]
    rw [dαβ, dγβ, dαξ, dγε]
    constructor
    · rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination (-1) * h2
    · rw [div_eq_div_iff (by positivity) (by positivity)]; linear_combination b * h2 - a * p ^ 2 * hab

/-- `hero-mechanica-i-13` (I.13). "If a line moves about a point, and two points are taken on the line dividing it
from the fixed point in a given ratio, the two points moving with the line will describe similar figures. If the line
moves in a plane, the figures are plane; if not in a plane but in a solid, they are solid." (Any motion `γ` of the
first point; the second divides the moving line from `O` so that `OQ = k · OP`.) -/
def c29 : Prop :=
  (∀ (O : Pt) (k : ℝ), 0 < k → ∀ γ : ℝ → Pt,
    Hb.FigSim (Set.range γ) (Set.range fun t => O + k • (γ t - O))) ∧
  (∀ (O : EuclideanSpace ℝ (Fin 3)) (k : ℝ), 0 < k → ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
    Hb.FigSim (Set.range γ) (Set.range fun t => O + k • (γ t - O)))

theorem c29_true : c29 :=
  ⟨fun O _ hk γ => Hb.figSim_hom O hk γ, fun O _ hk γ => Hb.figSim_hom O hk γ⟩

/-- `hero-mechanica-i-14` (I.14). "We prove that for every given figure we can find a similar one which stands to it
in a given ratio. We prove this first for the plane." -/
def c30 : Prop :=
  ∀ F : Set Pt, (MeasurableSet F ∧ Bornology.IsBounded F ∧ 0 < area F) → ∀ r : ℝ, 0 < r →
    ∃ (k : ℝ) (f : Pt → Pt), 0 < k ∧ (∀ p q, dist (f p) (f q) = k * dist p q) ∧ area (f '' F) = r * area F

theorem c30_true : c30 := by
  intro F _ r hr
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  refine ⟨Real.sqrt r, Hb.scale _ hs, hs, (Hb.scale_sim _ hs).2, ?_⟩
  have := Hb.toReal_sim (Hb.scale_sim (n := 2) _ hs) F
  rw [area, area, this, Real.sq_sqrt hr.le]

/-- `hero-mechanica-i-23b` (I.23). "When a line touches a circle and a perpendicular is erected at the point of
contact, it passes through the centre of the circle." -/
def c37 : Prop :=
  ∀ (O T P : Pt) (r : ℝ), 0 < r → dist T O = r → P ≠ T →
    (∀ X ∈ line[ℝ, T, P], dist X O = r → X = T) →
    ∀ Q : Pt, Q ≠ T → ∠ P T Q = Real.pi / 2 → O ∈ line[ℝ, T, Q]

theorem c37_true : c37 := by
  intro O T P r hr hT hPT htan Q hQT hang
  have hvq : inner ℝ (P - T) (Q - T) = 0 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at hang
    simpa using hang
  have hv0 : 0 < ‖P - T‖ := norm_pos_iff.2 (sub_ne_zero.2 hPT)
  have hoT : ‖O - T‖ = r := by rw [← dist_eq_norm, dist_comm, hT]
  -- the radius is perpendicular to the tangent
  have hvo : inner ℝ (P - T) (O - T) = 0 := by
    set s := 2 * inner ℝ (P - T) (O - T) / ‖P - T‖ ^ 2 with hs
    have hX := htan _ (AffineMap.lineMap_mem_affineSpan_pair s T P)
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hX
    have hd : dist (s • (P - T) + T) O = r := by
      refine (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 ?_
      rw [dist_eq_norm, show s • (P - T) + T - O = s • (P - T) - (O - T) by abel, norm_sub_sq_real,
        norm_smul, real_inner_smul_left, hoT, Real.norm_eq_abs, mul_pow, sq_abs, hs]
      field_simp
      ring
    have h1 := hX hd
    have h2 : s • (P - T) = 0 := by
      have := congrArg (· - T) h1
      simpa only [add_sub_cancel_right, sub_self] using this
    rcases smul_eq_zero.1 h2 with h | h
    · rw [hs] at h
      have : (2 : ℝ) * inner ℝ (P - T) (O - T) = 0 := by
        rcases div_eq_zero_iff.1 h with h' | h'
        · exact h'
        · exact absurd h' (by positivity)
      linarith
    · exact absurd h (sub_ne_zero.2 hPT)
  -- in the plane, two lines perpendicular to the tangent at `T` coincide
  set c := inner ℝ (O - T) (Q - T) / ‖Q - T‖ ^ 2
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨c, ?_⟩
  have hq0 : 0 < ‖Q - T‖ := norm_pos_iff.2 (sub_ne_zero.2 hQT)
  have hqn : ‖Q - T‖ ^ 2 = (Q 0 - T 0) ^ 2 + (Q 1 - T 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have i1 : (P 0 - T 0) * (Q 0 - T 0) + (P 1 - T 1) * (Q 1 - T 1) = 0 := by
    have := hvq; simp [PiLp.inner_apply, Fin.sum_univ_two] at this; linear_combination this
  have i2 : (P 0 - T 0) * (O 0 - T 0) + (P 1 - T 1) * (O 1 - T 1) = 0 := by
    have := hvo; simp [PiLp.inner_apply, Fin.sum_univ_two] at this; linear_combination this
  have hc : c = ((O 0 - T 0) * (Q 0 - T 0) + (O 1 - T 1) * (Q 1 - T 1)) /
      ((Q 0 - T 0) ^ 2 + (Q 1 - T 1) ^ 2) := by
    simp only [c]; rw [hqn]; congr 1; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hden : (Q 0 - T 0) ^ 2 + (Q 1 - T 1) ^ 2 ≠ 0 := by rw [← hqn]; positivity
  have hcross : (O 0 - T 0) * (Q 1 - T 1) - (O 1 - T 1) * (Q 0 - T 0) = 0 := by
    have hv : P 0 - T 0 ≠ 0 ∨ P 1 - T 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hPT
      ext i
      fin_cases i
      · simpa [sub_eq_zero] using hcon.1
      · simpa [sub_eq_zero] using hcon.2
    rcases hv with hv | hv
    · have : (P 0 - T 0) * ((O 0 - T 0) * (Q 1 - T 1) - (O 1 - T 1) * (Q 0 - T 0)) = 0 := by
        linear_combination (Q 1 - T 1) * i2 - (O 1 - T 1) * i1
      exact (mul_eq_zero.1 this).resolve_left hv
    · have : (P 1 - T 1) * ((O 0 - T 0) * (Q 1 - T 1) - (O 1 - T 1) * (Q 0 - T 0)) = 0 := by
        linear_combination (O 0 - T 0) * i1 - (Q 0 - T 0) * i2
      exact (mul_eq_zero.1 this).resolve_left hv
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hc]
  ext i
  fin_cases i
  · simp
    field_simp
    linear_combination (-(Q 1 - T 1)) * hcross
  · simp
    field_simp
    linear_combination (Q 0 - T 0) * hcross

/-- `hero-mechanica-ii-5` (II.5). "The line described about it is of this nature: take any side of a cylinder and at
the end of this side a point which moves along it and runs through it entirely in the same time in which the side goes
once round the surface of the cylinder and returns to where it began; the line the point describes on the surface is
a helix. To describe it: take in a plane two lines at right angles, one equal to the side of the cylinder, the other
to the circle of its base; join the ends of the lines enclosing the right angle; lay the line equal to the side on the
side of the cylinder and the line equal to the circle on that circle; then the side opposite the right angle winds
onto the surface and a helix arises there." -/
def c48 : Prop :=
  ∀ r h : ℝ, 0 < r → 0 < h →
    Hb.wrap r '' segment ℝ ((0 : ℝ), h) (2 * Real.pi * r, (0 : ℝ)) = Hb.helix r h

theorem c48_true : c48 := by
  intro r h hr _
  rw [segment_eq_image, Hb.helix, Set.image_image]
  refine Set.image_congr fun t _ => ?_
  simp only [Hb.wrap, smul_eq_mul, Prod.smul_mk, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  have : ((1 - t) * 0 + t * (2 * Real.pi * r)) / r = 2 * Real.pi * t := by field_simp; ring
  simp only [Prod.mk.injEq]
  refine ⟨by rw [this], by rw [this], by ring⟩

end OldestOpen.Listed.r3u34
