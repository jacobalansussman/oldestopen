import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u44, half a: *Jiuzhang suanshu* (Nine Chapters), chapters I-V

Conventions (beyond the shared rules).
* A circle (field) of radius `r` is the disk `closedBall O r` in the plane `Pt`; its area is `area` (Lebesgue
  measure), its diameter (徑) `2r`, its circumference (周) `2πr`. An annulus (環田) with inner radius `r` and outer
  radius `R` is `closedBall O R \ ball O r`; its "width" (徑) is `R - r`.
* A segment of a circle (弧田) is `{p ∈ closedBall O r | t ≤ ⟪p - O, u⟫}` with `‖u‖ = 1`, `-r < t < r`; its chord
  (弦) is `2√(r² - t²)` and its sagitta (矢) `r - t`.
* Space is `E3 = EuclideanSpace ℝ (Fin 3)`, volume is Lebesgue measure. A solid "in any position" is the image of
  a standard solid under `v ↦ O + L v` with `L` a linear isometry. A wall/dike/ditch (城垣隄溝壍渠) of length `len`
  is a prism whose cross-section is any trapezoid with parallel sides `b` (at height 0) and `a` (at height `h`),
  the upper side shifted by `c`. A square prism (方堢壔) has a square base of side `s` and height `h`.
* A sphere's surface is measured by Archimedes' relation (as Mathlib's `Measure.toSphere`): a region `A` of the
  sphere of radius `R` and centre `C` has area `3 / R` times the volume of the solid sector (the cone from `C`
  over `A`). The domed field (宛田) is a spherical cap of polar angle `θ` (`0 < θ < π`); its "diameter" 徑 is the
  arc `2Rθ` across the dome (the data 周 99, 徑 51 exceed 徑 = 周/3, so 徑 is measured over the surface) and
  its "lower circumference" 下周 is `2πR sin θ`.
* Taking a (square, cube) root is stated by its defining property for the positive root.
* The counting-board root extractions (開方, 開立方) are modelled on the digits of the number in base 100
  (base 1000), highest group first: with root-so-far `x` and remainder `r`, the next group `p` is brought down
  (`100 r + p`, resp. `1000 r + p`), the next digit `b` is the greatest `b ≤ 9` with
  `(20x + b) b ≤ 100 r + p` (the doubled fixed divisor `2x`, shifted, plus `b`, times `b`), resp.
  `(300x² + 30xb + b²) b ≤ 1000 r + p` (fixed divisor `3x²`, middle row `3x`, lower row `1`), and is subtracted.
* Rules on prices, shares and workers are stated over ℚ, since the text computes with fractions (counts of
  things and coins as naturals where the rule divides with remainder).
-/

namespace OldestOpen.Listed.r3u44

open OldestOpen.Euclid MeasureTheory Real

namespace Ha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A solid placed anywhere in space. -/
def place (O : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (S : Set E3) : Set E3 := (fun v => O + L v) '' S

/-- Prism of length `len` (coordinate 1) over a trapezoid in coordinates 0 (height, `0..h`) and 2 (across):
width `b` at height 0, `a` at height `h`, upper side shifted by `c`. -/
def wall (a b h len c : ℝ) : Set E3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ h ∧ 0 ≤ p 1 ∧ p 1 ≤ len ∧ c * p 0 / h ≤ p 2 ∧
    p 2 ≤ c * p 0 / h + b + (a - b) * p 0 / h}

/-- Square prism: height `h` (coordinate 0), square base of side `s`. -/
def box (s h : ℝ) : Set E3 := {p | 0 ≤ p 0 ∧ p 0 ≤ h ∧ 0 ≤ p 1 ∧ p 1 ≤ s ∧ 0 ≤ p 2 ∧ p 2 ≤ s}

/-- Spherical cap of the sphere (centre `C`, radius `R`) about the unit direction `u`, polar angle `θ`. -/
def cap (C u : E3) (R θ : ℝ) : Set E3 := {p | dist p C = R ∧ R * Real.cos θ ≤ inner ℝ (p - C) u}

/-- Area of a region `A` of the sphere of centre `C`, radius `R`: `3 / R` times the volume of its sector. -/
noncomputable def sphArea (C : E3) (R : ℝ) (A : Set E3) : ℝ :=
  3 / R * (volume {x | ∃ p ∈ A, ∃ s ∈ Set.Icc (0 : ℝ) 1, x = C + s • (p - C)}).toReal

/-- One step of square-root extraction: bring down the group `p`, find the greatest digit, subtract. -/
def sqStep (s : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  let b := Nat.findGreatest (fun b => (20 * s.1 + b) * b ≤ 100 * s.2 + p) 9
  (10 * s.1 + b, 100 * s.2 + p - (20 * s.1 + b) * b)

/-- Square-root extraction on base-100 digit groups (lowest first in the list, so the highest is used first):
returns (root, remainder). -/
def sqRun : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | p :: ps => sqStep (sqRun ps) p

/-- One step of cube-root extraction. -/
def cbStep (s : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  let b := Nat.findGreatest (fun b => (300 * s.1 ^ 2 + 30 * s.1 * b + b ^ 2) * b ≤ 1000 * s.2 + p) 9
  (10 * s.1 + b, 1000 * s.2 + p - (300 * s.1 ^ 2 + 30 * s.1 * b + b ^ 2) * b)

/-- Cube-root extraction on base-1000 digit groups: returns (root, remainder). -/
def cbRun : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | p :: ps => cbStep (cbRun ps) p

lemma area_ball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = π * r ^ 2 := by
  unfold area
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

lemma area_cball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  exact area_ball O hr

lemma area_annulus (O : Pt) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    area (Metric.closedBall O R \ Metric.ball O r) = π * R ^ 2 - π * r ^ 2 := by
  have hsub : Metric.ball O r ⊆ Metric.closedBall O R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le)
  unfold area
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) measure_closedBall_lt_top.ne]
  rw [← area_cball O (hr.trans hrR.le), ← area_ball O hr]
  rfl

lemma vol_cball3 (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall x r)).toReal = 4 / 3 * π * r ^ 3 := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,
    InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp) x r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    Nat.doubleFactorial]
  rw [ENNReal.toReal_ofReal (by positivity)]; ring

/-- Half a ball (by a hyperplane through the centre) has half its volume. -/
lemma half_vol {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : u ≠ 0) (r : ℝ) :
    volume {x | x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∧ 0 ≤ inner ℝ x u} +
      volume {x | x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∧ 0 ≤ inner ℝ x u} =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
  set H := {x | x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∧ 0 ≤ inner ℝ x u}
  set H' := {x | x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∧ inner ℝ x u ≤ 0}
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) => inner ℝ x u :=
    continuous_id.inner continuous_const
  have hH : MeasurableSet H := measurableSet_closedBall.inter (measurableSet_le measurable_const hcont.measurable)
  have hH' : MeasurableSet H' :=
    measurableSet_closedBall.inter (measurableSet_le hcont.measurable measurable_const)
  have hneg : volume H' = volume H := by
    have : H' = (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) ⁻¹' H := by
      ext x; simp [H, H', inner_neg_left]
    rw [this]
    exact (LinearIsometryEquiv.neg ℝ).measurePreserving.measure_preimage hH.nullMeasurableSet
  have hun : H ∪ H' = Metric.closedBall 0 r := by
    ext x
    simp only [H, H', Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h; rcases le_total 0 (inner ℝ x u) with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
  have hne : (ℝ ∙ u)ᗮ ≠ ⊤ := by
    intro h
    have : u ∈ (ℝ ∙ u)ᗮ := h ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at this
    exact hu this
  have hint : volume (H ∩ H') = 0 := by
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume _ hne)
    intro x hx
    simp only [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [real_inner_comm]
    exact le_antisymm hx.2.2 hx.1.2
  have := measure_union_add_inter H hH' (μ := volume)
  rw [hun, hint, add_zero, hneg] at this
  exact this.symm

lemma half_real {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (hu : u ≠ 0) (r : ℝ) :
    (volume {x | x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∧ 0 ≤ inner ℝ x u}).toReal =
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal / 2 := by
  have hfin : volume {x | x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∧ 0 ≤ inner ℝ x u} ≠ ⊤ :=
    ((measure_mono (s := {x | x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∧ 0 ≤ inner ℝ x u})
      (t := Metric.closedBall 0 r) (fun x hx => hx.1)).trans_lt measure_closedBall_lt_top).ne
  rw [← half_vol u hu r, ENNReal.toReal_add hfin hfin]
  ring

lemma vol_place (O : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (S : Set E3) (hS : MeasurableSet S) :
    volume (place O L S) = volume S := by
  have h1 : place O L S = (fun x => O + x) '' (L '' S) := by
    unfold place; rw [Set.image_image]
  have h2 : ⇑L '' S = ⇑L.symm ⁻¹' S := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨L.symm x, hx, L.apply_symm_apply x⟩
  rw [h1, Set.image_add_left, measure_preimage_add, h2]
  exact L.symm.measurePreserving.measure_preimage hS.nullMeasurableSet

lemma wall_meas (a b h len c : ℝ) : MeasurableSet (wall a b h len c) := by
  have hc0 : Measurable fun p : E3 => p 0 := (continuous_apply 0 |>.comp (PiLp.continuous_ofLp 2 _)).measurable
  have hc1 : Measurable fun p : E3 => p 1 := (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _)).measurable
  have hc2 : Measurable fun p : E3 => p 2 := (continuous_apply 2 |>.comp (PiLp.continuous_ofLp 2 _)).measurable
  exact (measurableSet_le measurable_const hc0).inter ((measurableSet_le hc0 measurable_const).inter
    ((measurableSet_le measurable_const hc1).inter ((measurableSet_le hc1 measurable_const).inter
    ((measurableSet_le (by fun_prop) hc2).inter (measurableSet_le hc2 (by fun_prop))))))

lemma vol_wall (a b h len c : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hl : 0 ≤ len) :
    volume (wall a b h len c) = ENNReal.ofReal ((a + b) / 2 * h * len) := by
  let cE : E3 → ℝ × (Fin 2 → ℝ) := fun p => (p 0, ![p 1, p 2])
  have mp : MeasurePreserving cE volume volume := by
    have e : cE = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘ (WithLp.ofLp) := by
      funext p
      refine Prod.ext rfl (funext fun j => ?_)
      fin_cases j <;> rfl
    rw [e]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  set W' : Set (ℝ × (Fin 2 → ℝ)) := {x | 0 ≤ x.1 ∧ x.1 ≤ h ∧ 0 ≤ x.2 0 ∧ x.2 0 ≤ len ∧
    c * x.1 / h ≤ x.2 1 ∧ x.2 1 ≤ c * x.1 / h + b + (a - b) * x.1 / h} with hW'
  have hW : wall a b h len c = cE ⁻¹' W' := rfl
  have hm : MeasurableSet W' := by
    have h0 : Measurable fun x : ℝ × (Fin 2 → ℝ) => x.2 0 := (measurable_pi_apply 0).comp measurable_snd
    have h1 : Measurable fun x : ℝ × (Fin 2 → ℝ) => x.2 1 := (measurable_pi_apply 1).comp measurable_snd
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_le measurable_const h0).inter ((measurableSet_le h0 measurable_const).inter
      ((measurableSet_le (by fun_prop) h1).inter (measurableSet_le h1 (by fun_prop))))))
  let F : ℝ → ℝ := fun t => len * (b + (a - b) * t / h)
  have hF0 : ∀ t ∈ Set.Icc 0 h, 0 ≤ F t := by
    intro t ht
    have : 0 ≤ b + (a - b) * t / h := by
      have e : b + (a - b) * t / h = b * (1 - t / h) + a * (t / h) := by field_simp; ring
      have h1 : t / h ≤ 1 := (div_le_one hh).2 ht.2
      have h2 : 0 ≤ t / h := div_nonneg ht.1 hh.le
      rw [e]; nlinarith
    exact mul_nonneg hl this
  have hs : ∀ t, volume (Prod.mk t ⁻¹' W') = (Set.Icc 0 h).indicator (fun t => ENNReal.ofReal (F t)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc 0 h
    · rw [Set.indicator_of_mem ht]
      have e : Prod.mk t ⁻¹' W' = Set.Icc ![0, c * t / h] ![len, c * t / h + b + (a - b) * t / h] := by
        ext q
        simp only [hW', Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have := ht.1; have := ht.2
        tauto
      rw [e, Real.volume_Icc_pi, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      rw [← ENNReal.ofReal_mul hl]
      congr 1
      simp only [F]; ring
    · rw [Set.indicator_of_notMem ht]
      have e : Prod.mk t ⁻¹' W' = ∅ := by
        ext q
        simp only [hW', Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, -⟩
        exact ht ⟨h0, h1⟩
      rw [e, measure_empty]
  have hFc : Continuous F := by fun_prop
  rw [hW, mp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hm,
    lintegral_congr hs, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hFc.integrableOn_Icc
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hF0 x hx),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
  congr 1
  have e : F = fun t => len * b + (len * (a - b) / h) * t := by
    funext t; simp only [F]; ring
  rw [e]
  show ∫ x in (0 : ℝ)..h, (len * b + len * (a - b) / h * x) = _
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

lemma box_eq (s h : ℝ) : box s h = wall s s h s 0 := by
  ext p
  simp [box, wall]

lemma sqStep_spec (x r M p : ℕ) (hp : p < 100) (h1 : x ^ 2 + r = M) (h2 : M < (x + 1) ^ 2) :
    (sqStep (x, r) p).1 ^ 2 + (sqStep (x, r) p).2 = 100 * M + p ∧
      100 * M + p < ((sqStep (x, r) p).1 + 1) ^ 2 := by
  set b := Nat.findGreatest (fun b => (20 * x + b) * b ≤ 100 * r + p) 9 with hbdef
  have hP : (20 * x + b) * b ≤ 100 * r + p :=
    Nat.findGreatest_spec (P := fun b => (20 * x + b) * b ≤ 100 * r + p) (m := 0) (by norm_num) (by simp)
  have hb9 : b ≤ 9 := Nat.findGreatest_le 9
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hP
  have e1 : (sqStep (x, r) p).1 = 10 * x + b := rfl
  have e2 : (sqStep (x, r) p).2 = k := by
    show 100 * r + p - (20 * x + b) * b = k
    rw [hk, Nat.add_sub_cancel_left]
  rw [e1, e2]
  refine ⟨by nlinarith, ?_⟩
  rcases Nat.lt_or_ge b 9 with hlt | hge
  · have hn : ¬ (20 * x + (b + 1)) * (b + 1) ≤ 100 * r + p :=
      Nat.findGreatest_is_greatest (P := fun b => (20 * x + b) * b ≤ 100 * r + p) (Nat.lt_succ_self b) hlt
    push Not at hn
    nlinarith
  · have : b = 9 := le_antisymm hb9 hge
    rw [this]
    nlinarith

lemma sqRun_spec : ∀ L : List ℕ, (∀ p ∈ L, p < 100) →
    (sqRun L).1 ^ 2 + (sqRun L).2 = Nat.ofDigits 100 L ∧ Nat.ofDigits 100 L < ((sqRun L).1 + 1) ^ 2
  | [], _ => by simp [sqRun, Nat.ofDigits]
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := sqRun_spec ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have := sqStep_spec (sqRun ps).1 (sqRun ps).2 _ p (h p (by simp)) h1 h2
    rw [Prod.mk.eta] at this
    simp only [sqRun, Nat.ofDigits_cons]
    exact ⟨by rw [this.1]; push_cast; ring, by have := this.2; push_cast; linarith⟩

lemma cbStep_spec (x r M p : ℕ) (hp : p < 1000) (h1 : x ^ 3 + r = M) (h2 : M < (x + 1) ^ 3) :
    (cbStep (x, r) p).1 ^ 3 + (cbStep (x, r) p).2 = 1000 * M + p ∧
      1000 * M + p < ((cbStep (x, r) p).1 + 1) ^ 3 := by
  set b := Nat.findGreatest (fun b => (300 * x ^ 2 + 30 * x * b + b ^ 2) * b ≤ 1000 * r + p) 9 with hbdef
  have hP : (300 * x ^ 2 + 30 * x * b + b ^ 2) * b ≤ 1000 * r + p :=
    Nat.findGreatest_spec (P := fun b => (300 * x ^ 2 + 30 * x * b + b ^ 2) * b ≤ 1000 * r + p) (m := 0)
      (by norm_num) (by simp)
  have hb9 : b ≤ 9 := Nat.findGreatest_le 9
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hP
  have e1 : (cbStep (x, r) p).1 = 10 * x + b := rfl
  have e2 : (cbStep (x, r) p).2 = k := by
    show 1000 * r + p - (300 * x ^ 2 + 30 * x * b + b ^ 2) * b = k
    rw [hk, Nat.add_sub_cancel_left]
  rw [e1, e2]
  refine ⟨by nlinarith, ?_⟩
  rcases Nat.lt_or_ge b 9 with hlt | hge
  · have hn : ¬ (300 * x ^ 2 + 30 * x * (b + 1) + (b + 1) ^ 2) * (b + 1) ≤ 1000 * r + p :=
      Nat.findGreatest_is_greatest (P := fun b => (300 * x ^ 2 + 30 * x * b + b ^ 2) * b ≤ 1000 * r + p)
        (Nat.lt_succ_self b) hlt
    push Not at hn
    nlinarith
  · have : b = 9 := le_antisymm hb9 hge
    rw [this]
    nlinarith

lemma cbRun_spec : ∀ L : List ℕ, (∀ p ∈ L, p < 1000) →
    (cbRun L).1 ^ 3 + (cbRun L).2 = Nat.ofDigits 1000 L ∧ Nat.ofDigits 1000 L < ((cbRun L).1 + 1) ^ 3
  | [], _ => by simp [cbRun, Nat.ofDigits]
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := cbRun_spec ps (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have := cbStep_spec (cbRun ps).1 (cbRun ps).2 _ p (h p (by simp)) h1 h2
    rw [Prod.mk.eta] at this
    simp only [cbRun, Nat.ofDigits_cons]
    exact ⟨by rw [this.1]; push_cast; ring, by have := this.2; push_cast; linarith⟩

end Ha

open Ha

/-- jiuzhang-suanshu-circle-ratio-3 (I.31-32). "Now there is a circular field, circumference 30 bu, diameter
10 bu ... Again a circular field, circumference 181 bu, diameter 60 1/3 bu": a circle of circumference 30 has
diameter 10, and one of circumference 181 has diameter 60 1/3 (circumference three times the diameter). -/
def c01 : Prop := ∀ r : ℝ, 0 < r → (2 * π * r = 30 → 2 * r = 10) ∧ (2 * π * r = 181 → 2 * r = 60 + 1 / 3)

theorem c01_false : ¬ c01 := by
  intro h
  have hp := Real.pi_gt_three
  have h1 := (h (15 / π) (by positivity)).1 (by field_simp; ring)
  field_simp at h1
  nlinarith

/-- jiuzhang-suanshu-rule-circle-1 (I, after 32). "Half the circumference and half the diameter multiplied
together give the area in square bu." -/
def c02 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r →
  area (Metric.closedBall O r) = (2 * π * r) / 2 * ((2 * r) / 2)

theorem c02_true : c02 := by
  intro O r hr; rw [area_cball O hr.le]; ring

/-- jiuzhang-suanshu-rule-circle-2. "Another method: multiply circumference and diameter, divide by 4." -/
def c03 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r) * (2 * r) / 4

theorem c03_true : c03 := by
  intro O r hr; rw [area_cball O hr.le]; ring

/-- jiuzhang-suanshu-rule-circle-3. "Another method: the diameter multiplied by itself, tripled, divided by 4." -/
def c04 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * r) ^ 2 * 3 / 4

theorem c04_false : ¬ c04 := by
  intro h
  have := h 0 1 one_pos
  rw [area_cball 0 zero_le_one] at this
  have := Real.pi_gt_three
  nlinarith

/-- jiuzhang-suanshu-rule-circle-4. "Another method: the circumference multiplied by itself, divided by 12." -/
def c05 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r) ^ 2 / 12

theorem c05_false : ¬ c05 := by
  intro h
  have := h 0 1 one_pos
  rw [area_cball 0 zero_le_one] at this
  have := Real.pi_gt_three
  nlinarith [Real.pi_pos]

/-- jiuzhang-suanshu-rule-wantian (I, after 34). Domed field: "Multiply the circumference by the diameter and
divide by 4." -/
def c06 : Prop := ∀ (C u : E3) (R θ : ℝ), ‖u‖ = 1 → 0 < R → 0 < θ → θ < π →
  sphArea C R (cap C u R θ) = (2 * R * θ) * (2 * π * R * Real.sin θ) / 4

theorem c06_false : ¬ c06 := by
  intro h
  set e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he; exact zero_ne_one he
  have hcone : {x | ∃ p ∈ cap 0 e 1 (π / 2), ∃ s ∈ Set.Icc (0 : ℝ) 1, x = 0 + s • (p - 0)} =
      {x | x ∈ Metric.closedBall (0 : E3) 1 ∧ 0 ≤ inner ℝ x e} := by
    ext x
    simp only [cap, Real.cos_pi_div_two, mul_zero, sub_zero, zero_add, dist_zero_right,
      Metric.mem_closedBall, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hp1]; linarith
      · rw [real_inner_smul_left]; exact mul_nonneg hs0 hp2
    · rintro ⟨hx1, hx2⟩
      by_cases hx : x = 0
      · refine ⟨e, ⟨he, ?_⟩, 0, ⟨le_refl _, zero_le_one⟩, by simp [hx]⟩
        rw [real_inner_self_eq_norm_sq, he]; norm_num
      · refine ⟨‖x‖⁻¹ • x, ⟨norm_smul_inv_norm hx, ?_⟩, ‖x‖, ⟨norm_nonneg _, hx1⟩, ?_⟩
        · rw [real_inner_smul_left]; exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hx2
        · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  have h1 := h 0 e 1 (π / 2) he one_pos (by positivity) (by linarith [Real.pi_pos])
  rw [sphArea, hcone, half_real e he0 1, vol_cball3 0 zero_le_one, Real.sin_pi_div_two] at h1
  have := Real.pi_lt_d2
  nlinarith [Real.pi_pos]

/-- jiuzhang-suanshu-rule-hutian (I, after 36). Segment field: "Multiply the chord by the sagitta, multiply the
sagitta by itself, add them and halve." -/
def c07 : Prop := ∀ (O u : Pt) (r t : ℝ), 0 < r → ‖u‖ = 1 → -r < t → t < r →
  area {p | p ∈ Metric.closedBall O r ∧ t ≤ inner ℝ (p - O) u} =
    (2 * √(r ^ 2 - t ^ 2) * (r - t) + (r - t) ^ 2) / 2

theorem c07_false : ¬ c07 := by
  intro h
  set e : Pt := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have he0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he; exact zero_ne_one he
  have h1 := h 0 e 1 0 one_pos he (by norm_num) one_pos
  simp only [sub_zero] at h1
  unfold area at h1
  rw [half_real e he0 1] at h1
  have h2 := area_cball (0 : Pt) zero_le_one
  unfold area at h2
  rw [h2] at h1
  have := Real.pi_gt_three
  norm_num at h1 <;> linarith

/-- jiuzhang-suanshu-rule-huantian (I, after 38). Annular field: "Add the inner and outer circumferences and
halve; multiply by the width; this is the area in square bu." -/
def c08 : Prop := ∀ (O : Pt) (r R : ℝ), 0 < r → r < R →
  area (Metric.closedBall O R \ Metric.ball O r) = (2 * π * r + 2 * π * R) / 2 * (R - r)

theorem c08_true : c08 := by
  intro O r R hr hrR; rw [area_annulus O hr.le hrR]; ring

/-- jiuzhang-suanshu-rule-huantian-milu. "Precise method: set out the bu of the inner and outer circumferences,
each with its denominator and numerator below; cross-multiply numerators by denominators, multiply the
denominators together, convert the whole bu and add in the numerators; add and halve (or subtract the inner
from the outer circumference, halve the remainder and add it to the inner); likewise convert the width and
multiply by the circumference for the dividend; the product of the denominators is the divisor; divide to get
the area in bu; ... divide by the mu-measure to get mu." Circumferences `a₁ + n₁/d₁`, `a₂ + n₂/d₂`, width
`a₃ + n₃/d₃`. -/
def c09 : Prop := ∀ (O : Pt) (r R : ℝ) (a₁ n₁ d₁ a₂ n₂ d₂ a₃ n₃ d₃ : ℕ), 0 < r → r < R →
  0 < d₁ → 0 < d₂ → 0 < d₃ →
  2 * π * r = a₁ + n₁ / d₁ → 2 * π * R = a₂ + n₂ / d₂ → R - r = a₃ + n₃ / d₃ →
  area (Metric.closedBall O R \ Metric.ball O r) =
      ((((a₁ * d₁ + n₁) * d₂ + (a₂ * d₂ + n₂) * d₁ : ℕ) : ℝ) / 2 * (a₃ * d₃ + n₃ : ℕ)) / (d₁ * d₂ * d₃ : ℕ) ∧
  area (Metric.closedBall O R \ Metric.ball O r) =
      ((((a₂ * d₂ + n₂) * d₁ : ℕ) - ((a₁ * d₁ + n₁) * d₂ : ℕ) : ℝ) / 2 + ((a₁ * d₁ + n₁) * d₂ : ℕ))
        * (a₃ * d₃ + n₃ : ℕ) / (d₁ * d₂ * d₃ : ℕ)

theorem c09_true : c09 := by
  intro O r R a₁ n₁ d₁ a₂ n₂ d₂ a₃ n₃ d₃ hr hrR hd₁ hd₂ hd₃ h₁ h₂ h₃
  have key := c08_true O r R hr hrR
  have e₁ : (d₁ : ℝ) ≠ 0 := by positivity
  have e₂ : (d₂ : ℝ) ≠ 0 := by positivity
  have e₃ : (d₃ : ℝ) ≠ 0 := by positivity
  have hR : R = r + (a₃ + n₃ / d₃) := by linarith
  rw [key]
  push_cast
  constructor
  · rw [h₃, h₁, h₂]; field_simp; try ring
  · rw [h₃, h₁, h₂]; field_simp; try ring

/-- jiuzhang-suanshu-rule-jinyou (II, opening). "Rule of 'now there is': multiply the given quantity by the
sought rate for the dividend, the given rate is the divisor; divide." The sought quantity `y` stands to the
given quantity `q` as the sought rate `s` to the given rate `g`. -/
def c10 : Prop := ∀ q g s y : ℚ, 0 < q → 0 < g → 0 < s → (y / q = s / g ↔ y = q * s / g)

theorem c10_true : c10 := by
  intro q g s y hq hg hs
  constructor
  · intro h; field_simp at h ⊢; linarith
  · rintro rfl; field_simp

/-- jiuzhang-suanshu-rule-jinglu-1 (II, after 33). "The number bought is the divisor, the money paid the
dividend; divide to get [the price of] one." -/
def c11 : Prop := ∀ m n p : ℚ, 0 < m → 0 < n → (n * p = m ↔ p = m / n)

theorem c11_true : c11 := by
  intro m n p hm hn
  constructor
  · intro h; field_simp; linarith
  · rintro rfl; field_simp

/-- jiuzhang-suanshu-rule-jinglu-2 (II, after 37). "Multiply the money by the sought rate [the unit] for the
dividend, the quantity bought is the divisor; divide." The price `p` of a unit `u` at the rate of `m` coins for
the quantity `Q`. -/
def c12 : Prop := ∀ m Q u p : ℚ, 0 < m → 0 < Q → 0 < u → (p / u = m / Q ↔ p = m * u / Q)

theorem c12_true : c12 := by
  intro m Q u p hm hQ hu
  constructor
  · intro h; field_simp at h ⊢; linarith
  · rintro rfl; field_simp

/-- jiuzhang-suanshu-rule-qilu (II, after 43). "Set out the shi, jun, jin, liang bought as the divisor; multiply
the money by the rate for the dividend; divide. What does not fill the divisor, subtract from the divisor in
turn: the divisor [remainder] is the cheap, the dividend [remainder] the dear." Quantity `Q` base units, money
`m`, the rate asked per `u` base units; with `m u = q Q + r`, `0 ≤ r < Q`: `r` units at the dear price `q + 1`
and `Q - r` at the cheap price `q` (coins per `u` units) cost exactly `m`. -/
def c13 : Prop := ∀ m Q u : ℕ, 0 < m → 0 < Q → 0 < u →
  m * u % Q < Q ∧
  ((m * u % Q : ℕ) : ℚ) * ((m * u / Q : ℕ) + 1) / u + ((Q - m * u % Q : ℕ) : ℚ) * (m * u / Q : ℕ) / u = m

theorem c13_true : c13 := by
  intro m Q u _ hQ hu
  have hlt := Nat.mod_lt (m * u) hQ
  have hle := hlt.le
  refine ⟨hlt, ?_⟩
  have hd := Nat.div_add_mod (m * u) Q
  have h' : (Q : ℚ) * ((m * u / Q : ℕ) : ℚ) + ((m * u % Q : ℕ) : ℚ) = m * u := by exact_mod_cast hd
  rw [Nat.cast_sub hle]
  have hu' : (u : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination h'

/-- jiuzhang-suanshu-rule-fanqilu (II, after 46). "Inverse rate: the money is the divisor, the rate [quantity]
the dividend; divide. What does not fill the divisor, subtract from the divisor in turn: the divisor [remainder]
is the fewer, the dividend [remainder] the more; multiply divisor and dividend each by its number [things per
coin] to get the things." With `Q = q m + r`: `r` coins at `q + 1` things per coin and `m - r` coins at `q`
things per coin buy exactly `Q` things. -/
def c14 : Prop := ∀ m Q : ℕ, 0 < m → 0 < Q → Q % m < m ∧ (Q % m) * (Q / m + 1) + (m - Q % m) * (Q / m) = Q

theorem c14_true : c14 := by
  intro m Q hm _
  have hlt := Nat.mod_lt Q hm
  have hle := hlt.le
  refine ⟨hlt, ?_⟩
  have hd := Nat.div_add_mod Q m
  zify [hle] at hd ⊢
  linear_combination hd

/-- jiuzhang-suanshu-rule-cuifen (III, opening). "Set out the proportions; add them aside for the divisor;
multiply the amount to be divided by each unadded proportion for its dividend; divide." The shares `s` summing
to `A` in proportion to the weights `w` are exactly `A wᵢ / Σ w`. -/
def c15 : Prop := ∀ (n : ℕ) (w : Fin (n + 1) → ℚ) (A : ℚ), (∀ i, 0 < w i) → 0 < A →
  ∀ s : Fin (n + 1) → ℚ,
    ((∑ i, s i = A) ∧ ∃ k : ℚ, ∀ i, s i = k * w i) ↔ ∀ i, s i = A * w i / ∑ j, w j

theorem c15_true : c15 := by
  intro n w A hw hA s
  have hS : 0 < ∑ j, w j := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  constructor
  · rintro ⟨hsum, k, hk⟩ i
    have : A = k * ∑ j, w j := by rw [← hsum, Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => hk j)
    rw [hk i, this]; field_simp
  · intro h
    refine ⟨?_, A / ∑ j, w j, fun i => by rw [h i]; ring⟩
    simp_rw [h, ← Finset.sum_div, ← Finset.mul_sum]
    field_simp

/-- jiuzhang-suanshu-rule-fancui (III, after 7). "Inverse proportion: set out the proportions and multiply them
together; [each] moving one gives the proportion of one not moved": the product of the other weights is an
inverse weight, proportional to `1 / wᵢ`. -/
def c16 : Prop := ∀ (n : ℕ) (w : Fin n → ℚ), (∀ i, 0 < w i) →
  ∃ k : ℚ, 0 < k ∧ ∀ i, ∏ j ∈ Finset.univ.erase i, w j = k / w i

theorem c16_true : c16 := by
  intro n w hw
  refine ⟨∏ j, w j, Finset.prod_pos (fun j _ => hw j), fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
  have := (hw i).ne'
  field_simp

/-- jiuzhang-suanshu-rule-shaoguang (IV, opening). "Set out the whole bu with the denominators and numerators;
multiply all numerators and the whole bu by the lowest denominator ... again multiply by the denominators until
all are reduced to the same; add them for the divisor. Set out the bu of the area, multiply by the whole-bu
[multiplier] for the dividend; divide to get the length in bu." Width `1 + 1/2 + ... + 1/n`, area `A`: for any
common multiple `M` of the denominators (the successive multiplications give some such `M`, not a fixed one), the
length is `A M / Σ M/k`. -/
def c17 : Prop := ∀ (n M : ℕ) (A L : ℚ), 1 ≤ n → 0 < M → (∀ k ∈ Finset.Icc 1 n, k ∣ M) → 0 < A →
  (L * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k = A ↔ L = A * M / ∑ k ∈ Finset.Icc 1 n, ((M / k : ℕ) : ℚ))

theorem c17_true : c17 := by
  intro n M A L hn hM hdiv hA
  have hsum : ∑ k ∈ Finset.Icc 1 n, ((M / k : ℕ) : ℚ) = M * ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk0 : (k : ℚ) ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; positivity
    rw [Nat.cast_div (hdiv k hk) hk0]; ring
  have hS : 0 < ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k :=
    Finset.sum_pos (fun k hk => by have := (Finset.mem_Icc.1 hk).1; positivity) ⟨1, by simp; omega⟩
  have hf : (0 : ℚ) < M := by exact_mod_cast hM
  rw [hsum]
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- jiuzhang-suanshu-rule-kaifang (IV, after 16). "Extracting the square root: set the area as the dividend;
borrow one rod and move it forward, skipping one place; [estimate the first digit] and divide; after dividing,
double the divisor for the fixed divisor; to divide again, shift the divisor back; [estimate the next digit],
multiply the borrowed rod by it once, add it to the fixed divisor and divide; ... If it does not come out, it
cannot be extracted: name it by the side. If the area has a fraction, convert the whole into the numerator for
the fixed dividend and extract it; then extract the denominator and divide [if it can be extracted]; if the
denominator cannot be extracted, multiply the fixed dividend by the denominator, extract, and divide by the
denominator." -/
def c18 : Prop :=
  (∀ N : ℕ, (sqRun (Nat.digits 100 N)).1 ^ 2 + (sqRun (Nat.digits 100 N)).2 = N ∧
    N < ((sqRun (Nat.digits 100 N)).1 + 1) ^ 2 ∧
    ((sqRun (Nat.digits 100 N)).2 ≠ 0 → ¬ ∃ y : ℕ, y ^ 2 = N)) ∧
  (∀ a b c : ℕ, 0 < a → 0 < b → c ^ 2 = b → √((a : ℝ) / b) = √(a : ℝ) / c) ∧
  (∀ a b : ℕ, 0 < a → 0 < b → (¬ ∃ c : ℕ, c ^ 2 = b) → √((a : ℝ) / b) = √((a : ℝ) * b) / b)

theorem c18_true : c18 := by
  refine ⟨fun N => ?_, fun a b c ha hb hc => ?_, fun a b ha hb _ => ?_⟩
  · have hL : ∀ p ∈ Nat.digits 100 N, p < 100 := fun p hp => Nat.digits_lt_base (by norm_num) hp
    obtain ⟨h1, h2⟩ := sqRun_spec _ hL
    rw [Nat.ofDigits_digits] at h1 h2
    refine ⟨h1, h2, fun hr ⟨y, hy⟩ => ?_⟩
    set x := (sqRun (Nat.digits 100 N)).1
    rcases lt_trichotomy y x with h | h | h
    · have := Nat.pow_lt_pow_left h (two_ne_zero); linarith
    · subst h; exact hr (by linarith)
    · have := Nat.pow_le_pow_left (h : x + 1 ≤ y) 2; linarith
  · have hb0 : (0 : ℝ) ≤ b := by positivity
    rw [Real.sqrt_div' _ hb0, ← hc]; push_cast
    rw [Real.sqrt_sq (by positivity)]
  · have hb0 : (0 : ℝ) < b := by positivity
    have ha0 : (0 : ℝ) ≤ a := by positivity
    have hs : √(b : ℝ) * √(b : ℝ) = b := Real.mul_self_sqrt hb0.le
    have hsp : 0 < √(b : ℝ) := Real.sqrt_pos.2 hb0
    have h3 : √(b : ℝ) / b = 1 / √b := by
      rw [div_eq_div_iff hb0.ne' hsp.ne', one_mul, hs]
    rw [Real.sqrt_div' _ hb0.le, Real.sqrt_mul ha0, mul_div_assoc, h3]; ring

/-- jiuzhang-suanshu-rule-kaiyuan (IV, after 18). "Extracting the circle: set out the bu of the area, multiply
by 12, extract the square root; this is the circumference." -/
def c19 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r → 2 * π * r = √(12 * area (Metric.closedBall O r))

theorem c19_false : ¬ c19 := by
  intro h
  have h1 := h 0 1 one_pos
  rw [area_cball 0 zero_le_one] at h1
  have h2 : (2 * π * 1) ^ 2 = 12 * (π * 1 ^ 2) := by
    rw [h1, Real.sq_sqrt (by positivity)]
  have := Real.pi_gt_three
  nlinarith [Real.pi_pos]

/-- jiuzhang-suanshu-rule-kailifang (IV, after 22). "Extracting the cube root: set the volume as the dividend;
borrow one rod and move it forward, skipping two places; divide; after dividing, triple [the square of the
root] for the fixed divisor; to divide again, shift it back; multiply the root found by 3 and put it in the
middle row; borrow one rod for the lower row, move it, the middle skipping one place, the lower two; set the
estimate, multiply the middle by it once and the lower twice, add both to the fixed divisor, and divide ...
If it does not come out, it likewise cannot be extracted. If the volume has a fraction, convert to the fixed
dividend, extract, then extract the denominator and divide; if the denominator cannot be extracted, multiply
the fixed dividend twice by the denominator, extract, and divide by the denominator." -/
def c20 : Prop :=
  (∀ N : ℕ, (cbRun (Nat.digits 1000 N)).1 ^ 3 + (cbRun (Nat.digits 1000 N)).2 = N ∧
    N < ((cbRun (Nat.digits 1000 N)).1 + 1) ^ 3 ∧
    ((cbRun (Nat.digits 1000 N)).2 ≠ 0 → ¬ ∃ y : ℕ, y ^ 3 = N)) ∧
  (∀ (a b c : ℕ) (v : ℝ), 0 < a → 0 < b → c ^ 3 = b → 0 < v → v ^ 3 = a → (v / c) ^ 3 = (a : ℝ) / b) ∧
  (∀ (a b : ℕ) (z : ℝ), 0 < a → 0 < b → (¬ ∃ c : ℕ, c ^ 3 = b) → 0 < z → z ^ 3 = (a : ℝ) * b ^ 2 →
    (z / b) ^ 3 = (a : ℝ) / b)

theorem c20_true : c20 := by
  refine ⟨fun N => ?_, fun a b c v ha hb hc hv hva => ?_, fun a b z ha hb _ hz hza => ?_⟩
  · have hL : ∀ p ∈ Nat.digits 1000 N, p < 1000 := fun p hp => Nat.digits_lt_base (by norm_num) hp
    obtain ⟨h1, h2⟩ := cbRun_spec _ hL
    rw [Nat.ofDigits_digits] at h1 h2
    refine ⟨h1, h2, fun hr ⟨y, hy⟩ => ?_⟩
    set x := (cbRun (Nat.digits 1000 N)).1
    rcases lt_trichotomy y x with h | h | h
    · have := Nat.pow_lt_pow_left h (by norm_num : (3 : ℕ) ≠ 0); linarith
    · subst h; exact hr (by linarith)
    · have := Nat.pow_le_pow_left (h : x + 1 ≤ y) 3; linarith
  · rw [div_pow, hva, ← hc]; push_cast; rfl
  · have hb0 : (b : ℝ) ≠ 0 := by positivity
    rw [div_pow, hza]; field_simp

/-- jiuzhang-suanshu-rule-kailiyuan (IV, after 24). "Extracting the sphere: set out the chi of the volume,
multiply by 16, divide by 9, extract the cube root of the result: this is the diameter of the ball." (The
diameter's cube is `16 V / 9`.) -/
def c21 : Prop := ∀ (x : E3) (r : ℝ), 0 < r → (2 * r) ^ 3 = 16 * (volume (Metric.closedBall x r)).toReal / 9

theorem c21_false : ¬ c21 := by
  intro h
  have h1 := h 0 1 one_pos
  rw [vol_cball3 0 zero_le_one] at h1
  have := Real.pi_lt_d2
  nlinarith

/-- jiuzhang-suanshu-rule-wall (V, after 1). "Walls, ramparts, dikes, ditches, moats and canals all use the same
rule: add the upper and lower widths and halve; multiply by the height or depth, and again by the length; this
is the volume in chi." -/
def c22 : Prop := ∀ (O : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (a b h len c : ℝ), 0 < a → 0 < b → 0 < h → 0 < len →
  (volume (place O L (wall a b h len c))).toReal = (a + b) / 2 * h * len

theorem c22_true : c22 := by
  intro O L a b h len c ha hb hh hl
  rw [vol_place O L _ (wall_meas a b h len c), vol_wall a b h len c ha hb hh hl.le,
    ENNReal.toReal_ofReal (by positivity)]

/-- jiuzhang-suanshu-rule-workers (V, after 4). "Take the volume in chi as the dividend, the chi of a worker's
daily quota as the divisor; divide: this is the number of workers." -/
def c23 : Prop := ∀ V q n : ℚ, 0 < V → 0 < q → (n * q = V ↔ n = V / q)

theorem c23_true : c23 := by
  intro V q n hV hq
  constructor
  · intro h; field_simp; linarith
  · rintro rfl; field_simp

/-- jiuzhang-suanshu-rule-canal-length (V, after 7). "Multiply the chi of one man's work by the number of men
arriving first for the dividend; add the upper and lower widths of the canal, halve, multiply by the depth for
the divisor; divide to get the length in chi." The canal length `len` whose volume equals the work `q m` of
`m` men at quota `q`. -/
def c24 : Prop := ∀ (O : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (a b h c q m len : ℝ), 0 < a → 0 < b → 0 < h →
  0 < q → 0 < m → 0 < len →
  ((volume (place O L (wall a b h len c))).toReal = q * m ↔ len = q * m / ((a + b) / 2 * h))

theorem c24_true : c24 := by
  intro O L a b h c q m len ha hb hh hq hm hl
  rw [c22_true O L a b h len c ha hb hh hl]
  have : 0 < (a + b) / 2 * h := by positivity
  constructor
  · intro e; rw [← e]; field_simp
  · intro e; rw [e]; field_simp

/-- jiuzhang-suanshu-rule-fangbaodao (V, after 8). Square prism: "Multiply the side by itself, multiply by the
height: this is the volume in chi." -/
def c25 : Prop := ∀ (O : E3) (L : E3 ≃ₗᵢ[ℝ] E3) (s h : ℝ), 0 < s → 0 < h →
  (volume (place O L (box s h))).toReal = s ^ 2 * h

theorem c25_true : c25 := by
  intro O L s h hs hh
  rw [box_eq, c22_true O L s s h s 0 hs hs hh hs]
  ring

end OldestOpen.Listed.r3u44
