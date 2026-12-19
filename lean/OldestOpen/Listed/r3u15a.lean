import Mathlib
import OldestOpen.Archimedes.QuadratureParabola

/-!
# Unit r3u15, half a: Archimedes, Quadrature of the Parabola 16; the Peking University Qin slips
*Suan shu* (乙 and 甲): rules for fields, circles, solids and fractions

Conventions (beyond the shared rules):
* Plane: `Pt` and `area` (Lebesgue measure) of `OldestOpen.Euclid.Basic`. Parabolas, their diameters and segments
  are those of `OldestOpen.Archimedes.QP` (a rigid motion of `y = a x²`). The tangent at the point with parameter
  `t` is the line through it in the direction of the image of `(1, 2 a t)`.
* A rectangle (field) with sides `a`, `b` is the image under a rigid motion of `[0, a] × [0, b]`; a trapezoid
  ("winnowing-basket" field) with its two parallel sides (the "widths") at distance `L` (the "length") is the image
  under a rigid motion of `{(x, y) | 0 ≤ x ≤ L, l(x) ≤ y ≤ r(x)}` with `l`, `r` affine; every rectangle and
  trapezoid in the plane is of this form.
* A circular field of radius `r` is the closed disc; its circumference is `2 π r` and its diameter `2 r`.
* Space is `E3 = EuclideanSpace ℝ (Fin 3)`, volume is Lebesgue measure (`vol`). A solid of height `h` is placed by
  a rigid motion `Φ` of space; before the motion its horizontal section at height `z ∈ [0, h]` (the plane
  `p 2 = z`, coordinates `(p 0, p 1)`) is `S z` (`solid`). `lin x y h z = x + (y - x) z / h` runs from `x` at the
  bottom to `y` at the top. Square and rectangular sections (`box c₀ c₁ u v`: centre `(c₀, c₁)`, sides `u` along the
  first axis and `v` along the second) whose centre and sides vary linearly give the polyhedra of the rules (square
  frustum, dike, stack, ridge solid), oblique ones included; circular sections give cones and circular frustums.
* Units: 1 mu = 240 square bu, 1 dou = 10 sheng.
-/

set_option linter.style.longLine false

namespace OldestOpen.Listed.r3u15

open OldestOpen.Euclid OldestOpen.Archimedes.QP MeasureTheory Set Real

noncomputable section

namespace Ha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid (Lebesgue measure, as a real number). -/
def vol (s : Set E3) : ℝ := (volume s).toReal

/-- The value at height `z` of a quantity that is `x` at the bottom (`z = 0`) and `y` at the top (`z = h`). -/
def lin (x y h z : ℝ) : ℝ := x + (y - x) * z / h

/-- A solid of height `h` with horizontal section `S z` at height `z`, placed in space by the rigid motion `Φ`. -/
def solid (Φ : E3 ≃ᵃⁱ[ℝ] E3) (h : ℝ) (S : ℝ → Set Pt) : Set E3 :=
  Φ '' {p : E3 | p 2 ∈ Icc 0 h ∧ (!₂[p 0, p 1] : Pt) ∈ S (p 2)}

/-- The rectangle with centre `(c₀, c₁)`, side `u` along the first axis and `v` along the second. -/
def box (c₀ c₁ u v : ℝ) : Set Pt := {q : Pt | |q 0 - c₀| ≤ u / 2 ∧ |q 1 - c₁| ≤ v / 2}

/-- The rectangle with sides `a`, `b`, placed by the rigid motion `f`. -/
def rect (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ) : Set Pt := f '' {q : Pt | q 0 ∈ Icc 0 a ∧ 0 ≤ q 1 ∧ q 1 ≤ b}

/-- The trapezoid whose parallel sides are `[l₀, r₀]` at `x = 0` and `[l₁, r₁]` at `x = L`, placed by `f`. -/
def trap (f : Pt ≃ᵃⁱ[ℝ] Pt) (L l₀ l₁ r₀ r₁ : ℝ) : Set Pt :=
  f '' {q : Pt | q 0 ∈ Icc 0 L ∧ lin l₀ l₁ L (q 0) ≤ q 1 ∧ q 1 ≤ lin r₀ r₁ L (q 0)}

/-- The tangent direction of a parabola at the point with parameter `t`. -/
def tanDir (P : Parabola) (t : ℝ) : Submodule ℝ Pt :=
  Submodule.span ℝ {P.frame.linearIsometryEquiv (xy 1 (2 * P.a * t))}

/-- Mutual subtraction of numerator `a` and denominator `b` ends with the equal pair `(g, g)`. -/
inductive MutSub : ℕ → ℕ → ℕ → Prop
  | stop (a : ℕ) : MutSub a a a
  | subDen {a b g : ℕ} : a < b → MutSub a (b - a) g → MutSub a b g
  | subNum {a b g : ℕ} : b < a → MutSub (a - b) b g → MutSub a b g

lemma cont0 : Continuous fun q : Pt => q 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
lemma cont1 : Continuous fun q : Pt => q 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous

lemma lin_nonneg {x y h z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 < h) (hz : z ∈ Icc 0 h) :
    0 ≤ lin x y h z := by
  have h1 : 0 ≤ z / h := div_nonneg hz.1 hh.le
  have h2 : z / h ≤ 1 := (div_le_one hh).2 hz.2
  have : lin x y h z = x * (1 - z / h) + y * (z / h) := by unfold lin; ring
  rw [this]
  exact add_nonneg (mul_nonneg hx (by linarith)) (mul_nonneg hy h1)

lemma vol_image (f : E3 ≃ᵃⁱ[ℝ] E3) (S : Set E3) : volume (f '' S) = volume S := by
  have hf : ∀ x, f x = f.linearIsometryEquiv x + f 0 := by
    intro x
    have := f.map_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this]; abel
  have : (f : E3 → E3) = (fun x => x + f 0) ∘ f.linearIsometryEquiv := funext hf
  rw [this, Set.image_comp, Set.image_add_right, measure_preimage_add_right,
    LinearIsometryEquiv.image_eq_preimage_symm,
    f.linearIsometryEquiv.symm.measurePreserving.measure_preimage_emb
      f.linearIsometryEquiv.symm.toHomeomorph.measurableEmbedding]

/-- Height and horizontal point of a point of space. -/
def T (p : E3) : ℝ × Pt := (p 2, !₂[p 0, p 1])

lemma mpT : MeasurePreserving T volume volume := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp (PiLp.volume_preserving_ofLp (Fin 3)))
  convert h using 1
  funext p
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> rfl

lemma vol_slices (Φ : E3 ≃ᵃⁱ[ℝ] E3) {h : ℝ} (hh : 0 ≤ h) (S : ℝ → Set Pt) (g : ℝ → ℝ) (hg : Continuous g)
    (hW : IsClosed {x : ℝ × Pt | x.1 ∈ Icc 0 h ∧ x.2 ∈ S x.1})
    (hS : ∀ z ∈ Icc 0 h, volume (S z) = ENNReal.ofReal (g z)) (hg0 : ∀ z ∈ Icc 0 h, 0 ≤ g z) :
    vol (solid Φ h S) = ∫ z in (0 : ℝ)..h, g z := by
  unfold vol solid
  rw [vol_image]
  have hset : {p : E3 | p 2 ∈ Icc 0 h ∧ (!₂[p 0, p 1] : Pt) ∈ S (p 2)} =
      T ⁻¹' {x : ℝ × Pt | x.1 ∈ Icc 0 h ∧ x.2 ∈ S x.1} := rfl
  rw [hset, mpT.measure_preimage hW.measurableSet.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hW.measurableSet]
  have hfib : ∀ z, volume (Prod.mk z ⁻¹' {x : ℝ × Pt | x.1 ∈ Icc 0 h ∧ x.2 ∈ S x.1}) =
      (Icc 0 h).indicator (fun z => ENNReal.ofReal (g z)) z := by
    intro z
    by_cases hz : z ∈ Icc 0 h
    · rw [Set.indicator_of_mem hz, ← hS z hz]
      congr 1
      ext q
      simp only [mem_preimage, mem_setOf_eq]
      exact ⟨fun hq => hq.2, fun hq => ⟨hz, hq⟩⟩
    · rw [Set.indicator_of_notMem hz]
      have : Prod.mk z ⁻¹' {x : ℝ × Pt | x.1 ∈ Icc 0 h ∧ x.2 ∈ S x.1} = ∅ := by
        ext q
        simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun hq => hz hq.1
      rw [this, measure_empty]
  have hint : ∫⁻ z in Icc 0 h, ENNReal.ofReal (g z) = ENNReal.ofReal (∫ z in Icc 0 h, g z) :=
    (ofReal_integral_eq_lintegral_ofReal hg.integrableOn_Icc
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hg0 x hx)).symm
  rw [lintegral_congr (fun z => hfib z), lintegral_indicator measurableSet_Icc, hint,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hg0), intervalIntegral.integral_of_le hh,
    integral_Icc_eq_integral_Ioc]

lemma volume_box (c₀ c₁ u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    volume (box c₀ c₁ u v) = ENNReal.ofReal (u * v) := by
  have : box c₀ c₁ u v = E ⁻¹' (Icc (c₀ - u / 2) (c₀ + u / 2) ×ˢ Icc (c₁ - v / 2) (c₁ + v / 2)) := by
    ext q
    simp only [box, E, mem_setOf_eq, mem_preimage, mem_prod, mem_Icc, abs_le]
    constructor <;> rintro ⟨⟨a1, a2⟩, b1, b2⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [this, mpE.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

lemma vol_box (Φ : E3 ≃ᵃⁱ[ℝ] E3) {h : ℝ} (hh : 0 < h) (c₀ c₁ : ℝ → ℝ) (hc₀ : Continuous c₀)
    (hc₁ : Continuous c₁) (u₀ u₁ v₀ v₁ : ℝ) (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁) (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    vol (solid Φ h (fun z => box (c₀ z) (c₁ z) (lin u₀ u₁ h z) (lin v₀ v₁ h z))) =
      h / 6 * (2 * u₀ * v₀ + u₀ * v₁ + u₁ * v₀ + 2 * u₁ * v₁) := by
  have e0 := cont0
  have e1 := cont1
  have hW : IsClosed {x : ℝ × Pt | x.1 ∈ Icc 0 h ∧
      x.2 ∈ box (c₀ x.1) (c₁ x.1) (lin u₀ u₁ h x.1) (lin v₀ v₁ h x.1)} := by
    simp only [box, lin, mem_setOf_eq, setOf_and]
    refine (isClosed_Icc.preimage continuous_fst).inter ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)) <;>
      fun_prop
  rw [vol_slices Φ hh.le _ (fun z => lin u₀ u₁ h z * lin v₀ v₁ h z) (by unfold lin; fun_prop) hW
    (fun z hz => volume_box _ _ _ _ (lin_nonneg hu₀ hu₁ hh hz) (lin_nonneg hv₀ hv₁ hh hz))
    (fun z hz => mul_nonneg (lin_nonneg hu₀ hu₁ hh hz) (lin_nonneg hv₀ hv₁ hh hz))]
  rw [intervalIntegral.integral_congr (g := fun z => u₀ * v₀ + ((u₀ * (v₁ - v₀) + v₀ * (u₁ - u₀)) / h) * z +
      ((u₁ - u₀) * (v₁ - v₀) / h ^ 2) * z ^ 2) (fun z _ => by simp only [lin]; field_simp; ring),
    integral_quad]
  field_simp
  ring

lemma vol_round (Φ : E3 ≃ᵃⁱ[ℝ] E3) {h : ℝ} (hh : 0 < h) (c : ℝ → Pt) (hc : Continuous c) (ρ₀ ρ₁ : ℝ)
    (h₀ : 0 ≤ ρ₀) (h₁ : 0 ≤ ρ₁) :
    vol (solid Φ h (fun z => Metric.closedBall (c z) (lin ρ₀ ρ₁ h z))) =
      π * h * (ρ₀ ^ 2 + ρ₀ * ρ₁ + ρ₁ ^ 2) / 3 := by
  have hW : IsClosed {x : ℝ × Pt | x.1 ∈ Icc 0 h ∧ x.2 ∈ Metric.closedBall (c x.1) (lin ρ₀ ρ₁ h x.1)} := by
    simp only [Metric.mem_closedBall, lin, setOf_and]
    exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hS : ∀ z ∈ Icc 0 h, volume (Metric.closedBall (c z) (lin ρ₀ ρ₁ h z)) =
      ENNReal.ofReal (π * lin ρ₀ ρ₁ h z ^ 2) := by
    intro z hz
    have hl := lin_nonneg h₀ h₁ hh hz
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hl,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [vol_slices Φ hh.le _ (fun z => π * lin ρ₀ ρ₁ h z ^ 2) (by unfold lin; fun_prop) hW hS
    (fun z _ => by positivity)]
  rw [intervalIntegral.integral_congr (g := fun z => π * ρ₀ ^ 2 + (2 * π * ρ₀ * (ρ₁ - ρ₀) / h) * z +
      (π * (ρ₁ - ρ₀) ^ 2 / h ^ 2) * z ^ 2) (fun z _ => by simp only [lin]; field_simp; ring),
    integral_quad]
  field_simp
  ring

lemma area_disk (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma area_rect (f : Pt ≃ᵃⁱ[ℝ] Pt) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : area (rect f a b) = a * b := by
  rw [rect, area_image_frame]
  unfold area
  have hset : {q : Pt | q 0 ∈ Icc 0 a ∧ 0 ≤ q 1 ∧ q 1 ≤ b} =
      E ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc 0 a ∧ (fun _ => (0 : ℝ)) p.1 ≤ p.2 ∧ p.2 ≤ (fun _ => b) p.1} := rfl
  rw [hset, mpE.measure_preimage (meas_cc _ _ continuous_const continuous_const 0 a).nullMeasurableSet,
    vol_cc _ _ continuous_const continuous_const ha (fun _ _ => hb)]
  have : ∫ x in (0 : ℝ)..a, ((fun _ : ℝ => b) x - (fun _ : ℝ => (0 : ℝ)) x) = a * b := by simp
  rw [this, ENNReal.toReal_ofReal (mul_nonneg ha hb)]

lemma area_trap (f : Pt ≃ᵃⁱ[ℝ] Pt) {L l₀ l₁ r₀ r₁ : ℝ} (hL : 0 < L) (h₀ : l₀ ≤ r₀) (h₁ : l₁ ≤ r₁) :
    area (trap f L l₀ l₁ r₀ r₁) = ((r₀ - l₀) + (r₁ - l₁)) / 2 * L := by
  rw [trap, area_image_frame]
  unfold area
  have hset : {q : Pt | q 0 ∈ Icc 0 L ∧ lin l₀ l₁ L (q 0) ≤ q 1 ∧ q 1 ≤ lin r₀ r₁ L (q 0)} =
      E ⁻¹' {p : ℝ × ℝ | p.1 ∈ Icc 0 L ∧ (fun x => lin l₀ l₁ L x) p.1 ≤ p.2 ∧ p.2 ≤ (fun x => lin r₀ r₁ L x) p.1} :=
    rfl
  have hl : Continuous fun x => lin l₀ l₁ L x := by unfold lin; fun_prop
  have hr : Continuous fun x => lin r₀ r₁ L x := by unfold lin; fun_prop
  have hle : ∀ x ∈ Icc 0 L, lin l₀ l₁ L x ≤ lin r₀ r₁ L x := by
    intro x hx
    have := lin_nonneg (sub_nonneg.2 h₀) (sub_nonneg.2 h₁) hL hx
    have e : lin r₀ r₁ L x - lin l₀ l₁ L x = lin (r₀ - l₀) (r₁ - l₁) L x := by unfold lin; ring
    linarith
  rw [hset, mpE.measure_preimage (meas_cc _ _ hl hr 0 L).nullMeasurableSet, vol_cc _ _ hl hr hL.le hle]
  rw [intervalIntegral.integral_congr (g := fun x => (r₀ - l₀) + (((r₁ - l₁) - (r₀ - l₀)) / L) * x + 0 * x ^ 2)
    (fun x _ => by simp only [lin]; field_simp; ring), integral_quad, ENNReal.toReal_ofReal]
  · field_simp; ring
  · field_simp; nlinarith [sub_nonneg.2 h₀, sub_nonneg.2 h₁]

lemma ai_of_cross {A B C : Pt} (h : cross A B C ≠ 0) : AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := A) (by simp)).1 hc
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨s, hs⟩ := hv C (by simp)
  apply h
  rw [hr, hs]
  simp only [cross, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma mem_tan (P : Parabola) (p r v : Pt) :
    P.frame p ∈ AffineSubspace.mk' (P.frame r) (Submodule.span ℝ {P.frame.linearIsometryEquiv v}) ↔
      ∃ c : ℝ, p - r = c • v := by
  rw [AffineSubspace.mem_mk', ← P.frame.map_vsub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rw [← LinearIsometryEquiv.map_smul] at hc
    exact ⟨c, (P.frame.linearIsometryEquiv.injective hc).symm⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← LinearIsometryEquiv.map_smul, ← hc]; rfl⟩

lemma mutsub_gcd {a b g : ℕ} (h : MutSub a b g) : g = Nat.gcd a b := by
  induction h with
  | stop a => exact (Nat.gcd_self a).symm
  | subDen hab _ ih => rw [ih, Nat.gcd_sub_self_right hab.le]
  | subNum hab _ ih => rw [ih, Nat.gcd_sub_self_left hab.le]

lemma mutsub_exists : ∀ k a b : ℕ, a + b ≤ k → 0 < a → 0 < b → ∃ g, MutSub a b g := by
  intro k
  induction k with
  | zero => intro a b h ha _; omega
  | succ k ih =>
    intro a b h ha hb
    rcases lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨g, hg⟩ := ih a (b - a) (by omega) ha (by omega)
      exact ⟨g, .subDen hab hg⟩
    · exact ⟨a, .stop a⟩
    · obtain ⟨g, hg⟩ := ih (a - b) b (by omega) (by omega) hb
      exact ⟨g, .subNum hab hg⟩

end Ha

open Ha

/-! ## Archimedes, Quadrature of the Parabola 16 -/

/-- `archimedes-quadrature-of-the-parabola-16`: For a parabolic segment on chord BC, with D on the diameter through B and on the tangent at C, the area of the segment is one third of the area of triangle BDC. -/
def c01 : Prop :=
  ∀ (P : Parabola) (s t : ℝ) (D : Pt), s ≠ t → D ∈ AffineSubspace.mk' (P.pt s) P.diameter →
    D ∈ AffineSubspace.mk' (P.pt t) (tanDir P t) →
    area (P.region (min s t) (max s t)) = area (convexHull ℝ {P.pt s, D, P.pt t}) / 3

theorem c01_true : c01 := by
  intro P s t D hst hD hT
  set q := P.frame.symm D with hqdef
  have hDq : D = P.frame q := by simp [q]
  rw [hDq] at hD hT
  have hq0 : q 0 = s := by
    have := (P.mem_diam q (xy s (P.a * s ^ 2))).1 hD
    simpa using this
  have hq1 : q 1 = P.a * t ^ 2 + 2 * P.a * t * (s - t) := by
    obtain ⟨c, hc⟩ := (mem_tan P q (xy t (P.a * t ^ 2)) (xy 1 (2 * P.a * t))).1 hT
    have h0 : q 0 - t = c := by simpa using congrArg (fun v : Pt => v 0) hc
    have h1 : q 1 - P.a * t ^ 2 = c * (2 * P.a * t) := by simpa using congrArg (fun v : Pt => v 1) hc
    have hc' : c = s - t := by linarith
    rw [hc'] at h1; linarith
  have hT' : convexHull ℝ {P.pt s, P.frame q, P.pt t} =
      P.frame '' convexHull ℝ {xy s (P.a * s ^ 2), q, xy t (P.a * t ^ 2)} := by
    rw [show (P.frame : Pt → Pt) = (P.frame.toAffineMap : Pt → Pt) from rfl, AffineMap.image_convexHull]
    simp [Set.image_insert_eq, Parabola.pt]
  have hc : cross (xy s (P.a * s ^ 2)) q (xy t (P.a * t ^ 2)) = P.a * (t - s) ^ 3 := by
    simp only [cross, xy_zero, xy_one, hq0, hq1]; ring
  rw [hDq, hT', area_image_frame, area_tri, hc, P.region_area min_le_max]
  have ha := P.ha
  rcases lt_or_gt_of_ne hst with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, abs_of_pos (mul_pos ha (pow_pos (by linarith) 3))]
    ring
  · rw [min_eq_right h.le, max_eq_left h.le, abs_of_neg (by
      have : 0 < s - t := by linarith
      have : 0 < P.a * (s - t) ^ 3 := by positivity
      nlinarith)]
    ring

/-! ## Peking University Qin slips, *Suan shu* 乙 (ch07) -/

/-- `pku-qin-suan-shu-bing-p03`: For every rectangle with right side a and left side b (bu): if a = 240k + r with k a whole number and 0 <= r < 240, the area is 240*(k*b) + r*b (k*b mu plus r*b square bu); and likewise with the roles of a and b exchanged. -/
def c02 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ), 0 < a → 0 < b →
    (∀ (k : ℕ) (r : ℝ), a = 240 * k + r → 0 ≤ r → r < 240 → area (rect f a b) = 240 * (k * b) + r * b) ∧
    (∀ (k : ℕ) (r : ℝ), b = 240 * k + r → 0 ≤ r → r < 240 → area (rect f a b) = 240 * (k * a) + r * a)

theorem c02_true : c02 := by
  intro f a b ha hb
  refine ⟨fun k r hk _ _ => ?_, fun k r hk _ _ => ?_⟩ <;> rw [area_rect f ha.le hb.le, hk] <;> ring

/-- `pku-qin-suan-shu-bing-p04-r1`: For every disc of radius r > 0, its area equals (2πr/2)*(2r/2). -/
def c03 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r / 2) * (2 * r / 2)

theorem c03_true : c03 := by
  intro O r hr; rw [area_disk O hr.le]; ring

/-- `pku-qin-suan-shu-bing-p04-r2`: For every disc of radius r > 0, its area equals (2πr)^2/13. -/
def c04 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r) * (2 * π * r) / 13

theorem c04_false : ¬ c04 := by
  intro h
  have := h 0 1 one_pos
  rw [area_disk 0 zero_le_one] at this
  nlinarith [pi_gt_three, pi_lt_d2]

/-- `pku-qin-suan-shu-bing-p04-r3`: For every disc of radius r > 0, its area equals (2r)*(2πr)/4. -/
def c05 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * r) * (2 * π * r) / 4

theorem c05_true : c05 := by
  intro O r hr; rw [area_disk O hr.le]; ring

/-- `pku-qin-suan-shu-bing-p04-r4`: For every disc of radius r > 0, its area equals (2πr/3)*(2πr/4). -/
def c06 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r / 3) * (2 * π * r / 4)

theorem c06_false : ¬ c06 := by
  intro h
  have := h 0 1 one_pos
  rw [area_disk 0 zero_le_one] at this
  nlinarith [pi_gt_three]

/-- `pku-qin-suan-shu-bing-p04-r5`: For every disc of radius r > 0, its area equals (2r)*(2r)*3/4. -/
def c07 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * r) * (2 * r) * 3 / 4

theorem c07_false : ¬ c07 := by
  intro h
  have := h 0 1 one_pos
  rw [area_disk 0 zero_le_one] at this
  nlinarith [pi_gt_three]

/-- `pku-qin-suan-shu-bing-p05-r2`: For every equilateral triangle of side s > 0, its area equals (s/2)(4s/5); refuted (the equilateral triangle of side 2 has area √3, not 8/5). -/
def c08 : Prop :=
  ∀ (A B C : Pt) (s : ℝ), 0 < s → dist A B = s → dist B C = s → dist C A = s →
    area (convexHull ℝ {A, B, C}) = s / 2 * (4 * s / 5)

theorem c08_false : ¬ c08 := by
  intro h
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3p : (0 : ℝ) < √3 := by positivity
  have d2 : ∀ x : ℝ, 0 ≤ x → x ^ 2 = 4 → √(x ^ 2) = 2 := fun x _ hx => by
    rw [hx, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hAB : dist (xy 0 0) (xy 2 0) = 2 := by
    rw [dist_xy, show ((0 : ℝ) - 2) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBC : dist (xy 2 0) (xy 1 √3) = 2 := by
    rw [dist_xy, show ((2 : ℝ) - 1) ^ 2 + (0 - √3) ^ 2 = 2 ^ 2 by nlinarith, Real.sqrt_sq (by norm_num)]
  have hCA : dist (xy 1 √3) (xy 0 0) = 2 := by
    rw [dist_xy, show ((1 : ℝ) - 0) ^ 2 + (√3 - 0) ^ 2 = 2 ^ 2 by nlinarith, Real.sqrt_sq (by norm_num)]
  have := h (xy 0 0) (xy 2 0) (xy 1 √3) 2 two_pos hAB hBC hCA
  have key : |cross (xy 0 0) (xy 2 0) (xy 1 √3)| / 2 = √3 := by
    simp only [cross, xy_zero, xy_one]
    rw [show ((2 : ℝ) - 0) * (√3 - 0) - (0 - 0) * (1 - 0) = 2 * √3 by ring, abs_of_pos (by positivity)]
    ring
  rw [area_tri, key] at this
  nlinarith

/-- `pku-qin-suan-shu-bing-p06-r`: For positive whole fractions num_i/den_i, with D the product of denominators and N the sum of each numerator times the other denominators: their sum is N/D, N/D equals the quotient plus remainder/D, and each fraction equals (num_i times the other denominators)/D. -/
def c09 : Prop :=
  ∀ (n : ℕ) (num den : Fin n → ℕ), (∀ i, 0 < num i) → (∀ i, 0 < den i) →
    ∀ D N : ℕ, D = ∏ i, den i → N = ∑ i, num i * ∏ j ∈ Finset.univ.erase i, den j →
      (∑ i, (num i : ℚ) / den i) = (N : ℚ) / D ∧ (N : ℚ) / D = ((N / D : ℕ) : ℚ) + ((N % D : ℕ) : ℚ) / D ∧
      ∀ i, (num i : ℚ) / den i = ((num i * ∏ j ∈ Finset.univ.erase i, den j : ℕ) : ℚ) / D

theorem c09_true : c09 := by
  intro n num den _ hd D N hD hN
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]; exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (hd i).ne')
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [eq_div_iff hD0, hD, hN]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (den j : ℚ)) (Finset.mem_univ i)]
    have : (den i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hd i).ne'
    field_simp
  · have h := Nat.div_add_mod N D
    have hq : (N : ℚ) = D * ((N / D : ℕ) : ℚ) + ((N % D : ℕ) : ℚ) := by exact_mod_cast h.symm
    rw [hq]
    field_simp
  · rw [eq_div_iff hD0, hD]
    push_cast
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (den j : ℚ)) (Finset.mem_univ i)]
    have : (den i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hd i).ne'
    field_simp

/-- `pku-qin-suan-shu-bing-p07-r`: For positive n, d, mutual subtraction of n and d ends in some equal number g, and for any such g, g divides both and n/d = (n/g)/(d/g); and mutual subtraction of 162 and 2016 ends in 18, giving 9/112. -/
def c10 : Prop :=
  (∀ n d : ℕ, 0 < n → 0 < d → (∃ g, MutSub n d g) ∧
    ∀ g, MutSub n d g → g ∣ n ∧ g ∣ d ∧
      (n : ℚ) / d = ((n / g : ℕ) : ℚ) / ((d / g : ℕ) : ℚ)) ∧
  ∀ g, MutSub 162 2016 g → g = 18 ∧ 162 / g = 9 ∧ 2016 / g = 112

theorem c10_true : c10 := by
  refine ⟨fun n d hn hd => ?_, fun g hg => ?_⟩
  swap
  · have e : Nat.gcd 162 2016 = 18 := by norm_num
    rw [mutsub_gcd hg, e]; norm_num
  refine ⟨mutsub_exists (n + d) n d le_rfl hn hd, fun g hg => ?_⟩
  rw [mutsub_gcd hg]
  have hpos : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left d hn
  have hg0 : ((Nat.gcd n d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  refine ⟨Nat.gcd_dvd_left n d, Nat.gcd_dvd_right n d, ?_⟩
  rw [Nat.cast_div (Nat.gcd_dvd_left n d) hg0, Nat.cast_div (Nat.gcd_dvd_right n d) hg0]
  have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  field_simp

/-- `pku-qin-suan-shu-bing-p11`: For every cone (any position, apex possibly oblique) of height h > 0 and base radius r > 0, its volume equals (2πr)^2*h/36. -/
def c11 : Prop :=
  ∀ (Φ : E3 ≃ᵃⁱ[ℝ] E3) (h r : ℝ) (m : Pt), 0 < h → 0 < r →
    vol (solid Φ h (fun z => Metric.closedBall ((z / h) • m) (lin r 0 h z))) = (2 * π * r) ^ 2 * h / 36

theorem c11_false : ¬ c11 := by
  intro hc
  have := hc (AffineIsometryEquiv.refl ℝ E3) 1 1 0 one_pos one_pos
  rw [vol_round _ one_pos (fun z => (z / 1) • (0 : Pt)) (by fun_prop) 1 0 zero_le_one le_rfl] at this
  nlinarith [pi_gt_three]

/-- `pku-qin-suan-shu-bing-p12-r`: For every square frustum (oblique allowed) of height h, top side a, bottom side b, a != b, its volume is (a^2 + b^2 + ab)h/3. -/
def c12 : Prop :=
  ∀ (Φ : E3 ≃ᵃⁱ[ℝ] E3) (h a b m₀ m₁ : ℝ), 0 < h → 0 < a → 0 < b → a ≠ b →
    vol (solid Φ h (fun z => box (m₀ * z / h) (m₁ * z / h) (lin b a h z) (lin b a h z))) =
      (a * a + b * b + b * a) * h / 3

theorem c12_true : c12 := by
  intro Φ h a b m₀ m₁ hh ha hb _
  rw [vol_box Φ hh (fun z => m₀ * z / h) (fun z => m₁ * z / h) (by fun_prop) (by fun_prop) b a b a hb.le ha.le
    hb.le ha.le]
  ring

/-- `pku-qin-suan-shu-bing-p13-r`: For every circular frustum of height h with radii R != r, its volume equals (C_top^2 + C_bot^2 + C_bot C_top)h/36 with C = 2 pi radius; refuted. -/
def c13 : Prop :=
  ∀ (Φ : E3 ≃ᵃⁱ[ℝ] E3) (h R r : ℝ) (m : Pt), 0 < h → 0 < R → 0 < r → R ≠ r →
    vol (solid Φ h (fun z => Metric.closedBall ((z / h) • m) (lin R r h z))) =
      ((2 * π * r) ^ 2 + (2 * π * R) ^ 2 + (2 * π * R) * (2 * π * r)) * h / 36

theorem c13_false : ¬ c13 := by
  intro hc
  have := hc (AffineIsometryEquiv.refl ℝ E3) 1 2 1 0 one_pos two_pos one_pos (by norm_num)
  rw [vol_round _ one_pos (fun z => (z / 1) • (0 : Pt)) (by fun_prop) 2 1 zero_le_two zero_le_one] at this
  nlinarith [pi_gt_three]

/-- `pku-qin-suan-shu-bing-p14-r`: For every solid of height H whose horizontal sections are rectangles of length L and width going linearly from b (bottom) to a (top) (trapezoidal cross-section, any position), its volume equals (a+b)/2*L*H. -/
def c14 : Prop :=
  ∀ (Φ : E3 ≃ᵃⁱ[ℝ] E3) (H L a b m : ℝ), 0 < H → 0 < L → 0 < a → 0 < b →
    vol (solid Φ H (fun z => box 0 (m * z / H) L (lin b a H z))) = (a + b) / 2 * L * H

theorem c14_true : c14 := by
  intro Φ H L a b m hH hL ha hb
  rw [show (fun z => box 0 (m * z / H) L (lin b a H z)) =
      (fun z => box ((fun _ => (0 : ℝ)) z) ((fun z => m * z / H) z) (lin L L H z) (lin b a H z)) from by
    funext z; simp [lin]]
  rw [vol_box Φ hH (fun _ => (0 : ℝ)) (fun z => m * z / H) continuous_const (by fun_prop) L L b a hL.le hL.le
    hb.le ha.le]
  ring

/-- `pku-qin-suan-shu-bing-p15-r1`: For every solid of height h with rectangular top (length tl, thickness tw) and bottom (length bl, thickness bw) whose horizontal sections are rectangles varying linearly (any position), its volume equals ((2bw+tw)*bl + (2tw+bw)*tl)/6*h. -/
def c15 : Prop :=
  ∀ (Φ : E3 ≃ᵃⁱ[ℝ] E3) (h tl tw bl bw m₀ m₁ : ℝ), 0 < h → 0 < tl → 0 < tw → 0 < bl → 0 < bw →
    vol (solid Φ h (fun z => box (m₀ * z / h) (m₁ * z / h) (lin bl tl h z) (lin bw tw h z))) =
      ((2 * bw + tw) * bl + (2 * tw + bw) * tl) / 6 * h

theorem c15_true : c15 := by
  intro Φ h tl tw bl bw m₀ m₁ hh htl htw hbl hbw
  rw [vol_box Φ hh (fun z => m₀ * z / h) (fun z => m₁ * z / h) (by fun_prop) (by fun_prop) bl tl bw tw hbl.le
    htl.le hbw.le htw.le]
  ring

/-- `pku-qin-suan-shu-bing-p15-r2`: For every solid of height h with rectangular bottom (length bl, thickness bw) and a top edge of length tl, sections varying linearly (any position), its volume equals (tl/2 + bl)*bw*h/3. -/
def c16 : Prop :=
  ∀ (Φ : E3 ≃ᵃⁱ[ℝ] E3) (h tl bl bw m₀ m₁ : ℝ), 0 < h → 0 < tl → 0 < bl → 0 < bw →
    vol (solid Φ h (fun z => box (m₀ * z / h) (m₁ * z / h) (lin bl tl h z) (lin bw 0 h z))) =
      (tl / 2 + bl) * bw * h / 3

theorem c16_true : c16 := by
  intro Φ h tl bl bw m₀ m₁ hh htl hbl hbw
  rw [vol_box Φ hh (fun z => m₀ * z / h) (fun z => m₁ * z / h) (by fun_prop) (by fun_prop) bl tl bw 0 hbl.le
    htl.le hbw.le le_rfl]
  ring

/-! ## Peking University Qin slips, *Suan shu* 甲 -/

/-- `pku-qin-suan-shu-jia-r03`: A rectangle of length L > 0 and width w > 0 (any position) has area 240 iff w = 240/L; and for whole L > 0, 240/L equals its quotient plus remainder/L. -/
def c17 : Prop :=
  (∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (L w : ℝ), 0 < L → 0 < w → (area (rect f L w) = 240 ↔ w = 240 / L)) ∧
    ∀ L : ℕ, 0 < L → (240 : ℚ) / L = ((240 / L : ℕ) : ℚ) + ((240 % L : ℕ) : ℚ) / L

theorem c17_true : c17 := by
  constructor
  · intro f L w hL hw
    rw [area_rect f hL.le hw.le, eq_div_iff hL.ne']
    constructor <;> intro h <;> linarith
  · intro L hL
    have hL' : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
    have hq : ((240 : ℕ) : ℚ) = L * ((240 / L : ℕ) : ℚ) + ((240 % L : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod 240 L).symm
    rw [show (240 : ℚ) = ((240 : ℕ) : ℚ) by norm_num, hq]
    field_simp

/-- `pku-qin-suan-shu-jia-r04`: A rectangle of length l > 0 and width W > 0 (any position) has area 240 iff l = 240/W; and for whole W > 0, 240/W equals its quotient plus remainder/W. -/
def c18 : Prop :=
  (∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (l W : ℝ), 0 < l → 0 < W → (area (rect f l W) = 240 ↔ l = 240 / W)) ∧
    ∀ W : ℕ, 0 < W → (240 : ℚ) / W = ((240 / W : ℕ) : ℚ) + ((240 % W : ℕ) : ℚ) / W

theorem c18_true : c18 := by
  constructor
  · intro f l W hl hW
    rw [area_rect f hl.le hW.le, eq_div_iff hW.ne']
  · intro W hW
    have hW' : (W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hW.ne'
    have hq : ((240 : ℕ) : ℚ) = W * ((240 / W : ℕ) : ℚ) + ((240 % W : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod 240 W).symm
    rw [show (240 : ℚ) = ((240 : ℕ) : ℚ) by norm_num, hq]
    field_simp

/-- `pku-qin-suan-shu-jia-r05`: For every trapezoid with parallel sides (widths) of lengths a and b at distance L, its area equals (a+b)/2*L. -/
def c19 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (L l₀ l₁ r₀ r₁ : ℝ), 0 < L → l₀ < r₀ → l₁ < r₁ →
    area (trap f L l₀ l₁ r₀ r₁) = ((r₀ - l₀) + (r₁ - l₁)) / 2 * L

theorem c19_true : c19 := by
  intro f L l₀ l₁ r₀ r₁ hL h₀ h₁
  exact area_trap f hL h₀.le h₁.le

/-- `pku-qin-suan-shu-jia-r06`: For every isosceles triangle ABC (AB = AC), its area equals the distance from A to the midpoint of BC times half of BC. -/
def c20 : Prop := ∀ (A B C : Pt), AffineIndependent ℝ ![A, B, C] → dist A B = dist A C →
  area (convexHull ℝ {A, B, C}) = dist A (midpoint ℝ B C) * (dist B C / 2)

private lemma c20_dist (A B : Pt) : dist A B = √((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem c20_true : c20 := by
  intro A B C _ hiso
  have m0 : (midpoint ℝ B C) 0 = (B 0 + C 0) / 2 := by simp [midpoint_eq_smul_add]; ring
  have m1 : (midpoint ℝ B C) 1 = (B 1 + C 1) / 2 := by simp [midpoint_eq_smul_add]; ring
  have h2 : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := by
    have := congrArg (· ^ 2) hiso
    simp only [c20_dist, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2)] at this
    exact this
  rw [area_tri, c20_dist, c20_dist, m0, m1, mul_div_assoc', ← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← Real.sqrt_sq_eq_abs]
  congr 1
  congr 1
  simp only [cross]
  linear_combination (-(((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) - ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2)) / 4) * h2

/-- `pku-qin-suan-shu-jia-r07a`: For every disc of radius r > 0, its area equals (2πr/2)*(2r/2). -/
def c21 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r / 2) * (2 * r / 2)

theorem c21_true : c21 := c03_true

/-- `pku-qin-suan-shu-jia-r07b`: For every disc of radius r > 0, its area equals (2πr)^2/12. -/
def c22 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r) * (2 * π * r) / 12

theorem c22_false : ¬ c22 := by
  intro h
  have := h 0 1 one_pos
  rw [area_disk 0 zero_le_one] at this
  nlinarith [pi_gt_three]

/-- `pku-qin-suan-shu-jia-r07c`: For every disc of radius r > 0, its area equals (2πr/2)^2/3. -/
def c23 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → area (Metric.closedBall O r) = (2 * π * r / 2) * (2 * π * r / 2) / 3

theorem c23_false : ¬ c23 := by
  intro h
  have := h 0 1 one_pos
  rw [area_disk 0 zero_le_one] at this
  nlinarith [pi_gt_three]

/-- `pku-qin-suan-shu-jia-r10`: For every rectangle with width a and length b (bu): if a = 240k + r with k whole and 0 <= r < 240, the area is 240*(k*b) + r*b; and likewise with a and b exchanged. -/
def c24 : Prop :=
  ∀ (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : ℝ), 0 < a → 0 < b →
    (∀ (k : ℕ) (r : ℝ), a = 240 * k + r → 0 ≤ r → r < 240 → area (rect f a b) = 240 * (k * b) + r * b) ∧
    (∀ (k : ℕ) (r : ℝ), b = 240 * k + r → 0 ≤ r → r < 240 → area (rect f a b) = 240 * (k * a) + r * a)

theorem c24_true : c24 := c02_true

/-- `pku-qin-suan-shu-jia-r15`: For tax field F > 0, tally T > 0 and shrunk rate s0 + p/m bu per dou equal to 10F/T, T = 10 F m/(m s0 + p). -/
def c25 : Prop :=
  ∀ (F T : ℚ) (s₀ p m : ℕ), 0 < F → 0 < T → 0 < m → (s₀ : ℚ) + p / m = 10 * F / T →
    T = 10 * F * m / (m * s₀ + p)

theorem c25_true : c25 := by
  intro F T s₀ p m hF hT hm h
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hpos : (0 : ℚ) < m * s₀ + p := by
    have h1 : (0 : ℚ) < s₀ + p / m := by rw [h]; positivity
    have h2 : (m * s₀ + p : ℚ) = m * (s₀ + p / m) := by field_simp
    rw [h2]; positivity
  have h3 : (m * s₀ + p : ℚ) = m * (10 * F / T) := by rw [← h]; field_simp
  rw [eq_div_iff hpos.ne', h3]
  field_simp

end

end OldestOpen.Listed.r3u15
