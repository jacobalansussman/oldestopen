import Mathlib
import OldestOpen.Archimedes.QuadratureParabola
import OldestOpen.Euclid.BookI

/-!
# Unit r3u12, half a: Archimedes, *Method* (Props. 2-15) and *On Conoids and Spheroids* (preface)

Conventions (beyond the shared rules):
* Space is `EuclideanSpace ℝ (Fin 3)` (`Ha.E3`); the size of a solid is its Lebesgue measure, as a real number
  (`Ha.vol`). A surface (of a sphere, or a disc lying in space) is measured by 2-dimensional Hausdorff measure.
  A plane figure lies in the plane `Pt` of `OldestOpen.Euclid.Basic`, with `area`.
* A solid "in any position" is the image `g '' S` of a solid `S` given in a standard frame under a rigid motion
  `g : E3 ≃ᵃⁱ[ℝ] E3`; every position of each of these solids arises so. Figures said to have "the same base and
  axis" are placed by the same motion. In the standard frame of a solid of revolution the axis is the first
  coordinate `p 0`, and `p 1 ^ 2 + p 2 ^ 2` is the squared distance from the axis.
* Standard solids (vertex at the origin, axis along `p 0`):
  - right cone `cone R2 h`: vertex at the origin, base the disc of squared radius `R2` in the plane `p 0 = h`;
  - cylinder `cyl R2 h`: bases the discs of squared radius `R2` in the planes `p 0 = 0` and `p 0 = h`;
  - sphere of radius `r` through the origin: `closedBall (P3 r 0 0) r`;
  - spheroid `spheroid a b`: the ellipse with semi-axis `a` on the axis of revolution and `b` across it, rotated
    about its axis, `b² (p 0 - a)² + a² ρ² ≤ a² b²` (`a ≠ b`); its axis has length `2a`, its greatest circle radius
    `b`, its centre is `P3 a 0 0`;
  - right-angled conoid (paraboloid of revolution) `para ℓ`: `ρ² ≤ ℓ p 0`;
  - obtuse-angled conoid (one sheet of a hyperboloid of revolution) `hyp k d`: `ρ² ≤ k (p 0 ² + 2 d p 0)`,
    `p 0 ≥ 0`; the vertex of its enveloping cone (the centre of the hyperbola) is `P3 (-d) 0 0`, so for a
    segment cut perpendicular to the axis "the line adjoining the axis" has length `d`.
* A segment cut off by a plane perpendicular to the axis is `S ∩ {p | p 0 ≤ t}` in the standard frame; its axis is
  the stretch `[0, t]` of the axis. A segment cut off by any plane `{x | ⟪x, n⟫ = c}` is `seg S n c`, the part with
  `⟪x, n⟫ ≤ c`; its vertex is the point of the solid where `⟪·, n⟫` is least (the point of contact of the tangent
  plane parallel to the base). Its axis runs from the vertex to the base: for the right-angled conoid parallel to
  the axis of the conoid; for the spheroid along the line to the opposite vertex (where `⟪·, n⟫` is greatest);
  for the obtuse-angled conoid along the line from the centre through the vertex. The cone with the same base and
  axis (for an oblique section, the segment of a cone) is `coneOver T base`, the union of the segments from the
  vertex `T` to the points of the base.
* Centre of gravity: the barycentre of the solid with uniform density (`Ha.centroid`).
* The hoof (Props. 12-15): the prism has square bases of side `2r` and height `h`; in its frame the cylinder's axis
  is `p 2`, the cylinder is `p 0 ² + p 1 ² ≤ r²`, `0 ≤ p 2 ≤ h`; the cutting plane passes through the diameter
  `p 0 = p 2 = 0` of the lower base and the side `p 0 = r`, `p 2 = h` of the upper square: `r p 2 = h p 0`; the hoof
  and the cut-off prism are the parts on the side `r p 2 ≤ h p 0`.
* Prop. 13 (c17): `Θ` is the centre of the square cross-section `MN` and `M`, `H` the ends of one of its sides.
-/

namespace OldestOpen.Listed.r3u12

open MeasureTheory Set Real OldestOpen.Euclid

namespace Ha

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Size of a solid: its Lebesgue measure. -/
noncomputable def vol (S : Set E3) : ℝ := (volume S).toReal

/-- The point with coordinates `(x, y, z)`. -/
noncomputable def P3 (x y z : ℝ) : E3 := !₂[x, y, z]

@[simp] lemma P3_0 (x y z : ℝ) : P3 x y z 0 = x := rfl
@[simp] lemma P3_1 (x y z : ℝ) : P3 x y z 1 = y := rfl
@[simp] lemma P3_2 (x y z : ℝ) : P3 x y z 2 = z := rfl

/-- Centre of gravity (barycentre) of a solid of uniform density. -/
noncomputable def centroid (A : Set E3) : E3 := (volume A).toReal⁻¹ • ∫ x in A, x

/-- Right cone: vertex at the origin, axis along `p 0` of length `h`, base of squared radius `R2`. -/
def cone (R2 h : ℝ) : Set E3 := {p | 0 ≤ p 0 ∧ p 0 ≤ h ∧ p 1 ^ 2 + p 2 ^ 2 ≤ R2 * (p 0 / h) ^ 2}

/-- Right cylinder on the axis `p 0` from `0` to `h`, bases of squared radius `R2`. -/
def cyl (R2 h : ℝ) : Set E3 := {p | 0 ≤ p 0 ∧ p 0 ≤ h ∧ p 1 ^ 2 + p 2 ^ 2 ≤ R2}

/-- Spheroid: vertex at the origin, centre `P3 a 0 0`, semi-axis `a` along the axis of revolution, `b` across. -/
def spheroid (a b : ℝ) : Set E3 := {p | b ^ 2 * (p 0 - a) ^ 2 + a ^ 2 * (p 1 ^ 2 + p 2 ^ 2) ≤ a ^ 2 * b ^ 2}

/-- Right-angled conoid (paraboloid of revolution), vertex at the origin. -/
def para (ℓ : ℝ) : Set E3 := {p | 0 ≤ p 0 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ ℓ * p 0}

/-- Obtuse-angled conoid (hyperboloid of revolution), vertex at the origin, centre `P3 (-d) 0 0`. -/
def hyp (k d : ℝ) : Set E3 := {p | 0 ≤ p 0 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ k * (p 0 ^ 2 + 2 * d * p 0)}

/-- Segment cut off from a solid by the plane `⟪x, n⟫ = c`: the part on the side `⟪x, n⟫ ≤ c`. -/
def seg (S : Set E3) (n : E3) (c : ℝ) : Set E3 := S ∩ {x | inner ℝ x n ≤ c}

/-- `T` is the vertex of the segments cut off by planes normal to `n`: the point of `S` where `⟪·, n⟫` is least. -/
def IsVertex (S : Set E3) (n T : E3) : Prop := T ∈ S ∧ ∀ x ∈ S, inner ℝ T n ≤ inner ℝ x n

/-- The cone (or segment of a cone) with vertex `T` and base `B`. -/
def coneOver (T : E3) (B : Set E3) : Set E3 := {x | ∃ y ∈ B, ∃ s ∈ Icc (0 : ℝ) 1, x = T + s • (y - T)}

/-- The plane `⟪x, n⟫ = c` touches the solid `E`: it meets it, and `E` lies wholly on one side of it. -/
def Touches (E : Set E3) (n : E3) (c : ℝ) : Prop :=
  (∃ x ∈ E, inner ℝ x n = c) ∧ ((∀ x ∈ E, inner ℝ x n ≤ c) ∨ (∀ x ∈ E, c ≤ inner ℝ x n))

/-- The square prism containing the cylinder (cylinder axis `p 2`). -/
def prism (r h : ℝ) : Set E3 := {p | -r ≤ p 0 ∧ p 0 ≤ r ∧ -r ≤ p 1 ∧ p 1 ≤ r ∧ 0 ≤ p 2 ∧ p 2 ≤ h}

/-- The hoof cut from the inscribed cylinder by the plane through the diameter `p 0 = p 2 = 0` of the lower base
and the side `p 0 = r, p 2 = h` of the upper square. -/
def hoof (r h : ℝ) : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ h ∧ r * p 2 ≤ h * p 0}

/-- The prism cut off from the whole prism by the same plane. -/
def cutPrism (r h : ℝ) : Set E3 := prism r h ∩ {p | r * p 2 ≤ h * p 0}

/-- Prop. 13: the prism on the triangle `ΘMH` (centre `Θ`, side `MH` of the square section) along the axis. -/
def triPrism (r h : ℝ) : Set E3 := {p | 0 ≤ p 0 ∧ p 0 ≤ r ∧ -p 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ 0 ≤ p 2 ∧ p 2 ≤ h}

/-- Right prism on the triangle `ABC` with height vector `v`. -/
def TriPrism (A B C v : E3) : Set E3 := {x | ∃ y ∈ convexHull ℝ {A, B, C}, ∃ s ∈ Icc (0 : ℝ) 1, x = y + s • v}

/-- A solid figure made of right prisms of equal height whose triangular bases are similar. -/
def IsPrismFig (K : Set E3) : Prop :=
  ∃ (m : ℕ) (A B C v : Fin m → E3) (hgt : ℝ), 0 < hgt ∧
    (∀ i, AffineIndependent ℝ ![A i, B i, C i] ∧ inner ℝ (v i) (B i - A i) = 0 ∧
      inner ℝ (v i) (C i - A i) = 0 ∧ ‖v i‖ = hgt) ∧
    (∀ i j, ∃ κ : ℝ, 0 < κ ∧ dist (A j) (B j) = κ * dist (A i) (B i) ∧
      dist (B j) (C j) = κ * dist (B i) (C i) ∧ dist (C j) (A j) = κ * dist (C i) (A i)) ∧
    K = ⋃ i, TriPrism (A i) (B i) (C i) (v i)

/-! ### Volumes by slices -/

/-- Coordinates `p ↦ (p 0, (p 1, p 2))`. -/
noncomputable def cE (p : E3) : ℝ × (Fin 2 → ℝ) := (p 0, ![p 1, p 2])

lemma mpE3 : MeasurePreserving cE volume volume := by
  have h : cE = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) ∘ (WithLp.ofLp) := by
    funext p
    refine Prod.ext rfl (funext fun j => ?_)
    fin_cases j <;> rfl
  rw [h]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

lemma vol_gen (Φ : ℝ → ℝ → ℝ → Prop) (hT : MeasurableSet {x : ℝ × (Fin 2 → ℝ) | Φ x.1 (x.2 0) (x.2 1)})
    (a b : ℝ) (hab : a ≤ b) (F : ℝ → ℝ) (hF : Continuous F) (hF0 : ∀ t ∈ Icc a b, 0 ≤ F t)
    (hs : ∀ t, volume {q : Fin 2 → ℝ | Φ t (q 0) (q 1)} = (Icc a b).indicator (fun t => ENNReal.ofReal (F t)) t) :
    vol {p : E3 | Φ (p 0) (p 1) (p 2)} = ∫ t in a..b, F t := by
  have hset : {p : E3 | Φ (p 0) (p 1) (p 2)} = cE ⁻¹' {x | Φ x.1 (x.2 0) (x.2 1)} := rfl
  unfold vol
  rw [hset, mpE3.measure_preimage hT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hT]
  have hs' : ∀ t, volume (Prod.mk t ⁻¹' {x : ℝ × (Fin 2 → ℝ) | Φ x.1 (x.2 0) (x.2 1)}) =
      (Icc a b).indicator (fun t => ENNReal.ofReal (F t)) t := fun t => hs t
  rw [lintegral_congr hs', lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn_Icc
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx using hF0 x hx),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hF0),
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

lemma vol_disc (c : ℝ) (hc : 0 ≤ c) :
    volume {q : Fin 2 → ℝ | q 0 ^ 2 + q 1 ^ 2 ≤ c} = ENNReal.ofReal (π * c) := by
  have hm : MeasurableSet {q : Fin 2 → ℝ | q 0 ^ 2 + q 1 ^ 2 ≤ c} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
  have : (WithLp.ofLp ⁻¹' {q : Fin 2 → ℝ | q 0 ^ 2 + q 1 ^ 2 ≤ c} : Set Pt) = Metric.closedBall 0 (√c) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_le_sqrt_iff hc]
  rw [this, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c),
    Real.sq_sqrt hc, ← ENNReal.ofReal_mul hc, mul_comm]

/-- A solid of revolution about the first axis, between `a` and `b`, with squared radius `f`. -/
def rev (a b : ℝ) (f : ℝ → ℝ) : Set E3 := {p | a ≤ p 0 ∧ p 0 ≤ b ∧ p 1 ^ 2 + p 2 ^ 2 ≤ f (p 0)}

lemma vol_rev (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (c0 c1 c2 : ℝ) (hfq : ∀ x, f x = c0 + c1 * x + c2 * x ^ 2)
    (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) :
    vol (rev a b f) = π * (c0 * (b - a) + c1 * (b ^ 2 - a ^ 2) / 2 + c2 * (b ^ 3 - a ^ 3) / 3) := by
  have hfe : f = fun x => c0 + c1 * x + c2 * x ^ 2 := funext hfq
  have hf : Continuous f := by rw [hfe]; fun_prop
  have hT : MeasurableSet {x : ℝ × (Fin 2 → ℝ) | a ≤ x.1 ∧ x.1 ≤ b ∧ x.2 0 ^ 2 + x.2 1 ^ 2 ≤ f x.1} := by
    apply IsClosed.measurableSet
    exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le (by fun_prop) (hf.comp continuous_fst)))
  have := vol_gen (fun x y z => a ≤ x ∧ x ≤ b ∧ y ^ 2 + z ^ 2 ≤ f x) hT a b hab (fun t => π * f t)
    (continuous_const.mul hf) (fun t ht => mul_nonneg pi_pos.le (hf0 t ht)) (by
      intro t
      by_cases ht : t ∈ Icc a b
      · rw [Set.indicator_of_mem ht]
        have : {q : Fin 2 → ℝ | a ≤ t ∧ t ≤ b ∧ q 0 ^ 2 + q 1 ^ 2 ≤ f t} =
            {q : Fin 2 → ℝ | q 0 ^ 2 + q 1 ^ 2 ≤ f t} := by
          ext q; simp only [Set.mem_ofPred_eq]; exact ⟨fun h => h.2.2, fun h => ⟨ht.1, ht.2, h⟩⟩
        rw [this, vol_disc _ (hf0 t ht)]
      · rw [Set.indicator_of_notMem ht]
        have : {q : Fin 2 → ℝ | a ≤ t ∧ t ≤ b ∧ q 0 ^ 2 + q 1 ^ 2 ≤ f t} = ∅ := by
          ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => ht ⟨h.1, h.2.1⟩
        rw [this, measure_empty])
  rw [show rev a b f = {p : E3 | (fun x y z => a ≤ x ∧ x ≤ b ∧ y ^ 2 + z ^ 2 ≤ f x) (p 0) (p 1) (p 2)} from rfl,
    this, intervalIntegral.integral_const_mul, hfe, OldestOpen.Archimedes.QP.integral_quad]

/-- A solid sliced along `p 0` into rectangles. -/
def slab (a b : ℝ) (l1 u1 l2 u2 : ℝ → ℝ) : Set E3 :=
  {p | a ≤ p 0 ∧ p 0 ≤ b ∧ l1 (p 0) ≤ p 1 ∧ p 1 ≤ u1 (p 0) ∧ l2 (p 0) ≤ p 2 ∧ p 2 ≤ u2 (p 0)}

lemma vol_slab (a b : ℝ) (hab : a ≤ b) (l1 u1 l2 u2 : ℝ → ℝ) (hl1 : Continuous l1) (hu1 : Continuous u1)
    (hl2 : Continuous l2) (hu2 : Continuous u2) (h1 : ∀ t ∈ Icc a b, l1 t ≤ u1 t)
    (h2 : ∀ t ∈ Icc a b, l2 t ≤ u2 t) :
    vol (slab a b l1 u1 l2 u2) = ∫ t in a..b, (u1 t - l1 t) * (u2 t - l2 t) := by
  have c0 : Continuous fun x : ℝ × (Fin 2 → ℝ) => x.2 0 := (continuous_apply 0).comp continuous_snd
  have c1 : Continuous fun x : ℝ × (Fin 2 → ℝ) => x.2 1 := (continuous_apply 1).comp continuous_snd
  have hT : MeasurableSet {x : ℝ × (Fin 2 → ℝ) | a ≤ x.1 ∧ x.1 ≤ b ∧ l1 x.1 ≤ x.2 0 ∧ x.2 0 ≤ u1 x.1 ∧
      l2 x.1 ≤ x.2 1 ∧ x.2 1 ≤ u2 x.1} := by
    apply IsClosed.measurableSet
    exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (hl1.comp continuous_fst) c0).inter ((isClosed_le c0 (hu1.comp continuous_fst)).inter
      ((isClosed_le (hl2.comp continuous_fst) c1).inter (isClosed_le c1 (hu2.comp continuous_fst))))))
  have := vol_gen (fun x y z => a ≤ x ∧ x ≤ b ∧ l1 x ≤ y ∧ y ≤ u1 x ∧ l2 x ≤ z ∧ z ≤ u2 x) hT a b hab
    (fun t => (u1 t - l1 t) * (u2 t - l2 t)) (by fun_prop)
    (fun t ht => mul_nonneg (sub_nonneg.2 (h1 t ht)) (sub_nonneg.2 (h2 t ht))) (by
      intro t
      by_cases ht : t ∈ Icc a b
      · rw [Set.indicator_of_mem ht]
        have : {q : Fin 2 → ℝ | a ≤ t ∧ t ≤ b ∧ l1 t ≤ q 0 ∧ q 0 ≤ u1 t ∧ l2 t ≤ q 1 ∧ q 1 ≤ u2 t} =
            Icc ![l1 t, l2 t] ![u1 t, u2 t] := by
          ext q
          simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons]
          constructor
          · rintro ⟨-, -, a1, b1, a2, b2⟩; exact ⟨⟨a1, a2⟩, b1, b2⟩
          · rintro ⟨⟨a1, a2⟩, b1, b2⟩; exact ⟨ht.1, ht.2, a1, b1, a2, b2⟩
        rw [this, Real.volume_Icc_pi, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [← ENNReal.ofReal_mul (sub_nonneg.2 (h1 t ht))]
      · rw [Set.indicator_of_notMem ht]
        have : {q : Fin 2 → ℝ | a ≤ t ∧ t ≤ b ∧ l1 t ≤ q 0 ∧ q 0 ≤ u1 t ∧ l2 t ≤ q 1 ∧ q 1 ≤ u2 t} = ∅ := by
          ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h => ht ⟨h.1, h.2.1⟩
        rw [this, measure_empty])
  exact this

/-- A rigid motion preserves volume. -/
lemma vol_image (g : E3 ≃ᵃⁱ[ℝ] E3) (S : Set E3) : vol (g '' S) = vol S := by
  have hf : ∀ x, g x = g.linearIsometryEquiv x + g 0 := by
    intro x
    have := g.map_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at this
    rw [this]; abel
  have : (g : E3 → E3) = (fun x => x + g 0) ∘ g.linearIsometryEquiv := funext hf
  unfold vol
  rw [this, Set.image_comp, Set.image_add_right, measure_preimage_add_right,
    LinearIsometryEquiv.image_eq_preimage_symm,
    g.linearIsometryEquiv.symm.measurePreserving.measure_preimage_emb
      g.linearIsometryEquiv.symm.toHomeomorph.measurableEmbedding]

lemma g_affine (g : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) : g x = g.linearIsometryEquiv x + g 0 := by
  have := g.map_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at this
  rw [this]; abel

/-! ### The solids, sliced -/

lemma cone_eq (R2 h : ℝ) : cone R2 h = rev 0 h (fun x => R2 * (x / h) ^ 2) := rfl

lemma vol_cone (R2 h : ℝ) (hR : 0 ≤ R2) (hh : 0 < h) : vol (cone R2 h) = π * R2 * h / 3 := by
  rw [cone_eq, vol_rev 0 h hh.le _ 0 0 (R2 / h ^ 2) (fun x => by field_simp; ring) (fun t _ => by positivity)]
  field_simp; ring

lemma vol_cyl (R2 h : ℝ) (hR : 0 ≤ R2) (hh : 0 < h) : vol (cyl R2 h) = π * R2 * h := by
  rw [show cyl R2 h = rev 0 h (fun _ => R2) from rfl,
    vol_rev 0 h hh.le _ R2 0 0 (fun x => by ring) (fun t _ => hR)]
  ring

lemma ball_mem (r : ℝ) (hr : 0 < r) (p : E3) :
    p ∈ Metric.closedBall (P3 r 0 0) r ↔ 0 ≤ p 0 ∧ p 0 ≤ 2 * r ∧ p 1 ^ 2 + p 2 ^ 2 ≤ p 0 * (2 * r - p 0) := by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [P3_0, P3_1, P3_2, Real.dist_eq, sq_abs, sub_zero]
  have hs : 0 ≤ (p 0 - r) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by positivity
  constructor
  · intro h
    have h2 : (p 0 - r) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ r ^ 2 := by
      have := Real.sq_sqrt hs
      nlinarith [Real.sqrt_nonneg ((p 0 - r) ^ 2 + p 1 ^ 2 + p 2 ^ 2)]
    refine ⟨?_, ?_, by nlinarith⟩ <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  · rintro ⟨-, -, h⟩
    calc √((p 0 - r) ^ 2 + p 1 ^ 2 + p 2 ^ 2) ≤ √(r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r := Real.sqrt_sq hr.le

lemma ball_cap (r t : ℝ) (hr : 0 < r) (ht : t ≤ 2 * r) :
    Metric.closedBall (P3 r 0 0) r ∩ {p | p 0 ≤ t} = rev 0 t (fun x => x * (2 * r - x)) := by
  ext p
  simp only [Set.mem_inter_iff, ball_mem r hr, Set.mem_ofPred_eq, rev]
  constructor
  · rintro ⟨⟨a, -, c⟩, d⟩; exact ⟨a, d, c⟩
  · rintro ⟨a, d, c⟩; exact ⟨⟨a, by linarith, c⟩, d⟩

lemma vol_ballO (O : E3) (r : ℝ) (hr : 0 < r) : vol (Metric.closedBall O r) = 4 / 3 * π * r ^ 3 := by
  have h1 : vol (Metric.closedBall O r) = vol (Metric.closedBall (P3 r 0 0) r) := by
    unfold vol
    rw [Measure.addHaar_closedBall_center, Measure.addHaar_closedBall_center volume (P3 r 0 0)]
  have h2 : Metric.closedBall (P3 r 0 0) r = rev 0 (2 * r) (fun x => x * (2 * r - x)) := by
    rw [← ball_cap r (2 * r) hr le_rfl]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, iff_self_and]
    intro hp; exact ((ball_mem r hr p).1 hp).2.1
  rw [h1, h2, vol_rev 0 (2 * r) (by linarith) _ 0 (2 * r) (-1) (fun x => by ring)
    (fun t ht => mul_nonneg ht.1 (by linarith [ht.2]))]
  ring

lemma spheroid_cap (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : t ≤ 2 * a) :
    spheroid a b ∩ {p | p 0 ≤ t} = rev 0 t (fun x => b ^ 2 / a ^ 2 * (x * (2 * a - x))) := by
  ext p
  simp only [Set.mem_inter_iff, spheroid, Set.mem_ofPred_eq, rev]
  have ha2 : 0 < a ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have key : b ^ 2 * (p 0 - a) ^ 2 + a ^ 2 * (p 1 ^ 2 + p 2 ^ 2) ≤ a ^ 2 * b ^ 2 ↔
      p 1 ^ 2 + p 2 ^ 2 ≤ b ^ 2 / a ^ 2 * (p 0 * (2 * a - p 0)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha2]
    constructor <;> intro h <;> nlinarith
  rw [key]
  constructor
  · rintro ⟨h, d⟩
    have : 0 ≤ p 0 * (2 * a - p 0) := by
      have := mul_nonneg (div_pos hb2 ha2).le (le_trans (by positivity) h)
      by_contra hc
      have : b ^ 2 / a ^ 2 * (p 0 * (2 * a - p 0)) < 0 := mul_neg_of_pos_of_neg (div_pos hb2 ha2) (by linarith)
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    refine ⟨?_, d, h⟩
    by_contra hc
    push_neg at hc
    nlinarith
  · rintro ⟨-, d, h⟩; exact ⟨h, d⟩

lemma vol_spheroid_cap (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht : t ≤ 2 * a) :
    vol (spheroid a b ∩ {p | p 0 ≤ t}) = π * (b ^ 2 / a ^ 2) * (a * t ^ 2 - t ^ 3 / 3) := by
  rw [spheroid_cap a b t ha hb ht, vol_rev 0 t ht0 _ 0 (2 * a * (b ^ 2 / a ^ 2)) (-(b ^ 2 / a ^ 2))
    (fun x => by ring) (fun x hx => mul_nonneg (by positivity) (mul_nonneg hx.1 (by linarith [hx.2])))]
  ring

lemma para_cap (ℓ t : ℝ) : para ℓ ∩ {p | p 0 ≤ t} = rev 0 t (fun x => ℓ * x) := by
  ext p
  simp only [Set.mem_inter_iff, para, Set.mem_ofPred_eq, rev]
  constructor
  · rintro ⟨⟨a, c⟩, d⟩; exact ⟨a, d, c⟩
  · rintro ⟨a, d, c⟩; exact ⟨⟨a, c⟩, d⟩

lemma hoof_eq (r h : ℝ) (hr : 0 < r) (hh : 0 < h) :
    hoof r h = slab 0 r (fun x => -√(r ^ 2 - x ^ 2)) (fun x => √(r ^ 2 - x ^ 2)) (fun _ => 0)
      (fun x => h * x / r) := by
  ext p
  simp only [hoof, slab, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hp0 : 0 ≤ p 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_pos hh (neg_pos.2 hc)]
    have hab := Real.abs_le_sqrt (show p 1 ^ 2 ≤ r ^ 2 - p 0 ^ 2 by linarith)
    refine ⟨hp0, by nlinarith, (abs_le.1 hab).1, (abs_le.1 hab).2, h2, ?_⟩
    rw [le_div_iff₀ hr]; linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    rw [le_div_iff₀ hr] at h5
    have hq : 0 ≤ r ^ 2 - p 0 ^ 2 := by nlinarith
    have : p 1 ^ 2 ≤ r ^ 2 - p 0 ^ 2 := by
      rw [← Real.sq_sqrt hq]; exact sq_le_sq' h2 h3
    refine ⟨by linarith, h4, ?_, by linarith⟩
    nlinarith

lemma int_hoof (r h : ℝ) (hr : 0 < r) :
    ∫ t in (0 : ℝ)..r, (√(r ^ 2 - t ^ 2) - -√(r ^ 2 - t ^ 2)) * (h * t / r - 0) = 2 * r ^ 2 * h / 3 := by
  have hG : ∀ x ∈ Ioo 0 r, HasDerivAt (fun t => -(2 * h / (3 * r)) * ((r ^ 2 - t ^ 2) * √(r ^ 2 - t ^ 2)))
      ((√(r ^ 2 - x ^ 2) - -√(r ^ 2 - x ^ 2)) * (h * x / r - 0)) x := by
    intro x hx
    have hpos : 0 < r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun t => r ^ 2 - t ^ 2) (-(2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_sub (r ^ 2)
      convert this using 1; norm_num
    have h3 := (h1.mul (h1.sqrt hpos.ne')).const_mul (-(2 * h / (3 * r)))
    convert h3 using 1
    set s := √(r ^ 2 - x ^ 2) with hsdef
    have hs : s ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    have hs0 : 0 < s := Real.sqrt_pos.2 hpos
    have e : (r ^ 2 - x ^ 2) * (-(2 * x) / (2 * s)) = -x * s := by
      rw [← hs]; field_simp
    rw [e]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
    (by apply Continuous.continuousOn; fun_prop) hG (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, Real.sqrt_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, Real.sqrt_sq hr.le]
  field_simp; ring

lemma vol_hoof (r h : ℝ) (hr : 0 < r) (hh : 0 < h) : vol (hoof r h) = 2 * r ^ 2 * h / 3 := by
  rw [hoof_eq r h hr hh, vol_slab 0 r hr.le _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t _ => by linarith [Real.sqrt_nonneg (r ^ 2 - t ^ 2)])
    (fun t ht => div_nonneg (mul_nonneg hh.le ht.1) hr.le), int_hoof r h hr]

lemma vol_prism (r h : ℝ) (hr : 0 < r) (hh : 0 < h) : vol (prism r h) = 4 * r ^ 2 * h := by
  rw [show prism r h = slab (-r) r (fun _ => -r) (fun _ => r) (fun _ => 0) (fun _ => h) from rfl,
    vol_slab (-r) r (by linarith) _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t _ => by linarith) (fun t _ => hh.le),
    intervalIntegral.integral_congr (g := fun x => (r - -r) * (h - 0) + 0 * x + 0 * x ^ 2)
      (fun x _ => by simp only; ring), OldestOpen.Archimedes.QP.integral_quad]
  ring

lemma vol_cutPrism (r h : ℝ) (hr : 0 < r) (hh : 0 < h) : vol (cutPrism r h) = r ^ 2 * h := by
  have e : cutPrism r h = slab 0 r (fun _ => -r) (fun _ => r) (fun _ => 0) (fun x => h * x / r) := by
    ext p
    simp only [cutPrism, prism, slab, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩
      have hp0 : 0 ≤ p 0 := by
        by_contra hc; push_neg at hc; nlinarith [mul_pos hh (neg_pos.2 hc)]
      refine ⟨hp0, h1, h2, h3, h4, ?_⟩
      rw [le_div_iff₀ hr]; linarith
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      rw [le_div_iff₀ hr] at h5
      exact ⟨⟨by linarith, h1, h2, h3, h4, by nlinarith⟩, by linarith⟩
  rw [e, vol_slab 0 r hr.le _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t _ => by linarith) (fun t ht => div_nonneg (mul_nonneg hh.le ht.1) hr.le),
    intervalIntegral.integral_congr (g := fun x => 0 + (2 * h) * x + 0 * x ^ 2)
      (fun x _ => by simp only; field_simp; ring), OldestOpen.Archimedes.QP.integral_quad]
  ring

lemma vol_triPrism (r h : ℝ) (hr : 0 < r) (hh : 0 < h) : vol (triPrism r h) = r ^ 2 * h := by
  rw [show triPrism r h = slab 0 r (fun x => -x) (fun x => x) (fun _ => 0) (fun _ => h) from rfl,
    vol_slab 0 r hr.le _ _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t ht => by linarith [ht.1]) (fun t _ => hh.le),
    intervalIntegral.integral_congr (g := fun x => 0 + (2 * h) * x + 0 * x ^ 2)
      (fun x _ => by simp only; ring), OldestOpen.Archimedes.QP.integral_quad]
  ring

/-! ### The spheroid: tangent planes -/

/-- Membership in a moved solid. -/
lemma mem_img (g : E3 ≃ᵃⁱ[ℝ] E3) (S : Set E3) (x : E3) : x ∈ g '' S ↔ g.symm x ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨g.symm x, h, by simp⟩

lemma g_mid (g : E3 ≃ᵃⁱ[ℝ] E3) (y z : E3) : g ((1 / 2 : ℝ) • (y + z)) = (1 / 2 : ℝ) • (g y + g z) := by
  rw [g_affine g, g_affine g y, g_affine g z, map_smul, map_add]; module

lemma g_refl (g : E3 ≃ᵃⁱ[ℝ] E3) (c y : E3) : g ((2 : ℝ) • c - y) = (2 : ℝ) • g c - g y := by
  rw [g_affine g, g_affine g c, g_affine g y, map_sub, map_smul]; module

/-- The defining quadratic of the spheroid. -/
def qS (a b : ℝ) (y : E3) : ℝ := b ^ 2 * (y 0 - a) ^ 2 + a ^ 2 * (y 1 ^ 2 + y 2 ^ 2)

lemma qS_cont (a b : ℝ) : Continuous (qS a b) := by
  unfold qS
  have h : ∀ i : Fin 3, Continuous fun y : E3 => y i := fun i => (EuclideanSpace.proj i).continuous
  fun_prop

lemma qS_mid (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y z : E3) (hyz : y ≠ z) (hy : qS a b y ≤ a ^ 2 * b ^ 2)
    (hz : qS a b z ≤ a ^ 2 * b ^ 2) : qS a b ((1 / 2 : ℝ) • (y + z)) < a ^ 2 * b ^ 2 := by
  have key : qS a b ((1 / 2 : ℝ) • (y + z)) = (qS a b y + qS a b z) / 2 -
      (b ^ 2 * (y 0 - z 0) ^ 2 + a ^ 2 * ((y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2)) / 4 := by
    simp only [qS, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hD : 0 < b ^ 2 * (y 0 - z 0) ^ 2 + a ^ 2 * ((y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2) := by
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
      by_contra hc; push_neg at hc; exact hyz (by ext i; exact hc i)
    have hi' : 0 < (y i - z i) ^ 2 := by positivity
    fin_cases i
    · have : 0 < b ^ 2 * (y 0 - z 0) ^ 2 := by simp at hi'; positivity
      positivity
    · have : 0 < a ^ 2 * (y 1 - z 1) ^ 2 := by simp at hi'; positivity
      nlinarith [sq_nonneg (y 0 - z 0), sq_nonneg (y 2 - z 2)]
    · have : 0 < a ^ 2 * (y 2 - z 2) ^ 2 := by simp at hi'; positivity
      nlinarith [sq_nonneg (y 0 - z 0), sq_nonneg (y 1 - z 1)]
  rw [key]; linarith

lemma touch_unique (g : E3 ≃ᵃⁱ[ℝ] E3) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : E3) (c : ℝ) (hn : n ≠ 0)
    (hside : (∀ x ∈ g '' spheroid a b, inner ℝ x n ≤ c) ∨ (∀ x ∈ g '' spheroid a b, c ≤ inner ℝ x n))
    (x₁ x₂ : E3) (h₁ : x₁ ∈ g '' spheroid a b) (h₂ : x₂ ∈ g '' spheroid a b) (e₁ : inner ℝ x₁ n = c)
    (e₂ : inner ℝ x₂ n = c) : x₁ = x₂ := by
  by_contra hne
  rw [mem_img] at h₁ h₂
  set y₁ := g.symm x₁
  set y₂ := g.symm x₂
  have hy : y₁ ≠ y₂ := fun h => hne (g.symm.injective h)
  set m' : E3 := (1 / 2 : ℝ) • (y₁ + y₂)
  have hm' := qS_mid a b ha hb y₁ y₂ hy h₁ h₂
  have hU : IsOpen {y : E3 | qS a b y < a ^ 2 * b ^ 2} := isOpen_lt (qS_cont a b) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU m' hm'
  have hgm : g m' = (1 / 2 : ℝ) • (x₁ + x₂) := by rw [g_mid]; simp [y₁, y₂]
  have hmc : inner ℝ (g m') n = c := by
    rw [hgm, real_inner_smul_left, inner_add_left, e₁, e₂]; ring
  have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn
  set δ := ε / (2 * ‖n‖)
  have hδ : 0 < δ := by positivity
  have hin : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → g m' + (σ * δ) • n ∈ g '' spheroid a b := by
    intro σ hσ
    rw [mem_img]
    have hd : dist (g.symm (g m' + (σ * δ) • n)) m' < ε := by
      have : dist (g.symm (g m' + (σ * δ) • n)) m' = dist (g m' + (σ * δ) • n) (g m') := by
        rw [← g.symm.dist_map (g m' + (σ * δ) • n) (g m')]; simp
      rw [this, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_pos hδ]; simp only [δ]; field_simp; linarith
      · rw [neg_one_mul, abs_neg, abs_of_pos hδ]; simp only [δ]; field_simp; linarith
    exact (show qS a b _ < a ^ 2 * b ^ 2 from hball hd).le
  have hval : ∀ σ : ℝ, inner ℝ (g m' + (σ * δ) • n) n = c + σ * δ * ‖n‖ ^ 2 := by
    intro σ; rw [inner_add_left, real_inner_smul_left, hmc, real_inner_self_eq_norm_sq]
  have hpos : 0 < δ * ‖n‖ ^ 2 := by positivity
  rcases hside with hs | hs
  · have := hs _ (hin 1 (Or.inl rfl)); rw [hval] at this; nlinarith
  · have := hs _ (hin (-1) (Or.inr rfl)); rw [hval] at this; nlinarith

lemma spheroid_refl (g : E3 ≃ᵃⁱ[ℝ] E3) (a b : ℝ) (x : E3) (hx : x ∈ g '' spheroid a b) :
    (2 : ℝ) • g (P3 a 0 0) - x ∈ g '' spheroid a b := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← g_refl]
  refine ⟨_, ?_, rfl⟩
  simp only [spheroid, Set.mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, P3_0, P3_1,
    P3_2] at hy ⊢
  nlinarith [hy]

end Ha

open Ha

/-! ## The records -/

/-- `archimedes-method-p2`: As the record says: Every sphere is four times the cone with base its great circle and height its radius; the cylinder with base the great circle and height the diameter is 3/2 of the sphere. -/
def c01 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ g g' : E3 ≃ᵃⁱ[ℝ] E3,
    vol (Metric.closedBall O r) = 4 * vol (g '' cone (r ^ 2) r) ∧
      vol (g' '' cyl (r ^ 2) (2 * r)) = 3 / 2 * vol (Metric.closedBall O r)

theorem c01_true : c01 := by
  intro O r hr g g'
  rw [vol_image, vol_image, vol_ballO O r hr, vol_cone _ _ (by positivity) hr,
    vol_cyl _ _ (by positivity) (by linarith)]
  constructor <;> ring

/-- `archimedes-method-p2b`: For every sphere (centre O, radius r>0) and every plane through O, the 2-dimensional Hausdorff measure of the sphere is 4 times that of the disc cut from the ball by the plane. -/
def c02 : Prop :=
  ∀ (O : E3) (r : ℝ) (n : E3), 0 < r → n ≠ 0 →
    (Measure.hausdorffMeasure 2 (Metric.sphere O r)).toReal =
      4 * (Measure.hausdorffMeasure 2 (Metric.closedBall O r ∩ {x | inner ℝ (x - O) n = 0})).toReal

/-- `archimedes-method-p2c`: As the record says: Every circle equals the triangle whose base is the circumference and height the radius. -/
def c03 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ A B C : Pt, dist A B = 2 * π * r →
    Metric.infDist C (line[ℝ, A, B] : Set Pt) = r →
    area (Metric.closedBall O r) = area (convexHull ℝ {A, B, C})

theorem c03_true : c03 := by
  intro O r hr A B C hd hC
  have hAB : A ≠ B := dist_pos.1 (by rw [hd]; positivity)
  rw [OldestOpen.Archimedes.QP.area_tri_dist A B C hAB, hd, hC]
  unfold area
  rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal pi_pos.le]
  ring

/-- `archimedes-method-p2d`: As the record says: Every sphere equals the cone whose base is the surface of the sphere and height the radius. -/
def c04 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r → ∀ (g : E3 ≃ᵃⁱ[ℝ] E3) (R2 : ℝ), 0 < R2 →
    (Measure.hausdorffMeasure 2 (g '' {p : E3 | p 0 = r ∧ p 1 ^ 2 + p 2 ^ 2 ≤ R2})).toReal =
      (Measure.hausdorffMeasure 2 (Metric.sphere O r)).toReal →
    vol (Metric.closedBall O r) = vol (g '' cone R2 r)

/-- `archimedes-method-p3`: As the record says: The cylinder with base the greatest circle of a spheroid and height its axis is 3/2 of the spheroid. -/
def c05 : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → ∀ g g' : E3 ≃ᵃⁱ[ℝ] E3,
    vol (g' '' cyl (b ^ 2) (2 * a)) = 3 / 2 * vol (g '' spheroid a b)

theorem c05_true : c05 := by
  intro a b ha hb _ g g'
  have hs : spheroid a b = spheroid a b ∩ {p | p 0 ≤ 2 * a} := by
    rw [spheroid_cap a b (2 * a) ha hb le_rfl]
    ext p
    have := (Set.ext_iff.1 (spheroid_cap a b (2 * a) ha hb le_rfl) p)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at this
    constructor
    · intro hp
      refine this.1 ⟨hp, ?_⟩
      by_contra hc; push_neg at hc
      simp only [spheroid, Set.mem_ofPred_eq] at hp
      have h1 : a ^ 2 < (p 0 - a) ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left h1 (pow_pos hb 2),
        mul_nonneg (sq_nonneg a) (add_nonneg (sq_nonneg (p 1)) (sq_nonneg (p 2)))]
    · intro hp; exact (this.2 hp).1
  rw [vol_image, vol_image, vol_cyl _ _ (by positivity) (by linarith), hs,
    vol_spheroid_cap a b (2 * a) ha hb (by linarith) le_rfl]
  field_simp; ring

/-- `archimedes-method-p3c`: As the record says: Hence half a spheroid cut through the centre perpendicular to the axis is twice the cone with the same base and axis. -/
def c06 : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → a ≠ b → ∀ g : E3 ≃ᵃⁱ[ℝ] E3,
    vol (g '' (spheroid a b ∩ {p | p 0 ≤ a})) = 2 * vol (g '' cone (b ^ 2) a)

theorem c06_true : c06 := by
  intro a b ha hb _ g
  rw [vol_image, vol_image, vol_spheroid_cap a b a ha hb ha.le (by linarith),
    vol_cone _ _ (by positivity) ha]
  field_simp; ring

/-- `archimedes-method-p4`: As the record says: Every segment of a paraboloid cut off perpendicular to the axis is 3/2 of the cone with the same base and axis. -/
def c07 : Prop :=
  ∀ (ℓ t : ℝ), 0 < ℓ → 0 < t → ∀ g : E3 ≃ᵃⁱ[ℝ] E3,
    vol (g '' (para ℓ ∩ {p | p 0 ≤ t})) = 3 / 2 * vol (g '' cone (ℓ * t) t)

theorem c07_true : c07 := by
  intro ℓ t hℓ ht g
  rw [vol_image, vol_image, para_cap, vol_rev 0 t ht.le _ 0 ℓ 0 (fun x => by ring)
    (fun x hx => mul_nonneg hℓ.le hx.1), vol_cone _ _ (by positivity) ht]
  ring

/-- `archimedes-method-p5`: As the record says: The centre of gravity of a paraboloid segment cut perpendicular to the axis lies on the axis, dividing it so the part toward the vertex is double the rest. -/
def c08 : Prop :=
  ∀ (ℓ t : ℝ), 0 < ℓ → 0 < t → ∀ g : E3 ≃ᵃⁱ[ℝ] E3,
    ∃ s : ℝ, 0 < s ∧ s < t ∧ centroid (g '' (para ℓ ∩ {p | p 0 ≤ t})) = g (P3 s 0 0) ∧ s = 2 * (t - s)

/-- `archimedes-method-p6`: As the record says: The centre of gravity of any hemisphere lies on its axis, dividing it so the part toward the surface is to the rest as 5 to 3. -/
def c09 : Prop :=
  ∀ (O : E3) (r : ℝ) (u : E3), 0 < r → ‖u‖ = 1 →
    ∃ s : ℝ, 0 < s ∧ s < r ∧
      centroid (Metric.closedBall O r ∩ {x | 0 ≤ inner ℝ (x - O) u}) = O + s • u ∧ (r - s) / s = 5 / 3

/-- `archimedes-method-p7`: As the record says: Any segment of a sphere is to the cone with the same base and axis as radius plus height of the remaining segment is to that height. -/
def c10 : Prop :=
  ∀ (r t : ℝ), 0 < r → 0 < t → t < 2 * r → ∀ g : E3 ≃ᵃⁱ[ℝ] E3,
    vol (g '' (Metric.closedBall (P3 r 0 0) r ∩ {p | p 0 ≤ t})) / vol (g '' cone (t * (2 * r - t)) t) =
      (r + (2 * r - t)) / (2 * r - t)

theorem c10_true : c10 := by
  intro r t hr ht htr g
  rw [vol_image, vol_image, ball_cap r t hr htr.le, vol_rev 0 t ht.le _ 0 (2 * r) (-1) (fun x => by ring)
    (fun x hx => mul_nonneg hx.1 (by linarith [hx.2])), vol_cone _ _ (by nlinarith) ht]
  have h1 : 0 < 2 * r - t := by linarith
  field_simp; ring

/-- `archimedes-method-p8`: As the record says: Any spheroid segment cut perpendicular to the axis is to the cone with same base and axis as half the spheroid's axis plus the opposite segment's axis to the opposite segment's axis. -/
def c11 : Prop :=
  ∀ (a b t : ℝ), 0 < a → 0 < b → a ≠ b → 0 < t → t < 2 * a → ∀ g : E3 ≃ᵃⁱ[ℝ] E3,
    vol (g '' (spheroid a b ∩ {p | p 0 ≤ t})) / vol (g '' cone (b ^ 2 / a ^ 2 * (t * (2 * a - t))) t) =
      (a + (2 * a - t)) / (2 * a - t)

theorem c11_true : c11 := by
  intro a b t ha hb _ ht hta g
  have h1 : 0 < 2 * a - t := by linarith
  rw [vol_image, vol_image, vol_spheroid_cap a b t ha hb ht.le hta.le,
    vol_cone _ _ (by positivity) ht]
  field_simp; ring

/-- `archimedes-method-p9`: As the record says: The centre of gravity of any sphere segment divides its axis so vertex part : rest = (axis + 4 x opposite axis) : (axis + 2 x opposite axis). -/
def c12 : Prop :=
  ∀ (r t : ℝ), 0 < r → 0 < t → t < 2 * r → ∀ g : E3 ≃ᵃⁱ[ℝ] E3,
    ∃ s : ℝ, 0 < s ∧ s < t ∧
      centroid (g '' (Metric.closedBall (P3 r 0 0) r ∩ {p | p 0 ≤ t})) = g (P3 s 0 0) ∧
      s / (t - s) = (t + 4 * (2 * r - t)) / (t + 2 * (2 * r - t))

/-- `archimedes-method-p10`: As the record says: The centre of gravity of any spheroid segment divides its axis so vertex part : rest = (axis + 4 x opposite axis) : (axis + 2 x opposite axis). -/
def c13 : Prop :=
  ∀ (g : E3 ≃ᵃⁱ[ℝ] E3) (a b : ℝ) (n : E3) (c : ℝ) (T T' F : E3), 0 < a → 0 < b → a ≠ b → n ≠ 0 →
    IsVertex (g '' spheroid a b) n T → IsVertex (g '' spheroid a b) (-n) T' →
    inner ℝ T n < c → c < inner ℝ T' n → F ∈ segment ℝ T T' → inner ℝ F n = c →
    ∃ X ∈ segment ℝ T F, centroid (seg (g '' spheroid a b) n c) = X ∧
      dist T X / dist X F = (dist T F + 4 * dist F T') / (dist T F + 2 * dist F T')

/-- `archimedes-method-p11a`: As the record says: Any segment of a hyperboloid is to the cone with same base and axis as (axis + 3 x adjunct) to (axis + 2 x adjunct). -/
def c14 : Prop :=
  ∀ (g : E3 ≃ᵃⁱ[ℝ] E3) (k d : ℝ) (n : E3) (c : ℝ) (T F : E3), 0 < k → 0 < d → n ≠ 0 →
    Bornology.IsBounded (seg (g '' hyp k d) n c) → IsVertex (g '' hyp k d) n T → inner ℝ T n < c →
    (∃ s : ℝ, 0 < s ∧ F = T + s • (T - g (P3 (-d) 0 0))) → inner ℝ F n = c →
    vol (seg (g '' hyp k d) n c) / vol (coneOver T (g '' hyp k d ∩ {x | inner ℝ x n = c})) =
      (dist T F + 3 * dist (g (P3 (-d) 0 0)) T) / (dist T F + 2 * dist (g (P3 (-d) 0 0)) T)

/-- `archimedes-method-p11b`: As the record says: The centre of gravity of a hyperboloid segment divides the axis so vertex part : rest = (3 x axis + 8 x adjunct) : (axis + 4 x adjunct). -/
def c15 : Prop :=
  ∀ (g : E3 ≃ᵃⁱ[ℝ] E3) (k d : ℝ) (n : E3) (c : ℝ) (T F : E3), 0 < k → 0 < d → n ≠ 0 →
    Bornology.IsBounded (seg (g '' hyp k d) n c) → IsVertex (g '' hyp k d) n T → inner ℝ T n < c →
    (∃ s : ℝ, 0 < s ∧ F = T + s • (T - g (P3 (-d) 0 0))) → inner ℝ F n = c →
    ∃ X ∈ segment ℝ T F, centroid (seg (g '' hyp k d) n c) = X ∧
      dist T X / dist X F =
        (3 * dist T F + 8 * dist (g (P3 (-d) 0 0)) T) / (dist T F + 4 * dist (g (P3 (-d) 0 0)) T)

/-- `archimedes-method-p12`: As the record says: Mechanical investigation: the hoof cut from a cylinder inscribed in a square prism by a plane through the base centre and a side of the opposite square is 1/6 of the prism. -/
def c16 : Prop :=
  ∀ (r h : ℝ), 0 < r → 0 < h → ∀ g : E3 ≃ᵃⁱ[ℝ] E3, vol (g '' hoof r h) = 1 / 6 * vol (g '' prism r h)

theorem c16_true : c16 := by
  intro r h hr hh g
  rw [vol_image, vol_image, vol_hoof r h hr hh, vol_prism r h hr hh]; ring

/-- `archimedes-method-p13a`: As the record says: The prism with base the triangle THETA-M-H and height the cylinder's axis is one quarter of the whole prism containing the cylinder. -/
def c17 : Prop :=
  ∀ (r h : ℝ), 0 < r → 0 < h → ∀ g : E3 ≃ᵃⁱ[ℝ] E3, vol (g '' triPrism r h) = 1 / 4 * vol (g '' prism r h)

theorem c17_true : c17 := by
  intro r h hr hh g
  rw [vol_image, vol_image, vol_triPrism r h hr hh, vol_prism r h hr hh]; ring

/-- `archimedes-method-p14a`: As the record says: The parallelogram on the base of a parabolic segment is 3/2 of the segment (shown in earlier published works). -/
def c18 : Prop :=
  ∀ (P : OldestOpen.Archimedes.QP.Parabola) (s t : ℝ), s < t → ∀ C D : Pt,
    C ∈ AffineSubspace.mk' (P.pt t) P.diameter → D -ᵥ C = P.pt s -ᵥ P.pt t → C ≠ P.pt t →
    (∃! Q, Q ∈ P.curve ∧ Q ∈ line[ℝ, D, C]) →
    area (convexHull ℝ {P.pt s, P.pt t, C, D}) = 3 / 2 * area (P.region s t)

theorem c18_true : c18 := by
  intro P s t hst C D hC hD _ huniq
  obtain ⟨c, rfl⟩ := P.frame.surjective C
  obtain ⟨d, rfl⟩ := P.frame.surjective D
  have hc0 : c 0 = t := by
    have := (P.mem_diam c (OldestOpen.Archimedes.QP.xy t (P.a * t ^ 2))).1 hC
    simpa using this
  have hd : d = c + (OldestOpen.Archimedes.QP.xy s (P.a * s ^ 2) - OldestOpen.Archimedes.QP.xy t (P.a * t ^ 2)) := by
    have h := hD
    simp only [OldestOpen.Archimedes.QP.Parabola.pt] at h
    rw [← P.frame.map_vsub, ← P.frame.map_vsub] at h
    have := P.frame.linearIsometryEquiv.injective h
    simp only [vsub_eq_sub] at this
    rw [← this]; abel
  set lam := P.a * t ^ 2 - c 1 with hlam
  have hcxy : c = OldestOpen.Archimedes.QP.xy t (P.a * t ^ 2 - lam) := by
    apply OldestOpen.Archimedes.QP.pt_ext <;> simp [hc0, hlam]
  have hdxy : d = OldestOpen.Archimedes.QP.xy s (P.a * s ^ 2 - lam) := by
    rw [hd, hcxy]; apply OldestOpen.Archimedes.QP.pt_ext <;> simp <;> ring
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.ne'
  have key : ∀ x, P.pt x ∈ line[ℝ, P.frame d, P.frame c] ↔
      P.a * x ^ 2 - P.a * (s + t) * x + P.a * s * t + lam = 0 := by
    intro x
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    have hl : ∀ μ : ℝ, AffineMap.lineMap (P.frame d) (P.frame c) μ = P.frame (AffineMap.lineMap d c μ) :=
      fun μ => (AffineMap.apply_lineMap P.frame.toAffineMap d c μ).symm
    simp only [hl, OldestOpen.Archimedes.QP.Parabola.pt, P.frame.injective.eq_iff]
    constructor
    · rintro ⟨μ, hμ⟩
      have h0 := congrArg (· 0) hμ
      have h1 := congrArg (· 1) hμ
      simp only [AffineMap.lineMap_apply_module, hcxy, hdxy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        OldestOpen.Archimedes.QP.xy_zero, OldestOpen.Archimedes.QP.xy_one] at h0 h1
      rw [← h0]
      rw [← h0] at h1
      linear_combination (-1 : ℝ) * h1
    · intro hx
      set μ := (x - s) / (t - s)
      have hμ : μ * (t - s) = x - s := div_mul_cancel₀ _ hts
      refine ⟨μ, ?_⟩
      apply OldestOpen.Archimedes.QP.pt_ext
      · simp only [AffineMap.lineMap_apply_module, hcxy, hdxy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          OldestOpen.Archimedes.QP.xy_zero, OldestOpen.Archimedes.QP.xy_one]
        linear_combination hμ
      · simp only [AffineMap.lineMap_apply_module, hcxy, hdxy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          OldestOpen.Archimedes.QP.xy_zero, OldestOpen.Archimedes.QP.xy_one]
        linear_combination (P.a * (t + s)) * hμ - hx
  obtain ⟨Q, ⟨hQc, hQl⟩, hQu⟩ := huniq
  obtain ⟨x0, rfl⟩ := hQc
  have h0 := (key x0).1 hQl
  have h1 : P.pt (s + t - x0) ∈ line[ℝ, P.frame d, P.frame c] := (key _).2 (by linear_combination h0)
  have h2 := hQu (P.pt (s + t - x0)) ⟨⟨_, rfl⟩, h1⟩
  have hx : s + t - x0 = x0 := by
    by_contra hne; exact P.pt_ne hne h2
  have hlam' : lam = P.a * (t - s) ^ 2 / 4 := by
    have : x0 = (s + t) / 2 := by linarith
    rw [this] at h0; linear_combination h0
  have hset : ({P.pt s, P.pt t, P.frame c, P.frame d} : Set Pt) =
      P.frame '' {OldestOpen.Archimedes.QP.xy s (P.a * s ^ 2), OldestOpen.Archimedes.QP.xy t (P.a * t ^ 2), c, d} := by
    simp only [Set.image_insert_eq, Set.image_singleton]; rfl
  have himg := AffineMap.image_convexHull P.frame.toAffineMap
    {OldestOpen.Archimedes.QP.xy s (P.a * s ^ 2), OldestOpen.Archimedes.QP.xy t (P.a * t ^ 2), c, d}
  rw [hset, show convexHull ℝ (P.frame '' {OldestOpen.Archimedes.QP.xy s (P.a * s ^ 2),
      OldestOpen.Archimedes.QP.xy t (P.a * t ^ 2), c, d}) = P.frame '' convexHull ℝ
      {OldestOpen.Archimedes.QP.xy s (P.a * s ^ 2), OldestOpen.Archimedes.QP.xy t (P.a * t ^ 2), c, d}
      from himg.symm, OldestOpen.Archimedes.QP.area_image_frame,
    OldestOpen.Euclid.BookI.Prop43to46Aux.area_pgram (by
      rw [hcxy, hdxy]; apply OldestOpen.Archimedes.QP.pt_ext <;> simp <;> ring),
    P.region_area hst.le]
  have hpos : 0 < (t - s) * lam := by
    have := P.ha; have : 0 < t - s := by linarith
    rw [hlam']; positivity
  simp only [OldestOpen.Euclid.BookI.Prop43to46Aux.det2, PiLp.sub_apply, OldestOpen.Archimedes.QP.xy_zero,
    OldestOpen.Archimedes.QP.xy_one, hdxy]
  rw [show (t - s) * (P.a * s ^ 2 - lam - P.a * s ^ 2) - (P.a * t ^ 2 - P.a * s ^ 2) * (s - s) =
      -((t - s) * lam) by ring, abs_neg, abs_of_pos hpos, hlam']
  ring

/-- `archimedes-method-p14`: Main now asserts, for any placed square prism, cylinder and hoof, the cut-off prism : hoof = parallelogram : parabolic segment for every parabolic segment with its parallelogram, the cut prism is 3/2 of the hoof, the whole prism is 4 times the cut prism, and the hoof is 1/6 of the whole prism; proved. -/
def c19 : Prop :=
  ∀ (r h : ℝ), 0 < r → 0 < h → ∀ g : E3 ≃ᵃⁱ[ℝ] E3,
    (∀ (P : OldestOpen.Archimedes.QP.Parabola) (s t : ℝ), s < t → ∀ C D : Pt,
      C ∈ AffineSubspace.mk' (P.pt t) P.diameter → D -ᵥ C = P.pt s -ᵥ P.pt t → C ≠ P.pt t →
      (∃! Q, Q ∈ P.curve ∧ Q ∈ line[ℝ, D, C]) →
      vol (g '' cutPrism r h) / vol (g '' hoof r h) =
        area (convexHull ℝ {P.pt s, P.pt t, C, D}) / area (P.region s t)) ∧
    vol (g '' cutPrism r h) = 3 / 2 * vol (g '' hoof r h) ∧
      vol (g '' prism r h) = 4 * vol (g '' cutPrism r h) ∧
      vol (g '' hoof r h) = 1 / 6 * vol (g '' prism r h)

theorem c19_true : c19 := by
  intro r h hr hh g
  simp only [vol_image]
  rw [vol_hoof r h hr hh, vol_prism r h hr hh, vol_cutPrism r h hr hh]
  refine ⟨?_, by ring, by ring, by ring⟩
  intro P s t hst C D hC hD hne hu
  rw [c18_true P s t hst C D hC hD hne hu, P.region_area hst.le]
  have ha := P.ha
  have hts : 0 < t - s := by linarith
  have h1 : P.a * (t - s) ^ 3 / 6 ≠ 0 := by positivity
  have h2 : 2 * r ^ 2 * h / 3 ≠ 0 := by positivity
  field_simp

/-- `archimedes-method-p15`: As the record says: The segment cut from the cylinder by the plane will be shown (by exhaustion) to be 1/6 of the whole prism. -/
def c20 : Prop :=
  ∀ (r h : ℝ), 0 < r → 0 < h → ∀ g : E3 ≃ᵃⁱ[ℝ] E3, vol (g '' hoof r h) = 1 / 6 * vol (g '' prism r h)

theorem c20_true : c20 := c16_true

/-- `archimedes-method-p15a`: For any placed hoof and any eps>0 there are solids I inside and K containing the hoof, each a union of right prisms of one common height on similar triangles, with vol K - vol I < eps. -/
def c21 : Prop :=
  ∀ (r h : ℝ), 0 < r → 0 < h → ∀ g : E3 ≃ᵃⁱ[ℝ] E3, ∀ ε : ℝ, 0 < ε →
    ∃ I K : Set E3, IsPrismFig I ∧ IsPrismFig K ∧ I ⊆ g '' hoof r h ∧ g '' hoof r h ⊆ K ∧ vol K - vol I < ε

/-- `archimedes-on-conoids-and-spheroids-pr-para`: As the record says: Announced: a paraboloid segment cut perpendicular to the axis is 3/2 of the cone with the same base and axis; two segments cut by any planes are in the duplicate ratio of their axes. -/
def c22 : Prop :=
  ∀ (g : E3 ≃ᵃⁱ[ℝ] E3) (ℓ : ℝ), 0 < ℓ →
    (∀ t : ℝ, 0 < t → vol (g '' (para ℓ ∩ {p | p 0 ≤ t})) = 3 / 2 * vol (g '' cone (ℓ * t) t)) ∧
    (∀ (n₁ n₂ : E3) (c₁ c₂ : ℝ) (T₁ T₂ : E3) (t₁ t₂ : ℝ),
      0 < inner ℝ n₁ (g.linearIsometryEquiv (P3 1 0 0)) → 0 < inner ℝ n₂ (g.linearIsometryEquiv (P3 1 0 0)) →
      IsVertex (g '' para ℓ) n₁ T₁ → IsVertex (g '' para ℓ) n₂ T₂ → 0 < t₁ → 0 < t₂ →
      inner ℝ (T₁ + t₁ • g.linearIsometryEquiv (P3 1 0 0)) n₁ = c₁ →
      inner ℝ (T₂ + t₂ • g.linearIsometryEquiv (P3 1 0 0)) n₂ = c₂ →
      vol (seg (g '' para ℓ) n₁ c₁) / vol (seg (g '' para ℓ) n₂ c₂) = t₁ ^ 2 / t₂ ^ 2)

/-- `archimedes-on-conoids-and-spheroids-pr-similar-para`: As the record says: All right-angled conoids (paraboloids) are similar. -/
def c23 : Prop :=
  ∀ (g g' : E3 ≃ᵃⁱ[ℝ] E3) (ℓ ℓ' : ℝ), 0 < ℓ → 0 < ℓ' →
    ∃ (f : E3 → E3) (κ : ℝ), 0 < κ ∧ (∀ x y, dist (f x) (f y) = κ * dist x y) ∧
      f '' (g '' para ℓ) = g' '' para ℓ'

theorem c23_true : c23 := by
  intro g g' ℓ ℓ' hℓ hℓ'
  set κ := ℓ' / ℓ with hκ
  have hκ0 : 0 < κ := div_pos hℓ' hℓ
  refine ⟨fun x => g' (κ • g.symm x), κ, hκ0, ?_, ?_⟩
  · intro x y
    rw [g'.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos hκ0, g.symm.dist_map]
  · rw [Set.image_image]
    have : (fun x => g' (κ • g.symm (g x))) = g' ∘ (fun x => κ • x) := by funext x; simp
    rw [this, Set.image_comp]
    congr 1
    ext y
    simp only [Set.mem_image, para, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      refine ⟨mul_nonneg hκ0.le h0, ?_⟩
      have : ℓ' = κ * ℓ := by rw [hκ]; field_simp
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)]
    · rintro ⟨h0, h1⟩
      refine ⟨κ⁻¹ • y, ⟨?_, ?_⟩, ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hκ0.le) h0
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have : ℓ' = κ * ℓ := by rw [hκ]; field_simp
        rw [this] at h1
        have hk2 : 0 < κ ^ 2 := by positivity
        rw [mul_pow, mul_pow, ← mul_add, inv_pow]
        rw [inv_mul_le_iff₀ hk2]
        have e : κ ^ 2 * (ℓ * (κ⁻¹ * y 0)) = κ * ℓ * y 0 := by field_simp
        rw [e]; exact h1
      · rw [smul_smul, mul_inv_cancel₀ hκ0.ne', one_smul]

/-- `archimedes-on-conoids-and-spheroids-pr-hyper`: As the record says: Announced: a hyperboloid segment, cut perpendicular or obliquely, is to the cone (or cone-segment) with same base and axis as (axis + 3 x adjacent) to (axis + 2 x adjacent); adjacent = segment vertex to cone vertex. -/
def c24 : Prop :=
  ∀ (g : E3 ≃ᵃⁱ[ℝ] E3) (k d : ℝ) (n : E3) (c : ℝ) (T F : E3), 0 < k → 0 < d → n ≠ 0 →
    Bornology.IsBounded (seg (g '' hyp k d) n c) → IsVertex (g '' hyp k d) n T → inner ℝ T n < c →
    (∃ s : ℝ, 0 < s ∧ F = T + s • (T - g (P3 (-d) 0 0))) → inner ℝ F n = c →
    vol (seg (g '' hyp k d) n c) / vol (coneOver T (g '' hyp k d ∩ {x | inner ℝ x n = c})) =
      (dist T F + 3 * dist (g (P3 (-d) 0 0)) T) / (dist T F + 2 * dist (g (P3 (-d) 0 0)) T)

/-- `archimedes-on-conoids-and-spheroids-pr-tangent`: As the record says: Planes tangent to a spheroid touch its surface at one point only, and the line joining the points of contact of parallel tangent planes passes through the centre (to be shown). -/
def c25 : Prop :=
  ∀ (g : E3 ≃ᵃⁱ[ℝ] E3) (a b : ℝ), 0 < a → 0 < b → a ≠ b →
    (∀ (n : E3) (c : ℝ), n ≠ 0 → Touches (g '' spheroid a b) n c →
      ∃! x, x ∈ g '' spheroid a b ∧ inner ℝ x n = c) ∧
    (∀ (n₁ n₂ : E3) (c₁ c₂ : ℝ) (P₁ P₂ : E3), n₁ ≠ 0 → n₂ ≠ 0 → (∃ k : ℝ, n₂ = k • n₁) →
      {x : E3 | inner ℝ x n₁ = c₁} ≠ {x | inner ℝ x n₂ = c₂} →
      Touches (g '' spheroid a b) n₁ c₁ → Touches (g '' spheroid a b) n₂ c₂ →
      P₁ ∈ g '' spheroid a b → inner ℝ P₁ n₁ = c₁ → P₂ ∈ g '' spheroid a b → inner ℝ P₂ n₂ = c₂ →
      g (P3 a 0 0) ∈ line[ℝ, P₁, P₂])

theorem c25_true : c25 := by
  intro g a b ha hb _
  refine ⟨?_, ?_⟩
  · rintro n c hn ⟨⟨x, hx, hxc⟩, hside⟩
    exact ⟨x, ⟨hx, hxc⟩, fun y hy => touch_unique g a b ha hb n c hn hside y x hy.1 hx hy.2 hxc⟩
  · intro n₁ n₂ c₁ c₂ P₁ P₂ hn₁ hn₂ ⟨k, hk⟩ hne ⟨_, hs₁⟩ ⟨_, hs₂⟩ hP₁ e₁ hP₂ e₂
    set E := g '' spheroid a b
    set C := g (P3 a 0 0)
    have hk0 : k ≠ 0 := by rintro rfl; exact hn₂ (by rw [hk, zero_smul])
    have hi : ∀ x, inner ℝ x n₂ = k * inner ℝ x n₁ := fun x => by rw [hk, real_inner_smul_right]
    have hR : ∀ x, inner ℝ ((2 : ℝ) • C - x) n₁ = 2 * inner ℝ C n₁ - inner ℝ x n₁ := fun x => by
      rw [inner_sub_left, real_inner_smul_left]
    -- sides in terms of `n₁`
    have s₁ : (∀ x ∈ E, inner ℝ x n₁ ≤ inner ℝ P₁ n₁) ∨ (∀ x ∈ E, inner ℝ P₁ n₁ ≤ inner ℝ x n₁) := by
      rw [e₁]; exact hs₁
    have s₂ : (∀ x ∈ E, inner ℝ x n₁ ≤ inner ℝ P₂ n₁) ∨ (∀ x ∈ E, inner ℝ P₂ n₁ ≤ inner ℝ x n₁) := by
      rcases lt_or_gt_of_ne hk0 with hkn | hkp
      · rcases hs₂ with h | h
        · right; intro x hx; have := h x hx; rw [← e₂, hi, hi] at this; nlinarith
        · left; intro x hx; have := h x hx; rw [← e₂, hi, hi] at this; nlinarith
      · rcases hs₂ with h | h
        · left; intro x hx; have := h x hx; rw [← e₂, hi, hi] at this; nlinarith
        · right; intro x hx; have := h x hx; rw [← e₂, hi, hi] at this; nlinarith
    have hneq : inner ℝ P₂ n₁ ≠ inner ℝ P₁ n₁ := by
      intro heq
      apply hne
      ext x
      simp only [Set.mem_ofPred_eq]
      rw [hi, ← e₁, ← e₂, hi, heq]
      constructor
      · intro h; rw [h]
      · intro h; exact mul_left_cancel₀ hk0 h
    have hR₁ := spheroid_refl g a b P₁ hP₁
    have hR₂ := spheroid_refl g a b P₂ hP₂
    have hv : inner ℝ P₂ n₁ = 2 * inner ℝ C n₁ - inner ℝ P₁ n₁ := by
      rcases s₁ with h₁ | h₁ <;> rcases s₂ with h₂ | h₂
      · exact absurd (le_antisymm (h₁ P₂ hP₂) (h₂ P₁ hP₁)) hneq
      · have := h₁ _ hR₂; have := h₂ _ hR₁; rw [hR] at *; linarith
      · have := h₁ _ hR₂; have := h₂ _ hR₁; rw [hR] at *; linarith
      · exact absurd (le_antisymm (h₂ P₁ hP₁) (h₁ P₂ hP₂)) hneq
    have hside₂ : (∀ x ∈ E, inner ℝ x n₂ ≤ c₂) ∨ (∀ x ∈ E, c₂ ≤ inner ℝ x n₂) := hs₂
    have hEq : (2 : ℝ) • C - P₁ = P₂ := by
      refine touch_unique g a b ha hb n₂ c₂ hn₂ hside₂ _ _ hR₁ hP₂ ?_ e₂
      rw [hi, hR, ← e₂, hi, hv]
    have : C = AffineMap.lineMap P₁ P₂ (1 / 2 : ℝ) := by
      rw [AffineMap.lineMap_apply, ← hEq, vsub_eq_sub, vadd_eq_add]; module
    rw [this]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

end OldestOpen.Listed.r3u12
