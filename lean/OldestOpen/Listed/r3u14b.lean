import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u14, half b: Archimedes, *Quadrature of the Parabola* (preface, Props. 1-15)

Conventions (not fixed by the rules):
* The plane is `Pt` (`OldestOpen.Euclid.Basic`), area is `area` (Lebesgue measure).
* A parabola ("section of a right-angled cone") is given by a point `o` and two non-parallel vectors `u`, `v`
  (`cr u v ≠ 0`); its points are `par o u v t = o + t • u + t ^ 2 • v`. Every parabola has this form (the image of
  `y = x²` under an affine bijection) and every such curve is a parabola. Its diameters are the lines parallel to `v`.
  A tangent at the point of parameter `b` is a line through it, not parallel to the diameters, meeting the curve
  only there (`Hb.IsTan`, direction `w`). A segment of the parabola cut off by the chord between the parameters
  `a < b` is the region between chord and arc: the points `o + s • u + w • v` with `a ≤ s ≤ b`,
  `s² ≤ w ≤ (a + b) s - a b`. Its height is the greatest perpendicular from the arc to the base (Archimedes'
  definition in this treatise).
* Statics (Props. 6-13): the vertical plane is `Pt`, coordinate `0` horizontal, coordinate `1` upward. A balance is
  a horizontal beam `A C` with `A` on the left and fulcrum at the midpoint `B` (`Hb.Beam`). An area `F` hung at `A`
  balances a plane figure `S` hung "as it now lies" when the moments about `B` agree:
  `F · (B₀ - A₀) = ∫_S (x₀ - B₀)` (`Hb.Balances`; the figure acts with its whole area at each of its points).
  "Right angle at `B`", "perpendicular to the beam", "below" are read in these coordinates. The centre of gravity of
  a figure is its barycentre `(area S)⁻¹ • ∫_S x`.
* Solids (c30, c31) live in `ℝ × Pt` (height, then position in the base plane) with Lebesgue measure. The cone or
  pyramid over a base `Bs` at height `0` with apex at height `h` above `c` is `Hb.coneOver Bs c h`; a prism with the
  same base and height has its top face `Bs + d` at height `h` (any `d`); the cone and cylinder are right (Euclid XI
  defs. 18, 21: `c` the centre, the cylinder `Icc 0 h ×ˢ Bs`). A rectilineal base is a finite union of triangles.
* Spheres (c29) live in `EuclideanSpace ℝ (Fin 3)`; a circle or sphere is the closed ball.
-/

namespace OldestOpen.Listed.r3u14

open OldestOpen.Euclid MeasureTheory Real EuclideanGeometry

namespace Hb

open BookI.Prop39to42Aux (aff aff_apply area_aff_image tri_eq T0 e₀ e₁ lin lin_apply det_lin)
open BookI.Prop43to46Aux (det2 ext2 affInd_iff mem_line_iff inner2 norm_sq2 dist_sq2)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The 2×2 determinant of two vectors (nonzero iff they are not parallel). -/
def cr (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

lemma cr_eq (u v : Pt) : BookI.Prop39to42Aux.cross u v = cr u v := rfl

/-- The point of parameter `t` on the parabola `(o, u, v)`. -/
def par (o u v : Pt) (t : ℝ) : Pt := o + t • u + t ^ 2 • v

/-- The line through `par o u v b` with direction `w` is the tangent there. -/
def IsTan (o u v : Pt) (b : ℝ) (w : Pt) : Prop :=
  (¬ ∃ k : ℝ, w = k • v) ∧ ∀ s t : ℝ, par o u v t = par o u v b + s • w → t = b

/-- The segment of the parabola cut off by the chord between the parameters `a` and `b`. -/
def pseg (o u v : Pt) (a b : ℝ) : Set Pt :=
  {X | ∃ s w : ℝ, a ≤ s ∧ s ≤ b ∧ s ^ 2 ≤ w ∧ w ≤ (a + b) * s - a * b ∧ X = o + s • u + w • v}

/-- `d` is the length of the perpendicular from `X` to the line `PQ`. -/
def PerpLen (P Q X : Pt) (d : ℝ) : Prop :=
  ∃ F ∈ line[ℝ, P, Q], inner ℝ (X - F) (Q - P) = 0 ∧ dist X F = d

/-- A balance: horizontal beam `AC`, `A` on the left, fulcrum `B` at the midpoint. -/
def Beam (A B C : Pt) : Prop := A 1 = C 1 ∧ A 0 < C 0 ∧ B = midpoint ℝ A C

/-- The area `F` hung at `A` balances the figure `S` about the fulcrum `B`. -/
def Balances (F : ℝ) (A B : Pt) (S : Set Pt) : Prop := F * (B 0 - A 0) = ∫ x in S, (x 0 - B 0)

/-- Centre of gravity of a plane figure. -/
noncomputable def centroid (S : Set Pt) : Pt := (area S)⁻¹ • ∫ x in S, x

/-- The solid cone (or pyramid) over the base `B` (at height 0) with apex at height `h` above `c`. -/
noncomputable def coneOver (B : Set Pt) (c : Pt) (h : ℝ) : Set (ℝ × Pt) :=
  ({x | 0 ≤ x.1} ∩ {x | x.1 < h} ∩ (fun x : ℝ × Pt => c + (1 - x.1 / h)⁻¹ • (x.2 - c)) ⁻¹' B) ∪ {(h, c)}

/-- The construction of Props. 14-15: `E j` divides `BC` (parameters `b`, `c`) into `n` equal parts, `Q j` is the
point of the curve on the diameter through `E j`, `K j` is where `C Q j` meets the diameter through `E (j-1)`,
`R j` where `C Q j` meets the diameter through `E (j+1)`, and `Ξ` where the tangent at `C` (direction `w`) meets the
diameter through `E (n-1)`. -/
def Strips (o u v : Pt) (b c : ℝ) (n : ℕ) (w : Pt) (E Q K R : ℕ → Pt) (Ξ : Pt) : Prop :=
  (∀ j : ℕ, E j = par o u v b + ((j : ℝ) / n) • (par o u v c - par o u v b)) ∧
  (∀ j, 1 ≤ j → j < n → (∃ t, Q j = par o u v t) ∧ ∃ k : ℝ, Q j = E j + k • v) ∧
  (∀ j, 1 ≤ j → j < n → K j ∈ line[ℝ, par o u v c, Q j] ∧ ∃ k : ℝ, K j = E (j - 1) + k • v) ∧
  (∀ j, 1 ≤ j → j + 1 < n → R j ∈ line[ℝ, par o u v c, Q j] ∧ ∃ k : ℝ, R j = E (j + 1) + k • v) ∧
  (∃ k : ℝ, Ξ = par o u v c + k • w) ∧ ∃ k : ℝ, Ξ = E (n - 1) + k • v

/-- The circumscribed figure: the trapezia `E(j-1) E(j) Q(j) K(j)` and the triangle `E(n-1) Ξ C`. -/
noncomputable def outerA (E Q K : ℕ → Pt) (Ξ C : Pt) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 n, area (convexHull ℝ {E (j - 1), E j, Q j, K j})) + area (convexHull ℝ {E (n - 1), Ξ, C})

/-- The inscribed figure: the trapezia `E(j) Q(j) R(j) E(j+1)` and the triangle `E(n-1) Q(n-1) C`. -/
noncomputable def innerA (E Q R : ℕ → Pt) (C : Pt) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.Ico 1 (n - 1), area (convexHull ℝ {E j, Q j, R j, E (j + 1)})) +
    area (convexHull ℝ {E (n - 1), Q (n - 1), C})

/-! ### Algebra of the parabola -/

lemma ind2 {u v : Pt} (h : cr u v ≠ 0) {α β : ℝ} (e : α • u + β • v = 0) : α = 0 ∧ β = 0 := by
  have e0 := congrArg (fun z : Pt => z 0) e
  have e1 := congrArg (fun z : Pt => z 1) e
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
  unfold cr at h
  constructor
  · have : α * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * e0 - v 0 * e1
    exact (mul_eq_zero.1 this).resolve_right h
  · have : β * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * e1 - u 1 * e0
    exact (mul_eq_zero.1 this).resolve_right h

lemma decomp {u v : Pt} (h : cr u v ≠ 0) (w : Pt) : ∃ α β : ℝ, w = α • u + β • v := by
  refine ⟨(w 0 * v 1 - w 1 * v 0) / cr u v, (u 0 * w 1 - u 1 * w 0) / cr u v, ?_⟩
  unfold cr at h ⊢
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]; ring

lemma v_ne {u v : Pt} (h : cr u v ≠ 0) : v ≠ 0 := by
  rintro rfl; apply h; simp [cr]

lemma tan_iff {o u v : Pt} (h : cr u v ≠ 0) (b α β : ℝ) :
    IsTan o u v b (α • u + β • v) ↔ α ≠ 0 ∧ β = 2 * b * α := by
  have key : ∀ s t : ℝ, par o u v t = par o u v b + s • (α • u + β • v) ↔
      t = b + s * α ∧ t ^ 2 = b ^ 2 + s * β := by
    intro s t
    constructor
    · intro e
      have := ind2 h (α := t - (b + s * α)) (β := t ^ 2 - (b ^ 2 + s * β))
        (by unfold par at e; linear_combination (norm := module) e)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rintro ⟨e1, e2⟩
      unfold par
      rw [e2, e1]
      module
  have hnp : (¬ ∃ k : ℝ, α • u + β • v = k • v) ↔ α ≠ 0 := by
    constructor
    · intro hn hα; exact hn ⟨β, by rw [hα, zero_smul, zero_add]⟩
    · rintro hα ⟨k, hk⟩
      exact hα (ind2 h (α := α) (β := β - k) (by linear_combination (norm := module) hk)).1
  unfold IsTan
  rw [hnp]
  simp only [key]
  constructor
  · rintro ⟨hα, hm⟩
    refine ⟨hα, ?_⟩
    have hsa : (β - 2 * b * α) / α ^ 2 * α ^ 2 = β - 2 * b * α := by field_simp
    have := hm ((β - 2 * b * α) / α ^ 2) (b + (β - 2 * b * α) / α ^ 2 * α)
      ⟨rfl, by linear_combination ((β - 2 * b * α) / α ^ 2) * hsa⟩
    have h0 : (β - 2 * b * α) / α ^ 2 * α = 0 := by linarith
    have h1 : (β - 2 * b * α) / α ^ 2 = 0 := (mul_eq_zero.1 h0).resolve_right hα
    rw [h1, zero_mul] at hsa
    linarith
  · rintro ⟨hα, hβ⟩
    refine ⟨hα, ?_⟩
    rintro s t ⟨e1, e2⟩
    rw [e1, hβ] at e2
    have h2 : (s * α) ^ 2 = 0 := by linear_combination e2
    have h3 : s * α = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    rw [e1, h3, add_zero]

lemma par_sub (o u v : Pt) (a c : ℝ) : par o u v c - par o u v a = (c - a) • u + (c ^ 2 - a ^ 2) • v := by
  unfold par; module

lemma par_ne {o u v : Pt} (h : cr u v ≠ 0) {a c : ℝ} (hac : a ≠ c) : par o u v c - par o u v a ≠ 0 := by
  intro e
  rw [par_sub] at e
  exact hac (by linarith [(ind2 h e).1])

lemma dist_add_v (X v : Pt) (l : ℝ) : dist X (X + l • v) = |l| * ‖v‖ := by
  rw [dist_self_add_right, norm_smul, Real.norm_eq_abs]

lemma mid_eq (x y : Pt) : midpoint ℝ x y = x + (1 / 2 : ℝ) • (y - x) := by
  rw [midpoint_eq_smul_add]; simp only [invOf_eq_inv]; module

/-! ### Measure helpers -/

def Ef (p : Pt) : ℝ × ℝ := (p 0, p 1)

lemma mpE : MeasurePreserving Ef volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma cpt3 (p q r : Pt) : IsCompact (convexHull ℝ ({p, q, r} : Set Pt)) :=
  (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

lemma cpt4 (p q r s : Pt) : IsCompact (convexHull ℝ ({p, q, r, s} : Set Pt)) :=
  (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

lemma intOn {K : Set Pt} (hK : IsCompact K) (f : Pt → ℝ) (hf : Continuous f) : IntegrableOn f K :=
  hf.continuousOn.integrableOn_compact hK

lemma constInt {K : Set Pt} (hK : IsCompact K) (k : ℝ) : ∫ x in K, k = k * area K := by
  rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl

lemma mom_sub {K : Set Pt} (hK : IsCompact K) (c : ℝ) :
    ∫ x in K, (x 0 - c) = (∫ x in K, x 0) - c * area K := by
  rw [integral_sub (intOn hK _ (by fun_prop)) (intOn hK _ continuous_const), constInt hK]

lemma line_null (e : ℝ) : volume {x : Pt | x 0 = e} = 0 := by
  have : {x : Pt | x 0 = e} = Ef ⁻¹' ({e} ×ˢ Set.univ) := by ext x; simp [Ef]
  rw [this, mpE.measure_preimage ((measurableSet_singleton e).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma pos_int {S : Set Pt} (hS : IsCompact S) (hpos : 0 < area S) {e : ℝ} (f : Pt → ℝ) (hf : Continuous f)
    (hnn : ∀ x ∈ S, 0 ≤ f x) (hz : ∀ x, f x = 0 → x 0 = e) : 0 < ∫ x in S, f x := by
  have hm : MeasurableSet S := hS.isClosed.measurableSet
  have hvS : 0 < volume S := (ENNReal.toReal_pos_iff.1 hpos).1
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hm).2 (Filter.Eventually.of_forall fun x hx => hnn x hx)) (intOn hS f hf)]
  refine lt_of_lt_of_le ?_ (measure_mono (s := S \ {x | x 0 = e}) ?_)
  · rw [measure_diff_null (line_null e)]; exact hvS
  · rintro x ⟨hx, hne⟩
    exact ⟨fun h0 => hne (hz x h0), hx⟩

lemma slab {S : Set Pt} (hS : IsCompact S) (hpos : 0 < area S) {e c : ℝ}
    (hsub : ∀ x ∈ S, e ≤ x 0 ∧ x 0 ≤ c) :
    e * area S < (∫ x in S, x 0) ∧ (∫ x in S, x 0) < c * area S := by
  have p1 := pos_int hS hpos (e := e) (fun x => x 0 - e) (by fun_prop)
    (fun x hx => sub_nonneg.2 (hsub x hx).1) (fun x h0 => sub_eq_zero.1 h0)
  have p2 := pos_int hS hpos (e := c) (fun x => c - x 0) (by fun_prop)
    (fun x hx => sub_nonneg.2 (hsub x hx).2) (fun x h0 => (sub_eq_zero.1 h0).symm)
  rw [mom_sub hS] at p1
  rw [integral_sub (intOn hS _ continuous_const) (intOn hS _ (by fun_prop)), constInt hS] at p2
  constructor <;> linarith

lemma hull_slab {s : Set Pt} {e c : ℝ} (h : ∀ x ∈ s, e ≤ x 0 ∧ x 0 ≤ c) :
    ∀ x ∈ convexHull ℝ s, e ≤ x 0 ∧ x 0 ≤ c := by
  have : convexHull ℝ s ⊆ {x : Pt | e ≤ x 0 ∧ x 0 ≤ c} := by
    refine convexHull_min (fun x hx => h x hx) ?_
    intro y hy z hz a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢
    constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.2 hy.1),
      mul_nonneg hb (sub_nonneg.2 hz.1), mul_nonneg ha (sub_nonneg.2 hy.2), mul_nonneg hb (sub_nonneg.2 hz.2)]
  exact fun x hx => this hx

lemma tri_pos (p q r : Pt) (h : cr (p - q) (r - q) ≠ 0) : 0 < area (convexHull ℝ {p, q, r}) := by
  rw [BookI.Prop39to42Aux.area_tri, cr_eq]
  exact mul_pos (abs_pos.2 h) BookI.Prop39to42Aux.area_T0_pos

lemma area_pos_sub {S T : Set Pt} (hT : IsCompact T) (hST : S ⊆ T) (hS : 0 < area S) : 0 < area T := by
  unfold area at *
  exact lt_of_lt_of_le hS (ENNReal.toReal_mono hT.measure_lt_top.ne (measure_mono hST))

/-! ### Change of variables and moments of a triangle -/

lemma intAff (p u v : Pt) (h : cr u v ≠ 0) (s : Set Pt) (hs : MeasurableSet s) (g : Pt → ℝ) :
    ∫ x in aff p u v '' s, g x = |cr u v| * ∫ x in s, g (aff p u v x) := by
  let L : Pt →L[ℝ] Pt := LinearMap.toContinuousLinearMap (lin u v)
  have hfun : (aff p u v : Pt → Pt) = fun y => L y + p := by
    funext y; rw [aff_apply]; simp [L, lin_apply]
  have hf : ∀ x ∈ s, HasFDerivWithinAt (aff p u v) L s x := by
    intro x _; rw [hfun]; exact (L.hasFDerivAt.add_const p).hasFDerivWithinAt
  have hinj : Set.InjOn (aff p u v) s := by
    intro x _ y _ hxy
    rw [aff_apply, aff_apply] at hxy
    have := ind2 h (α := x 0 - y 0) (β := x 1 - y 1) (by linear_combination (norm := module) hxy)
    exact ext2 (by linarith [this.1]) (by linarith [this.2])
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hinj g]
  have hdet : L.det = cr u v := by
    show LinearMap.det (L : Pt →ₗ[ℝ] Pt) = _
    rw [LinearMap.coe_toContinuousLinearMap, det_lin]; rfl
  simp_rw [hdet, smul_eq_mul]
  rw [integral_const_mul]

lemma T0_cpt : IsCompact T0 := (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

lemma T0_mom : ∫ y in T0, y 0 = area T0 / 3 ∧ ∫ y in T0, y 1 = area T0 / 3 := by
  have himg : aff e₀ (e₁ - e₀) (0 - e₀) '' T0 = T0 := by
    rw [← tri_eq, T0]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hcr : cr (e₁ - e₀) (0 - e₀) = 1 := by simp [cr]
  have hm := T0_cpt.isClosed.measurableSet
  have h0 := intAff e₀ (e₁ - e₀) (0 - e₀) (by rw [hcr]; norm_num) T0 hm (fun y => y 0)
  have h1 := intAff e₀ (e₁ - e₀) (0 - e₀) (by rw [hcr]; norm_num) T0 hm (fun y => y 1)
  have p0 : ∀ y : Pt, (aff e₀ (e₁ - e₀) (0 - e₀) y) 0 = 1 - y 0 - y 1 := by
    intro y; rw [aff_apply]; simp; ring
  have p1 : ∀ y : Pt, (aff e₀ (e₁ - e₀) (0 - e₀) y) 1 = y 0 := by
    intro y; rw [aff_apply]; simp
  simp only [himg, hcr, abs_one, one_mul, p0, p1] at h0 h1
  have i0 := intOn T0_cpt (fun y : Pt => y 0) (by fun_prop)
  have i1 := intOn T0_cpt (fun y : Pt => y 1) (by fun_prop)
  have ic := intOn T0_cpt (fun _ : Pt => (1 : ℝ)) continuous_const
  have hs : ∫ y in T0, (1 - y 0 - y 1) = area T0 - (∫ y in T0, y 0) - (∫ y in T0, y 1) := by
    rw [integral_sub (f := fun y : Pt => 1 - y 0) (g := fun y : Pt => y 1) (ic.sub i0) i1,
      integral_sub (f := fun _ : Pt => (1 : ℝ)) (g := fun y : Pt => y 0) ic i0, constInt T0_cpt, one_mul]
  rw [hs] at h0
  constructor <;> linarith

lemma momTri (p q r : Pt) (h : cr (p - q) (r - q) ≠ 0) (i : Fin 2) :
    ∫ x in convexHull ℝ {p, q, r}, x i = area (convexHull ℝ {p, q, r}) * ((p i + q i + r i) / 3) := by
  rw [BookI.Prop39to42Aux.area_tri, cr_eq, tri_eq,
    intAff q (p - q) (r - q) h T0 T0_cpt.isClosed.measurableSet (fun x => x i)]
  have pt : ∀ y : Pt, (aff q (p - q) (r - q) y) i = (p i - q i) * y 0 + (r i - q i) * y 1 + q i := by
    intro y; rw [aff_apply]; simp; ring
  simp only [pt]
  have i0 := intOn T0_cpt (fun y : Pt => (p i - q i) * y 0) (by fun_prop)
  have i1 := intOn T0_cpt (fun y : Pt => (r i - q i) * y 1) (by fun_prop)
  have ic := intOn T0_cpt (fun _ : Pt => q i) continuous_const
  rw [integral_add (f := fun y : Pt => (p i - q i) * y 0 + (r i - q i) * y 1) (g := fun _ : Pt => q i)
      (i0.add i1) ic,
    integral_add (f := fun y : Pt => (p i - q i) * y 0) (g := fun y : Pt => (r i - q i) * y 1) i0 i1,
    integral_const_mul, integral_const_mul,
    constInt T0_cpt, T0_mom.1, T0_mom.2]
  ring

/-! ### Balance helpers -/

lemma dist_h {P Q : Pt} (h : P 1 = Q 1) : dist P Q = |P 0 - Q 0| := by
  have e := dist_sq2 P Q
  rw [h, sub_self, zero_pow two_ne_zero, add_zero] at e
  rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_sq_eq_abs]

lemma beam_facts {A B C : Pt} (h : Beam A B C) :
    B 0 = (A 0 + C 0) / 2 ∧ B 1 = A 1 ∧ C 1 = A 1 ∧ dist A B = B 0 - A 0 ∧ 0 < B 0 - A 0 := by
  obtain ⟨h1, h2, rfl⟩ := h
  have e0 : (midpoint ℝ A C) 0 = (A 0 + C 0) / 2 := by rw [mid_eq]; simp; ring
  have e1 : (midpoint ℝ A C) 1 = A 1 := by rw [mid_eq]; simp [h1]
  refine ⟨e0, e1, h1.symm, ?_, by rw [e0]; linarith⟩
  rw [dist_h e1.symm, abs_sub_comm, abs_of_pos (by rw [e0]; linarith)]

lemma dist_right {B E : Pt} (h : E 1 = B 1) (hl : B 0 < E 0) : dist B E = E 0 - B 0 := by
  rw [dist_h h.symm, abs_sub_comm, abs_of_pos (by first | linarith | (intro hh; linarith))]

/-! ### Cones -/

lemma meas_cone (B : Set Pt) (c : Pt) (h : ℝ) (hB : MeasurableSet B) :
    MeasurableSet (coneOver B c h) := by
  unfold coneOver
  refine MeasurableSet.union (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) (hB.preimage ?_))
    (measurableSet_singleton _)
  · exact measurableSet_le measurable_const measurable_fst
  · exact measurableSet_lt measurable_fst measurable_const
  · fun_prop

lemma section_eq (B : Set Pt) (c : Pt) {h z : ℝ} (hz0 : 0 ≤ z) (hzh : z < h) :
    Prod.mk z ⁻¹' coneOver B c h = AffineMap.homothety c (1 - z / h) '' B := by
  have hk : (1 - z / h) ≠ 0 := by
    have : z / h < 1 := (div_lt_one (by first | linarith | (intro hh; linarith))).mpr hzh
    linarith
  ext p
  simp only [coneOver, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_singleton_iff, Set.mem_image, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro (⟨⟨_, _⟩, hp⟩ | hp)
    · exact ⟨_, hp, by simp [smul_smul, hk]⟩
    · exact absurd (congrArg Prod.fst hp) (ne_of_lt hzh)
  · rintro ⟨q, hq, rfl⟩
    left
    refine ⟨⟨hz0, hzh⟩, ?_⟩
    convert hq using 1
    simp [smul_smul, hk]

lemma cone_vol (B : Set Pt) (hB : MeasurableSet B) (c : Pt) (h : ℝ) (hh : 0 < h) :
    3 * volume (coneOver B c h) = volume (Set.Icc (0 : ℝ) h ×ˢ B) := by
  have hsec : ∀ z, volume (Prod.mk z ⁻¹' coneOver B c h) =
      (Set.Ico 0 h).indicator (fun z => ENNReal.ofReal ((1 - z / h) ^ 2) * volume B) z := by
    intro z
    by_cases hz : z ∈ Set.Ico 0 h
    · rw [Set.indicator_of_mem hz, section_eq B c hz.1 hz.2, Measure.addHaar_image_homothety,
        finrank_euclideanSpace_fin, abs_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hz]
      apply measure_mono_null (t := {c}) _ (measure_singleton c)
      intro p hp
      simp only [coneOver, Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨h0, h1⟩, _⟩ | hp
      · exact absurd ⟨h0, h1⟩ hz
      · exact Set.mem_singleton_iff.mpr (congrArg Prod.snd hp)
  have hI : ∫⁻ z in Set.Ico 0 h, ENNReal.ofReal ((1 - z / h) ^ 2) = ENNReal.ofReal (h / 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le]
      have hderiv : ∀ x ∈ Set.uIcc 0 h,
          HasDerivAt (fun z => -(h / 3) * (1 - z / h) ^ 3) ((1 - x / h) ^ 2) x := by
        intro x _
        have := ((((hasDerivAt_id x).div_const h).const_sub 1).pow 3).const_mul (-(h / 3))
        convert this using 1
        · funext y; rfl
        · simp only [id, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 from rfl]
          field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by apply Continuous.intervalIntegrable; fun_prop)]
      field_simp; ring
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ico_subset_Icc_self
    · exact ae_of_all _ fun _ => sq_nonneg _
  rw [Measure.volume_eq_prod, Measure.prod_apply (meas_cone B c h hB), Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Ico, lintegral_mul_const _ (by fun_prop), hI, Real.volume_Icc,
    sub_zero, ← mul_assoc]
  congr 1
  rw [show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-! ### The parabolic segment -/

lemma vol_S (a b : ℝ) (hab : a ≤ b) :
    volume {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ (a + b) * p.1 - a * b} =
      ENNReal.ofReal ((b - a) ^ 3 / 6) := by
  set S := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ (a + b) * p.1 - a * b} with hSdef
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | a ≤ p.1} := measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ b} := measurableSet_le measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := measurableSet_le (by fun_prop) measurable_snd
    have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ (a + b) * p.1 - a * b} :=
      measurableSet_le measurable_snd (by fun_prop)
    have := h1.inter (h2.inter (h3.inter h4))
    simpa only [hSdef, Set.setOf_and] using this
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      (Set.Icc a b).indicator (fun x => ENNReal.ofReal ((a + b) * x - a * b - x ^ 2)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' S = Set.Icc (x ^ 2) ((a + b) * x - a * b) := by
        ext y; simp [hSdef, hx.1, hx.2]
      rw [this, Real.volume_Icc]
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [hSdef, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, -⟩; exact hx ⟨h1, h2⟩
      rw [this, measure_empty]
  rw [Measure.volume_eq_prod, Measure.prod_apply hS]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => (a + b) / 2 * y ^ 2 - a * b * id y - y ^ 3 / 3)
        ((a + b) * x - a * b - x ^ 2) x := by
      intro x _
      exact ((((hasDerivAt_pow 2 x).const_mul ((a + b) / 2)).sub ((hasDerivAt_id x).const_mul (a * b))).sub
        ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by norm_num <;> ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [id]
    ring
  · exact Continuous.integrableOn_Icc (by fun_prop)
  · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => by
      simp only [Pi.zero_apply]
      nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)])

lemma area_pseg (o u v : Pt) {a b : ℝ} (hab : a ≤ b) :
    area (pseg o u v a b) = |cr u v| * ((b - a) ^ 3 / 6) := by
  have hset : pseg o u v a b =
      aff o u v '' {x : Pt | a ≤ x 0 ∧ x 0 ≤ b ∧ x 0 ^ 2 ≤ x 1 ∧ x 1 ≤ (a + b) * x 0 - a * b} := by
    ext X
    constructor
    · rintro ⟨s, w, h1, h2, h3, h4, rfl⟩
      refine ⟨!₂[s, w], by simpa using ⟨h1, h2, h3, h4⟩, ?_⟩
      rw [aff_apply]; simp; abel
    · rintro ⟨x, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact ⟨x 0, x 1, h1, h2, h3, h4, by rw [aff_apply]; abel⟩
  have hD : area {x : Pt | a ≤ x 0 ∧ x 0 ≤ b ∧ x 0 ^ 2 ≤ x 1 ∧ x 1 ≤ (a + b) * x 0 - a * b} =
      (b - a) ^ 3 / 6 := by
    have hpre : {x : Pt | a ≤ x 0 ∧ x 0 ≤ b ∧ x 0 ^ 2 ≤ x 1 ∧ x 1 ≤ (a + b) * x 0 - a * b} =
        Ef ⁻¹' {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ (a + b) * p.1 - a * b} := by
      ext x; simp [Ef]
    have hm : MeasurableSet {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ^ 2 ≤ p.2 ∧ p.2 ≤ (a + b) * p.1 - a * b} := by
      have h1 : MeasurableSet {p : ℝ × ℝ | a ≤ p.1} := measurableSet_le measurable_const measurable_fst
      have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ b} := measurableSet_le measurable_fst measurable_const
      have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := measurableSet_le (by fun_prop) measurable_snd
      have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ (a + b) * p.1 - a * b} :=
        measurableSet_le measurable_snd (by fun_prop)
      have := h1.inter (h2.inter (h3.inter h4))
      simpa only [Set.setOf_and] using this
    rw [area, hpre, mpE.measure_preimage hm.nullMeasurableSet, vol_S a b hab,
      ENNReal.toReal_ofReal (by have : 0 ≤ b - a := by linarith
                                positivity)]
  rw [hset, area_aff_image, cr_eq, hD]

lemma perp_len {P Q X : Pt} {d : ℝ} (h : PerpLen P Q X d) : d * ‖Q - P‖ = |det2 (Q - P) (X - P)| := by
  obtain ⟨F, hF, hin, hd⟩ := h
  obtain ⟨r, rfl⟩ := mem_line_iff.1 hF
  rw [inner2] at hin
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hin
  have hsq : (dist X (P + r • (Q - P)) * ‖Q - P‖) ^ 2 = (det2 (Q - P) (X - P)) ^ 2 := by
    rw [mul_pow, dist_sq2, norm_sq2]
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((X 0 - (P 0 + r * (Q 0 - P 0))) * (Q 0 - P 0) +
      (X 1 - (P 1 + r * (Q 1 - P 1))) * (Q 1 - P 1)) * hin
  rw [← hd, ← Real.sqrt_sq (by positivity : 0 ≤ dist X (P + r • (Q - P)) * ‖Q - P‖), hsq,
    Real.sqrt_sq_eq_abs]

lemma perp_ex {P Q : Pt} (hPQ : P ≠ Q) (X : Pt) : ∃ d, PerpLen P Q X d := by
  have hn : ‖Q - P‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hPQ))
  refine ⟨dist X (P + (inner ℝ (X - P) (Q - P) / ‖Q - P‖ ^ 2) • (Q - P)),
    P + (inner ℝ (X - P) (Q - P) / ‖Q - P‖ ^ 2) • (Q - P), mem_line_iff.2 ⟨_, rfl⟩, ?_, rfl⟩
  rw [show X - (P + (inner ℝ (X - P) (Q - P) / ‖Q - P‖ ^ 2) • (Q - P)) =
      (X - P) - (inner ℝ (X - P) (Q - P) / ‖Q - P‖ ^ 2) • (Q - P) by abel,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

lemma det_par (o u v : Pt) (a b t : ℝ) :
    det2 (par o u v b - par o u v a) (par o u v t - par o u v a) = (b - a) * (t - a) * (t - b) * cr u v := by
  simp only [det2, par, cr, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

end Hb

open Hb
open BookI.Prop43to46Aux (det2 ext2 affInd_iff inner2 norm_sq2)

/-- `archimedes-quadrature-of-the-parabola-pr-main`: In a parabolic segment the vertex (point of greatest distance from the base) lies on the diameter through the base's midpoint, and the segment's height is attained there. -/
def c26 : Prop :=
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (a b : ℝ), a < b → ∀ (h : ℝ) (R : Pt),
    IsGreatest {d | ∃ t ∈ Set.Icc a b, PerpLen (par o u v a) (par o u v b) (par o u v t) d} h →
    PerpLen (par o u v a) (par o u v b) R h →
    area (pseg o u v a b) = 4 / 3 * area (convexHull ℝ {par o u v a, par o u v b, R})

theorem c26_true : c26 := by
  intro o u v hc a b hab h R hG hR
  have hne : par o u v a ≠ par o u v b := fun e => par_ne hc hab.ne (by rw [e, sub_self])
  have hN : 0 < ‖par o u v b - par o u v a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  have hcp : 0 < |cr u v| := abs_pos.2 hc
  have hba : 0 < b - a := by linarith
  have hh : h * ‖par o u v b - par o u v a‖ = (b - a) ^ 3 / 4 * |cr u v| := by
    obtain ⟨⟨t, ⟨ht0, ht1⟩, hpt⟩, hub⟩ := hG
    have e1 := perp_len hpt
    rw [det_par, abs_mul, abs_mul, abs_mul, abs_of_pos hba, abs_of_nonneg (by linarith : 0 ≤ t - a),
      abs_of_nonpos (by linarith : t - b ≤ 0)] at e1
    obtain ⟨d, hd⟩ := perp_ex hne (par o u v ((a + b) / 2))
    have e2 := perp_len hd
    rw [det_par, abs_mul, abs_mul, abs_mul, abs_of_pos hba, abs_of_pos (by linarith : 0 < (a + b) / 2 - a),
      abs_of_neg (by linarith : (a + b) / 2 - b < 0)] at e2
    have hdh : d ≤ h := hub ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hd⟩
    have hle : d * ‖par o u v b - par o u v a‖ ≤ h * ‖par o u v b - par o u v a‖ :=
      mul_le_mul_of_nonneg_right hdh hN.le
    have hq : (t - a) * (-(t - b)) ≤ (b - a) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - a - b)]
    have hup : (b - a) * (t - a) * (-(t - b)) * |cr u v| ≤ (b - a) ^ 3 / 4 * |cr u v| := by
      have := mul_le_mul_of_nonneg_left hq hba.le
      nlinarith
    apply le_antisymm
    · rw [e1]; exact hup
    · calc (b - a) ^ 3 / 4 * |cr u v| = d * ‖par o u v b - par o u v a‖ := by rw [e2]; ring
        _ ≤ _ := hle
  have e3 := perp_len hR
  have hdet : det2 (par o u v b - par o u v a) (R - par o u v a) ≠ 0 := by
    intro h0
    rw [h0, abs_zero, hh] at e3
    have : 0 < (b - a) ^ 3 / 4 * |cr u v| := by positivity
    linarith
  rw [area_pseg o u v hab.le, BookI.Prop43to46Aux.area_tri (affInd_iff.2 hdet), ← e3, hh]
  ring

/-- `archimedes-quadrature-of-the-parabola-pr-lemma`: For positive reals a < b and any positive c there is a natural number n with c < n(b - a). -/
def c27 : Prop := ∀ a b c : ℝ, 0 < a → a < b → 0 < c → ∃ n : ℕ, c < n * (b - a)

theorem c27_true : c27 := by
  intro a b c _ hab _
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (b - a))
  exact ⟨n, (div_lt_iff₀ (by first | linarith | (intro hh; linarith))).1 hn⟩

/-- `archimedes-quadrature-of-the-parabola-pr-circles`: For any two discs of radii r1, r2 > 0, area(disc1)/area(disc2) = (2r1/2r2)^2. -/
def c28 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    area (Metric.closedBall O₁ r₁) / area (Metric.closedBall O₂ r₂) = ((2 * r₁) / (2 * r₂)) ^ 2

theorem c28_true : c28 := by
  intro O₁ O₂ r₁ r₂ h₁ h₂
  have hK : 0 < (volume (Metric.ball (0 : Pt) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hc : ∀ (O : Pt) (r : ℝ), 0 < r →
      area (Metric.closedBall O r) = r ^ 2 * (volume (Metric.ball (0 : Pt) 1)).toReal := by
    intro O r hr
    rw [area, Measure.addHaar_closedBall volume O hr.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hc O₁ r₁ h₁, hc O₂ r₂ h₂]
  field_simp

/-- `archimedes-quadrature-of-the-parabola-pr-spheres`: For any two solid balls in 3-space of radii r1, r2 > 0, vol(ball1)/vol(ball2) = (2r1/2r2)^3. -/
def c29 : Prop :=
  ∀ (O₁ O₂ : E3) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    (volume (Metric.closedBall O₁ r₁)).toReal / (volume (Metric.closedBall O₂ r₂)).toReal =
      ((2 * r₁) / (2 * r₂)) ^ 3

theorem c29_true : c29 := by
  intro O₁ O₂ r₁ r₂ h₁ h₂
  have hK : 0 < (volume (Metric.ball (0 : E3) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hc : ∀ (O : E3) (r : ℝ), 0 < r →
      (volume (Metric.closedBall O r)).toReal = r ^ 3 * (volume (Metric.ball (0 : E3) 1)).toReal := by
    intro O r hr
    rw [Measure.addHaar_closedBall volume O hr.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hc O₁ r₁ h₁, hc O₂ r₂ h₂]
  field_simp

/-- `archimedes-quadrature-of-the-parabola-pr-pyramid`: For any finite union B of triangles in a plane, any apex position c and any top-face shift d, and height h > 0: 3 x volume(pyramid on B with apex at height h above c) = volume(prism with base B and top face B + d at height h). -/
def c30 : Prop :=
  ∀ (T : Finset (Pt × Pt × Pt)) (c d : Pt) (h : ℝ), 0 < h →
    3 * volume (coneOver (⋃ τ ∈ T, convexHull ℝ {τ.1, τ.2.1, τ.2.2}) c h) =
      volume {x : ℝ × Pt | x.1 ∈ Set.Icc 0 h ∧
        x.2 - (x.1 / h) • d ∈ ⋃ τ ∈ T, convexHull ℝ {τ.1, τ.2.1, τ.2.2}}

/-- The prism of height `h` over `B` whose top face is `B` shifted by `d` (any prism, oblique allowed) has the
volume of the right prism. -/
private lemma c30_prism (B : Set Pt) (hB : MeasurableSet B) (d : Pt) (h : ℝ) :
    volume {x : ℝ × Pt | x.1 ∈ Set.Icc 0 h ∧ x.2 - (x.1 / h) • d ∈ B} =
      volume (Set.Icc (0 : ℝ) h ×ˢ B) := by
  have hm : MeasurableSet {x : ℝ × Pt | x.1 ∈ Set.Icc 0 h ∧ x.2 - (x.1 / h) • d ∈ B} :=
    MeasurableSet.inter (measurable_fst measurableSet_Icc)
      ((by fun_prop : Measurable fun x : ℝ × Pt => x.2 - (x.1 / h) • d) hB)
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, Measure.prod_apply (measurableSet_Icc.prod hB)]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ Set.Icc 0 h
  · have e1 : Prod.mk z ⁻¹' {x : ℝ × Pt | x.1 ∈ Set.Icc 0 h ∧ x.2 - (x.1 / h) • d ∈ B} =
        (fun p => p + -((z / h) • d)) ⁻¹' B := by
      ext p
      simp only [Set.mem_preimage, Set.mem_setOf_eq, ← sub_eq_add_neg]
      exact ⟨fun H => H.2, fun H => ⟨hz, H⟩⟩
    rw [e1, Set.mk_preimage_prod_right hz, measure_preimage_add_right]
  · have e1 : Prod.mk z ⁻¹' {x : ℝ × Pt | x.1 ∈ Set.Icc 0 h ∧ x.2 - (x.1 / h) • d ∈ B} = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun H => hz H.1
    rw [e1, Set.mk_preimage_prod_right_eq_empty hz]

theorem c30_true : c30 := by
  intro T c d h hh
  have hB : MeasurableSet (⋃ τ ∈ T, convexHull ℝ {τ.1, τ.2.1, τ.2.2}) :=
    Finset.measurableSet_biUnion T fun τ _ => (cpt3 _ _ _).isClosed.measurableSet
  rw [c30_prism _ hB]
  exact cone_vol _ hB c h hh

/-- `archimedes-quadrature-of-the-parabola-pr-cone`: For a disc of radius r > 0 and height h > 0: 3 x volume(right cone on the disc with apex at height h above its centre) = volume(right cylinder on the disc of height h). -/
def c31 : Prop :=
  ∀ (O : Pt) (r h : ℝ), 0 < r → 0 < h →
    3 * volume (coneOver (Metric.closedBall O r) O h) = volume (Set.Icc (0 : ℝ) h ×ˢ Metric.closedBall O r)

theorem c31_true : c31 := fun O _ h _ hh => cone_vol _ Metric.isClosed_closedBall.measurableSet O h hh

/-- `archimedes-quadrature-of-the-parabola-1`: For chord AC of a parabola and D on AC on the diameter through B: AC is parallel to the tangent at B iff AD = DC. -/
def c32 : Prop :=
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (a b c : ℝ) (D : Pt), a ≠ c →
    (∃ l : ℝ, D = par o u v b + l • v) → (∃ m : ℝ, D = par o u v a + m • (par o u v c - par o u v a)) →
    (((∃ w, IsTan o u v b w ∧ ∃ k : ℝ, par o u v c - par o u v a = k • w) →
        dist (par o u v a) D = dist D (par o u v c)) ∧
      (dist (par o u v a) D = dist D (par o u v c) →
        ∃ w, IsTan o u v b w ∧ ∃ k : ℝ, par o u v c - par o u v a = k • w))

theorem c32_true : c32 := by
  intro o u v hc a b c D hac hD1 hD2
  obtain ⟨l, rfl⟩ := hD1
  obtain ⟨m, hm⟩ := hD2
  have hmeq := ind2 hc (α := b - (a + m * (c - a))) (β := b ^ 2 + l - (a ^ 2 + m * (c ^ 2 - a ^ 2)))
    (by unfold par at hm; linear_combination (norm := module) hm)
  have hca : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
  have hdA : dist (par o u v a) (par o u v b + l • v) = |m| * ‖par o u v c - par o u v a‖ := by
    rw [hm, dist_add_v]
  have hdC : dist (par o u v b + l • v) (par o u v c) = |1 - m| * ‖par o u v c - par o u v a‖ := by
    rw [hm, dist_eq_norm, show par o u v a + m • (par o u v c - par o u v a) - par o u v c =
      (m - 1) • (par o u v c - par o u v a) by module, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have hn : ‖par o u v c - par o u v a‖ ≠ 0 := norm_ne_zero_iff.2 (par_ne hc hac)
  constructor
  · rintro ⟨w, hw, k, hk⟩
    obtain ⟨α, β, rfl⟩ := decomp hc w
    obtain ⟨hα, hβ⟩ := (tan_iff hc b α β).1 hw
    rw [par_sub] at hk
    have hk' := ind2 hc (α := c - a - k * α) (β := c ^ 2 - a ^ 2 - k * β)
      (by linear_combination (norm := module) hk)
    have hsum : c + a = 2 * b := by
      have h1 : (c - a) * (c + a) = (c - a) * (2 * b) := by
        rw [hβ] at hk'
        linear_combination hk'.2 - 2 * b * hk'.1
      exact mul_left_cancel₀ hca h1
    have hm2 : m = 1 / 2 := by
      have : (m - 1 / 2) * (c - a) = 0 := by linear_combination (-1) * hmeq.1 - (1 / 2) * hsum
      linarith [(mul_eq_zero.1 this).resolve_right hca]
    rw [hdA, hdC, hm2]; norm_num
  · intro hd
    rw [hdA, hdC] at hd
    have habs : |m| = |1 - m| := mul_right_cancel₀ hn hd
    have hm2 : m = 1 / 2 := by
      rcases abs_eq_abs.1 habs with h | h <;> linarith
    have h2b : 2 * b = a + c := by
      have := hmeq.1; rw [hm2] at this; linarith
    refine ⟨1 • u + (2 * b) • v, (tan_iff hc b 1 (2 * b)).2 ⟨one_ne_zero, by ring⟩, c - a, ?_⟩
    rw [par_sub, h2b]; module

/-- `archimedes-quadrature-of-the-parabola-2`: If AC is parallel to the tangent at B, and the tangent at C meets the diameter through B at E, then BD = BE. -/
def c33 : Prop :=
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (a b c : ℝ) (D E : Pt), a ≠ c →
    (∃ w, IsTan o u v b w ∧ ∃ k : ℝ, par o u v c - par o u v a = k • w) →
    (∃ l : ℝ, D = par o u v b + l • v) → (∃ m : ℝ, D = par o u v a + m • (par o u v c - par o u v a)) →
    (∃ w, IsTan o u v c w ∧ ∃ k : ℝ, E = par o u v c + k • w) → (∃ l : ℝ, E = par o u v b + l • v) →
    dist (par o u v b) D = dist (par o u v b) E

theorem c33_true : c33 := by
  intro o u v hc a b c D E hac ⟨w, hw, k, hk⟩ ⟨l, hl⟩ ⟨m, hm⟩ ⟨w', hw', k', hk'⟩ ⟨l', hl'⟩
  subst hl hl'
  have hca : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
  obtain ⟨α, β, rfl⟩ := decomp hc w
  obtain ⟨hα, hβ⟩ := (tan_iff hc b α β).1 hw
  rw [par_sub] at hk
  have hkI := ind2 hc (α := c - a - k * α) (β := c ^ 2 - a ^ 2 - k * β)
    (by linear_combination (norm := module) hk)
  have hsum : c + a = 2 * b := by
    have h1 : (c - a) * (c + a) = (c - a) * (2 * b) := by
      rw [hβ] at hkI
      linear_combination hkI.2 - 2 * b * hkI.1
    exact mul_left_cancel₀ hca h1
  have hmI := ind2 hc (α := b - (a + m * (c - a))) (β := b ^ 2 + l - (a ^ 2 + m * (c ^ 2 - a ^ 2)))
    (by unfold par at hm; linear_combination (norm := module) hm)
  obtain ⟨α', β', rfl⟩ := decomp hc w'
  obtain ⟨hα', hβ'⟩ := (tan_iff hc c α' β').1 hw'
  have hlI := ind2 hc (α := c + k' * α' - b) (β := c ^ 2 + k' * β' - (b ^ 2 + l'))
    (by unfold par at hk'; linear_combination (norm := module) -hk')
  have e1 : m * (c - a) = b - a := by linear_combination -hmI.1
  have e2 : l = a ^ 2 + m * (c ^ 2 - a ^ 2) - b ^ 2 := by linear_combination hmI.2
  have e3 : k' * α' = b - c := by linear_combination hlI.1
  have e4 : l' = c ^ 2 + k' * β' - b ^ 2 := by linear_combination -hlI.2
  have e2' : l = (b - a) ^ 2 := by
    rw [e2, show m * (c ^ 2 - a ^ 2) = (m * (c - a)) * (c + a) by ring, e1, hsum]; ring
  have e4' : l' = -(b - c) ^ 2 := by
    rw [e4, hβ', show k' * (2 * c * α') = 2 * c * (k' * α') by ring, e3]; ring
  rw [dist_add_v, dist_add_v, e2', e4', abs_neg]
  congr 2
  have : b - a = -(b - c) := by linarith
  rw [this]; ring

/-- `archimedes-quadrature-of-the-parabola-3`: For lines parallel to the tangent at B meeting the diameter at D, F: BD : BF = AD^2 : EF^2. -/
def c34 : Prop :=
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (a b e : ℝ) (D F : Pt), a ≠ b → e ≠ b →
    (∃ l : ℝ, D = par o u v b + l • v) → (∃ l : ℝ, F = par o u v b + l • v) →
    (∃ w, IsTan o u v b w ∧ (∃ k : ℝ, D = par o u v a + k • w) ∧ ∃ k : ℝ, F = par o u v e + k • w) →
    dist (par o u v b) D / dist (par o u v b) F = dist (par o u v a) D ^ 2 / dist (par o u v e) F ^ 2

theorem c34_true : c34 := by
  intro o u v hc a b e D F hab heb ⟨l, hl⟩ ⟨lF, hlF⟩ ⟨w, hw, ⟨k, hk⟩, ⟨kF, hkF⟩⟩
  subst hl hlF
  obtain ⟨α, β, rfl⟩ := decomp hc w
  obtain ⟨hα, hβ⟩ := (tan_iff hc b α β).1 hw
  have i1 := ind2 hc (α := b - (a + k * α)) (β := b ^ 2 + l - (a ^ 2 + k * β))
    (by unfold par at hk; linear_combination (norm := module) hk)
  have i2 := ind2 hc (α := b - (e + kF * α)) (β := b ^ 2 + lF - (e ^ 2 + kF * β))
    (by unfold par at hkF; linear_combination (norm := module) hkF)
  rw [hβ] at i1 i2
  have hl : l = (k * α) ^ 2 := by linear_combination i1.2 - (a + b - k * α) * i1.1
  have hlF : lF = (kF * α) ^ 2 := by linear_combination i2.2 - (e + b - kF * α) * i2.1
  have hk0 : k ≠ 0 := by rintro rfl; apply hab; linarith [i1.1]
  have hkF0 : kF ≠ 0 := by rintro rfl; apply heb; linarith [i2.1]
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (v_ne hc)
  have hw0 : ‖α • u + (2 * b * α) • v‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; intro h0
    exact hα (ind2 hc h0).1
  rw [← hβ] at hw0
  rw [dist_add_v, dist_add_v, hk, hkF, dist_add_v, dist_add_v, hl, hlF,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), div_eq_div_iff (by positivity) (by positivity)]
  simp only [mul_pow, sq_abs]
  ring

/-- `archimedes-quadrature-of-the-parabola-4`: For a parabolic segment on chord AC with BD the diameter from the midpoint D of AC, Z strictly inside AC (Z != D), Theta on line BC and H on the curve both on the diameter through Z: Z Theta : Theta H = DA : DZ. -/
def c35 : Prop :=
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (a c b h : ℝ) (D Z Θ H : Pt), a ≠ c →
    D = midpoint ℝ (par o u v a) (par o u v c) → (∃ l : ℝ, par o u v b = D + l • v) →
    (∃ m : ℝ, 0 < m ∧ m < 1 ∧ Z = par o u v a + m • (par o u v c - par o u v a)) → Z ≠ D →
    (∃ r : ℝ, Θ = par o u v b + r • (par o u v c - par o u v b)) → (∃ s : ℝ, Θ = Z + s • v) →
    H = par o u v h → (∃ s : ℝ, H = Z + s • v) →
    dist Z Θ / dist Θ H = dist D (par o u v a) / dist D Z

theorem c35_true : c35 := by
  intro o u v hc a c b h D Z Θ H hac hD ⟨l, hl⟩ ⟨m, _, hm1', hm⟩ hZD ⟨r, hr⟩ ⟨s, hs⟩ hH ⟨s', hs'⟩
  subst hD hm hs hH
  rw [mid_eq] at hl hZD ⊢
  have hca : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
  have iB := ind2 hc (α := b - (a + (1 / 2) * (c - a))) (β := b ^ 2 - (a ^ 2 + (1 / 2) * (c ^ 2 - a ^ 2) + l))
    (by unfold par at hl; linear_combination (norm := module) hl)
  have hb : b = (a + c) / 2 := by linarith [iB.1]
  have iΘ := ind2 hc (α := a + m * (c - a) - (b + r * (c - b)))
    (β := a ^ 2 + m * (c ^ 2 - a ^ 2) + s - (b ^ 2 + r * (c ^ 2 - b ^ 2)))
    (by unfold par at hr; linear_combination (norm := module) hr)
  have iH := ind2 hc (α := h - (a + m * (c - a))) (β := h ^ 2 - (a ^ 2 + m * (c ^ 2 - a ^ 2) + s'))
    (by unfold par at hs'; linear_combination (norm := module) hs')
  have hr' : r * (c - b) = a + m * (c - a) - b := by linear_combination -iΘ.1
  have es : s = b ^ 2 + (c + b) * (a + m * (c - a) - b) - a ^ 2 - m * (c ^ 2 - a ^ 2) := by
    linear_combination iΘ.2 + (c + b) * hr'
  have es' : s' = h ^ 2 - a ^ 2 - m * (c ^ 2 - a ^ 2) := by linear_combination -iH.2
  have eh : h = a + m * (c - a) := by linear_combination iH.1
  have key : s' = 2 * m * s := by rw [es', es, eh, hb]; ring
  have hsv : s = (c - a) ^ 2 * (m - 1) / 2 := by rw [es, hb]; ring
  have hm1 : m ≠ 1 := hm1'.ne
  have hm2 : m ≠ 1 / 2 := by rintro rfl; exact hZD rfl
  have hss : s - s' ≠ 0 := by
    rw [key, hsv]
    have : (c - a) ^ 2 * (m - 1) / 2 - 2 * m * ((c - a) ^ 2 * (m - 1) / 2) =
        (c - a) ^ 2 * (m - 1) * (1 / 2 - m) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hca) (sub_ne_zero.2 hm1)) (sub_ne_zero.2 (Ne.symm hm2))
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (v_ne hc)
  have hn : ‖par o u v c - par o u v a‖ ≠ 0 := norm_ne_zero_iff.2 (par_ne hc hac)
  have dΘH : dist (par o u v a + m • (par o u v c - par o u v a) + s • v)
      (par o u v a + m • (par o u v c - par o u v a) + s' • v) = |s - s'| * ‖v‖ := by
    rw [dist_eq_norm, show par o u v a + m • (par o u v c - par o u v a) + s • v -
      (par o u v a + m • (par o u v c - par o u v a) + s' • v) = (s - s') • v by module, norm_smul,
      Real.norm_eq_abs]
  have dDA : dist (par o u v a + (1 / 2 : ℝ) • (par o u v c - par o u v a)) (par o u v a) =
      |1 / 2| * ‖par o u v c - par o u v a‖ := by
    rw [dist_comm, dist_add_v]
  have dDZ : dist (par o u v a + (1 / 2 : ℝ) • (par o u v c - par o u v a))
      (par o u v a + m • (par o u v c - par o u v a)) = |1 / 2 - m| * ‖par o u v c - par o u v a‖ := by
    rw [dist_eq_norm, show par o u v a + (1 / 2 : ℝ) • (par o u v c - par o u v a) -
      (par o u v a + m • (par o u v c - par o u v a)) = (1 / 2 - m) • (par o u v c - par o u v a) by module,
      norm_smul, Real.norm_eq_abs]
  rw [hs', dist_add_v, dΘH, dDA, dDZ, div_eq_div_iff (mul_ne_zero (abs_ne_zero.2 hss) hv)
    (mul_ne_zero (abs_ne_zero.2 (sub_ne_zero.2 (Ne.symm hm2))) hn)]
  have : |s| * |1 / 2 - m| = |s - s'| * |1 / 2| := by
    rw [← abs_mul, ← abs_mul, show s - s' = s * (1 - 2 * m) by rw [key]; ring,
      show s * (1 - 2 * m) * (1 / 2) = s * (1 / 2 - m) by ring]
  calc |s| * ‖v‖ * (|1 / 2 - m| * ‖par o u v c - par o u v a‖)
      = (|s| * |1 / 2 - m|) * ‖v‖ * ‖par o u v c - par o u v a‖ := by ring
    _ = (|s - s'| * |1 / 2|) * ‖v‖ * ‖par o u v c - par o u v a‖ := by rw [this]
    _ = _ := by ring

/-- `archimedes-quadrature-of-the-parabola-5`: In triangle ZAC (ZA a diameter, CZ the tangent at C) a line parallel to AZ is cut by the curve in the ratio in which it cuts AC. -/
def c36 : Prop :=
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (a c q m : ℝ) (w Z X Q E : Pt), a ≠ c → IsTan o u v c w →
    (∃ k : ℝ, Z = par o u v a + k • v) → (∃ k : ℝ, Z = par o u v c + k • w) →
    0 < m → m < 1 → X = par o u v a + m • (par o u v c - par o u v a) →
    Q = par o u v q → (∃ k : ℝ, Q = X + k • v) → (∃ k : ℝ, E = X + k • v) →
    (∃ k : ℝ, E = par o u v c + k • w) →
    dist X Q / dist Q E = dist (par o u v a) X / dist X (par o u v c)

theorem c36_true : c36 := by
  intro o u v hc a c q m w Z X Q E hac hw _ _ hm0 hm1 hX hQ ⟨kQ, hkQ⟩ ⟨kE, hkE⟩ ⟨k, hk⟩
  subst hX hQ hkE
  obtain ⟨α, β, rfl⟩ := decomp hc w
  obtain ⟨hα, hβ⟩ := (tan_iff hc c α β).1 hw
  have iQ := ind2 hc (α := q - (a + m * (c - a))) (β := q ^ 2 - (a ^ 2 + m * (c ^ 2 - a ^ 2) + kQ))
    (by unfold par at hkQ; linear_combination (norm := module) hkQ)
  have iE := ind2 hc (α := a + m * (c - a) - (c + k * α))
    (β := a ^ 2 + m * (c ^ 2 - a ^ 2) + kE - (c ^ 2 + k * β))
    (by unfold par at hk; linear_combination (norm := module) hk)
  have hq : q = a + m * (c - a) := by linear_combination iQ.1
  have hkQv : kQ = q ^ 2 - a ^ 2 - m * (c ^ 2 - a ^ 2) := by linear_combination -iQ.2
  have hkα : k * α = a + m * (c - a) - c := by linear_combination -iE.1
  have hkEv : kE = c ^ 2 + k * β - a ^ 2 - m * (c ^ 2 - a ^ 2) := by linear_combination iE.2
  have e1 : kQ = -(m * (1 - m) * (c - a) ^ 2) := by rw [hkQv, hq]; ring
  have e2 : kE = -((1 - m) * (c - a) ^ 2) := by
    rw [hkEv, hβ, show k * (2 * c * α) = 2 * c * (k * α) by ring, hkα]; ring
  have hca : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (v_ne hc)
  have hn : ‖par o u v c - par o u v a‖ ≠ 0 := norm_ne_zero_iff.2 (par_ne hc hac)
  have hQE : kQ - kE ≠ 0 := by
    rw [e1, e2, show -(m * (1 - m) * (c - a) ^ 2) - -((1 - m) * (c - a) ^ 2) = (1 - m) ^ 2 * (c - a) ^ 2 by ring]
    exact mul_ne_zero (pow_ne_zero 2 (by first | linarith | (intro hh; linarith))) (pow_ne_zero 2 hca)
  rw [hkQ]
  have dQE : dist (par o u v a + m • (par o u v c - par o u v a) + kQ • v)
      (par o u v a + m • (par o u v c - par o u v a) + kE • v) = |kQ - kE| * ‖v‖ := by
    rw [dist_eq_norm, show par o u v a + m • (par o u v c - par o u v a) + kQ • v -
      (par o u v a + m • (par o u v c - par o u v a) + kE • v) = (kQ - kE) • v by module, norm_smul,
      Real.norm_eq_abs]
  have dXC : dist (par o u v a + m • (par o u v c - par o u v a)) (par o u v c) =
      |m - 1| * ‖par o u v c - par o u v a‖ := by
    rw [dist_eq_norm, show par o u v a + m • (par o u v c - par o u v a) - par o u v c =
      (m - 1) • (par o u v c - par o u v a) by module, norm_smul, Real.norm_eq_abs]
  rw [dist_add_v, dQE, dist_add_v, dXC, div_eq_div_iff (mul_ne_zero (abs_ne_zero.2 hQE) hv)
    (mul_ne_zero (abs_ne_zero.2 (by intro hh; linarith : m - 1 ≠ 0)) hn)]
  have key : |kQ| * |m - 1| = |kQ - kE| * |m| := by
    rw [← abs_mul, ← abs_mul]; congr 1; rw [e1, e2]; ring
  calc |kQ| * ‖v‖ * (|m - 1| * ‖par o u v c - par o u v a‖)
      = (|kQ| * |m - 1|) * ‖v‖ * ‖par o u v c - par o u v a‖ := by ring
    _ = (|kQ - kE| * |m|) * ‖v‖ * ‖par o u v c - par o u v a‖ := by rw [key]
    _ = _ := by ring

/-- `archimedes-quadrature-of-the-parabola-6`: Prop. 6 law-of-the-lever statement about a triangle hung on a horizontal beam (balance of moments). -/
def c37 : Prop :=
  ∀ (A B C D : Pt) (F : ℝ), Beam A B C → 0 < F → D 0 = B 0 → D 1 < B 1 →
    Balances F A B (convexHull ℝ {B, D, C}) → F = area (convexHull ℝ {B, D, C}) / 3

theorem c37_true : c37 := by
  intro A B C D F hb _ hD0 hD1 hbal
  obtain ⟨hB0, hB1, hC1, -, hpos⟩ := beam_facts hb
  have hcr : cr (B - D) (C - D) ≠ 0 := by
    have : cr (B - D) (C - D) = -((B 1 - D 1) * (C 0 - B 0)) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0, hC1, ← hB1]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (by first | linarith | (intro hh; linarith)) (by first | linarith | (intro hh; linarith)))
  unfold Balances at hbal
  rw [mom_sub (cpt3 _ _ _), momTri B D C hcr 0] at hbal
  set X := area (convexHull ℝ ({B, D, C} : Set Pt))
  have h0 : (F - X / 3) * (C 0 - B 0) = 0 := by linear_combination hbal - 2 * F * hB0 + (X / 3) * hD0
  have := (mul_eq_zero.1 h0).resolve_right (by first | linarith | (intro hh; linarith))
  linarith

/-- `archimedes-quadrature-of-the-parabola-6-conv`: Converse/companion of c37. -/
def c38 : Prop :=
  ∀ (A B C D : Pt) (F : ℝ), Beam A B C → 0 < F → D 0 = B 0 → D 1 < B 1 →
    area (convexHull ℝ {B, D, C}) = 3 * F → Balances F A B (convexHull ℝ {B, D, C})

theorem c38_true : c38 := by
  intro A B C D F hb _ hD0 hD1 hX
  obtain ⟨hB0, hB1, hC1, -, hpos⟩ := beam_facts hb
  have hcr : cr (B - D) (C - D) ≠ 0 := by
    have : cr (B - D) (C - D) = -((B 1 - D 1) * (C 0 - B 0)) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0, hC1, ← hB1]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (by first | linarith | (intro hh; linarith)) (by first | linarith | (intro hh; linarith)))
  unfold Balances
  rw [mom_sub (cpt3 _ _ _), momTri B D C hcr 0]
  set X := area (convexHull ℝ ({B, D, C} : Set Pt))
  linear_combination 2 * F * hB0 - F * hD0 + ((2 * B 0 - D 0 - C 0) / 3) * hX

/-- `archimedes-quadrature-of-the-parabola-6-centroid`: For a triangle BDC right-angled at B, E on segment BC with CE = 2 EB, K on line DC with KE parallel to DB: the centroid (barycentre of the region) of the triangle is the midpoint of KE. -/
def c39 : Prop :=
  ∀ (B D C E K : Pt), B ≠ D → B ≠ C → ∠ D B C = π / 2 → Wbtw ℝ B E C → dist C E = 2 * dist E B →
    (∃ t : ℝ, K = D + t • (C - D)) → (∃ k : ℝ, K - E = k • (D - B)) →
    centroid (convexHull ℝ {B, D, C}) = midpoint ℝ K E

theorem c39_true : c39 := by
  intro B D C E K hBD hBC hang hE hCE ⟨t, ht⟩ ⟨k, hk⟩
  have hin : inner ℝ (D - B) (C - B) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hang
  rw [inner2] at hin
  simp only [PiLp.sub_apply] at hin
  have hcr0 : cr (D - B) (C - B) ≠ 0 := by
    have hsq : cr (D - B) (C - B) ^ 2 = ‖D - B‖ ^ 2 * ‖C - B‖ ^ 2 := by
      rw [norm_sq2, norm_sq2]; simp only [cr, PiLp.sub_apply]
      linear_combination (-((D 0 - B 0) * (C 0 - B 0) + (D 1 - B 1) * (C 1 - B 1))) * hin
    have h1 : 0 < ‖D - B‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hBD))
    have h2 : 0 < ‖C - B‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hBC))
    intro h0; rw [h0] at hsq; nlinarith [mul_pos (pow_pos h1 2) (pow_pos h2 2)]
  have hcr : cr (B - D) (C - D) ≠ 0 := by
    have : cr (B - D) (C - D) = -cr (D - B) (C - B) := by simp only [cr, PiLp.sub_apply]; ring
    rw [this]; exact neg_ne_zero.2 hcr0
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hE
  rw [AffineMap.lineMap_apply] at hCE hk ⊢
  simp only [vsub_eq_sub, vadd_eq_add] at hCE hk ⊢
  have hnBC : ‖C - B‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hBC))
  have dCE : dist C (s • (C - B) + B) = |1 - s| * ‖C - B‖ := by
    rw [dist_eq_norm, show C - (s • (C - B) + B) = (1 - s) • (C - B) by module, norm_smul, Real.norm_eq_abs]
  have dEB : dist (s • (C - B) + B) B = |s| * ‖C - B‖ := by
    rw [dist_eq_norm, show s • (C - B) + B - B = s • (C - B) by abel, norm_smul, Real.norm_eq_abs]
  rw [dCE, dEB, abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonneg hs0] at hCE
  have hs : s = 1 / 3 := by
    have := mul_right_cancel₀ hnBC (show (1 - s) * ‖C - B‖ = (2 * s) * ‖C - B‖ by rw [hCE]; ring)
    linarith
  subst ht
  have iK := ind2 hcr0 (α := 1 - t - k) (β := t - s) (by linear_combination (norm := module) hk)
  have ht : t = 1 / 3 := by linarith [iK.2]
  subst hs ht
  set S := convexHull ℝ ({B, D, C} : Set Pt)
  have hX : 0 < area S := tri_pos B D C hcr
  have hcomp : ∀ i, (∫ x in S, x) i = ∫ x in S, x i := by
    intro i
    have hI : IntegrableOn (fun x : Pt => x) S := continuous_id.continuousOn.integrableOn_compact (cpt3 B D C)
    simpa using ((EuclideanSpace.proj i : Pt →L[ℝ] ℝ).integral_comp_comm hI).symm
  have hc : ∀ i, centroid S i = (B i + D i + C i) / 3 := by
    intro i
    simp only [centroid, PiLp.smul_apply, smul_eq_mul]
    rw [hcomp i, momTri B D C hcr i, show area (convexHull ℝ {B, D, C}) = area S from rfl]
    field_simp
  apply ext2
  · rw [hc 0, mid_eq]; simp; ring
  · rw [hc 1, mid_eq]; simp; ring

/-- `archimedes-quadrature-of-the-parabola-7`: Prop. 7 balance statement. -/
def c41 : Prop :=
  ∀ (A B C D H : Pt) (F : ℝ), Beam A B C → 0 < F → D 0 = B 0 → H 0 = B 0 → H 1 < D 1 → D 1 < B 1 →
    Balances F A B (convexHull ℝ {C, D, H}) → F = area (convexHull ℝ {C, D, H}) / 3

theorem c41_true : c41 := by
  intro A B C D H F hb _ hD0 hH0 hHD _ hbal
  obtain ⟨hB0, hB1, hC1, -, hpos⟩ := beam_facts hb
  have hcr : cr (C - D) (H - D) ≠ 0 := by
    have : cr (C - D) (H - D) = (C 0 - B 0) * (H 1 - D 1) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0, hH0]; ring
    rw [this]; exact mul_ne_zero (by first | linarith | (intro hh; linarith)) (by first | linarith | (intro hh; linarith))
  unfold Balances at hbal
  rw [mom_sub (cpt3 _ _ _), momTri C D H hcr 0] at hbal
  set X := area (convexHull ℝ ({C, D, H} : Set Pt))
  have h0 : (F - X / 3) * (C 0 - B 0) = 0 := by
    linear_combination hbal - 2 * F * hB0 + (X / 3) * hD0 + (X / 3) * hH0
  have := (mul_eq_zero.1 h0).resolve_right (by first | linarith | (intro hh; linarith))
  linarith

/-- `archimedes-quadrature-of-the-parabola-8`: Prop. 8 balance statement. -/
def c42 : Prop :=
  ∀ (A B C D E : Pt) (F K : ℝ), Beam A B C → E 1 = B 1 → B 0 < E 0 → E 0 < C 0 → D 0 = E 0 → D 1 < E 1 →
    0 < F → 0 < K → dist A B / dist B E = area (convexHull ℝ {C, D, E}) / K →
    Balances F A B (convexHull ℝ {C, D, E}) → F < area (convexHull ℝ {C, D, E}) ∧ K < F

theorem c42_true : c42 := by
  intro A B C D E F K hb hE1 hBE hEC hD0 hD1 _ hK hr hbal
  obtain ⟨hB0, hB1, hC1, hAB, hpos⟩ := beam_facts hb
  have hcr : cr (C - D) (E - D) ≠ 0 := by
    have : cr (C - D) (E - D) = (C 0 - E 0) * (E 1 - D 1) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0]; ring
    rw [this]; exact mul_ne_zero (by first | linarith | (intro hh; linarith)) (by first | linarith | (intro hh; linarith))
  have hX := tri_pos C D E hcr
  have hsl := slab (cpt3 C D E) hX (e := E 0) (c := C 0) (hull_slab (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith))
  unfold Balances at hbal
  rw [mom_sub (cpt3 _ _ _)] at hbal
  rw [hAB, dist_right hE1 hBE, div_eq_div_iff (by first | linarith | (intro hh; linarith)) hK.ne'] at hr
  set X := area (convexHull ℝ ({C, D, E} : Set Pt))
  set I := ∫ x in convexHull ℝ ({C, D, E} : Set Pt), x 0
  constructor
  · have : F * (B 0 - A 0) < X * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  · have : K * (B 0 - A 0) < F * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le

/-- `archimedes-quadrature-of-the-parabola-9`: Prop. 9 balance statement. -/
def c43 : Prop :=
  ∀ (A B C D K E : Pt) (F L : ℝ), Beam A B C → E 1 = B 1 → B 0 < E 0 → E 0 < C 0 → D 0 = E 0 → K 0 = E 0 →
    K 1 < D 1 → D 1 < E 1 → 0 < F → 0 < L → dist A B / dist B E = area (convexHull ℝ {C, D, K}) / L →
    Balances F A B (convexHull ℝ {C, D, K}) → L < F ∧ F < area (convexHull ℝ {C, D, K})

theorem c43_true : c43 := by
  intro A B C D K E F L hb hE1 hBE hEC hD0 hK0 hKD _ _ hL hr hbal
  obtain ⟨hB0, hB1, hC1, hAB, hpos⟩ := beam_facts hb
  have hcr : cr (C - D) (K - D) ≠ 0 := by
    have : cr (C - D) (K - D) = (C 0 - E 0) * (K 1 - D 1) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0, hK0]; ring
    rw [this]; exact mul_ne_zero (by first | linarith | (intro hh; linarith)) (by first | linarith | (intro hh; linarith))
  have hX := tri_pos C D K hcr
  have hsl := slab (cpt3 C D K) hX (e := E 0) (c := C 0) (hull_slab (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> linarith))
  unfold Balances at hbal
  rw [mom_sub (cpt3 _ _ _)] at hbal
  rw [hAB, dist_right hE1 hBE, div_eq_div_iff (by first | linarith | (intro hh; linarith)) hL.ne'] at hr
  set X := area (convexHull ℝ ({C, D, K} : Set Pt))
  set I := ∫ x in convexHull ℝ ({C, D, K} : Set Pt), x 0
  constructor
  · have : L * (B 0 - A 0) < F * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  · have : F * (B 0 - A 0) < X * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le

/-- `archimedes-quadrature-of-the-parabola-10`: Prop. 10 balance statement. -/
def c44 : Prop :=
  ∀ (A B C D H K : Pt) (F L : ℝ), Beam A B C → H 1 = B 1 → B 0 < H 0 → H 0 < C 0 → D 0 = B 0 → D 1 < B 1 →
    K 0 = H 0 → K 1 < H 1 → Collinear ℝ {K, D, C} → 0 < F → 0 < L →
    dist A B / dist B H = area (convexHull ℝ {B, D, H, K}) / L →
    Balances F A B (convexHull ℝ {B, D, H, K}) → F < L

theorem c44_true : c44 := by
  intro A B C D H K F L hb hH1 hBH hHC hD0 hD1 hK0 hK1 _ _ hL hr hbal
  obtain ⟨hB0, hB1, hC1, hAB, hpos⟩ := beam_facts hb
  have hcr : cr (B - D) (H - D) ≠ 0 := by
    have : cr (B - D) (H - D) = -((B 1 - D 1) * (H 0 - B 0)) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (by first | linarith | (intro hh; linarith)) (by first | linarith | (intro hh; linarith)))
  have hX := area_pos_sub (cpt4 B D H K) (convexHull_mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)) (tri_pos B D H hcr)
  have hsl := slab (cpt4 B D H K) hX (e := B 0) (c := H 0) (hull_slab (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith))
  unfold Balances at hbal
  rw [mom_sub (cpt4 _ _ _ _)] at hbal
  rw [hAB, dist_right hH1 hBH, div_eq_div_iff (by first | linarith | (intro hh; linarith)) hL.ne'] at hr
  set X := area (convexHull ℝ ({B, D, H, K} : Set Pt))
  set I := ∫ x in convexHull ℝ ({B, D, H, K} : Set Pt), x 0
  have : F * (B 0 - A 0) < L * (B 0 - A 0) := by nlinarith
  exact lt_of_mul_lt_mul_right this hpos.le

/-- `archimedes-quadrature-of-the-parabola-10-centroid`: Centroid of the triangle lies on the stated line dividing it in the stated ratio. -/
def c45 : Prop :=
  ∀ (C B D H K E N : Pt), C 1 = B 1 → H 1 = B 1 → B 0 < H 0 → H 0 < C 0 → D 0 = B 0 → D 1 < B 1 →
    K 0 = H 0 → K 1 < H 1 → Collinear ℝ {K, D, C} → Wbtw ℝ B E H →
    dist E H / dist B E = (2 * dist D B + dist K H) / (2 * dist K H + dist B D) →
    N ∈ line[ℝ, D, K] → (∃ k : ℝ, N - E = k • (D - B)) →
    centroid (convexHull ℝ {B, D, H, K}) = midpoint ℝ E N

/-- `archimedes-quadrature-of-the-parabola-11`: Prop. 11 balance statement. -/
def c46 : Prop :=
  ∀ (A B C D R K T H : Pt) (F L : ℝ), Beam A B C → H 1 = B 1 → B 0 < H 0 → H 0 < C 0 → D 0 = B 0 → R 0 = B 0 →
    D ≠ R → K 0 = H 0 → T 0 = H 0 → Collinear ℝ {C, K, D} → Collinear ℝ {C, T, R} → 0 < F → 0 < L →
    dist A B / dist B H = area (convexHull ℝ {K, D, T, R}) / L →
    Balances F A B (convexHull ℝ {K, D, T, R}) → F < L

theorem c46_true : c46 := by
  intro A B C D R K T H F L hb hH1 hBH hHC hD0 hR0 hDR hK0 hT0 _ _ _ hL hr hbal
  obtain ⟨hB0, hB1, hC1, hAB, hpos⟩ := beam_facts hb
  have hD1 : D 1 - R 1 ≠ 0 := by
    intro h; exact hDR (ext2 (by rw [hD0, hR0]) (by first | linarith | (intro hh; linarith)))
  have hcr : cr (D - R) (K - R) ≠ 0 := by
    have : cr (D - R) (K - R) = -((D 1 - R 1) * (H 0 - B 0)) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0, hR0, hK0]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero hD1 (by first | linarith | (intro hh; linarith)))
  have hX := area_pos_sub (cpt4 K D T R) (convexHull_mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)) (tri_pos D R K hcr)
  have hsl := slab (cpt4 K D T R) hX (e := B 0) (c := H 0) (hull_slab (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith))
  unfold Balances at hbal
  rw [mom_sub (cpt4 _ _ _ _)] at hbal
  rw [hAB, dist_right hH1 hBH, div_eq_div_iff (by first | linarith | (intro hh; linarith)) hL.ne'] at hr
  set X := area (convexHull ℝ ({K, D, T, R} : Set Pt))
  set I := ∫ x in convexHull ℝ ({K, D, T, R} : Set Pt), x 0
  have : F * (B 0 - A 0) < L * (B 0 - A 0) := by nlinarith
  exact lt_of_mul_lt_mul_right this hpos.le

/-- `archimedes-quadrature-of-the-parabola-12`: Prop. 12 balance statement. -/
def c47 : Prop :=
  ∀ (A B C D E K H : Pt) (F L M : ℝ), Beam A B C → E 1 = B 1 → H 1 = B 1 → B 0 < E 0 → E 0 < H 0 → H 0 < C 0 →
    D 0 = E 0 → D 1 < E 1 → K 0 = H 0 → K 1 < H 1 → Collinear ℝ {K, D, C} → 0 < F → 0 < L → 0 < M →
    dist A B / dist B H = area (convexHull ℝ {D, E, K, H}) / M →
    dist A B / dist B E = area (convexHull ℝ {D, E, K, H}) / L →
    Balances F A B (convexHull ℝ {D, E, K, H}) → L < F ∧ F < M

theorem c47_true : c47 := by
  intro A B C D E K H F L M hb hE1 hH1 hBE hEH hHC hD0 hD1 hK0 hK1 _ _ hL hM hrM hrL hbal
  obtain ⟨hB0, hB1, hC1, hAB, hpos⟩ := beam_facts hb
  have hcr : cr (D - E) (H - E) ≠ 0 := by
    have : cr (D - E) (H - E) = -((D 1 - E 1) * (H 0 - E 0)) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0, hH1, ← hE1]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero (by first | linarith | (intro hh; linarith)) (by first | linarith | (intro hh; linarith)))
  have hX := area_pos_sub (cpt4 D E K H) (convexHull_mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)) (tri_pos D E H hcr)
  have hsl := slab (cpt4 D E K H) hX (e := E 0) (c := H 0) (hull_slab (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith))
  unfold Balances at hbal
  rw [mom_sub (cpt4 _ _ _ _)] at hbal
  rw [hAB, dist_right hH1 (by first | linarith | (intro hh; linarith)), div_eq_div_iff (by first | linarith | (intro hh; linarith)) hM.ne'] at hrM
  rw [hAB, dist_right hE1 hBE, div_eq_div_iff (by first | linarith | (intro hh; linarith)) hL.ne'] at hrL
  set X := area (convexHull ℝ ({D, E, K, H} : Set Pt))
  set I := ∫ x in convexHull ℝ ({D, E, K, H} : Set Pt), x 0
  constructor
  · have : L * (B 0 - A 0) < F * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  · have : F * (B 0 - A 0) < M * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le

/-- `archimedes-quadrature-of-the-parabola-13`: Prop. 13 balance statement. -/
def c48 : Prop :=
  ∀ (A B C D T K R E H : Pt) (F L M : ℝ), Beam A B C → E 1 = B 1 → H 1 = B 1 → B 0 < E 0 → E 0 < H 0 →
    H 0 < C 0 → D 0 = E 0 → T 0 = E 0 → D ≠ T → K 0 = H 0 → R 0 = H 0 → Collinear ℝ {C, K, D} →
    Collinear ℝ {C, T, R} → 0 < F → 0 < L → 0 < M →
    dist A B / dist B E = area (convexHull ℝ {K, D, T, R}) / L →
    dist A B / dist B H = area (convexHull ℝ {K, D, T, R}) / M →
    Balances F A B (convexHull ℝ {K, D, T, R}) → L < F ∧ F < M

theorem c48_true : c48 := by
  intro A B C D T K R E H F L M hb hE1 hH1 hBE hEH hHC hD0 hT0 hDT hK0 hR0 _ _ _ hL hM hrL hrM hbal
  obtain ⟨hB0, hB1, hC1, hAB, hpos⟩ := beam_facts hb
  have hD1 : D 1 - T 1 ≠ 0 := by
    intro h; exact hDT (ext2 (by rw [hD0, hT0]) (by first | linarith | (intro hh; linarith)))
  have hcr : cr (D - T) (K - T) ≠ 0 := by
    have : cr (D - T) (K - T) = -((D 1 - T 1) * (H 0 - E 0)) := by
      simp only [cr, PiLp.sub_apply]; rw [hD0, hT0, hK0]; ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero hD1 (by first | linarith | (intro hh; linarith)))
  have hX := area_pos_sub (cpt4 K D T R) (convexHull_mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)) (tri_pos D T K hcr)
  have hsl := slab (cpt4 K D T R) hX (e := E 0) (c := H 0) (hull_slab (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith))
  unfold Balances at hbal
  rw [mom_sub (cpt4 _ _ _ _)] at hbal
  rw [hAB, dist_right hH1 (by first | linarith | (intro hh; linarith)), div_eq_div_iff (by first | linarith | (intro hh; linarith)) hM.ne'] at hrM
  rw [hAB, dist_right hE1 hBE, div_eq_div_iff (by first | linarith | (intro hh; linarith)) hL.ne'] at hrL
  set X := area (convexHull ℝ ({K, D, T, R} : Set Pt))
  set I := ∫ x in convexHull ℝ ({K, D, T, R} : Set Pt), x 0
  constructor
  · have : L * (B 0 - A 0) < F * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le
  · have : F * (B 0 - A 0) < M * (B 0 - A 0) := by nlinarith
    exact lt_of_mul_lt_mul_right this hpos.le

/-- `archimedes-quadrature-of-the-parabola-14`: For BC perpendicular to the diameter and n >= 2 equal parts, triangle BDC < 3 x circumscribed trapezia-and-triangle and > 3 x inscribed ones. -/
def c49 : Prop :=
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (b c : ℝ) (n : ℕ), b ≠ c → 2 ≤ n →
    inner ℝ (par o u v c - par o u v b) v = 0 →
    ∀ (w D Ξ : Pt) (E Q K R : ℕ → Pt), IsTan o u v c w →
    (∃ k : ℝ, D = par o u v b + k • v) → (∃ k : ℝ, D = par o u v c + k • w) →
    Strips o u v b c n w E Q K R Ξ →
    area (convexHull ℝ {par o u v b, D, par o u v c}) < 3 * outerA E Q K Ξ (par o u v c) n ∧
      3 * innerA E Q R (par o u v c) n < area (convexHull ℝ {par o u v b, D, par o u v c})

/-- `archimedes-quadrature-of-the-parabola-15`: (i) If chord BC of a parabola is not perpendicular to the diameter, the diameter-direction ray from B or the one from C, on the segment's side, makes an obtuse angle with BC; and (ii) with the obtuse one at B and the Prop. 14 construction, triangle BDC < 3 x circumscribed figure and > 3 x inscribed figure. -/
def c50 : Prop :=
  (∀ (o u v : Pt), cr u v ≠ 0 → ∀ b c : ℝ, b ≠ c → inner ℝ (par o u v c - par o u v b) v ≠ 0 →
    π / 2 < ∠ (par o u v b - v) (par o u v b) (par o u v c) ∨
      π / 2 < ∠ (par o u v c - v) (par o u v c) (par o u v b)) ∧
  ∀ (o u v : Pt), cr u v ≠ 0 → ∀ (b c : ℝ) (n : ℕ), b ≠ c → 2 ≤ n →
    inner ℝ (par o u v c - par o u v b) v ≠ 0 →
    ∀ (w D Ξ : Pt) (E Q K R : ℕ → Pt), IsTan o u v c w →
    (∃ k : ℝ, D = par o u v b + k • v) → (∃ k : ℝ, D = par o u v c + k • w) →
    π / 2 < ∠ D (par o u v b) (par o u v c) →
    Strips o u v b c n w E Q K R Ξ →
    area (convexHull ℝ {par o u v b, D, par o u v c}) < 3 * outerA E Q K Ξ (par o u v c) n ∧
      3 * innerA E Q R (par o u v c) n < area (convexHull ℝ {par o u v b, D, par o u v c})

end OldestOpen.Listed.r3u14
