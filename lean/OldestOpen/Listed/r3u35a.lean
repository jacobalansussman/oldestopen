import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Unit r3u35, half a: Heron, *Mechanica* II.8-41 and *Metrica* I (preface, I.4)

Conventions (not fixed by the rules):
* The plane is `Pt` (`OldestOpen.Euclid.Basic`), area is `area` (Lebesgue measure).
* Statements about real machines (levers, pulleys, screws, falling bodies) are claims about the physical world and
  get no Lean. The centre-of-gravity propositions (II.35-41) are stated by their mathematics:
  - the centre of gravity of a uniform plane figure `S` is its barycentre `Ha.bary S = (area S)⁻¹ • ∫_S x`;
  - weights `w_i` hung at points `P_i` "balance at" (have their common centre of gravity at) `X` when the moments
    vanish: `Σ w_i • (P_i - X) = 0`;
  - loads `r_i` carried by supports under points `P_i` take up a weight `W` acting at `X` when forces and moments
    agree: `Σ r_i = W` and `Σ r_i • P_i = W • X`.
* "Divide `PQ` at `X` so that `QX : XP = a : b`" is `X ∈ segment P Q` with `dist Q X * b = dist X P * a`.
* A quadrilateral `αβγδ` with its diagonal `βδ` drawn is given by `β ≠ δ` with `α`, `γ` strictly on opposite sides
  of the line `βδ`; its region is the union of the triangles `αβδ`, `βδγ`. A polygon is a rectilineal figure
  (`BookI.RectilinealFigure`, a finite union of non-degenerate triangles).
-/

namespace OldestOpen.Listed.r3u35

open OldestOpen.Euclid MeasureTheory Real EuclideanGeometry

namespace Ha

open BookI.Prop39to42Aux (aff aff_apply tri_eq T0 e₀ e₁ lin lin_apply det_lin)
open BookI.Prop43to46Aux (ext2)

/-- The 2×2 determinant of two vectors. -/
def cr (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

lemma cr_eq (u v : Pt) : BookI.Prop39to42Aux.cross u v = cr u v := rfl

/-- Centre of gravity (barycentre) of a uniform plane figure. -/
noncomputable def bary (S : Set Pt) : Pt := (area S)⁻¹ • ∫ x in S, x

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

lemma mid2 (x y : Pt) : midpoint ℝ x y = (1 / 2 : ℝ) • (x + y) := by
  rw [midpoint_eq_smul_add]; simp only [invOf_eq_inv]; norm_num

lemma cpt3 (p q r : Pt) : IsCompact (convexHull ℝ ({p, q, r} : Set Pt)) :=
  (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)

lemma intOn {K : Set Pt} (hK : IsCompact K) (f : Pt → ℝ) (hf : Continuous f) : IntegrableOn f K :=
  hf.continuousOn.integrableOn_compact hK

lemma constInt {K : Set Pt} (hK : IsCompact K) (k : ℝ) : ∫ x in K, k = k * area K := by
  rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl

lemma tri_pos (p q r : Pt) (h : cr (p - q) (r - q) ≠ 0) : 0 < area (convexHull ℝ {p, q, r}) := by
  rw [BookI.Prop39to42Aux.area_tri, cr_eq]
  exact mul_pos (abs_pos.2 h) BookI.Prop39to42Aux.area_T0_pos

lemma area_pos_sub {S T : Set Pt} (hT : IsCompact T) (hST : S ⊆ T) (hS : 0 < area S) : 0 < area T := by
  unfold area at *
  exact lt_of_lt_of_le hS (ENNReal.toReal_mono hT.measure_lt_top.ne (measure_mono hST))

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

lemma cr_of_ai {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : cr (A - B) (C - B) ≠ 0 :=
  BookI.Prop39to42Aux.cross_ne_zero_of_ai h

/-- The barycentre of a triangle is the mean of its vertices. -/
lemma bary_tri {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    bary (convexHull ℝ {A, B, C}) = (1 / 3 : ℝ) • (A + B + C) := by
  have hcr := cr_of_ai h
  have hX : 0 < area (convexHull ℝ ({A, B, C} : Set Pt)) := tri_pos A B C hcr
  have hcomp : ∀ i, (∫ x in convexHull ℝ ({A, B, C} : Set Pt), x) i =
      ∫ x in convexHull ℝ ({A, B, C} : Set Pt), x i := by
    intro i
    have hI : IntegrableOn (fun x : Pt => x) (convexHull ℝ ({A, B, C} : Set Pt)) :=
      continuous_id.continuousOn.integrableOn_compact (cpt3 A B C)
    simpa using ((EuclideanSpace.proj i : Pt →L[ℝ] ℝ).integral_comp_comm hI).symm
  apply ext2 <;>
  · simp only [bary, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
    rw [hcomp, momTri A B C hcr]
    field_simp

/-- Dividing `PQ` at `X` inversely as the weights `a` at `P` and `b` at `Q` makes their moments about `X`
cancel. -/
lemma lev {p q x : Pt} {a b : ℝ} (hx : x ∈ segment ℝ p q) (h : dist q x * b = dist x p * a) :
    a • (p - x) + b • (q - x) = 0 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  obtain rfl : s = 1 - t := by linarith
  have dq : dist q ((1 - t) • p + t • q) = (1 - t) * ‖q - p‖ := by
    rw [dist_eq_norm, show q - ((1 - t) • p + t • q) = (1 - t) • (q - p) by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hs]
  have dp : dist ((1 - t) • p + t • q) p = t * ‖q - p‖ := by
    rw [dist_eq_norm, show (1 - t) • p + t • q - p = t • (q - p) by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht]
  rw [dq, dp] at h
  rw [show a • (p - ((1 - t) • p + t • q)) + b • (q - ((1 - t) • p + t • q)) =
      (b * (1 - t) - a * t) • (q - p) by module]
  by_cases hpq : q - p = 0
  · rw [hpq, smul_zero]
  · have hn : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.2 hpq
    have : b * (1 - t) - a * t = 0 := by
      apply mul_right_cancel₀ hn; linear_combination h
    rw [this, zero_smul]

lemma lev_eq {p q x : Pt} {a b : ℝ} (hab : a + b ≠ 0) (hx : x ∈ segment ℝ p q)
    (h : dist q x * b = dist x p * a) : x = (a + b)⁻¹ • (a • p + b • q) := by
  have e := lev hx h
  have : a • p + b • q = (a + b) • x := by linear_combination (norm := module) e
  rw [this, smul_smul, inv_mul_cancel₀ hab, one_smul]

lemma uniq3 {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) {a b c : ℝ} (hs : a + b + c = 0)
    (hv : a • A + b • B + c • C = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hcr := cr_of_ai h
  have hb : b = -a - c := by linarith
  subst hb
  have e : a • (A - B) + c • (C - B) = 0 := by linear_combination (norm := module) hv
  have := ind2 hcr e
  refine ⟨this.1, ?_, this.2⟩
  linarith [this.1, this.2]

lemma bary_union {S T : Set Pt} (hS : IsCompact S) (hT : IsCompact T) (hS0 : 0 < area S)
    (hT0 : 0 < area T) (h0 : volume (S ∩ T) = 0) :
    bary (S ∪ T) = (area S + area T)⁻¹ • (area S • bary S + area T • bary T) := by
  have hTm : NullMeasurableSet T volume := hT.isClosed.measurableSet.nullMeasurableSet
  have hint : ∫ x in S ∪ T, x = (∫ x in S, x) + ∫ x in T, x :=
    setIntegral_union₀ h0 hTm (continuous_id.continuousOn.integrableOn_compact hS)
      (continuous_id.continuousOn.integrableOn_compact hT)
  have harea : area (S ∪ T) = area S + area T := by
    have := measure_union_add_inter₀ (μ := volume) S hTm
    rw [h0, add_zero] at this
    unfold area; rw [this, ENNReal.toReal_add hS.measure_lt_top.ne hT.measure_lt_top.ne]
  simp only [bary]
  rw [hint, harea, smul_smul, smul_smul, mul_inv_cancel₀ hS0.ne', mul_inv_cancel₀ hT0.ne', one_smul,
    one_smul]

lemma opp_cross {A D B C : Pt} (hBC : B ≠ C) (h : line[ℝ, B, C].SOppSide A D) :
    cr (A - B) (C - B) * cr (D - B) (C - B) < 0 := by
  rw [AffineSubspace.sOppSide_iff_exists_left (left_mem_affineSpan_pair ℝ B C)] at h
  obtain ⟨hA, hD, p₂, hp₂, hray⟩ := h
  have hd : cr (D - B) (C - B) ≠ 0 := fun e => hD ((BookI.Prop39to42Aux.mem_line_iff hBC).mpr e)
  have hp := (BookI.Prop39to42Aux.mem_line_iff hBC).mp hp₂
  have hA0 : A -ᵥ B ≠ 0 := by
    intro h0; rw [vsub_eq_zero_iff_eq] at h0; subst h0; exact hA (left_mem_affineSpan_pair ℝ _ _)
  have hD0 : p₂ -ᵥ D ≠ 0 := by
    intro h0; rw [vsub_eq_zero_iff_eq] at h0; subst h0; exact hD hp₂
  obtain ⟨r₁, r₂, h1, h2, heq⟩ := hray.exists_pos hA0 hD0
  have e0 := congrArg (fun w : Pt => w 0) heq
  have e1 := congrArg (fun w : Pt => w 1) heq
  simp only [vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
  have key : r₁ * cr (A - B) (C - B) = -(r₂ * cr (D - B) (C - B)) := by
    simp only [cr, BookI.Prop39to42Aux.cross, PiLp.sub_apply] at hp ⊢
    linear_combination (C 1 - B 1) * e0 - (C 0 - B 0) * e1 + r₂ * hp
  have hdd : 0 < cr (D - B) (C - B) * cr (D - B) (C - B) := mul_self_pos.mpr hd
  have h5 : r₁ * (cr (A - B) (C - B) * cr (D - B) (C - B)) < 0 := by
    rw [← mul_assoc, key]; nlinarith [mul_pos h2 hdd]
  by_contra hc
  push Not at hc
  have := mul_nonneg h1.le hc
  linarith

lemma half {B D : Pt} (k : ℝ) {s : Set Pt} (h : ∀ x ∈ s, 0 ≤ k * cr (x - B) (D - B)) :
    ∀ x ∈ convexHull ℝ s, 0 ≤ k * cr (x - B) (D - B) := by
  have : convexHull ℝ s ⊆ {x : Pt | 0 ≤ k * cr (x - B) (D - B)} := by
    refine convexHull_min (fun x hx => h x hx) ?_
    intro y hy z hz a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    simp only [Set.mem_setOf_eq] at hy hz ⊢
    have e : k * cr (a • y + (1 - a) • z - B) (D - B) =
        a * (k * cr (y - B) (D - B)) + (1 - a) * (k * cr (z - B) (D - B)) := by
      simp only [cr, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]; exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
  exact fun x hx => this hx

lemma quad_null {A B C D : Pt} (hBD : B ≠ D) (h : line[ℝ, B, D].SOppSide A C) :
    volume (convexHull ℝ {A, B, D} ∩ convexHull ℝ {B, D, C}) = 0 := by
  have hs := opp_cross hBD h
  have zB : cr (B - B) (D - B) = 0 := by simp only [cr, PiLp.sub_apply]; ring
  have zD : cr (D - B) (D - B) = 0 := by simp only [cr, PiLp.sub_apply]; ring
  have h1 := half (B := B) (D := D) (cr (A - B) (D - B)) (s := {A, B, D}) (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e <;> rw [e]
    · exact mul_self_nonneg _
    · rw [zB, mul_zero]
    · rw [zD, mul_zero])
  have h2 := half (B := B) (D := D) (cr (C - B) (D - B)) (s := {B, D, C}) (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with e | e | e <;> rw [e]
    · rw [zB, mul_zero]
    · rw [zD, mul_zero]
    · exact mul_self_nonneg _)
  have hsub : convexHull ℝ {A, B, D} ∩ convexHull ℝ {B, D, C} ⊆ (line[ℝ, B, D] : Set Pt) := by
    rintro x ⟨hx1, hx2⟩
    have a1 := h1 x hx1
    have a2 := h2 x hx2
    show x ∈ line[ℝ, B, D]
    rw [BookI.Prop39to42Aux.mem_line_iff hBD]
    show cr (x - B) (D - B) = 0
    by_contra hne
    have hq : 0 < cr (x - B) (D - B) * cr (x - B) (D - B) := mul_self_pos.mpr hne
    nlinarith [mul_nonneg a1 a2, mul_neg_of_neg_of_pos hs hq]
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace _ _
    (fun ht => h.2.1 (by rw [ht]; exact AffineSubspace.mem_top ℝ Pt A)))

lemma rf_cpt {X : Set Pt} (h : BookI.RectilinealFigure X) : IsCompact X := by
  obtain ⟨L, -, -, rfl⟩ := h
  exact (List.finite_toSet L).isCompact_biUnion (fun t _ => cpt3 _ _ _)

lemma rf_pos {X : Set Pt} (h : BookI.RectilinealFigure X) : 0 < area X := by
  have hc := rf_cpt h
  obtain ⟨L, hL, hai, rfl⟩ := h
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil L hL
  exact area_pos_sub hc (fun y hy => Set.mem_iUnion₂.2 ⟨t, ht, hy⟩) (tri_pos _ _ _ (cr_of_ai (hai t ht)))

end Ha

/-! ### Statements -/

/-- `hero-mechanica-ii-35` (Mechanica II.35): "First we will show how to find the centre of gravity of a triangle of
uniform thickness and weight. Let the triangle be αβγ; bisect βγ at δ and join αδ ... bisect αγ at ε and join βε
... the common point of intersection, ξ, is the centre of this weight ... αξ is double ξδ ... βξ is double ξε."
The median `AD` halves the triangle (asserted: "because the two triangles αβδ and αδγ are equal", R10), and the
barycentre `G` of every triangle `ABC` is a common point of the medians `AD`, `BE` (`D`, `E` the midpoints of `BC`,
`CA`), with `AG = 2 GD` and `BG = 2 GE`. -/
def c16 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    area (convexHull ℝ {A, B, midpoint ℝ B C}) = area (convexHull ℝ {A, midpoint ℝ B C, C}) ∧
    ∃ G : Pt, G ∈ line[ℝ, A, midpoint ℝ B C] ∧ G ∈ line[ℝ, B, midpoint ℝ A C] ∧
      Ha.bary (convexHull ℝ {A, B, C}) = G ∧ dist A G = 2 * dist G (midpoint ℝ B C) ∧
      dist B G = 2 * dist G (midpoint ℝ A C)

theorem c16_true : c16 := by
  intro A B C h
  have s1 : (1 / 3 : ℝ) • (A + B + C) ∈ segment ℝ A (midpoint ℝ B C) :=
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by rw [Ha.mid2]; module⟩
  have s2 : (1 / 3 : ℝ) • (A + B + C) ∈ segment ℝ B (midpoint ℝ A C) :=
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by rw [Ha.mid2]; module⟩
  refine ⟨?_, _, (mem_segment_iff_wbtw.1 s1).mem_affineSpan, (mem_segment_iff_wbtw.1 s2).mem_affineSpan,
    Ha.bary_tri h, ?_, ?_⟩
  · rw [BookI.Prop39to42Aux.area_tri, BookI.Prop39to42Aux.area_tri, Ha.mid2]
    congr 2
    simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  · rw [dist_eq_norm, dist_eq_norm, show A - (1 / 3 : ℝ) • (A + B + C) =
      (2 : ℝ) • ((1 / 3 : ℝ) • (A + B + C) - midpoint ℝ B C) by rw [Ha.mid2]; module, norm_smul]
    norm_num
  · rw [dist_eq_norm, dist_eq_norm, show B - (1 / 3 : ℝ) • (A + B + C) =
      (2 : ℝ) • ((1 / 3 : ℝ) • (A + B + C) - midpoint ℝ A C) by rw [Ha.mid2]; module, norm_smul]
    norm_num

/-- `hero-mechanica-ii-36` (Mechanica II.36): "Let the given quadrilateral be αβγδ. Draw βδ and bisect it at ε, join
αε and γε and divide them at ξ, η so that αξ is double ξε and γη double ηε; then the centre of gravity of the
triangle αβδ is at ξ and that of the triangle βδγ at η ... if we divide ξη at θ so that ηθ is to ξθ as the weight of
the triangle αβδ to the weight of the triangle βδγ, the point θ is the centre of gravity of this quadrilateral." -/
def c17 : Prop :=
  ∀ α β γ δ ε ξ η θ : Pt, β ≠ δ → line[ℝ, β, δ].SOppSide α γ → ε = midpoint ℝ β δ →
    ξ ∈ segment ℝ α ε → dist α ξ = 2 * dist ξ ε → η ∈ segment ℝ γ ε → dist γ η = 2 * dist η ε →
    θ ∈ segment ℝ ξ η →
    dist η θ * area (convexHull ℝ {β, δ, γ}) = dist θ ξ * area (convexHull ℝ {α, β, δ}) →
    Ha.bary (convexHull ℝ {α, β, δ}) = ξ ∧ Ha.bary (convexHull ℝ {β, δ, γ}) = η ∧
      Ha.bary (convexHull ℝ {α, β, δ} ∪ convexHull ℝ {β, δ, γ}) = θ

theorem c17_true : c17 := by
  intro α β γ δ ε ξ η θ hβδ hopp hε hξ hξd hη hηd hθ hθd
  have hs := Ha.opp_cross hβδ hopp
  have h1 : Ha.cr (α - β) (δ - β) ≠ 0 := fun e => by rw [e, zero_mul] at hs; exact lt_irrefl _ hs
  have h2 : Ha.cr (γ - β) (δ - β) ≠ 0 := fun e => by rw [e, mul_zero] at hs; exact lt_irrefl _ hs
  have h2' : Ha.cr (β - δ) (γ - δ) ≠ 0 := by
    rwa [show Ha.cr (β - δ) (γ - δ) = Ha.cr (γ - β) (δ - β) by simp only [Ha.cr, PiLp.sub_apply]; ring]
  have ai1 : AffineIndependent ℝ ![α, β, δ] := BookI.Prop39to42Aux.ai_of_cross_ne_zero h1
  have ai2 : AffineIndependent ℝ ![β, δ, γ] := BookI.Prop39to42Aux.ai_of_cross_ne_zero h2'
  have eξ : ξ = Ha.bary (convexHull ℝ {α, β, δ}) := by
    rw [Ha.bary_tri ai1, Ha.lev_eq (a := 1) (b := 2) (by norm_num) hξ
      (by rw [dist_comm ε ξ, dist_comm ξ α, hξd]; ring), hε, Ha.mid2]
    module
  have eη : η = Ha.bary (convexHull ℝ {β, δ, γ}) := by
    rw [Ha.bary_tri ai2, Ha.lev_eq (a := 1) (b := 2) (by norm_num) hη
      (by rw [dist_comm ε η, dist_comm η γ, hηd]; ring), hε, Ha.mid2]
    module
  have a1 := Ha.tri_pos _ _ _ h1
  have a2 := Ha.tri_pos _ _ _ h2'
  have eθ := Ha.lev_eq (add_pos a1 a2).ne' hθ hθd
  refine ⟨eξ.symm, eη.symm, ?_⟩
  rw [Ha.bary_union (Ha.cpt3 α β δ) (Ha.cpt3 β δ γ) a1 a2 (Ha.quad_null hβδ hopp), eθ, eξ, eη]

/-- `hero-mechanica-ii-37` (Mechanica II.37): "We will show the same for the pentagon αβγδε. Draw βε and find the
centre of gravity of the triangle αβε, ζ, and that of the quadrilateral βγδε, η; join ζη and divide it at θ so that
ηθ is to θζ as the weight of the triangle αβε to the weight of the quadrilateral βγδε; then θ is the centre of
gravity of the figure αβγδε. In the same way we must think of it for all polygons." (General case: a polygon cut
into two polygons.) -/
def c18 : Prop :=
  ∀ (P₁ P₂ : Set Pt) (ζ η θ : Pt), BookI.RectilinealFigure P₁ → BookI.RectilinealFigure P₂ →
    area (P₁ ∩ P₂) = 0 → Ha.bary P₁ = ζ → Ha.bary P₂ = η → θ ∈ segment ℝ ζ η →
    dist η θ * area P₂ = dist θ ζ * area P₁ → Ha.bary (P₁ ∪ P₂) = θ

theorem c18_true : c18 := by
  intro P₁ P₂ ζ η θ h1 h2 h0 hζ hη hθ hθd
  have c1 := Ha.rf_cpt h1
  have c2 := Ha.rf_cpt h2
  have a1 := Ha.rf_pos h1
  have a2 := Ha.rf_pos h2
  have hv : volume (P₁ ∩ P₂) = 0 := by
    have hfin : volume (P₁ ∩ P₂) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt c1.measure_lt_top).ne
    unfold area at h0
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with e | e
    · exact e
    · exact absurd e hfin
  rw [Ha.bary_union c1 c2 a1 a2 hv, Ha.lev_eq (add_pos a1 a2).ne' hθ hθd, hζ, hη]

/-- `hero-mechanica-ii-38` (Mechanica II.38): "If αβγ is a triangle of uniform thickness and weight and supports of
equal height are under the points α, β, γ, we will show how to find the amount of the weight that each of them
carries ... the loads at α, β, γ are equal, and so the supports carry equal weights."
The barycentre of the triangle lies on the median `αδ` with `αε = 2 εδ` (asserted: "so the point ε is the point
of the whole weight", R10); and for a triangle of weight `W` acting at its barycentre, any (nonnegative) loads at the
vertices that take it up are equal. -/
def c19 : Prop :=
  ∀ α β γ : Pt, AffineIndependent ℝ ![α, β, γ] →
    (Wbtw ℝ α (Ha.bary (convexHull ℝ {α, β, γ})) (midpoint ℝ β γ) ∧
      dist α (Ha.bary (convexHull ℝ {α, β, γ})) = 2 * dist (Ha.bary (convexHull ℝ {α, β, γ})) (midpoint ℝ β γ)) ∧
    ∀ W rα rβ rγ : ℝ, 0 < W → 0 ≤ rα → 0 ≤ rβ → 0 ≤ rγ →
      rα + rβ + rγ = W → rα • α + rβ • β + rγ • γ = W • Ha.bary (convexHull ℝ {α, β, γ}) →
      rα = rβ ∧ rβ = rγ

theorem c19_true : c19 := by
  intro α β γ h
  refine ⟨?_, fun W rα rβ rγ _ _ _ _ hs hm => ?_⟩
  · rw [Ha.bary_tri h]
    have s1 : (1 / 3 : ℝ) • (α + β + γ) ∈ segment ℝ α (midpoint ℝ β γ) :=
      ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by rw [Ha.mid2]; module⟩
    refine ⟨mem_segment_iff_wbtw.1 s1, ?_⟩
    rw [dist_eq_norm, dist_eq_norm, show α - (1 / 3 : ℝ) • (α + β + γ) =
      (2 : ℝ) • ((1 / 3 : ℝ) • (α + β + γ) - midpoint ℝ β γ) by rw [Ha.mid2]; module, norm_smul]
    norm_num
  · rw [Ha.bary_tri h] at hm
    obtain ⟨e1, e2, e3⟩ := Ha.uniq3 h (a := rα - W / 3) (b := rβ - W / 3) (c := rγ - W / 3) (by linarith)
      (by linear_combination (norm := module) hm)
    constructor <;> linarith

/-- `hero-mechanica-ii-39` (Mechanica II.39): "Let the triangle αβγ ... rest on supports of equal height, and let some
weight be laid or hung at the point ε, in any position whatever; we will find how much of the weight ε each support
carries. Draw αε and produce it to δ; divide the weight at ε so that ... the load at δ is to the load at α as αε to
εδ. Divide further the weight at δ so that ... the weight at γ is to the weight at β as βδ to γδ. The weight at δ is
determined; so the two weights γ, β are determined; and the weight at α is determined too; so the weights resting on
the supports are determined." -/
def c20 : Prop :=
  ∀ (α β γ δ ε : Pt) (W rα rβ rγ rδ : ℝ), AffineIndependent ℝ ![α, β, γ] → 0 < W →
    δ ∈ segment ℝ β γ → ε ∈ segment ℝ α δ →
    rα + rδ = W → rδ * dist ε δ = rα * dist α ε →
    rβ + rγ = rδ → rγ * dist γ δ = rβ * dist β δ →
    (rα + rβ + rγ = W ∧ rα • α + rβ • β + rγ • γ = W • ε) ∧
      ∀ sα sβ sγ : ℝ, sα + sβ + sγ = W → sα • α + sβ • β + sγ • γ = W • ε →
        sα = rα ∧ sβ = rβ ∧ sγ = rγ

theorem c20_true : c20 := by
  intro α β γ δ ε W rα rβ rγ rδ h _ hδ hε hW hαd hδs hγd
  have e1 := Ha.lev (a := rα) (b := rδ) hε (by rw [dist_comm δ ε, dist_comm ε α]; linear_combination hαd)
  have e2 := Ha.lev (a := rβ) (b := rγ) hδ (by rw [dist_comm δ β]; linear_combination hγd)
  subst hW
  subst hδs
  have hm : rα • α + rβ • β + rγ • γ = (rα + (rβ + rγ)) • ε := by
    linear_combination (norm := module) e1 + e2
  refine ⟨⟨by ring, hm⟩, fun sα sβ sγ hs hsm => ?_⟩
  obtain ⟨k1, k2, k3⟩ := Ha.uniq3 h (a := sα - rα) (b := sβ - rβ) (c := sγ - rγ) (by linarith)
    (by linear_combination (norm := module) hsm - hm)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `hero-mechanica-ii-40` (Mechanica II.40): "If a triangle αβγ is given and known weights hang at the points
α, β, γ, we will find inside the triangle a point such that the triangle, hung from it, is in equilibrium. Divide αβ
at δ so that βδ is to αδ as the weight at α to the weight at β; then δ is the point of the total weight of the two
loads. Join δγ and divide it at ε so that γε is to εδ as the weight of δ to the weight of γ; then ε is the point of
the total weight of all, and so the point of suspension." -/
def c21 : Prop :=
  ∀ (α β γ δ ε : Pt) (wα wβ wγ : ℝ), AffineIndependent ℝ ![α, β, γ] → 0 < wα → 0 < wβ → 0 < wγ →
    δ ∈ segment ℝ α β → dist β δ * wβ = dist δ α * wα →
    ε ∈ segment ℝ δ γ → dist γ ε * wγ = dist ε δ * (wα + wβ) →
    wα • (α - δ) + wβ • (β - δ) = 0 ∧ wα • (α - ε) + wβ • (β - ε) + wγ • (γ - ε) = 0 ∧
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ ε = a • α + b • β + c • γ

theorem c21_true : c21 := by
  intro α β γ δ ε wα wβ wγ _ ha hb hc hδ hδd hε hεd
  have e1 := Ha.lev hδ hδd
  have e2 := Ha.lev hε hεd
  have hm : wα • (α - ε) + wβ • (β - ε) + wγ • (γ - ε) = 0 := by
    linear_combination (norm := module) e1 + e2
  have hS : 0 < wα + wβ + wγ := by linarith
  refine ⟨e1, hm, wα / (wα + wβ + wγ), wβ / (wα + wβ + wγ), wγ / (wα + wβ + wγ), div_pos ha hS,
    div_pos hb hS, div_pos hc hS, by field_simp, ?_⟩
  have hsum : (wα + wβ + wγ) • ε = wα • α + wβ • β + wγ • γ := by
    linear_combination (norm := module) -hm
  calc ε = (wα + wβ + wγ)⁻¹ • ((wα + wβ + wγ) • ε) := by
        rw [smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
    _ = (wα + wβ + wγ)⁻¹ • (wα • α + wβ • β + wγ • γ) := by rw [hsum]
    _ = _ := by module

/-- `hero-mechanica-ii-41` (Mechanica II.41): "We will show the same for a polygon. Let αβγδε be a polygon. Hang
known weights at the points α, β, γ, δ, ε and divide αβ at ζ so that βζ is to ζα as the weight α to the weight β;
then ζ is the centre of gravity of the two weights at α and β. Divide also δε at η so that δη is to ηε as the load ε
to the load δ; then η is the point of the total weight of the two points ε, δ. Draw ζη and divide it at θ so that
(α + β) is to (δ + ε) as ηθ to θζ; then θ is the point of the total weight of αβδε. Join γθ and divide it at κ so
that γκ is to κθ as the total weight of αβδε to the weight of γ; then κ is the point of the weight composed of all." -/
def c22 : Prop :=
  ∀ (α β γ δ ε ζ η θ κ : Pt) (wα wβ wγ wδ wε : ℝ), 0 < wα → 0 < wβ → 0 < wγ → 0 < wδ → 0 < wε →
    ζ ∈ segment ℝ α β → dist β ζ * wβ = dist ζ α * wα →
    η ∈ segment ℝ δ ε → dist δ η * wδ = dist η ε * wε →
    θ ∈ segment ℝ ζ η → dist η θ * (wδ + wε) = dist θ ζ * (wα + wβ) →
    κ ∈ segment ℝ γ θ → dist γ κ * wγ = dist κ θ * (wα + wβ + wδ + wε) →
    wα • (α - ζ) + wβ • (β - ζ) = 0 ∧ wδ • (δ - η) + wε • (ε - η) = 0 ∧
      wα • (α - θ) + wβ • (β - θ) + wδ • (δ - θ) + wε • (ε - θ) = 0 ∧
      wα • (α - κ) + wβ • (β - κ) + wγ • (γ - κ) + wδ • (δ - κ) + wε • (ε - κ) = 0

theorem c22_true : c22 := by
  intro α β γ δ ε ζ η θ κ wα wβ wγ wδ wε _ _ _ _ _ hζ hζd hη hηd hθ hθd hκ hκd
  have e1 := Ha.lev hζ hζd
  have e2 := Ha.lev (a := wδ) (b := wε) hη (by rw [dist_comm ε η, dist_comm η δ]; linear_combination -hηd)
  have e3 := Ha.lev hθ hθd
  have e4 := Ha.lev (p := θ) (q := γ) (a := wα + wβ + wδ + wε) (b := wγ)
    (by rw [segment_symm]; exact hκ) hκd
  exact ⟨e1, e2, by linear_combination (norm := module) e1 + e2 + e3,
    by linear_combination (norm := module) e1 + e2 + e3 + e4⟩

namespace Ha

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid (Lebesgue measure). -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- Right circular cylinder: base centre `c`, unit axis `u`, radius `r`, height `h`. -/
def cyl (c u : E3) (r h : ℝ) : Set E3 :=
  {x | 0 ≤ inner ℝ (x - c) u ∧ inner ℝ (x - c) u ≤ h ∧ ‖(x - c) - inner ℝ (x - c) u • u‖ ≤ r}

/-- Right circular cone with the same base and height as `cyl c u r h` (apex `c + h • u`). -/
def cone (c u : E3) (r h : ℝ) : Set E3 :=
  {x | 0 ≤ inner ℝ (x - c) u ∧ inner ℝ (x - c) u ≤ h ∧
    ‖(x - c) - inner ℝ (x - c) u • u‖ ≤ r * (1 - inner ℝ (x - c) u / h)}

end Ha

/-- `hero-metrica-pr-1` (Metrica I preface): "it was impossible before Eudoxus' insight to make a proof by which the
cylinder is three times the cone having the same base and equal height, and that circles are to one another as the
squares on their diameters." The two theorems reported (R9: the mathematics inside a report is statable): every right
circular cylinder is three times the cone on the same base and height, and any two circles (as discs) are as the
squares on their diameters. -/
def c23 : Prop :=
  (∀ (c u : Ha.E3) (r h : ℝ), ‖u‖ = 1 → 0 < r → 0 < h → Ha.vol (Ha.cyl c u r h) = 3 * Ha.vol (Ha.cone c u r h)) ∧
  (∀ (p q : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    area (Metric.closedBall p r₁) / area (Metric.closedBall q r₂) = (2 * r₁) ^ 2 / (2 * r₂) ^ 2)

/-- `hero-metrica-pr-2` (Metrica I preface): "and before Archimedes' insight it was incredible that the surface of the
sphere is four times the greatest of the circles in it, and that its solid is two thirds of the cylinder enclosing it."
The surface of a sphere of radius `r` (its outer Minkowski content, the limit of the shell volume over the thickness) is
four times a disc of radius `r`; the ball is two thirds of the circumscribed right cylinder. -/
def c24 : Prop :=
  (∀ (c : Ha.E3) (r : ℝ), 0 < r →
    Filter.Tendsto (fun ε => (Ha.vol (Metric.closedBall c (r + ε)) - Ha.vol (Metric.closedBall c r)) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * area (Metric.closedBall (0 : Pt) r)))) ∧
  (∀ (c u : Ha.E3) (r : ℝ), ‖u‖ = 1 → 0 < r →
    Ha.vol (Metric.closedBall c r) = 2 / 3 * Ha.vol (Ha.cyl (c - r • u) u r (2 * r)))

/-- `hero-metrica-i-4` (Metrica I.4): "Let there be given a triangle ΑΒΓ ... we must examine whether the angle at Α
is right, obtuse or acute. If the square on ΒΓ is equal to the squares on ΒΑ, ΑΓ, it is clear that the angle at Α is
right; if less, acute; if greater, it is clear that the angle at Α is obtuse." -/
def c25 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    (dist B C ^ 2 = dist B A ^ 2 + dist A C ^ 2 → ∠ B A C = π / 2) ∧
    (dist B C ^ 2 < dist B A ^ 2 + dist A C ^ 2 → ∠ B A C < π / 2) ∧
    (dist B A ^ 2 + dist A C ^ 2 < dist B C ^ 2 → π / 2 < ∠ B A C)

theorem c25_true : c25 := by
  intro A B C h
  have hAB : A ≠ B := by
    intro e; have := h.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simp [e] at this
  have hAC : A ≠ C := by
    intro e; have := h.injective.ne (show (0 : Fin 3) ≠ 2 by decide); simp [e] at this
  have d1 := dist_pos.2 hAB.symm
  have d2 := dist_pos.2 hAC.symm
  have hP : 0 < 2 * dist B A * dist C A := by positivity
  have hlaw := EuclideanGeometry.law_cos B A C
  rw [dist_comm A C]
  have h0 := EuclideanGeometry.angle_nonneg B A C
  have hπ := EuclideanGeometry.angle_le_pi B A C
  have k1 : ∠ B A C < π / 2 → 0 < Real.cos (∠ B A C) :=
    fun hl => Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hl⟩
  have k2 : π / 2 < ∠ B A C → Real.cos (∠ B A C) < 0 :=
    fun hl => Real.cos_neg_of_pi_div_two_lt_of_lt hl (by linarith [Real.pi_pos])
  have k3 : ∠ B A C = π / 2 → Real.cos (∠ B A C) = 0 := fun e => by rw [e, Real.cos_pi_div_two]
  refine ⟨fun hE => ?_, fun hE => ?_, fun hE => ?_⟩ <;>
    rcases lt_trichotomy (∠ B A C) (π / 2) with hl | hl | hl
  all_goals first
    | exact hl
    | (exfalso; have := k1 hl; nlinarith [mul_pos hP this])
    | (exfalso; have := k2 hl; nlinarith [mul_neg_of_pos_of_neg hP this])
    | (exfalso; have := k3 hl; rw [this] at hlaw; nlinarith)

end OldestOpen.Listed.r3u35
