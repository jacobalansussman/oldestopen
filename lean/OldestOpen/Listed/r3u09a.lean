import Mathlib
import OldestOpen.Euclid.BookI

/-!
Archimedes, *On the Equilibrium of Planes* I.7 - II.10; Heron's report of *On Plinthides and Cylinders*;
the *Stomachion* (claims c01-c25 of unit r3u09, half a).

Conventions:
* A magnitude of these books is a plane figure: a measurable, bounded set of the plane `Pt` with positive area
  (`Ha.Fig`). Its weight is its area (a uniform lamina, R11) and its centre of gravity `Ha.cg` is the mean position
  of its points, `⨍ x in s, x`. The magnitude "composed of" two magnitudes is their union, the two overlapping in
  a null set; two magnitudes "balance" at a point when that point is the centre of gravity of the composite.
* A segment of a section of a right-angled cone (a parabolic segment) is described by the property Archimedes uses
  for it: along the diameter `w` (from the vertex `v` to the middle of the base) the squares on the ordinates,
  drawn parallel to the base, are as the abscissae. With `e` the half-base the segment is
  `{v + t e + s w | t ^ 2 ≤ s ≤ 1} = aff v e w '' S0`, `e` and `w` not parallel (`cross e w ≠ 0`). Every segment cut
  from a parabola by a chord is such a set and every such set is one.
* A rectilineal figure inscribed in a segment "in the recognised manner" (γνωρίμως) after `n` steps is the convex
  polygon whose angles are the points of the section at the parameters `t = k / 2 ^ n`, `|k| ≤ 2 ^ n` (the
  triangle with the segment's base and vertex, then the like triangles in the remaining segments, and so on).
  A frustum (τόμος) is the part of a segment between the base and a chord parallel to it.
* Similar triangles: sides proportional under the named correspondence. Similar parabolic segments: half-bases
  and diameters proportional and containing equal angles.
* Squares and rectangles of the *Stomachion* are given by their vertices in order; `Ha.IsSquare P Q R S`.
* Heron's numbers: the perimeter of a circle has to its diameter the ratio `π`.
-/

namespace OldestOpen.Listed.r3u09

open OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop39to42Aux MeasureTheory EuclideanGeometry AffineSubspace
open scoped Affine

namespace Ha

/-- Centre of gravity of a plane figure (uniform lamina): the mean of its points. -/
noncomputable def cg (s : Set Pt) : Pt := ⨍ x in s, x

/-- A plane magnitude: measurable, bounded, of positive area. -/
def Fig (s : Set Pt) : Prop := MeasurableSet s ∧ Bornology.IsBounded s ∧ 0 < area s

/-- The standard parabolic segment `t ^ 2 ≤ s ≤ 1`. -/
def S0 : Set Pt := {x | x 0 ^ 2 ≤ x 1 ∧ x 1 ≤ 1}

/-- The parabolic segment with vertex `v`, half-base `e`, diameter `w`. -/
noncomputable def seg (v e w : Pt) : Set Pt := aff v e w '' S0

/-- The point of the standard section at parameter `t`. -/
noncomputable def pt (t : ℝ) : Pt := !₂[t, t ^ 2]

/-- The angles of the figure inscribed in the recognised manner after `n` steps (standard segment). -/
def pts (n : ℕ) : Set Pt := {x | ∃ k : ℤ, |k| ≤ 2 ^ n ∧ x = pt ((k : ℝ) / 2 ^ n)}

/-- The figure inscribed in the recognised manner after `n` steps in the segment `(v, e, w)`. -/
noncomputable def insc (v e w : Pt) (n : ℕ) : Set Pt := aff v e w '' convexHull ℝ (pts n)

/-- Similar triangles `abc`, `a'b'c'` (sides proportional, `a ↔ a'`, `b ↔ b'`, `c ↔ c'`). -/
def SimTri (a b c a' b' c' : Pt) : Prop :=
  ∃ k : ℝ, 0 < k ∧ dist a' b' = k * dist a b ∧ dist b' c' = k * dist b c ∧ dist c' a' = k * dist c a

/-- Points similarly situated (I.11): the lines from them to the equal angles make equal angles with the
homologous sides. -/
def SimSit (a b c p a' b' c' p' : Pt) : Prop :=
  ∠ p a b = ∠ p' a' b' ∧ ∠ p a c = ∠ p' a' c' ∧ ∠ p b a = ∠ p' b' a' ∧ ∠ p b c = ∠ p' b' c' ∧
    ∠ p c a = ∠ p' c' a' ∧ ∠ p c b = ∠ p' c' b'

/-- Similar parabolic segments: half-bases and diameters proportional, containing equal angles. -/
def SimSeg (e w e' w' : Pt) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ‖e'‖ = k * ‖e‖ ∧ ‖w'‖ = k * ‖w‖ ∧
    InnerProductGeometry.angle e' w' = InnerProductGeometry.angle e w

/-- `PQRS` (in order) is a square. -/
def IsSquare (P Q R S : Pt) : Prop :=
  P ≠ Q ∧ dist P Q = dist P S ∧ ∠ Q P S = Real.pi / 2 ∧ R = Q + S - P

/-! ### General facts on centres of gravity -/

lemma coord (p u v x : Pt) (i : Fin 2) : aff p u v x i = x 0 * u i + x 1 * v i + p i := by
  simp [aff_apply]

lemma lmc (p q : Pt) (r : ℝ) (i : Fin 2) : AffineMap.lineMap p q r i = p i + r * (q i - p i) := by
  simp [AffineMap.lineMap_apply_module]; ring

lemma intOn {s : Set Pt} (hb : Bornology.IsBounded s) {f : Pt → Pt} (hf : Continuous f) :
    IntegrableOn f s volume :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

lemma vol_ne_top {s : Set Pt} (hb : Bornology.IsBounded s) : volume s ≠ ⊤ := hb.measure_lt_top.ne

lemma vol_ne_zero {s : Set Pt} (h : Fig s) : volume s ≠ 0 := by
  intro h0; have := h.2.2; simp [area, h0] at this

lemma mom {s : Set Pt} (h : Fig s) : ∫ x in s, x = area s • cg s := by
  rw [cg, setAverage_eq, smul_smul]
  have : (volume : Measure Pt).real s = area s := rfl
  rw [this, mul_inv_cancel₀ h.2.2.ne', one_smul]

lemma cg_mem {s K : Set Pt} (h : Fig s) (hK : Convex ℝ K) (hKc : IsClosed K) (hsK : s ⊆ K) :
    cg s ∈ K :=
  hK.set_average_mem hKc (vol_ne_zero h) (vol_ne_top h.2.1)
    ((ae_restrict_iff' h.1).2 (Filter.Eventually.of_forall fun _ hx => hsK hx))
    (intOn h.2.1 continuous_id')

lemma cg_union {A B : Set Pt} (hA : Fig A) (hB : Fig B) (hAB : volume (A ∩ B) = 0) :
    Fig (A ∪ B) ∧ area (A ∪ B) = area A + area B ∧
      area (A ∪ B) • cg (A ∪ B) = area A • cg A + area B • cg B := by
  have hvol : volume (A ∪ B) = volume A + volume B := measure_union₀ hB.1.nullMeasurableSet hAB
  have harea : area (A ∪ B) = area A + area B := by
    simp only [area]; rw [hvol, ENNReal.toReal_add (vol_ne_top hA.2.1) (vol_ne_top hB.2.1)]
  have hF : Fig (A ∪ B) :=
    ⟨hA.1.union hB.1, hA.2.1.union hB.2.1, by rw [harea]; linarith [hA.2.2, hB.2.2]⟩
  refine ⟨hF, harea, ?_⟩
  rw [← mom hF, ← mom hA, ← mom hB]
  exact setIntegral_union₀ hAB hB.1.nullMeasurableSet (intOn hA.2.1 continuous_id')
    (intOn hB.2.1 continuous_id')

lemma cg_union_lineMap {A B : Set Pt} (hA : Fig A) (hB : Fig B) (hAB : volume (A ∩ B) = 0) :
    cg (A ∪ B) = AffineMap.lineMap (cg A) (cg B) (area B / (area A + area B)) := by
  obtain ⟨-, harea, h⟩ := cg_union hA hB hAB
  rw [harea] at h
  have hS : area A + area B ≠ 0 := by linarith [hA.2.2, hB.2.2]
  have ht : area B / (area A + area B) * (area A + area B) = area B := div_mul_cancel₀ _ hS
  ext i
  have hi := congrArg (· i) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
  rw [lmc]
  apply mul_right_cancel₀ hS
  linear_combination hi - (cg B i - cg A i) * ht

lemma cg_ae {s t : Set Pt} (hst : s ⊆ t) (h0 : volume (t \ s) = 0) : cg s = cg t ∧ area s = area t := by
  have hae : s =ᵐ[volume] t := ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.2 hst]; simp, h0⟩
  refine ⟨?_, ?_⟩
  · simp only [cg]; rw [Measure.restrict_congr_set hae]
  · simp only [area]; rw [measure_congr hae]

/-- Centres of gravity go with affine maps. -/
lemma cg_aff {s : Set Pt} (hs : Fig s) (p u v : Pt) (huv : cross u v ≠ 0) :
    Fig (aff p u v '' s) ∧ area (aff p u v '' s) = |cross u v| * area s ∧
      cg (aff p u v '' s) = aff p u v (cg s) := by
  set L : Pt →L[ℝ] Pt := LinearMap.toContinuousLinearMap (lin u v) with hL
  have hf : (aff p u v : Pt → Pt) = fun x => L x + p := by
    funext x; simp [L, aff]
  have hdet : L.det = cross u v := by rw [← det_lin]; rfl
  have hinj : Function.Injective (aff p u v) := by
    intro x y hxy
    have h0 := congrArg (· 0) hxy
    have h1 := congrArg (· 1) hxy
    simp only [coord] at h0 h1
    have hc : cross u v = u 0 * v 1 - u 1 * v 0 := rfl
    have ex : (x 0 - y 0) * cross u v = 0 := by rw [hc]; linear_combination v 1 * h0 - v 0 * h1
    have ey : (x 1 - y 1) * cross u v = 0 := by rw [hc]; linear_combination u 0 * h1 - u 1 * h0
    have a0 : x 0 = y 0 := by
      rcases mul_eq_zero.1 ex with h | h
      · linarith
      · exact absurd h huv
    have a1 : x 1 = y 1 := by
      rcases mul_eq_zero.1 ey with h | h
      · linarith
      · exact absurd h huv
    ext i; fin_cases i <;> simp [a0, a1]
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt (aff p u v) L s x := by
    intro x _; rw [hf]; exact (L.hasFDerivAt.add_const p).hasFDerivWithinAt
  have hI := integral_image_eq_integral_abs_det_fderiv_smul volume hs.1 hderiv hinj.injOn (fun x => x)
  rw [hdet] at hI
  have harea : area (aff p u v '' s) = |cross u v| * area s := area_aff_image p u v s
  have hne : |cross u v| * area s ≠ 0 := mul_ne_zero (abs_ne_zero.2 huv) hs.2.2.ne'
  have hpos : 0 < area (aff p u v '' s) := by
    rw [harea]; exact mul_pos (abs_pos.2 huv) hs.2.2
  have hcont : Continuous (aff p u v) := by rw [hf]; exact L.continuous.add continuous_const
  have hmeas : MeasurableSet (aff p u v '' s) :=
    hs.1.image_of_continuousOn_injOn hcont.continuousOn hinj.injOn
  have hbdd : Bornology.IsBounded (aff p u v '' s) :=
    (hs.2.1.isCompact_closure.image hcont).isBounded.subset (Set.image_mono subset_closure)
  have hF : Fig (aff p u v '' s) := ⟨hmeas, hbdd, hpos⟩
  refine ⟨hF, harea, ?_⟩
  have hm := mom hF
  have h2 : ∫ x in s, |cross u v| • (aff p u v x) = |cross u v| • (area s • aff p u v (cg s)) := by
    rw [integral_smul]
    congr 1
    rw [hf]
    simp only
    rw [integral_add (intOn hs.2.1 L.continuous) (intOn hs.2.1 continuous_const),
      L.integral_comp_comm (intOn hs.2.1 continuous_id'), setIntegral_const, mom hs]
    simp only [map_smul, smul_add]
    rfl
  rw [hI, h2, harea] at hm
  calc cg (aff p u v '' s)
      = (|cross u v| * area s)⁻¹ • ((|cross u v| * area s) • cg (aff p u v '' s)) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = aff p u v (cg s) := by
        rw [← hm, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne, one_smul]

lemma image_invol {s : Set Pt} (f : Pt → Pt) (hf : ∀ x, f (f x) = x) (hs : ∀ x, f x ∈ s ↔ x ∈ s) :
    f '' s = s := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (hs x).2 hx
  · intro hy; exact ⟨f y, (hs y).2 hy, hf y⟩

lemma bdd {s : Set Pt} (h : ∀ x ∈ s, x 0 ^ 2 ≤ 4 ∧ x 1 ^ 2 ≤ 4) : Bornology.IsBounded s := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Pt)]
  refine ⟨3, fun x hx => ?_⟩
  obtain ⟨h0, h1⟩ := h x hx
  rw [Metric.mem_closedBall, dist_eq']
  calc √((x 0 - (0 : Pt) 0) ^ 2 + (x 1 - (0 : Pt) 1) ^ 2) ≤ √(3 ^ 2) :=
        Real.sqrt_le_sqrt (by simp; linarith)
    _ = 3 := Real.sqrt_sq (by norm_num)

lemma area_pos_of_open {s U : Set Pt} (hb : Bornology.IsBounded s) (hU : IsOpen U) (hne : U.Nonempty)
    (hUs : U ⊆ s) : 0 < area s :=
  ENNReal.toReal_pos ((hU.measure_pos volume hne).trans_le (measure_mono hUs)).ne' (vol_ne_top hb)

lemma hull_fig {S : Set Pt} (hS : S.Finite) (hpos : 0 < area (convexHull ℝ S)) : Fig (convexHull ℝ S) :=
  ⟨(hS.isCompact_convexHull (𝕜 := ℝ)).isClosed.measurableSet,
    (hS.isCompact_convexHull (𝕜 := ℝ)).isBounded, hpos⟩

lemma Kconv : Convex ℝ {x : Pt | 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  show 0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 1 ≤ 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

lemma c0f : Continuous fun x : Pt => x 0 := by fun_prop
lemma c1f : Continuous fun x : Pt => x 1 := by fun_prop

lemma Kclosed : IsClosed {x : Pt | 0 ≤ x 1 ∧ x 1 ≤ 1} :=
  (isClosed_le continuous_const c1f).inter (isClosed_le c1f continuous_const)

/-! ### Triangles and parallelograms -/

lemma tri_pos {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    0 < area (convexHull ℝ {A, B, C}) := by
  have hfin : ({A, B, C} : Set Pt).Finite := by simp
  have htop : affineSpan ℝ ({A, B, C} : Set Pt) = ⊤ := by
    have := (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp)
    simp_rw [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] at this
    exact this
  have hint : (interior (convexHull ℝ ({A, B, C} : Set Pt))).Nonempty := by
    rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull, htop]
  have hpos := MeasureTheory.Measure.measure_pos_of_nonempty_interior
    (μ := (MeasureTheory.volume : MeasureTheory.Measure Pt)) hint
  have hlt := (hfin.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top
    (μ := (MeasureTheory.volume : MeasureTheory.Measure Pt))
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

lemma cross_ne {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) : cross (a - b) (c - b) ≠ 0 := by
  intro h0; have := tri_pos h; rw [area_tri, h0] at this; simp at this

lemma T0_fig : Fig T0 := by
  have h := area_T0_pos
  unfold T0 at h ⊢
  exact hull_fig (Set.toFinite _) h

lemma cg_T0 : cg T0 = !₂[1 / 3, 1 / 3] := by
  have hT : aff e₁ (0 - e₁) (e₀ - e₁) '' T0 = T0 := by
    rw [← tri_eq, T0]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hc : cross (0 - e₁) (e₀ - e₁) ≠ 0 := by simp [cross]
  have h := (cg_aff T0_fig e₁ (0 - e₁) (e₀ - e₁) hc).2.2
  rw [hT] at h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [coord] at h0 h1
  simp at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

lemma cg_tri {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) :
    cg (convexHull ℝ {a, b, c}) = (1 / 3 : ℝ) • (a + b + c) := by
  rw [tri_eq a b c, (cg_aff T0_fig b (a - b) (c - b) (cross_ne h)).2.2, cg_T0]
  ext i; simp [coord]; ring

lemma refl0_invol (x : Pt) : refl0 (refl0 x) = x := by
  ext i; fin_cases i <;> simp [refl0, aff_apply]

lemma Sq_fig : Fig Sq := by
  have h : 0 < area Sq := by rw [area_Sq]; linarith [area_T0_pos]
  unfold Sq at h ⊢
  exact hull_fig (Set.toFinite _) h

lemma cg_Sq : cg Sq = !₂[1 / 2, 1 / 2] := by
  have hS : refl0 '' Sq = Sq := by
    rw [Sq_eq, Set.image_union, Set.image_image]
    simp only [refl0_invol, Set.image_id']
    exact Set.union_comm _ _
  have hc : cross (-e₀) (-e₁) ≠ 0 := by simp [cross]
  have h : cg (refl0 '' Sq) = refl0 (cg Sq) := (cg_aff Sq_fig (e₀ + e₁) (-e₀) (-e₁) hc).2.2
  rw [hS] at h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp [refl0, coord] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

lemma cg_para {a b c : Pt} (h : AffineIndependent ℝ ![a, b, c]) :
    cg (convexHull ℝ {a, b, c, a + c - b}) = (1 / 2 : ℝ) • (a + c) := by
  rw [para_eq, (cg_aff Sq_fig b (a - b) (c - b) (cross_ne h)).2.2, cg_Sq]
  ext i; simp [coord]; ring

/-! ### Parabolic segments -/

lemma S0_meas : MeasurableSet S0 :=
  (measurableSet_le (c0f.pow 2).measurable c1f.measurable).inter
    (measurableSet_le c1f.measurable measurable_const)

lemma S0_bdd : Bornology.IsBounded S0 :=
  bdd fun x hx => ⟨by nlinarith [hx.1, hx.2, sq_nonneg (x 0)], by nlinarith [hx.1, hx.2, sq_nonneg (x 0)]⟩

lemma S0_fig : Fig S0 := by
  refine ⟨S0_meas, S0_bdd, area_pos_of_open S0_bdd (U := {x : Pt | x 0 ^ 2 < x 1 ∧ x 1 < 1}) ?_ ?_ ?_⟩
  · exact (isOpen_lt (c0f.pow 2) c1f).inter (isOpen_lt c1f continuous_const)
  · exact ⟨!₂[0, 1 / 2], by simp; norm_num⟩
  · intro x hx; exact ⟨hx.1.le, hx.2.le⟩

lemma refl1_invol (x : Pt) : aff 0 (-e₀) e₁ (aff 0 (-e₀) e₁ x) = x := by
  ext i; fin_cases i <;> simp [coord]

lemma cg_S0_0 : cg S0 0 = 0 := by
  have hS : aff 0 (-e₀) e₁ '' S0 = S0 := by
    apply image_invol _ refl1_invol
    intro x
    show (aff 0 (-e₀) e₁ x 0) ^ 2 ≤ aff 0 (-e₀) e₁ x 1 ∧ aff 0 (-e₀) e₁ x 1 ≤ 1 ↔ x 0 ^ 2 ≤ x 1 ∧ x 1 ≤ 1
    simp [coord]
  have h := (cg_aff S0_fig 0 (-e₀) e₁ (by simp [cross])).2.2
  rw [hS] at h
  have h0 := congrArg (· 0) h
  simp [coord] at h0
  linarith

lemma cg_S0_1 : 0 ≤ cg S0 1 ∧ cg S0 1 ≤ 1 :=
  cg_mem S0_fig Kconv Kclosed fun x hx => ⟨le_trans (sq_nonneg _) hx.1, hx.2⟩

lemma cg_seg (v e w : Pt) (h : cross e w ≠ 0) :
    cg (seg v e w) = AffineMap.lineMap v (v + w) (cg S0 1) := by
  rw [seg, (cg_aff S0_fig v e w h).2.2]
  ext i; rw [coord, lmc, cg_S0_0]; simp; ring

lemma pts_finite (n : ℕ) : (pts n).Finite := by
  apply ((Set.finite_Icc (-(2 ^ n : ℤ)) (2 ^ n)).image (fun k : ℤ => pt ((k : ℝ) / 2 ^ n))).subset
  rintro x ⟨k, hk, rfl⟩
  exact ⟨k, ⟨(abs_le.1 hk).1, (abs_le.1 hk).2⟩, rfl⟩

lemma pt_mem (n : ℕ) (k : ℤ) (hk : |k| ≤ 2 ^ n) : pt ((k : ℝ) / 2 ^ n) ∈ pts n := ⟨k, hk, rfl⟩

lemma pts_K (n : ℕ) : convexHull ℝ (pts n) ⊆ {x : Pt | 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  apply convexHull_min _ Kconv
  rintro x ⟨k, hk, rfl⟩
  have h1 : |(k : ℝ) / 2 ^ n| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), div_le_one (by positivity : (0 : ℝ) < 2 ^ n)]
    exact_mod_cast hk
  have h2 := (sq_le_one_iff_abs_le_one _).2 h1
  have hp : ∀ t : ℝ, (pt t) 1 = t ^ 2 := fun t => by simp [pt]
  exact ⟨by rw [hp]; positivity, by rw [hp]; exact h2⟩

lemma F0_fig (n : ℕ) : Fig (convexHull ℝ (pts n)) := by
  have hsub : ({pt (-1), pt 0, pt 1} : Set Pt) ⊆ pts n := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · have := pt_mem n (-(2 ^ n)) (by simp)
      simpa using this
    · have := pt_mem n 0 (by simp)
      simpa using this
    · have := pt_mem n (2 ^ n) (by simp)
      simpa using this
  have htri : 0 < area (convexHull ℝ {pt (-1), pt 0, pt 1}) := by
    rw [area_tri]
    have : cross (pt (-1) - pt 0) (pt 1 - pt 0) = -2 := by simp [cross, pt]; norm_num
    rw [this]
    have := area_T0_pos
    simp; linarith
  have hfin := pts_finite n
  refine hull_fig hfin (lt_of_lt_of_le htri ?_)
  exact ENNReal.toReal_mono (hfin.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
    (measure_mono (convexHull_mono hsub))

lemma refl_pt (t : ℝ) : aff 0 (-e₀) e₁ (pt t) = pt (-t) := by
  ext i; fin_cases i <;> simp [coord, pt]

lemma cg_F0_0 (n : ℕ) : cg (convexHull ℝ (pts n)) 0 = 0 := by
  have hP : (aff 0 (-e₀) e₁ : Pt → Pt) '' pts n = pts n := by
    apply image_invol _ refl1_invol
    intro x
    constructor
    · rintro ⟨k, hk, hx⟩
      refine ⟨-k, by simpa using hk, ?_⟩
      rw [← refl1_invol x, hx, refl_pt]; push_cast; ring_nf
    · rintro ⟨k, hk, rfl⟩
      refine ⟨-k, by simpa using hk, ?_⟩
      rw [refl_pt]; push_cast; ring_nf
  have hS : aff 0 (-e₀) e₁ '' convexHull ℝ (pts n) = convexHull ℝ (pts n) := by
    rw [AffineMap.image_convexHull, hP]
  have h := (cg_aff (F0_fig n) 0 (-e₀) e₁ (by simp [cross])).2.2
  rw [hS] at h
  have h0 := congrArg (· 0) h
  simp [coord] at h0
  linarith

lemma cg_insc (v e w : Pt) (n : ℕ) (h : cross e w ≠ 0) :
    cg (insc v e w n) = AffineMap.lineMap v (v + w) (cg (convexHull ℝ (pts n)) 1) := by
  rw [insc, (cg_aff (F0_fig n) v e w h).2.2]
  ext i; rw [coord, lmc, cg_F0_0]; simp; ring

lemma lineMap_mem_seg (v w : Pt) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    AffineMap.lineMap v (v + w) r ∈ segment ℝ v (v + w) := by
  rw [segment_eq_image_lineMap]; exact ⟨r, ⟨h0, h1⟩, rfl⟩

/-- A horizontal line is null. -/
lemma null_h (c : ℝ) : volume {x : Pt | x 1 = c} = 0 := by
  have hsub : {x : Pt | x 1 = c} ⊆ (line[ℝ, !₂[0, c], !₂[1, c]] : Set Pt) := by
    intro x hx
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨x 0, ?_⟩
    ext i; fin_cases i <;> simp [lmc] <;> linarith [show x 1 = c from hx]
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace _ _ ?_)
  intro h
  have h0 : (!₂[0, c + 1] : Pt) ∈ line[ℝ, !₂[0, c], !₂[1, c]] := by
    rw [h]; exact AffineSubspace.mem_top ℝ Pt _
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0
  have := congrArg (fun p : Pt => p 1) hr
  simp [lmc] at this

def S1 : Set Pt := {x | x 0 ^ 2 ≤ x 1 ∧ x 1 < 1}
def T0' : Set Pt := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

lemma S1_cg : Fig S1 ∧ cg S1 = cg S0 ∧ area S1 = area S0 := by
  have hsub : S1 ⊆ S0 := fun x hx => ⟨hx.1, hx.2.le⟩
  have hnull : volume (S0 \ S1) = 0 :=
    measure_mono_null (fun x hx => by
      have h1 := hx.1; have h2 := hx.2
      simp only [S1, S0, Set.mem_setOf_eq, not_and, not_lt] at h1 h2
      show x 1 = 1
      linarith [h1.2, h2 h1.1]) (null_h 1)
  obtain ⟨h1, h2⟩ := cg_ae hsub hnull
  refine ⟨⟨?_, S0_bdd.subset hsub, by rw [h2]; exact S0_fig.2.2⟩, h1, h2⟩
  exact (measurableSet_le (c0f.pow 2).measurable c1f.measurable).inter
    (measurableSet_lt c1f.measurable measurable_const)

lemma T0_eq : T0 = T0' := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [T0']
    · intro x hx y hy a b ha hb hab
      obtain ⟨h1, h2, h3⟩ := hx
      obtain ⟨h4, h5, h6⟩ := hy
      show 0 ≤ (a • x + b • y) 0 ∧ 0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 0 + (a • x + b • y) 1 ≤ 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · exact T0_expl

/-- The centre of gravity of the standard segment is at three fifths of the diameter from the vertex. -/
lemma cg_S0_1_val : cg S0 1 = 3 / 5 := by
  obtain ⟨F1, c1, a1⟩ := S1_cg
  have FT : Fig T0' := T0_eq ▸ T0_fig
  have cT : cg T0' = !₂[1 / 3, 1 / 3] := T0_eq ▸ cg_T0
  -- the triangle with the segment's base and vertex
  have hT := cg_aff FT 0 (!₂[1, 1]) (!₂[-1, 1]) (by norm_num [cross])
  have hA1 := cg_aff F1 (!₂[1 / 2, 1 / 4]) (!₂[1 / 2, 1 / 2]) (!₂[0, 1 / 4]) (by norm_num [cross])
  have hA2 := cg_aff F1 (!₂[-1 / 2, 1 / 4]) (!₂[1 / 2, -1 / 2]) (!₂[0, 1 / 4]) (by norm_num [cross])
  set Tq := aff 0 (!₂[1, 1]) (!₂[-1, 1]) '' T0' with hTq
  set A1 := aff (!₂[1 / 2, 1 / 4]) (!₂[1 / 2, 1 / 2]) (!₂[0, 1 / 4]) '' S1 with hA1d
  set A2 := aff (!₂[-1 / 2, 1 / 4]) (!₂[1 / 2, -1 / 2]) (!₂[0, 1 / 4]) '' S1 with hA2d
  have mTq : ∀ y, y ∈ Tq ↔ -y 1 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ 1 := by
    intro y; constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      simp [coord]; refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨!₂[(y 0 + y 1) / 2, (y 1 - y 0) / 2], ?_, ?_⟩
      · show _ ∧ _ ∧ _
        simp; refine ⟨by linarith, by linarith, by linarith⟩
      · ext i; fin_cases i <;> simp [coord] <;> ring
  have mA1 : ∀ y, y ∈ A1 ↔ y 0 ^ 2 ≤ y 1 ∧ y 1 < y 0 := by
    intro y; constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      simp [coord]; refine ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨!₂[2 * y 0 - 1, 4 * y 1 - 4 * y 0 + 1], ?_, ?_⟩
      · show _ ∧ _
        simp; refine ⟨by nlinarith, by nlinarith⟩
      · ext i; fin_cases i <;> simp [coord] <;> ring
  have mA2 : ∀ y, y ∈ A2 ↔ y 0 ^ 2 ≤ y 1 ∧ y 1 < -y 0 := by
    intro y; constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      simp [coord]; refine ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨!₂[2 * y 0 + 1, 4 * y 1 + 4 * y 0 + 1], ?_, ?_⟩
      · show _ ∧ _
        simp; refine ⟨by nlinarith, by nlinarith⟩
      · ext i; fin_cases i <;> simp [coord] <;> ring
  have d1 : volume (Tq ∩ A1) = 0 := measure_mono_null (fun y hy => by
    have h1 := (mTq y).1 hy.1; have h2 := (mA1 y).1 hy.2
    exact absurd h2.2 (by linarith [h1.2.1])) measure_empty
  obtain ⟨FU1, aU1, mU1⟩ := cg_union hT.1 hA1.1 d1
  have d2 : volume ((Tq ∪ A1) ∩ A2) = 0 := measure_mono_null (fun y hy => by
    have h3 := (mA2 y).1 hy.2
    rcases hy.1 with h | h
    · have h1 := (mTq y).1 h
      exact absurd h3.2 (by linarith [h1.1])
    · have h2 := (mA1 y).1 h
      exact absurd h3.2 (by nlinarith [h2.1, h2.2, sq_nonneg (y 0)])) measure_empty
  obtain ⟨-, aU, mU⟩ := cg_union FU1 hA2.1 d2
  have hSU : Tq ∪ A1 ∪ A2 = S0 := by
    ext y
    simp only [Set.mem_union, mTq, mA1, mA2]
    constructor
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨by nlinarith, h3⟩
      · exact ⟨h1, by nlinarith⟩
      · exact ⟨h1, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      by_cases ha : -y 1 ≤ y 0 ∧ y 0 ≤ y 1
      · exact Or.inl (Or.inl ⟨ha.1, ha.2, h2⟩)
      · rcases not_and_or.1 ha with h | h
        · exact Or.inr ⟨h1, by linarith⟩
        · exact Or.inl (Or.inr ⟨h1, by linarith⟩)
  rw [hSU] at aU mU
  rw [aU1, hT.2.1, hA1.2.1, hA2.2.1, a1] at aU
  rw [mU1, hT.2.2, hA1.2.2, hA2.2.2, hT.2.1, hA1.2.1, hA2.2.1, a1, c1, cT] at mU
  have m1 := congrArg (· 1) mU
  norm_num [coord, cross] at m1 aU
  have hA := S0_fig.2.2
  have key : area S0 * (15 * cg S0 1 - 9) = 0 := by linarith
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · linarith

lemma cg_seg_val (v e w : Pt) (h : cross e w ≠ 0) :
    cg (seg v e w) = AffineMap.lineMap v (v + w) (3 / 5 : ℝ) := by
  rw [cg_seg v e w h, cg_S0_1_val]

lemma e00 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := by simp
lemma e01 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := by simp
lemma e10 : (![0, 1] : Fin 2 → ℝ) 0 = 0 := by simp
lemma e11 : (![0, 1] : Fin 2 → ℝ) 1 = 1 := by simp

/-- The frustum of the standard segment above the chord at height `u ^ 2`: its centre of gravity. -/
lemma frustum (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    Fig {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1} ∧
    cg {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1} 0 = 0 ∧
    cg {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1} 1 =
      3 * (1 + u + u ^ 2 + u ^ 3 + u ^ 4) / (5 * (1 + u + u ^ 2)) := by
  set Fr := {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1} with hFr
  obtain ⟨F1, c1, a1⟩ := S1_cg
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hsub : Fr ⊆ S0 := fun x hx => ⟨hx.1, hx.2.2⟩
  have FF : Fig Fr := by
    refine ⟨?_, S0_bdd.subset hsub, area_pos_of_open (S0_bdd.subset hsub)
      (U := {x : Pt | x 0 ^ 2 < x 1 ∧ u ^ 2 < x 1 ∧ x 1 < 1}) ?_ ?_ ?_⟩
    · exact (measurableSet_le (c0f.pow 2).measurable c1f.measurable).inter
        ((measurableSet_le measurable_const c1f.measurable).inter
          (measurableSet_le c1f.measurable measurable_const))
    · exact (isOpen_lt (c0f.pow 2) c1f).inter
        ((isOpen_lt continuous_const c1f).inter (isOpen_lt c1f continuous_const))
    · refine ⟨!₂[0, (1 + u ^ 2) / 2], ?_⟩
      refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith
    · intro x hx; exact ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  have hcr : cross (u • e₀) (u ^ 2 • e₁) = u ^ 3 := by simp [cross]; ring
  have hI := cg_aff F1 0 (u • e₀) (u ^ 2 • e₁) (by rw [hcr]; positivity)
  set Inn := aff 0 (u • e₀) (u ^ 2 • e₁) '' S1 with hInn
  have mI : ∀ y, y ∈ Inn ↔ y 0 ^ 2 ≤ y 1 ∧ y 1 < u ^ 2 := by
    intro y; constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      have k1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
      have k2 := mul_pos (sub_pos.2 h2) (pow_pos hu0 2)
      simp [coord]; refine ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨!₂[y 0 / u, y 1 / u ^ 2], ?_, ?_⟩
      · show _ ∧ _
        simp
        constructor
        · rw [div_pow, div_le_div_iff_of_pos_right (by positivity)]; exact h1
        · rw [div_lt_one (by positivity)]; exact h2
      · ext i; fin_cases i <;> simp [coord] <;> field_simp
  have d : volume (Fr ∩ Inn) = 0 := measure_mono_null (fun y hy => by
    have h1 := hy.1; have h2 := (mI y).1 hy.2
    exact absurd h2.2 (not_lt.2 h1.2.1)) measure_empty
  obtain ⟨-, aU, mU⟩ := cg_union FF hI.1 d
  have hSU : Fr ∪ Inn = S0 := by
    ext y; simp only [Set.mem_union, mI]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h3⟩
      · exact ⟨h1, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      by_cases hc : u ^ 2 ≤ y 1
      · exact Or.inl ⟨h1, hc, h2⟩
      · exact Or.inr ⟨h1, lt_of_not_ge hc⟩
  rw [hSU] at aU mU
  rw [hI.2.1, hcr, abs_of_pos (by positivity), a1] at aU
  rw [hI.2.2, hI.2.1, hcr, abs_of_pos (by positivity), a1, c1] at mU
  have m0 := congrArg (· 0) mU
  have m1 := congrArg (· 1) mU
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coord, e00, e01, e10, e11, PiLp.zero_apply,
    cg_S0_0, cg_S0_1_val] at m0 m1
  have hA := S0_fig.2.2
  have hF := FF.2.2
  refine ⟨FF, ?_, ?_⟩
  · have : area Fr * cg Fr 0 = 0 := by linear_combination -m0
    exact (mul_eq_zero.1 this).resolve_left hF.ne'
  · have key : (area S0 * (1 - u)) * (cg Fr 1 * (5 * (1 + u + u ^ 2)) - 3 * (1 + u + u ^ 2 + u ^ 3 + u ^ 4))
        = 0 := by linear_combination (-5) * m1 + 5 * cg Fr 1 * aU
    have hne : area S0 * (1 - u) ≠ 0 := mul_ne_zero hA.ne' (by linarith)
    have := (mul_eq_zero.1 key).resolve_left hne
    rw [eq_div_iff (by positivity)]
    linarith

lemma mk0 (a b : ℝ) : (!₂[a, b] : Pt) 0 = a := by simp
lemma mk1 (a b : ℝ) : (!₂[a, b] : Pt) 1 = b := by simp
lemma vc0 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := by simp
lemma vc1 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := by simp
lemma midc (p q : Pt) (i : Fin 2) : (midpoint ℝ p q) i = (p i + q i) / 2 := by
  rw [midpoint_eq_smul_add]; simp; ring

lemma null_line (r : ℝ) : volume {x : Pt | x 0 = r * x 1} = 0 := by
  have hsub : {x : Pt | x 0 = r * x 1} ⊆ (line[ℝ, (0 : Pt), !₂[r, 1]] : Set Pt) := by
    intro x hx
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨x 1, ?_⟩
    have hx' : x 0 = r * x 1 := hx
    ext i; fin_cases i
    · show (AffineMap.lineMap (0 : Pt) !₂[r, 1] (x 1)) 0 = x 0
      rw [lmc]; simp only [mk0, mk1, vc0, vc1, PiLp.zero_apply]; linarith
    · show (AffineMap.lineMap (0 : Pt) !₂[r, 1] (x 1)) 1 = x 1
      rw [lmc]; simp only [mk0, mk1, vc0, vc1, PiLp.zero_apply]; ring
  refine measure_mono_null hsub (Measure.addHaar_affineSubspace _ _ ?_)
  intro h
  have h0 : (!₂[1, 0] : Pt) ∈ line[ℝ, (0 : Pt), !₂[r, 1]] := by
    rw [h]; exact AffineSubspace.mem_top ℝ Pt _
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0
  have a1 := congrArg (fun p : Pt => p 1) ht
  have a0 := congrArg (fun p : Pt => p 0) ht
  simp only [lmc, mk0, mk1, vc0, vc1, PiLp.zero_apply] at a0 a1
  have : t = 0 := by linarith
  rw [this] at a0; linarith

def Qr (r : ℝ) : Set Pt := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + (1 - r) * x 1 ≤ 1}

/-- The standard trapezium with parallel sides `[(0,0),(1,0)]` and `[(0,1),(r,1)]`. -/
lemma Qr_cg (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[r, 1], !₂[0, 1]} = Qr r ∧ Fig (Qr r) ∧
    cg (Qr r) = !₂[(1 + r + r ^ 2) / (3 * (1 + r)), (1 + 2 * r) / (3 * (1 + r))] := by
  have FT : Fig T0' := T0_eq ▸ T0_fig
  have cT : cg T0' = !₂[1 / 3, 1 / 3] := T0_eq ▸ cg_T0
  have hcL : cross (!₂[0, 1]) (!₂[r, 1]) = -r := by simp [cross]
  have hcR : cross (!₂[1, 0]) (!₂[r, 1]) = 1 := by simp [cross]
  have hL := cg_aff FT 0 (!₂[0, 1]) (!₂[r, 1]) (by rw [hcL]; exact neg_ne_zero.2 hr0.ne')
  have hR := cg_aff FT 0 (!₂[1, 0]) (!₂[r, 1]) (by rw [hcR]; exact one_ne_zero)
  set L := aff 0 (!₂[0, 1]) (!₂[r, 1]) '' T0' with hLd
  set R := aff 0 (!₂[1, 0]) (!₂[r, 1]) '' T0' with hRd
  have mL : ∀ y, y ∈ L ↔ 0 ≤ y 0 ∧ y 0 ≤ r * y 1 ∧ y 1 ≤ 1 := by
    intro y; constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      simp only [coord, mk0, mk1, vc0, vc1, PiLp.zero_apply]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨!₂[y 1 - y 0 / r, y 0 / r], ?_, ?_⟩
      · show 0 ≤ (!₂[y 1 - y 0 / r, y 0 / r] : Pt) 0 ∧ 0 ≤ (!₂[y 1 - y 0 / r, y 0 / r] : Pt) 1 ∧
          (!₂[y 1 - y 0 / r, y 0 / r] : Pt) 0 + (!₂[y 1 - y 0 / r, y 0 / r] : Pt) 1 ≤ 1
        simp only [mk0, mk1, vc0, vc1]
        refine ⟨?_, div_nonneg h1 hr0.le, by linarith⟩
        rw [sub_nonneg, div_le_iff₀ hr0]; linarith
      · ext i; fin_cases i
        · show (aff 0 (!₂[0, 1]) (!₂[r, 1]) !₂[y 1 - y 0 / r, y 0 / r]) 0 = y 0
          simp only [coord, mk0, mk1, vc0, vc1, PiLp.zero_apply]; field_simp; ring
        · show (aff 0 (!₂[0, 1]) (!₂[r, 1]) !₂[y 1 - y 0 / r, y 0 / r]) 1 = y 1
          simp only [coord, mk0, mk1, vc0, vc1, PiLp.zero_apply]; ring
  have mR : ∀ y, y ∈ R ↔ 0 ≤ y 1 ∧ r * y 1 ≤ y 0 ∧ y 0 + (1 - r) * y 1 ≤ 1 := by
    intro y; constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      simp only [coord, mk0, mk1, vc0, vc1, PiLp.zero_apply]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨!₂[y 0 - r * y 1, y 1], ?_, ?_⟩
      · show 0 ≤ (!₂[y 0 - r * y 1, y 1] : Pt) 0 ∧ 0 ≤ (!₂[y 0 - r * y 1, y 1] : Pt) 1 ∧
          (!₂[y 0 - r * y 1, y 1] : Pt) 0 + (!₂[y 0 - r * y 1, y 1] : Pt) 1 ≤ 1
        simp only [mk0, mk1, vc0, vc1]
        refine ⟨by linarith, h1, by linarith⟩
      · ext i; fin_cases i
        · show (aff 0 (!₂[1, 0]) (!₂[r, 1]) !₂[y 0 - r * y 1, y 1]) 0 = y 0
          simp only [coord, mk0, mk1, vc0, vc1, PiLp.zero_apply]; ring
        · show (aff 0 (!₂[1, 0]) (!₂[r, 1]) !₂[y 0 - r * y 1, y 1]) 1 = y 1
          simp only [coord, mk0, mk1, vc0, vc1, PiLp.zero_apply]; ring
  have d : volume (L ∩ R) = 0 := measure_mono_null (fun y hy => by
    have h1 := (mL y).1 hy.1; have h2 := (mR y).1 hy.2
    show y 0 = r * y 1
    linarith [h1.2.1, h2.2.1]) (null_line r)
  have hU : L ∪ R = Qr r := by
    ext y; simp only [Set.mem_union, mL, mR]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by nlinarith, h3, by nlinarith⟩
      · exact ⟨by nlinarith, h1, by nlinarith, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hc : y 0 ≤ r * y 1
      · exact Or.inl ⟨h1, hc, h3⟩
      · exact Or.inr ⟨h2, by linarith, h4⟩
  obtain ⟨FU, aU, mU⟩ := cg_union hL.1 hR.1 d
  rw [hU] at FU aU mU
  have hull : convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[r, 1], !₂[0, 1]} = Qr r := by
    apply Set.Subset.antisymm
    · apply convexHull_min
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
        · show 0 ≤ (_ : Pt) 0 ∧ 0 ≤ (_ : Pt) 1 ∧ (_ : Pt) 1 ≤ 1 ∧ (_ : Pt) 0 + (1 - r) * (_ : Pt) 1 ≤ 1
          simp only [mk0, mk1, vc0, vc1]; refine ⟨by linarith, by linarith, by linarith, by nlinarith⟩
      · intro x hx y hy a b ha hb hab
        obtain ⟨h1, h2, h3, h4⟩ := hx
        obtain ⟨h5, h6, h7, h8⟩ := hy
        show 0 ≤ (a • x + b • y) 0 ∧ 0 ≤ (a • x + b • y) 1 ∧ (a • x + b • y) 1 ≤ 1 ∧
          (a • x + b • y) 0 + (1 - r) * (a • x + b • y) 1 ≤ 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · rw [← hU, hLd, hRd, ← T0_eq, T0, AffineMap.image_convexHull, AffineMap.image_convexHull]
      apply Set.union_subset <;> apply convexHull_mono <;>
      · rintro x ⟨y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        rcases hy with rfl | rfl | rfl
        · first
            | (left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; right; left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; right; right; ext i; fin_cases i <;> simp [coord]; done)
        · first
            | (left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; right; left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; right; right; ext i; fin_cases i <;> simp [coord]; done)
        · first
            | (left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; right; left; ext i; fin_cases i <;> simp [coord]; done)
            | (right; right; right; ext i; fin_cases i <;> simp [coord]; done)
  refine ⟨hull, FU, ?_⟩
  rw [hL.2.1, hR.2.1, hcL, hcR, abs_neg, abs_of_pos hr0, abs_one] at aU
  rw [hL.2.2, hR.2.2, hL.2.1, hR.2.1, hcL, hcR, abs_neg, abs_of_pos hr0, abs_one, cT] at mU
  have m0 := congrArg (· 0) mU
  have m1 := congrArg (· 1) mU
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coord, mk0, mk1, vc0, vc1, PiLp.zero_apply] at m0 m1
  have hτ := FT.2.2
  have h1r : (0 : ℝ) < 1 + r := by linarith
  ext i; fin_cases i
  · show cg (Qr r) 0 = (!₂[(1 + r + r ^ 2) / (3 * (1 + r)), (1 + 2 * r) / (3 * (1 + r))] : Pt) 0
    rw [mk0, eq_div_iff (by positivity)]
    have key : area T0' * (cg (Qr r) 0 * (3 * (1 + r)) - (1 + r + r ^ 2)) = 0 := by
      linear_combination 3 * m0 - 3 * cg (Qr r) 0 * aU
    have := (mul_eq_zero.1 key).resolve_left hτ.ne'
    linarith
  · show cg (Qr r) 1 = (!₂[(1 + r + r ^ 2) / (3 * (1 + r)), (1 + 2 * r) / (3 * (1 + r))] : Pt) 1
    rw [mk1, eq_div_iff (by positivity)]
    have key : area T0' * (cg (Qr r) 1 * (3 * (1 + r)) - (1 + 2 * r)) = 0 := by
      linear_combination 3 * m1 - 3 * cg (Qr r) 1 * aU
    have := (mul_eq_zero.1 key).resolve_left hτ.ne'
    linarith

/-! ### Stomachion configurations -/

lemma inner_c (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

lemma dist_sq' (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq', Real.sq_sqrt (by positivity)]

lemma nsq (x : Pt) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma ang_right {a b c : Pt} : ∠ a b c = Real.pi / 2 ↔ inner ℝ (a - b) (c - b) = 0 := by
  unfold EuclideanGeometry.angle
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).symm

lemma ang_obtuse {a b c : Pt} (h : inner ℝ (a - b) (c - b) < 0) : Real.pi / 2 < ∠ a b c := by
  unfold EuclideanGeometry.angle
  exact InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.1 h

lemma ang_acute {a b c : Pt} (h : 0 < inner ℝ (a - b) (c - b)) : ∠ a b c < Real.pi / 2 := by
  unfold EuclideanGeometry.angle
  exact lt_of_not_ge fun hle =>
    (not_le.2 h) (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.2 hle)

lemma ang_quarter {a b c : Pt} (L : ℝ) (hL : 0 < L) (h1 : ‖a - b‖ ^ 2 = L) (h2 : ‖c - b‖ ^ 2 = 8 / 9 * L)
    (h3 : inner ℝ (a - b) (c - b) = 2 / 3 * L) : ∠ a b c = Real.pi / 4 := by
  unfold EuclideanGeometry.angle
  have hcos : Real.cos (InnerProductGeometry.angle (a -ᵥ b) (c -ᵥ b)) = √2 / 2 := by
    rw [InnerProductGeometry.cos_angle]
    rw [vsub_eq_sub, vsub_eq_sub, h3]
    have hx : 0 ≤ ‖a - b‖ := norm_nonneg _
    have hy : 0 ≤ ‖c - b‖ := norm_nonneg _
    have hprod : ‖a - b‖ * ‖c - b‖ = 2 * √2 / 3 * L := by
      rw [← Real.sqrt_sq (mul_nonneg hx hy), mul_pow, h1, h2]
      rw [show L * (8 / 9 * L) = (2 * √2 / 3 * L) ^ 2 by
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [hprod, div_eq_iff (by positivity)]
    have h2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(1 / 3) * L) * h2'
  apply Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [hcos, Real.cos_pi_div_four]

/-- Algebra of the square figure of the lemma. -/
lemma alg_sq (u0 u1 v0 v1 t s : ℝ) (o : u0 * v0 + u1 * v1 = 0) (n : u0 ^ 2 + u1 ^ 2 = v0 ^ 2 + v1 ^ 2)
    (hL : 0 < v0 ^ 2 + v1 ^ 2) (E0 : t * (u0 + v0 / 2) = v0 + s * (u0 - v0))
    (E1 : t * (u1 + v1 / 2) = v1 + s * (u1 - v1)) : s = 2 / 3 := by
  have a : (t - s) * (v0 ^ 2 + v1 ^ 2) = 0 := by
    linear_combination u0 * E0 + u1 * E1 - (t / 2 - 1 + s) * o - (t - s) * n
  have b : (t / 2 - 1 + s) * (v0 ^ 2 + v1 ^ 2) = 0 := by
    linear_combination v0 * E0 + v1 * E1 - (t - s) * o
  have a' := (mul_eq_zero.1 a).resolve_right hL.ne'
  have b' := (mul_eq_zero.1 b).resolve_right hL.ne'
  linarith

/-- Algebra of the rectangle figure. -/
lemma alg_rect (u0 u1 v0 v1 t s : ℝ) (o : u0 * v0 + u1 * v1 = 0) (n : u0 ^ 2 + u1 ^ 2 = v0 ^ 2 + v1 ^ 2)
    (hL : 0 < v0 ^ 2 + v1 ^ 2) (E0 : t * (2 * u0 + v0) = v0 + s * (u0 - v0))
    (E1 : t * (2 * u1 + v1) = v1 + s * (u1 - v1)) : s = 2 / 3 := by
  have a : (2 * t - s) * (v0 ^ 2 + v1 ^ 2) = 0 := by
    linear_combination u0 * E0 + u1 * E1 - (t - 1 + s) * o - (2 * t - s) * n
  have b : (t - 1 + s) * (v0 ^ 2 + v1 ^ 2) = 0 := by
    linear_combination v0 * E0 + v1 * E1 - (2 * t - s) * o
  have a' := (mul_eq_zero.1 a).resolve_right hL.ne'
  have b' := (mul_eq_zero.1 b).resolve_right hL.ne'
  linarith

/-- The point `H` of the lemma: `ΓK` meets `BE` two thirds of the way from `B` to `E`. -/
lemma sq_conf {Γ E Z B K H : Pt} (hsq : IsSquare Γ E Z B) (hK : K = midpoint ℝ E Z)
    (h1 : H ∈ line[ℝ, Γ, K]) (h2 : H ∈ line[ℝ, B, E]) :
    (E 0 - Γ 0) * (B 0 - Γ 0) + (E 1 - Γ 1) * (B 1 - Γ 1) = 0 ∧
      (E 0 - Γ 0) ^ 2 + (E 1 - Γ 1) ^ 2 = (B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2 ∧
      0 < (B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2 ∧
      H 0 = B 0 + 2 / 3 * (E 0 - B 0) ∧ H 1 = B 1 + 2 / 3 * (E 1 - B 1) := by
  obtain ⟨hΓE, hd, ha, hZ⟩ := hsq
  have o : (E 0 - Γ 0) * (B 0 - Γ 0) + (E 1 - Γ 1) * (B 1 - Γ 1) = 0 := by
    have := ang_right.1 ha; rw [inner_c] at this; simpa using this
  have n : (E 0 - Γ 0) ^ 2 + (E 1 - Γ 1) ^ 2 = (B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2 := by
    have := congrArg (· ^ 2) hd; simp only [dist_sq'] at this; linarith
  have hL : 0 < (B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2 := by
    have := dist_pos.2 hΓE
    have h2 := dist_sq' Γ E
    nlinarith
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h1
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h2
  have k0 : ∀ i, K i = (E i + (E i + B i - Γ i)) / 2 := by
    intro i; rw [hK, hZ, midpoint_eq_smul_add]; simp; ring
  have a0 : ∀ i, H i = Γ i + t * (K i - Γ i) := fun i => by rw [← ht, lmc]
  have b0 : ∀ i, H i = B i + s * (E i - B i) := fun i => by rw [← hs, lmc]
  have E0 : ∀ i, t * ((E i - Γ i) + (B i - Γ i) / 2) = (B i - Γ i) + s * ((E i - Γ i) - (B i - Γ i)) := by
    intro i; have := a0 i; rw [k0] at this; linear_combination b0 i - this
  have hs' := alg_sq _ _ _ _ t s o n hL (E0 0) (E0 1)
  refine ⟨o, n, hL, ?_, ?_⟩
  · rw [b0, hs']
  · rw [b0, hs']

end Ha

open Ha

/-! ## Book I -/

/-- `archimedes-on-the-equilibrium-of-planes-i-7`: For two plane figures A, B (overlapping in a null set) with incommensurable areas, any point strictly between their centres of gravity whose distances to the centres of A and B are as area B to area A is the centre of gravity of A and B together. -/
def c01 : Prop :=
  ∀ A B : Set Pt, Ha.Fig A → Ha.Fig B → MeasureTheory.volume (A ∩ B) = 0 →
    Irrational (area A / area B) → ∀ o : Pt, Sbtw ℝ (Ha.cg A) o (Ha.cg B) →
      dist o (Ha.cg A) / dist o (Ha.cg B) = area B / area A → Ha.cg (A ∪ B) = o

theorem c01_true : c01 := by
  intro A B hA hB hAB _ o ho hr
  rw [Ha.cg_union_lineMap hA hB hAB]
  obtain ⟨⟨t, ⟨ht0, ht1⟩, rfl⟩, hne1, hne2⟩ := ho
  have hd : 0 < dist (Ha.cg A) (Ha.cg B) := by
    rcases eq_or_ne (Ha.cg A) (Ha.cg B) with h | h
    · exfalso; apply hne1; rw [← h]; simp
    · exact dist_pos.2 h
  rw [dist_lineMap_left, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0, abs_of_nonneg (by linarith)] at hr
  have ht1' : t ≠ 1 := by rintro rfl; apply hne2; simp
  have h1t : 0 < 1 - t := by rcases lt_or_eq_of_le ht1 with h | h; linarith; exact absurd h ht1'
  have hA0 := hA.2.2; have hB0 := hB.2.2
  rw [mul_div_mul_right _ _ hd.ne', div_eq_div_iff h1t.ne' hA0.ne'] at hr
  congr 1
  rw [div_eq_iff (by linarith)]
  linarith

/-- `archimedes-on-the-equilibrium-of-planes-i-8`: For a plane figure W and a part R of it (both of positive area, the remainder W\R of positive area, R and W with different centres): the centre of W lies strictly between the centres of R and of W\R, and (centre of W to centre of W\R) : (centre of R to centre of W) = area R : area (W\R). -/
def c02 : Prop :=
  ∀ W R : Set Pt, Ha.Fig W → Ha.Fig R → R ⊆ W → 0 < area (W \ R) → Ha.cg R ≠ Ha.cg W →
    Sbtw ℝ (Ha.cg R) (Ha.cg W) (Ha.cg (W \ R)) ∧
      dist (Ha.cg W) (Ha.cg (W \ R)) / dist (Ha.cg R) (Ha.cg W) = area R / area (W \ R)

theorem c02_true : c02 := by
  intro W R hW hR hRW hD hne
  have hFD : Ha.Fig (W \ R) := ⟨hW.1.diff hR.1, hW.2.1.subset Set.sdiff_subset, hD⟩
  have hnull : MeasureTheory.volume (R ∩ (W \ R)) = 0 := by
    rw [Set.inter_sdiff_self]; simp
  have hU := Ha.cg_union_lineMap hR hFD hnull
  rw [Set.union_sdiff_cancel hRW] at hU
  have hR0 := hR.2.2
  have hcRD : Ha.cg R ≠ Ha.cg (W \ R) := by
    intro h; apply hne; rw [hU, ← h]; simp
  have ht0 : 0 < area (W \ R) / (area R + area (W \ R)) := by positivity
  have ht1 : area (W \ R) / (area R + area (W \ R)) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  refine ⟨?_, ?_⟩
  · rw [hU]; exact sbtw_lineMap_iff.2 ⟨hcRD, ht0, ht1⟩
  · rw [hU, dist_lineMap_right, dist_left_lineMap, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht0, abs_of_pos (by linarith), mul_div_mul_right _ _ (dist_pos.2 hcRD).ne']
    field_simp
    ring

/-- `archimedes-on-the-equilibrium-of-planes-i-9`: For a parallelogram abcd (vertices in order, a, b, c not collinear), the centre of gravity of the region lies on the segment joining the midpoints of ab and cd. -/
def c03 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] → b - a = c - d →
    Ha.cg (convexHull ℝ {a, b, c, d}) ∈ segment ℝ (midpoint ℝ a b) (midpoint ℝ c d)

theorem c03_true : c03 := by
  intro a b c d h hd
  have hd' : d = a + c - b := by
    ext i; have := congrArg (· i) hd; simp at this ⊢; linarith
  subst hd'
  rw [Ha.cg_para h]
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; simp [midpoint_eq_smul_add]; ring

/-- `archimedes-on-the-equilibrium-of-planes-i-10`: For a parallelogram abcd, the centre of gravity of the region lies on both diagonals ac and bd. -/
def c04 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] → b - a = c - d →
    Ha.cg (convexHull ℝ {a, b, c, d}) ∈ segment ℝ a c ∧ Ha.cg (convexHull ℝ {a, b, c, d}) ∈ segment ℝ b d

theorem c04_true : c04 := by
  intro a b c d h hd
  have hd' : d = a + c - b := by
    ext i; have := congrArg (· i) hd; simp at this ⊢; linarith
  subst hd'
  rw [Ha.cg_para h]
  refine ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · ext i; simp <;> ring
  · ext i; simp <;> ring

/-- `archimedes-on-the-equilibrium-of-planes-i-11`: For similar triangles abc and a'b'c' (sides proportional) with points p, p' inside them similarly situated (equal angles to homologous sides), if p is the centroid of abc then p' is the centroid of a'b'c'. -/
def c05 : Prop :=
  ∀ a b c a' b' c' p p' : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![a', b', c'] →
    Ha.SimTri a b c a' b' c' → p ∈ convexHull ℝ {a, b, c} → p' ∈ convexHull ℝ {a', b', c'} →
      Ha.SimSit a b c p a' b' c' p' → p = Ha.cg (convexHull ℝ {a, b, c}) →
        p' = Ha.cg (convexHull ℝ {a', b', c'})

/-- `archimedes-on-the-equilibrium-of-planes-i-12`: For similar triangles abc, a'b'c': if the centre of gravity of abc lies on the segment from a to the midpoint of bc, then that of a'b'c' lies on the segment from a' to the midpoint of b'c'. -/
def c06 : Prop :=
  ∀ a b c a' b' c' : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![a', b', c'] →
    Ha.SimTri a b c a' b' c' → Ha.cg (convexHull ℝ {a, b, c}) ∈ segment ℝ a (midpoint ℝ b c) →
      Ha.cg (convexHull ℝ {a', b', c'}) ∈ segment ℝ a' (midpoint ℝ b' c')

/-- `archimedes-on-the-equilibrium-of-planes-i-13`: The centre of gravity of a (non-degenerate) triangle abc lies on the segment from a to the midpoint of bc. -/
def c07 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    Ha.cg (convexHull ℝ {a, b, c}) ∈ segment ℝ a (midpoint ℝ b c)

theorem c07_true : c07 := by
  intro a b c h
  rw [Ha.cg_tri h]
  refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; simp [midpoint_eq_smul_add]; ring

theorem c06_true : c06 := fun a b c a' b' c' _ h' _ _ => c07_true a' b' c' h'

/-- `archimedes-on-the-equilibrium-of-planes-i-14`: The centre of gravity of a triangle abc lies on each of the three segments from a vertex to the midpoint of the opposite side. -/
def c08 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] →
    Ha.cg (convexHull ℝ {a, b, c}) ∈ segment ℝ a (midpoint ℝ b c) ∧
      Ha.cg (convexHull ℝ {a, b, c}) ∈ segment ℝ b (midpoint ℝ c a) ∧
      Ha.cg (convexHull ℝ {a, b, c}) ∈ segment ℝ c (midpoint ℝ a b)

theorem c08_true : c08 := by
  intro a b c h
  rw [Ha.cg_tri h]
  refine ⟨⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
  · ext i; simp [midpoint_eq_smul_add]; ring

/-- `archimedes-on-the-equilibrium-of-planes-i-15`: For a trapezium abcd with dc parallel to ab and shorter (c - d = r(b - a), 0 < r < 1, a, b, c not collinear), the centre of gravity g of the region lies on the segment from the midpoint N of dc to the midpoint M of ab, and Ng : gM = (2·ab + dc) : (2·dc + ab). -/
def c09 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] → ∀ r : ℝ, 0 < r → r < 1 → c - d = r • (b - a) →
    Ha.cg (convexHull ℝ {a, b, c, d}) ∈ segment ℝ (midpoint ℝ d c) (midpoint ℝ a b) ∧
      dist (midpoint ℝ d c) (Ha.cg (convexHull ℝ {a, b, c, d})) /
          dist (Ha.cg (convexHull ℝ {a, b, c, d})) (midpoint ℝ a b) =
        (2 * dist a b + dist d c) / (2 * dist d c + dist a b)

theorem c09_true : c09 := by
  intro a b c d h r hr0 hr1 hcd
  obtain ⟨hull, FQ, cQ⟩ := Ha.Qr_cg r hr0 hr1
  have hc : c = d + r • (b - a) := by rw [← hcd]; abel
  subst hc
  have hcross : cross (b - a) (d - a) ≠ 0 := by
    have := Ha.cross_ne h
    intro h0; apply this
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination -h0
  have hab : a ≠ b := by rintro rfl; apply hcross; simp [cross]
  have hT : convexHull ℝ {a, b, d + r • (b - a), d} = aff a (b - a) (d - a) '' Ha.Qr r := by
    rw [← hull, AffineMap.image_convexHull]
    have i1 : aff a (b - a) (d - a) !₂[0, 0] = a := by ext i; simp [Ha.coord]
    have i2 : aff a (b - a) (d - a) !₂[1, 0] = b := by ext i; simp [Ha.coord]
    have i3 : aff a (b - a) (d - a) !₂[r, 1] = d + r • (b - a) := by ext i; simp [Ha.coord]; ring
    have i4 : aff a (b - a) (d - a) !₂[0, 1] = d := by ext i; simp [Ha.coord]
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, i1, i2, i3, i4]
  rw [hT, (Ha.cg_aff FQ a (b - a) (d - a) hcross).2.2, cQ]
  have h1r : (0 : ℝ) < 1 + r := by linarith
  set l : ℝ := (r + 2) / (3 * (1 + r)) with hl
  have hg : aff a (b - a) (d - a) !₂[(1 + r + r ^ 2) / (3 * (1 + r)), (1 + 2 * r) / (3 * (1 + r))] =
      AffineMap.lineMap (midpoint ℝ d (d + r • (b - a))) (midpoint ℝ a b) l := by
    ext i
    rw [Ha.coord, Ha.lmc, Ha.midc, Ha.midc, hl]
    simp only [Ha.mk0, Ha.mk1, Ha.vc0, Ha.vc1, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [hg]
  have hl0 : 0 < l := by positivity
  have h1l : 1 - l = (2 * r + 1) / (3 * (1 + r)) := by rw [hl]; field_simp; ring
  have hl1 : 0 < 1 - l := by rw [h1l]; positivity
  have hNM : midpoint ℝ d (d + r • (b - a)) ≠ midpoint ℝ a b := by
    intro hEq; apply hcross
    have e0 := congrArg (· 0) hEq
    have e1 := congrArg (· 1) hEq
    simp only [Ha.midc, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1
    simp only [cross, PiLp.sub_apply]
    linear_combination (b 0 - a 0) * e1 - (b 1 - a 1) * e0
  refine ⟨?_, ?_⟩
  · rw [segment_eq_image_lineMap]; exact ⟨l, ⟨hl0.le, by linarith⟩, rfl⟩
  · have hdc : dist d (d + r • (b - a)) = r * dist a b := by
      rw [dist_eq_norm, show d - (d + r • (b - a)) = -(r • (b - a)) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr0, dist_eq_norm']
    rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0,
      abs_of_pos hl1, mul_div_mul_right _ _ (dist_ne_zero.2 hNM), hdc, h1l, hl]
    have hAB : 0 < dist a b := dist_pos.2 hab
    have h2 : 2 * (r * dist a b) + dist a b ≠ 0 := by positivity
    have h3 : (2 : ℝ) * r + 1 ≠ 0 := by positivity
    field_simp
    ring

/-! ## Book II -/

/-- `archimedes-on-the-equilibrium-of-planes-ii-1`: Two parabolic segments overlapping in a null set with distinct centroids: the centroid of their union lies strictly between theirs and divides the joining segment inversely as their areas. -/
def c10 : Prop :=
  ∀ v e w v' e' w' : Pt, cross e w ≠ 0 → cross e' w' ≠ 0 →
    MeasureTheory.volume (Ha.seg v e w ∩ Ha.seg v' e' w') = 0 → Ha.cg (Ha.seg v e w) ≠ Ha.cg (Ha.seg v' e' w') →
      Sbtw ℝ (Ha.cg (Ha.seg v e w)) (Ha.cg (Ha.seg v e w ∪ Ha.seg v' e' w')) (Ha.cg (Ha.seg v' e' w')) ∧
        dist (Ha.cg (Ha.seg v e w)) (Ha.cg (Ha.seg v e w ∪ Ha.seg v' e' w')) /
            dist (Ha.cg (Ha.seg v e w ∪ Ha.seg v' e' w')) (Ha.cg (Ha.seg v' e' w')) =
          area (Ha.seg v' e' w') / area (Ha.seg v e w)

theorem c10_true : c10 := by
  intro v e w v' e' w' h h' hnull hne
  have hA := (Ha.cg_aff Ha.S0_fig v e w h).1
  have hB := (Ha.cg_aff Ha.S0_fig v' e' w' h').1
  rw [← Ha.seg] at hA hB
  rw [Ha.cg_union_lineMap hA hB hnull]
  have hA0 := hA.2.2; have hB0 := hB.2.2
  have ht0 : 0 < area (Ha.seg v' e' w') / (area (Ha.seg v e w) + area (Ha.seg v' e' w')) := by positivity
  have ht1 : area (Ha.seg v' e' w') / (area (Ha.seg v e w) + area (Ha.seg v' e' w')) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  refine ⟨sbtw_lineMap_iff.2 ⟨hne, ht0, ht1⟩, ?_⟩
  have hS : area (Ha.seg v e w) + area (Ha.seg v' e' w') ≠ 0 := by linarith
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ht0, abs_of_pos (by linarith), mul_div_mul_right _ _ (dist_pos.2 hne).ne',
    one_sub_div hS, add_sub_cancel_right, div_div_div_cancel_right₀ hS]

/-- `archimedes-on-the-equilibrium-of-planes-ii-2`: For a parabolic segment with vertex v, half-base e and diameter w, and the figure inscribed in the recognised manner after n steps, each chord joining the angles at parameters -k/2^n and k/2^n is parallel to the base, its midpoint lies on the diameter segment from v to v+w, and successive midpoints cut the diameter in the ratios of successive odd numbers starting from the vertex. -/
def c11 : Prop :=
  ∀ v e w : Pt, cross e w ≠ 0 → ∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ n →
    line[ℝ, aff v e w (Ha.pt (-(k : ℝ) / 2 ^ n)), aff v e w (Ha.pt ((k : ℝ) / 2 ^ n))] ∥
        line[ℝ, aff v e w (Ha.pt (-1)), aff v e w (Ha.pt 1)] ∧
      midpoint ℝ (aff v e w (Ha.pt (-(k : ℝ) / 2 ^ n))) (aff v e w (Ha.pt ((k : ℝ) / 2 ^ n))) ∈
        segment ℝ v (v + w) ∧
      dist (midpoint ℝ (aff v e w (Ha.pt (-((k - 1 : ℕ) : ℝ) / 2 ^ n)))
          (aff v e w (Ha.pt (((k - 1 : ℕ) : ℝ) / 2 ^ n))))
        (midpoint ℝ (aff v e w (Ha.pt (-(k : ℝ) / 2 ^ n))) (aff v e w (Ha.pt ((k : ℝ) / 2 ^ n)))) =
      (2 * k - 1) * dist v
        (midpoint ℝ (aff v e w (Ha.pt (-1 / 2 ^ n))) (aff v e w (Ha.pt (1 / 2 ^ n))))

theorem c11_true : c11 := by
  intro v e w h n k hk1 hkN
  have mid : ∀ t : ℝ, midpoint ℝ (aff v e w (Ha.pt (-t))) (aff v e w (Ha.pt t)) =
      AffineMap.lineMap v (v + w) (t ^ 2) := by
    intro t; ext i; rw [Ha.lmc, midpoint_eq_smul_add]; simp [Ha.coord, Ha.pt]; ring
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hkN' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hkN
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  refine ⟨?_, ?_, ?_⟩
  · rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
    have e1 : aff v e w (Ha.pt (-(k : ℝ) / 2 ^ n)) -ᵥ aff v e w (Ha.pt ((k : ℝ) / 2 ^ n)) =
        (-(2 * (k : ℝ) / 2 ^ n)) • e := by
      rw [vsub_eq_sub]; ext i; simp [Ha.coord, Ha.pt]; ring
    have e2 : aff v e w (Ha.pt (-1)) -ᵥ aff v e w (Ha.pt 1) = (-2 : ℝ) • e := by
      rw [vsub_eq_sub]; ext i; simp [Ha.coord, Ha.pt]; ring
    rw [e1, e2, Submodule.span_singleton_smul_eq, Submodule.span_singleton_smul_eq]
    · exact isUnit_iff_ne_zero.2 (by norm_num)
    · have : (0 : ℝ) < k := by linarith
      exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 (by positivity))
  · rw [show -(k : ℝ) / 2 ^ n = -((k : ℝ) / 2 ^ n) by ring, mid]
    apply Ha.lineMap_mem_seg
    · positivity
    · rw [div_pow]; rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ (by positivity) hkN' 2
  · rw [show -((k - 1 : ℕ) : ℝ) / 2 ^ n = -(((k - 1 : ℕ) : ℝ) / 2 ^ n) by ring,
      show -(k : ℝ) / 2 ^ n = -((k : ℝ) / 2 ^ n) by ring,
      show (-1 : ℝ) / 2 ^ n = -(1 / 2 ^ n) by ring, mid, mid, mid]
    rw [dist_lineMap_lineMap, dist_left_lineMap, Real.dist_eq, Real.norm_eq_abs, ← mul_assoc]
    congr 1
    push_cast [Nat.cast_sub hk1]
    rw [abs_of_nonpos, abs_of_nonneg (by positivity)]
    · field_simp; ring
    · rw [div_pow, div_pow, ← sub_div, div_nonpos_iff]
      right; exact ⟨by nlinarith, by positivity⟩

/-- `archimedes-on-the-equilibrium-of-planes-ii-3`: For similar parabolic segments and figures inscribed in the recognised manner with the same number of steps, both figures' centroids lie on their diameters at the same fraction rho in [0,1] from the vertex. -/
def c12 : Prop :=
  ∀ v e w v' e' w' : Pt, cross e w ≠ 0 → cross e' w' ≠ 0 → Ha.SimSeg e w e' w' → ∀ n : ℕ,
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ Ha.cg (Ha.insc v e w n) = AffineMap.lineMap v (v + w) ρ ∧
      Ha.cg (Ha.insc v' e' w' n) = AffineMap.lineMap v' (v' + w') ρ

theorem c12_true : c12 := by
  intro v e w v' e' w' h h' _ n
  have hK := Ha.cg_mem (Ha.F0_fig n) Ha.Kconv Ha.Kclosed (Ha.pts_K n)
  exact ⟨_, hK.1, hK.2, Ha.cg_insc v e w n h, Ha.cg_insc v' e' w' n h'⟩

/-- `archimedes-on-the-equilibrium-of-planes-ii-4`: The centroid of any parabolic segment lies on its diameter (the segment from vertex to base midpoint). -/
def c13 : Prop :=
  ∀ v e w : Pt, cross e w ≠ 0 → Ha.cg (Ha.seg v e w) ∈ segment ℝ v (v + w)

theorem c13_true : c13 := by
  intro v e w h
  rw [Ha.cg_seg v e w h]
  exact Ha.lineMap_mem_seg v w Ha.cg_S0_1.1 Ha.cg_S0_1.2

/-- `archimedes-on-the-equilibrium-of-planes-ii-5`: For any parabolic segment and any figure inscribed in it in the recognised manner, the segment's centroid is strictly nearer the vertex than the figure's centroid. -/
def c14 : Prop :=
  ∀ v e w : Pt, cross e w ≠ 0 → ∀ n : ℕ, dist v (Ha.cg (Ha.seg v e w)) < dist v (Ha.cg (Ha.insc v e w n))

/-- `archimedes-on-the-equilibrium-of-planes-ii-6`: For any parabolic segment and any epsilon>0 some figure inscribed in the recognised manner has its centroid within epsilon of the segment's centroid. -/
def c15 : Prop :=
  ∀ v e w : Pt, cross e w ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
    dist (Ha.cg (Ha.seg v e w)) (Ha.cg (Ha.insc v e w n)) < ε

/-- `archimedes-on-the-equilibrium-of-planes-ii-7`: For similar parabolic segments both centroids lie on their diameters at the same fraction rho in [0,1] from the vertex. -/
def c16 : Prop :=
  ∀ v e w v' e' w' : Pt, cross e w ≠ 0 → cross e' w' ≠ 0 → Ha.SimSeg e w e' w' →
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ Ha.cg (Ha.seg v e w) = AffineMap.lineMap v (v + w) ρ ∧
      Ha.cg (Ha.seg v' e' w') = AffineMap.lineMap v' (v' + w') ρ

theorem c16_true : c16 := by
  intro v e w v' e' w' h h' _
  exact ⟨_, Ha.cg_S0_1.1, Ha.cg_S0_1.2, Ha.cg_seg v e w h, Ha.cg_seg v' e' w' h'⟩

/-- `archimedes-on-the-equilibrium-of-planes-ii-8`: The centroid of any parabolic segment lies on its diameter with the part toward the vertex 3/2 of the part toward the base. -/
def c17 : Prop :=
  ∀ v e w : Pt, cross e w ≠ 0 →
    Wbtw ℝ v (Ha.cg (Ha.seg v e w)) (v + w) ∧
      dist v (Ha.cg (Ha.seg v e w)) = 3 / 2 * dist (Ha.cg (Ha.seg v e w)) (v + w)

theorem c17_true : c17 := by
  intro v e w h
  rw [Ha.cg_seg_val v e w h]
  refine ⟨⟨3 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  rw [dist_left_lineMap, dist_lineMap_right]
  norm_num
  ring

/-- `archimedes-on-the-equilibrium-of-planes-ii-9`: If a > b > c > d > 0, a:b = b:c = c:d, x > 0 with d:(a-d) = x:(3/5)(a-c), and y > 0 with (2a+4b+6c+3d):(5a+10b+10c+5d) = y:(a-c), then x + y = (2/5)a. -/
def c18 : Prop :=
  ∀ a b c d x y : ℝ, 0 < d → d < c → c < b → b < a → a / b = b / c → b / c = c / d → 0 < x → 0 < y →
    d / (a - d) = x / (3 / 5 * (a - c)) →
    (2 * a + 4 * b + 6 * c + 3 * d) / (5 * a + 10 * b + 10 * c + 5 * d) = y / (a - c) →
    x + y = 2 / 5 * a

theorem c18_true : c18 := by
  intro a b c d x y hd hdc hcb hba h1 h2 _ _ hx hy
  have ha : 0 < a := by linarith
  obtain ⟨q, rfl⟩ : ∃ q, b = a * q := ⟨b / a, by field_simp⟩
  have hq0 : 0 < q := by
    by_contra hq; push Not at hq; nlinarith
  have hq1 : q < 1 := by by_contra hq; push Not at hq; nlinarith
  have hc : c = a * q ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by linarith)] at h1
    apply mul_left_cancel₀ ha.ne'; linear_combination h1
  subst hc
  have hd' : d = a * q ^ 3 := by
    rw [div_eq_div_iff (by positivity) (by linarith)] at h2
    apply mul_left_cancel₀ (by positivity : a * q ≠ 0); linear_combination h2
  subst hd'
  have hq3 : q ^ 3 < 1 := by nlinarith [pow_pos hq0 2]
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hD1 : a - a * q ^ 3 ≠ 0 := by nlinarith
  have hD2 : 3 / 5 * (a - a * q ^ 2) ≠ 0 := by nlinarith
  have hD3 : 5 * a + 10 * (a * q) + 10 * (a * q ^ 2) + 5 * (a * q ^ 3) ≠ 0 := by positivity
  have hD4 : a - a * q ^ 2 ≠ 0 := by nlinarith
  rw [div_eq_div_iff hD1 hD2] at hx
  rw [div_eq_div_iff hD3 hD4] at hy
  have hx' : x = a * q ^ 3 * (3 / 5 * (a - a * q ^ 2)) / (a - a * q ^ 3) := by
    rw [eq_div_iff hD1]; linear_combination -hx
  have hy' : y = (2 * a + 4 * (a * q) + 6 * (a * q ^ 2) + 3 * (a * q ^ 3)) * (a - a * q ^ 2) /
      (5 * a + 10 * (a * q) + 10 * (a * q ^ 2) + 5 * (a * q ^ 3)) := by
    rw [eq_div_iff hD3]; linear_combination -hy
  rw [hx', hy']
  have e1 : (1 : ℝ) + q + q ^ 2 ≠ 0 := by positivity
  have e2 : (1 : ℝ) - q ≠ 0 := by linarith
  have e3 : (1 : ℝ) + q ≠ 0 := by linarith
  rw [show a - a * q ^ 3 = a * (1 - q) * (1 + q + q ^ 2) by ring,
    show 5 * a + 10 * (a * q) + 10 * (a * q ^ 2) + 5 * (a * q ^ 3) = 5 * a * (1 + q) * (1 + q + q ^ 2) by ring]
  field_simp
  ring

/-- `archimedes-on-the-equilibrium-of-planes-ii-10`: For the frustum of a parabolic segment between its base (length B) and a parallel chord (length b), the centroid lies on the middle fifth PQ of the frustum's diameter with Pg : gQ = B^2(2b+B) : b^2(2B+b), P nearer the lesser base. -/
def c19 : Prop :=
  ∀ (v e w : Pt) (u : ℝ), cross e w ≠ 0 → 0 < u → u < 1 →
    Wbtw ℝ (AffineMap.lineMap (v + u ^ 2 • w) (v + w) (2 / 5 : ℝ))
        (Ha.cg (aff v e w '' {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1}))
        (AffineMap.lineMap (v + u ^ 2 • w) (v + w) (3 / 5 : ℝ)) ∧
      dist (AffineMap.lineMap (v + u ^ 2 • w) (v + w) (2 / 5 : ℝ))
          (Ha.cg (aff v e w '' {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1})) /
        dist (Ha.cg (aff v e w '' {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1}))
          (AffineMap.lineMap (v + u ^ 2 • w) (v + w) (3 / 5 : ℝ)) =
      dist (v - e + w) (v + e + w) ^ 2 *
          (2 * dist (v - u • e + u ^ 2 • w) (v + u • e + u ^ 2 • w) + dist (v - e + w) (v + e + w)) /
        (dist (v - u • e + u ^ 2 • w) (v + u • e + u ^ 2 • w) ^ 2 *
          (2 * dist (v - e + w) (v + e + w) + dist (v - u • e + u ^ 2 • w) (v + u • e + u ^ 2 • w)))

theorem c19_true : c19 := by
  intro v e w u h hu0 hu1
  obtain ⟨FF, f0, f1⟩ := Ha.frustum u hu0 hu1
  have hcg := (Ha.cg_aff FF v e w h).2.2
  set c := Ha.cg {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1} 1 with hc
  have hu2 : u ^ 2 < 1 := by nlinarith
  have hg : Ha.cg (aff v e w '' {x : Pt | x 0 ^ 2 ≤ x 1 ∧ u ^ 2 ≤ x 1 ∧ x 1 ≤ 1}) =
      AffineMap.lineMap v (v + w) c := by
    rw [hcg]; ext i; rw [Ha.coord, Ha.lmc, f0, ← hc]; simp only [PiLp.add_apply]; ring
  have hP : AffineMap.lineMap (v + u ^ 2 • w) (v + w) (2 / 5 : ℝ) =
      AffineMap.lineMap v (v + w) (u ^ 2 + 2 / 5 * (1 - u ^ 2)) := by
    ext i; simp only [Ha.lmc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hQ : AffineMap.lineMap (v + u ^ 2 • w) (v + w) (3 / 5 : ℝ) =
      AffineMap.lineMap v (v + w) (u ^ 2 + 3 / 5 * (1 - u ^ 2)) := by
    ext i; simp only [Ha.lmc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hD3 : (1 : ℝ) + u + u ^ 2 ≠ 0 := by positivity
  have hp' : c - (u ^ 2 + 2 / 5 * (1 - u ^ 2)) = (1 - u) * (1 + 2 * u) / (5 * (1 + u + u ^ 2)) := by
    rw [f1]; field_simp; ring
  have hq' : (u ^ 2 + 3 / 5 * (1 - u ^ 2)) - c = u ^ 2 * (1 - u) * (2 + u) / (5 * (1 + u + u ^ 2)) := by
    rw [f1]; field_simp; ring
  have hp0 : 0 < (1 - u) * (1 + 2 * u) / (5 * (1 + u + u ^ 2)) :=
    div_pos (mul_pos (by linarith) (by positivity)) (by positivity)
  have hq0 : 0 < u ^ 2 * (1 - u) * (2 + u) / (5 * (1 + u + u ^ 2)) :=
    div_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by positivity)) (by positivity)
  have hw : w ≠ 0 := by rintro rfl; apply h; simp [cross]
  have he : e ≠ 0 := by rintro rfl; apply h; simp [cross]
  have hE : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he
  have hEp : 0 < ‖e‖ := norm_pos_iff.2 he
  have hDd : dist v (v + w) ≠ 0 := by
    rw [dist_ne_zero]; intro h'; apply hw
    have := congrArg (· - v) h'; simpa using this.symm
  have hB : dist (v - e + w) (v + e + w) = 2 * ‖e‖ := by
    rw [dist_eq_norm, show v - e + w - (v + e + w) = (-2 : ℝ) • e by ext i; simp; ring, norm_smul]
    norm_num
  have hb : dist (v - u • e + u ^ 2 • w) (v + u • e + u ^ 2 • w) = 2 * u * ‖e‖ := by
    rw [dist_eq_norm, show v - u • e + u ^ 2 • w - (v + u • e + u ^ 2 • w) = (-2 * u) • e by
      ext i; simp; ring, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  rw [hg, hP, hQ, hB, hb]
  have h1u : (1 : ℝ) - u ^ 2 ≠ 0 := by linarith
  refine ⟨⟨(c - (u ^ 2 + 2 / 5 * (1 - u ^ 2))) * 5 / (1 - u ^ 2), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith
  · ext i; simp only [Ha.lmc]; field_simp; ring
  · rw [dist_lineMap_lineMap, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq,
      mul_div_mul_right _ _ hDd, abs_of_neg (by linarith), abs_of_neg (by linarith), neg_sub, neg_sub,
      hp', hq']
    have hu : u ≠ 0 := hu0.ne'
    have h1 : (1 : ℝ) - u ≠ 0 := by linarith
    have h2 : (2 : ℝ) + u ≠ 0 := by linarith
    have h3 : 2 * (2 * ‖e‖) + 2 * u * ‖e‖ ≠ 0 := by positivity
    have h4 : 2 * (2 * u * ‖e‖) + 2 * ‖e‖ ≠ 0 := by positivity
    field_simp
    ring

/-! ## Heron, *Metrica* I.26: Archimedes, *On Plinthides and Cylinders* -/

/-- **archimedes-plinthides-and-cylinders-pi-limits** (Heron, *Metrica* I.26).
"The same Archimedes shows in the book on plinthides and cylinders that the perimeter of every circle has to the
diameter a ratio greater than that of 211875 to 67441, and less than that of 197888 to 62351."
As transmitted (R7): `211875/67441 < π < 197888/62351`. -/
def c20 : Prop := (211875 / 67441 : ℝ) < Real.pi ∧ Real.pi < 197888 / 62351

theorem c20_false : ¬ c20 := by
  rintro ⟨h, -⟩
  have h1 := Real.pi_lt_d6
  have h2 : (3.141593 : ℝ) < 211875 / 67441 := by norm_num
  linarith

/-! ## The *Stomachion* -/

/-- **archimedes-stomachion-lemma** (*Stomachion*, the preliminary theorem).
"Let there be a right-angled parallelogram ΖΓ, and let ΕΖ be bisected at Κ, and let ΓΚ, ΒΕ be joined from Γ, Ε;
it is to be shown that ΓΒ is greater than ΒΗ."
The parallelogram is the square `ΓΕΖΒ` (vertices in order; the proof takes the angles at `Β` to be half right
and says the parallelogram is supposed equilateral). With `Κ` the midpoint of `ΕΖ` and `Η` the meeting point of
`ΓΚ` and `ΒΕ`: `ΒΗ < ΓΒ`. -/
def c22 : Prop :=
  ∀ Γ E Z B K H : Pt, Ha.IsSquare Γ E Z B → K = midpoint ℝ E Z → H ∈ line[ℝ, Γ, K] → H ∈ line[ℝ, B, E] →
    dist B H < dist Γ B

theorem c22_true : c22 := by
  intro Γ E Z B K H hsq hK h1 h2
  obtain ⟨o, n, hL, hH0, hH1⟩ := Ha.sq_conf hsq hK h1 h2
  rw [dist_eq', dist_eq']
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [hH0, hH1]
  nlinarith

/-- **archimedes-stomachion-lemma-cor** (*Stomachion*, after the lemma).
"If then ΓΗ is bisected at Χ, the angle ΓΧΒ will be obtuse ... and the next one acute; and the angle ΓΒΗ is half
a right angle, the parallelogram being supposed equilateral; and ΒΧΗ is acute."
In the configuration of the lemma, with `Χ` the midpoint of `ΓΗ`: `ΓΧΒ` is obtuse, `ΒΧΗ` acute, and `ΓΒΗ` is
half a right angle. -/
def c23 : Prop :=
  ∀ Γ E Z B K H X : Pt, Ha.IsSquare Γ E Z B → K = midpoint ℝ E Z → H ∈ line[ℝ, Γ, K] → H ∈ line[ℝ, B, E] →
    X = midpoint ℝ Γ H →
    Real.pi / 2 < ∠ Γ X B ∧ ∠ B X H < Real.pi / 2 ∧ ∠ Γ B H = Real.pi / 4

theorem c23_true : c23 := by
  intro Γ E Z B K H X hsq hK h1 h2 hX
  obtain ⟨o, n, hL, hH0, hH1⟩ := Ha.sq_conf hsq hK h1 h2
  have x0 : X 0 = (Γ 0 + H 0) / 2 := by rw [hX, midpoint_eq_smul_add]; simp; ring
  have x1 : X 1 = (Γ 1 + H 1) / 2 := by rw [hX, midpoint_eq_smul_add]; simp; ring
  refine ⟨Ha.ang_obtuse ?_, Ha.ang_acute ?_, Ha.ang_quarter ((B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2) hL ?_ ?_ ?_⟩
  · rw [Ha.inner_c]; simp only [PiLp.sub_apply]; rw [x0, x1, hH0, hH1]; nlinarith
  · rw [Ha.inner_c]; simp only [PiLp.sub_apply]; rw [x0, x1, hH0, hH1]; nlinarith
  · rw [Ha.nsq]; simp only [PiLp.sub_apply]; ring
  · rw [Ha.nsq]; simp only [PiLp.sub_apply]; rw [hH0, hH1]; nlinarith
  · rw [Ha.inner_c]; simp only [PiLp.sub_apply]; rw [hH0, hH1]; nlinarith

/-- **archimedes-stomachion-construction** (*Stomachion*, the construction of the figure).
"Let there be a rectangle ΑΒ having ΓΑ double of ΓΒ ... let ΓΑ be bisected at Ε, and through Ε let ΕΖ be drawn
parallel to ΒΓ; then ΓΖ, ΖΑ are squares. Let the diagonals ΓΔ, ΒΕ, ΕΔ be drawn ..."
The drawings are posits; the asserted clause is that `ΓΖ`, `ΖΑ` are squares: for the rectangle `ΓΑΔΒ` (vertices
in order) with `ΓΑ = 2 ΓΒ`, `Ε` the midpoint of `ΓΑ` and `Ζ` on `ΒΔ` with `ΕΖ ∥ ΒΓ`, the quadrilaterals `ΓΕΖΒ`
and `ΕΑΔΖ` are squares. -/
def c24 : Prop :=
  ∀ Γ A Δ B E Z : Pt, Γ ≠ B → ∠ A Γ B = Real.pi / 2 → Δ = A + B - Γ → dist Γ A = 2 * dist Γ B →
    E = midpoint ℝ Γ A → Z ∈ line[ℝ, B, Δ] → E ≠ Z → line[ℝ, E, Z] ∥ line[ℝ, B, Γ] →
      Ha.IsSquare Γ E Z B ∧ Ha.IsSquare E A Δ Z

theorem c24_true : c24 := by
  intro Γ A Δ B E Z hΓB ha hΔ hd hE hZ hEZ hpar
  have o : (A 0 - Γ 0) * (B 0 - Γ 0) + (A 1 - Γ 1) * (B 1 - Γ 1) = 0 := by
    have := Ha.ang_right.1 ha; rw [Ha.inner_c] at this; simpa using this
  have n : (A 0 - Γ 0) ^ 2 + (A 1 - Γ 1) ^ 2 = 4 * ((B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2) := by
    have := congrArg (· ^ 2) hd; simp only [mul_pow, Ha.dist_sq'] at this; linarith
  have hL : 0 < (B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2 := by
    have := dist_pos.2 hΓB; have h2 := Ha.dist_sq' Γ B; nlinarith
  have e0 : ∀ i, E i = (Γ i + A i) / 2 := by intro i; rw [hE, midpoint_eq_smul_add]; simp; ring
  have d0 : ∀ i, Δ i = A i + B i - Γ i := by intro i; rw [hΔ]; simp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
  have z0 : ∀ i, Z i = B i + r * (Δ i - B i) := fun i => by rw [← hr, Ha.lmc]
  have hv := AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq.1 hpar
  have hm : Z -ᵥ E ∈ vectorSpan ℝ ({B, Γ} : Set Pt) := hv ▸ vsub_rev_mem_vectorSpan_pair ℝ E Z
  obtain ⟨c, hc⟩ := mem_vectorSpan_pair.1 hm
  have c0 : ∀ i, Z i - E i = c * (B i - Γ i) := by
    intro i; have := congrArg (· i) hc; simp at this; linarith
  -- `r = 1/2`, so `Z = E + B - Γ`
  have hr2 : (2 * r - 1) * ((A 0 - Γ 0) ^ 2 + (A 1 - Γ 1) ^ 2) = 0 := by
    have q0 := c0 0; have q1 := c0 1
    rw [z0, d0, e0] at q0; rw [z0, d0, e0] at q1
    linear_combination 2 * (A 0 - Γ 0) * q0 + 2 * (A 1 - Γ 1) * q1 + 2 * (c - 1) * o
  have hA : 0 < (A 0 - Γ 0) ^ 2 + (A 1 - Γ 1) ^ 2 := by linarith
  have hr' : r = 1 / 2 := by have := (mul_eq_zero.1 hr2).resolve_right hA.ne'; linarith
  have hZ' : ∀ i, Z i = E i + B i - Γ i := by intro i; rw [z0, d0, e0, hr']; ring
  have hZv : Z = E + B - Γ := by ext i; rw [hZ']; simp
  have hΔv : Δ = A + Z - E := by
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply]; rw [d0, hZ']; ring
  refine ⟨⟨?_, ?_, ?_, hZv⟩, ⟨?_, ?_, ?_, hΔv⟩⟩
  · intro h; apply hΓB
    have h0 := e0 0; have h1 := e0 1; rw [← h] at h0 h1
    have : (A 0 - Γ 0) = 0 ∧ (A 1 - Γ 1) = 0 := ⟨by linarith, by linarith⟩
    nlinarith [this.1, this.2]
  · rw [dist_eq', dist_eq', e0, e0]; congr 1; nlinarith
  · rw [Ha.ang_right, Ha.inner_c]; simp only [PiLp.sub_apply]; rw [e0, e0]; nlinarith
  · intro h
    have h0 := e0 0; have h1 := e0 1; rw [h] at h0 h1
    have : (A 0 - Γ 0) = 0 ∧ (A 1 - Γ 1) = 0 := ⟨by linarith, by linarith⟩
    nlinarith [this.1, this.2]
  · rw [dist_eq', dist_eq', e0, e0, hZ', hZ', e0, e0]; congr 1; nlinarith
  · rw [Ha.ang_right, Ha.inner_c]; simp only [PiLp.sub_apply]; rw [hZ', hZ', e0, e0]; nlinarith

/-- **archimedes-stomachion-triangle-bgth** (*Stomachion*, after the construction).
"By the preceding theorem, then, in the triangle ΒΓΘ the angle at Θ is obtuse and the remaining ones acute."
In the rectangle `ΓΑΔΒ` with `ΓΑ = 2 ΓΒ`, `Ε` the midpoint of `ΓΑ`, `Η` the meeting point of the diagonals `ΓΔ`
and `ΒΕ`, and `Θ` the midpoint of `ΓΗ`: in the triangle `ΒΓΘ` the angle at `Θ` is obtuse and those at `Β`, `Γ`
are acute. -/
def c25 : Prop :=
  ∀ Γ A Δ B E H Θ : Pt, Γ ≠ B → ∠ A Γ B = Real.pi / 2 → Δ = A + B - Γ → dist Γ A = 2 * dist Γ B →
    E = midpoint ℝ Γ A → H ∈ line[ℝ, Γ, Δ] → H ∈ line[ℝ, B, E] → Θ = midpoint ℝ Γ H →
      Real.pi / 2 < ∠ B Θ Γ ∧ ∠ Θ B Γ < Real.pi / 2 ∧ ∠ Θ Γ B < Real.pi / 2

theorem c25_true : c25 := by
  intro Γ A Δ B E H Θ hΓB ha hΔ hd hE h1 h2 hΘ
  have e0 : ∀ i, E i = (Γ i + A i) / 2 := by intro i; rw [hE, midpoint_eq_smul_add]; simp; ring
  have o : (E 0 - Γ 0) * (B 0 - Γ 0) + (E 1 - Γ 1) * (B 1 - Γ 1) = 0 := by
    have := Ha.ang_right.1 ha; rw [Ha.inner_c] at this; simp at this; rw [e0, e0]; linarith
  have n : (E 0 - Γ 0) ^ 2 + (E 1 - Γ 1) ^ 2 = (B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2 := by
    have := congrArg (· ^ 2) hd; simp only [mul_pow, Ha.dist_sq'] at this; rw [e0, e0]; linarith
  have hL : 0 < (B 0 - Γ 0) ^ 2 + (B 1 - Γ 1) ^ 2 := by
    have := dist_pos.2 hΓB; have h2 := Ha.dist_sq' Γ B; nlinarith
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h1
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h2
  have a0 : ∀ i, H i = Γ i + t * (Δ i - Γ i) := fun i => by rw [← ht, Ha.lmc]
  have b0 : ∀ i, H i = B i + s * (E i - B i) := fun i => by rw [← hs, Ha.lmc]
  have d0 : ∀ i, Δ i = A i + B i - Γ i := by intro i; rw [hΔ]; simp
  have E0 : ∀ i, t * (2 * (E i - Γ i) + (B i - Γ i)) = (B i - Γ i) + s * ((E i - Γ i) - (B i - Γ i)) := by
    intro i; linear_combination b0 i - a0 i + 2 * t * e0 i - t * d0 i
  have hs' := Ha.alg_rect _ _ _ _ t s o n hL (E0 0) (E0 1)
  have hH : ∀ i, H i = B i + 2 / 3 * (E i - B i) := fun i => by rw [b0, hs']
  have th : ∀ i, Θ i = (Γ i + H i) / 2 := by intro i; rw [hΘ, midpoint_eq_smul_add]; simp; ring
  refine ⟨Ha.ang_obtuse ?_, Ha.ang_acute ?_, Ha.ang_acute ?_⟩ <;>
  · rw [Ha.inner_c]; simp only [PiLp.sub_apply]; rw [th, th, hH, hH]; nlinarith
