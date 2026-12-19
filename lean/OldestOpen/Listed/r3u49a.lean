import Mathlib
import OldestOpen.Euclid.BookI

/-!
Conventions (unit r3u49, half a).
* The plane is `Pt` (`OldestOpen.Euclid.Basic`); space is `EuclideanSpace ℝ (Fin 3)`.
* The cosmos is a sphere with centre `c` and radius `r > 0`. A circle "bisecting the cosmos" (cutting it into
  two equal parts) is its section by a plane through the centre, `{x | dist x c = r ∧ ⟪n, x - c⟫ = 0}`, `n ≠ 0`.
  A circle "is bisected" by another when the two open sides of the other's plane cut it into parts of equal
  length; length of a curve is the 1-dimensional Hausdorff measure `μH[1]`.
* c11: an arc of a circle is measured by the angle it subtends at its own centre. "The same diameters cut the
  arcs equally" is read: for any two points `A`, `B` of the second circle, the arc `AB` subtends at the second
  circle's centre the angle the two diameters `O₁A`, `O₁B` of the first circle make at `O₁`.
* c19: a figure is a nonempty compact set in space; its diameter is `Metric.diam`; the sphere is the closed ball;
  "can contain" means some congruent copy (image under an isometry of space) lies inside.
* c23: arcs standing on equal angles are taken with the angle at their circles' centres (Elements VI.33, the
  geometers' lemma Cleomedes cites); the arc standing on the angle `α` (`0 < α < π`) is
  `{c + r e^{i(β+t)} | 0 ≤ t ≤ α}` in `ℂ`; its "ratio to its own circle" is the ratio of the `μH[1]` lengths.
-/

namespace OldestOpen.Listed.r3u49

open EuclideanGeometry MeasureTheory OldestOpen.Euclid
open scoped Pointwise

namespace Ha

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A circle bisecting the sphere with centre `c`, radius `r`: its section by the plane through `c` normal to `n`. -/
def greatCircle (c : E3) (r : ℝ) (n : E3) : Set E3 :=
  {x | dist x c = r ∧ inner ℝ n (x - c) = 0}

/-- The arc of the circle with centre `c`, radius `r`, from direction `β` through the angle `α` (in `ℂ`). -/
noncomputable def arc (c : ℂ) (r β α : ℝ) : Set ℂ :=
  (fun t : ℝ => c + (r : ℂ) * Complex.exp (((β + t : ℝ) : ℂ) * Complex.I)) '' Set.Icc 0 α

end Ha

open Ha

/-- **cleomedes-caelestia-i-5-bisect** (Cleomedes, *Caelestia* I.5). "Every circle cutting the cosmos into two
equal parts either is the horizon or is divided into two equal parts by the horizon, so as to have the one half
always above the earth and visible, the other half hidden. So the equator too, being a greatest circle, keeps the
same relation." -/
def c06 : Prop :=
  ∀ (c : E3) (r : ℝ), 0 < r → ∀ n m : E3, n ≠ 0 → m ≠ 0 →
    greatCircle c r n = greatCircle c r m ∨
      μH[1] (greatCircle c r n ∩ {x | 0 < inner ℝ m (x - c)}) =
        μH[1] (greatCircle c r n ∩ {x | inner ℝ m (x - c) < 0})

/-- **cleomedes-caelestia-i-6-concentric** (Cleomedes, *Caelestia* I.6). "For only circles that have the same
centres have their arcs cut into equal parts by the diameters; eccentric ones no longer." -/
def c11 : Prop :=
  ∀ (O₁ O₂ : Pt) (r : ℝ), 0 < r →
    ((∀ A B : Pt, dist A O₂ = r → dist B O₂ = r → ∠ A O₂ B = ∠ A O₁ B) ↔ O₁ = O₂)

/-- **cleomedes-caelestia-i-8-perfect** (Cleomedes, *Caelestia* I.8). "For the sphere is able to contain all the
figures that have the same diameter; but none of the other figures is able to contain the sphere having a
diameter equal to its own." -/
def c19 : Prop :=
  ∀ (c : E3) (d : ℝ), 0 < d →
    (∀ F : Set E3, IsCompact F → F.Nonempty → Metric.diam F = d →
      ∃ e : E3 ≃ᵢ E3, e '' F ⊆ Metric.closedBall c (d / 2)) ∧
    (∀ F : Set E3, IsCompact F → F.Nonempty → Metric.diam F = d →
      ∀ e : E3 ≃ᵢ E3, Metric.closedBall c (d / 2) ⊆ e '' F → e '' F = Metric.closedBall c (d / 2))

/-- **cleomedes-caelestia-i-10-alt-angles** (Cleomedes, *Caelestia* I.10). "Fourth, let this be assumed, shown by
the geometers: straight lines falling on parallels make the alternate angles equal." Setting-out as in Elements
I.29 (`OldestOpen.Euclid.BookI.Prop29`): `EF` falls on the parallels `AB`, `CD` at `G`, `H`. -/
def c22 : Prop :=
  ∀ A B C D E F G H : Pt,
    A ≠ B → C ≠ D →
    (¬ ∃ P : Pt, P ∈ line[ℝ, A, B] ∧ P ∈ line[ℝ, C, D]) →
    G ∈ line[ℝ, A, B] → H ∈ line[ℝ, C, D] →
    G ∈ line[ℝ, E, F] → H ∈ line[ℝ, E, F] →
    Sbtw ℝ E G H →
    (line[ℝ, E, F]).SSameSide A C → (line[ℝ, E, F]).SSameSide B D →
    (line[ℝ, E, F]).SOppSide A B →
    ∠ A G H = ∠ G H D

/-- **cleomedes-caelestia-i-10-similar-arcs** (Cleomedes, *Caelestia* I.10). "Fifth, that arcs standing on equal
angles are similar, that is, have the same proportion and the same ratio to their own circles, this too being
shown by the geometers. For whenever arcs stand on equal angles, if any one of them is a tenth part of its own
circle, all the rest will also be tenth parts of their own circles." -/
def c23 : Prop :=
  ∀ (c₁ c₂ : ℂ) (r₁ r₂ β₁ β₂ α : ℝ), 0 < r₁ → 0 < r₂ → 0 < α → α < Real.pi →
    μH[1] (arc c₁ r₁ β₁ α) / μH[1] (Metric.sphere c₁ r₁) =
        μH[1] (arc c₂ r₂ β₂ α) / μH[1] (Metric.sphere c₂ r₂) ∧
      (μH[1] (arc c₁ r₁ β₁ α) / μH[1] (Metric.sphere c₁ r₁) = 1 / 10 →
        μH[1] (arc c₂ r₂ β₂ α) / μH[1] (Metric.sphere c₂ r₂) = 1 / 10)

namespace Ha

lemma refl_isometry (c : E3) : Isometry (fun x : E3 => c + (c - x)) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    rw [show c + (c - x) - (c + (c - y)) = -(x - y) by abel, norm_neg]

lemma mid_zero {a b o : E3} {ρ : ℝ} (ha : ‖a - o‖ ≤ ρ) (hb : ‖b - o‖ ≤ ρ) (hab : ‖a - b‖ = 2 * ρ) :
    (a - o) + (b - o) = 0 := by
  have h1 := norm_add_sq_real (a - o) (b - o)
  have h2 := norm_sub_sq_real (a - o) (b - o)
  rw [show (a - o) - (b - o) = a - b by abel, hab] at h2
  have hn1 := norm_nonneg (a - o)
  have hn2 := norm_nonneg (b - o)
  have hsq : ‖(a - o) + (b - o)‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖(a - o) + (b - o)‖ = 0 := by nlinarith [norm_nonneg ((a - o) + (b - o))]
  exact norm_eq_zero.mp this

lemma dist_single (i j : Fin 3) (h : i ≠ j) :
    dist (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, PiLp.single_apply] <;> norm_num

lemma measure_affine (w k : ℂ) (hw : w ≠ 0) (s : Set ℂ) :
    μH[1] ((fun z => w * z + k) '' s) = (‖w‖₊ : ENNReal) * μH[1] s := by
  have hiso : Isometry (fun z : ℂ => z + k) :=
    Isometry.of_dist_eq fun x y => dist_add_right x y k
  have : (fun z => w * z + k) '' s = (fun z : ℂ => z + k) '' (w • s) := by
    rw [← Set.image_smul, Set.image_image]; rfl
  rw [this, hiso.hausdorffMeasure_image (Or.inl zero_le_one),
    Measure.hausdorffMeasure_smul₀ zero_le_one hw]
  simp

end Ha

/-- Two distinct great circles bisect each other: the reflection in the centre maps the circle to itself and
exchanges the two sides of the other's plane (Theodosius, *Spherics* I.11). -/
theorem c06_true : c06 := by
  intro c r _ n m _ _
  right
  set f : E3 → E3 := fun x => c + (c - x)
  have hinv : Function.Involutive f := fun x => by simp only [f]; abel
  have himg : f '' (greatCircle c r n ∩ {x | 0 < inner ℝ m (x - c)}) =
      greatCircle c r n ∩ {x | inner ℝ m (x - c) < 0} := by
    rw [hinv.image_eq_preimage_symm]
    ext x
    have e1 : f x - c = -(x - c) := by simp only [f]; abel
    have e2 : dist (f x) c = dist x c := by
      rw [dist_eq_norm, dist_eq_norm, e1, norm_neg]
    simp only [Set.mem_preimage, Set.mem_inter_iff, greatCircle, Set.mem_setOf_eq, e1, e2,
      inner_neg_right, neg_eq_zero, Left.neg_pos_iff]
  rw [← himg, (refl_isometry c).hausdorffMeasure_image (Or.inl zero_le_one)]

/-- Concentric circles: trivially. Eccentric: take `A` on the line of centres beyond `O₂` and `B` with `O₂B ⊥ O₁O₂`;
the arc `AB` is a quarter circle but `∠AO₁B` is acute. -/
theorem c11_true : c11 := by
  intro O₁ O₂ r hr
  constructor
  · intro h
    by_contra hne
    set D : Pt := O₂ - O₁ with hDdef
    have hD : D ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    haveI : Fact (Module.finrank ℝ Pt = 1 + 1) := ⟨by simp⟩
    have hrank : Module.finrank ℝ (ℝ ∙ D)ᗮ = 1 :=
      Submodule.finrank_orthogonal_span_singleton (n := 1) hD
    have hne_bot : (ℝ ∙ D)ᗮ ≠ ⊥ := by
      intro hb; rw [hb, finrank_bot] at hrank; exact absurd hrank (by norm_num)
    obtain ⟨w, hwmem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hDw : inner ℝ D w = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hwmem
    have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set A : Pt := (r / ‖D‖) • D + O₂
    set B : Pt := (r / ‖w‖) • w + O₂
    have hA : dist A O₂ = r := by
      simp only [A, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hDn)]
      field_simp
    have hB : dist B O₂ = r := by
      simp only [B, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hwn)]
      field_simp
    have key := h A B hA hB
    simp only [EuclideanGeometry.angle, vsub_eq_sub] at key
    have e1 : A - O₂ = (r / ‖D‖) • D := by simp [A]
    have e2 : B - O₂ = (r / ‖w‖) • w := by simp [B]
    have e3 : A - O₁ = (r / ‖D‖ + 1) • D := by simp only [A, hDdef, add_smul, one_smul]; abel
    have e4 : B - O₁ = (r / ‖w‖) • w + D := by simp only [B, hDdef]; abel
    rw [e1, e2, e3, e4] at key
    have hl : InnerProductGeometry.angle ((r / ‖D‖) • D) ((r / ‖w‖) • w) = Real.pi / 2 := by
      rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
      simp [inner_smul_left, inner_smul_right, hDw]
    rw [hl, eq_comm, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at key
    rw [inner_smul_left, inner_add_right, inner_smul_right, hDw, real_inner_self_eq_norm_sq] at key
    simp only [RCLike.conj_to_real, mul_zero, zero_add] at key
    have : 0 < (r / ‖D‖ + 1) * ‖D‖ ^ 2 := by positivity
    linarith
  · rintro rfl A B _ _
    rfl

/-- False: the triangle on three mutually perpendicular unit vectors has diameter `√2` (all sides `√2`), but no
ball of diameter `√2` holds three points at mutual distance `√2` (Jung's theorem in its simplest case). -/
theorem c19_false : ¬ c19 := by
  intro h
  set a : E3 := EuclideanSpace.single 0 (1 : ℝ)
  set b : E3 := EuclideanSpace.single 1 (1 : ℝ)
  set d : E3 := EuclideanSpace.single 2 (1 : ℝ)
  have hab : dist a b = Real.sqrt 2 := dist_single 0 1 (by decide)
  have hbd : dist b d = Real.sqrt 2 := dist_single 1 2 (by decide)
  have had : dist a d = Real.sqrt 2 := dist_single 0 2 (by decide)
  set T : Set E3 := {a, b, d}
  have hdiamT : Metric.diam T = Real.sqrt 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
      intro x hx y hy
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [hab, hbd, had, dist_comm]
    · rw [← hab]
      exact Metric.dist_le_diam_of_mem (Set.toFinite T).isBounded (by simp [T]) (by simp [T])
  have hcomp : IsCompact (convexHull ℝ T) := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite T)
  have hne : (convexHull ℝ T).Nonempty := ⟨a, subset_convexHull ℝ T (by simp [T])⟩
  have hdiam : Metric.diam (convexHull ℝ T) = Real.sqrt 2 := by rw [convexHull_diam, hdiamT]
  obtain ⟨e, he⟩ := (h 0 (Real.sqrt 2) (by positivity)).1 _ hcomp hne hdiam
  have mem : ∀ x ∈ T, ‖e x - 0‖ ≤ Real.sqrt 2 / 2 := by
    intro x hx
    have := he ⟨x, subset_convexHull ℝ T hx, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hd' : ∀ x y : E3, dist x y = Real.sqrt 2 → ‖e x - e y‖ = 2 * (Real.sqrt 2 / 2) := by
    intro x y hxy; rw [← dist_eq_norm, e.dist_eq, hxy]; ring
  have h1 := mid_zero (mem a (by simp [T])) (mem b (by simp [T])) (hd' a b hab)
  have h2 := mid_zero (mem b (by simp [T])) (mem d (by simp [T])) (hd' b d hbd)
  have hea : e a = e d := by
    have : e a - 0 = e d - 0 := by
      rw [← neg_eq_of_add_eq_zero_left h1, neg_eq_of_add_eq_zero_right h2]
    simpa using this
  have : dist a d = 0 := by rw [← e.dist_eq, hea, dist_self]
  rw [had] at this
  exact absurd this (by positivity)

/-- Elements I.29 (first clause). -/
theorem c22_true : c22 := by
  intro A B C D E F G H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact (OldestOpen.Euclid.BookI.Prop29_true A B C D E F G H h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11).1

/-- The similarity `z ↦ c₂ + w (z - c₁)`, `w = (r₂/r₁) e^{i(β₂-β₁)}`, carries the first arc and circle onto the
second and multiplies all lengths by `r₂/r₁`. -/
theorem c23_true : c23 := by
  intro c₁ c₂ r₁ r₂ β₁ β₂ α hr₁ hr₂ _ _
  have hr₁' : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂' : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  set w : ℂ := (r₂ : ℂ) / r₁ * Complex.exp (((β₂ - β₁ : ℝ) : ℂ) * Complex.I) with hw
  have hw0 : w ≠ 0 := mul_ne_zero (div_ne_zero hr₂' hr₁') (Complex.exp_ne_zero _)
  have hwn : ‖w‖ = r₂ / r₁ := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂]
  set k : ℂ := c₂ - w * c₁
  have hf : ∀ z, w * z + k = c₂ + w * (z - c₁) := fun z => by simp only [k]; ring
  have harc : (fun z => w * z + k) '' arc c₁ r₁ β₁ α = arc c₂ r₂ β₂ α := by
    simp only [arc, Set.image_image, hf]
    congr 1
    funext t
    rw [add_sub_cancel_left]
    have : Complex.exp (((β₂ + t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((β₂ - β₁ : ℝ) : ℂ) * Complex.I) * Complex.exp (((β₁ + t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, hw]
    field_simp
  have hsph : (fun z => w * z + k) '' Metric.sphere c₁ r₁ = Metric.sphere c₂ r₂ := by
    ext y
    simp only [Set.mem_image, Metric.mem_sphere, dist_eq_norm, hf]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [add_sub_cancel_left, norm_mul, hwn, hz]; field_simp
    · intro hy
      refine ⟨c₁ + (y - c₂) / w, ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_div, hwn, hy]; field_simp
      · rw [add_sub_cancel_left]; field_simp; ring
  have hk0 : (‖w‖₊ : ENNReal) ≠ 0 := by simpa using hw0
  have hrat : μH[1] (arc c₂ r₂ β₂ α) / μH[1] (Metric.sphere c₂ r₂) =
      μH[1] (arc c₁ r₁ β₁ α) / μH[1] (Metric.sphere c₁ r₁) := by
    rw [← harc, ← hsph, measure_affine w k hw0, measure_affine w k hw0,
      ENNReal.mul_div_mul_left _ _ hk0 ENNReal.coe_ne_top]
  exact ⟨hrat.symm, fun h => hrat.trans h⟩

/-! ## Records added at the fidelity fix (c01, c02, c03, c05, c07, c17, c21) -/

section Fix

open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 area_tri affInd_iff mem_line_det dist_sq2)

/-- The cosmos: the sphere of radius `R` about the origin of space. -/
private noncomputable def sph49 (R : ℝ) : Set E3 := Metric.sphere (0 : E3) R

/-- The parallel circle at height `z` along the axis `e`. -/
private noncomputable def par49 (R : ℝ) (e : E3) (z : ℝ) : Set E3 := {x ∈ sph49 R | inner ℝ x e = z}

/-- The great circle whose plane has normal `n`. -/
private noncomputable def great49 (R : ℝ) (n : E3) : Set E3 := {x ∈ sph49 R | inner ℝ x n = 0}

/-- Always-visible stars for the zenith `u` (axis `e`): the whole parallel is on or above the horizon. -/
private noncomputable def AV49 (R : ℝ) (e u : E3) : Set E3 :=
  {x ∈ sph49 R | ∀ y ∈ sph49 R, inner ℝ y e = inner ℝ x e → 0 ≤ inner ℝ y u}

/-- **hiranyakesin-sulbasutra-6-17-22** (Satyāṣāḍha Śrauta 25.6.17–22). "The sixteenth one should enclose with
four [boards]: with an eighth, three eighths, a quarter and the quarter's saviśeṣa. The half brick with three:
two quarters and the quarter's saviśeṣa. The quarter brick with three: one quarter and two halves of the quarter's
saviśeṣa." Lengths in puruṣa; the sixteenth brick has area `1/16`; the saviśeṣa of the quarter is the diagonal
`√2/4` of the square of side `1/4`. The four boards form a quadrilateral with the `1/8` and `3/8` boards
opposite. -/
def c01 : Prop :=
  (∃ A B C D : Pt, AffineIndependent ℝ ![A, B, C] ∧ AffineIndependent ℝ ![B, C, D] ∧
      AffineIndependent ℝ ![C, D, A] ∧ AffineIndependent ℝ ![D, A, B] ∧
      (segment ℝ A C ∩ segment ℝ B D).Nonempty ∧
      dist A B = 1 / 8 ∧ dist B C = 1 / 4 ∧ dist C D = 3 / 8 ∧ dist D A = Real.sqrt 2 / 4 ∧
      area (convexHull ℝ {A, B, C, D}) = 1 / 16) ∧
  (∀ A B C : Pt, dist A B = 1 / 4 → dist A C = 1 / 4 → dist B C = Real.sqrt 2 / 4 →
      area (convexHull ℝ {A, B, C}) = 1 / 2 * (1 / 16)) ∧
  (∀ A B C : Pt, dist A B = 1 / 4 → dist A C = Real.sqrt 2 / 4 / 2 → dist B C = Real.sqrt 2 / 4 / 2 →
      area (convexHull ℝ {A, B, C}) = 1 / 4 * (1 / 16))

/-- **cleomedes-caelestia-i-2-circles** (Cleomedes, *Caelestia* I.2). "Five parallel circles are drawn in the
heaven: one cutting the heaven into two equal parts, the equator; on either side of it two, smaller than it and
equal to each other, the tropics, drawn through the sun's tropic points; ... the arctic and antarctic, which differ
with the climates, becoming greater and smaller and vanishing entirely." Axis `e`; the ecliptic is the great circle
with unit normal `n`, inclined to the equator (`⟪n, e⟫ ≠ 0`, `n ≠ ±e`); the tropics are the parallels at the
ecliptic's greatest and least heights. The arctic region (always-visible stars) grows strictly with northern
latitude and vanishes (only the poles remain, on the horizon) at the equator. -/
noncomputable def c02 : Prop :=
  ∀ (R : ℝ) (e : E3), 0 < R → ‖e‖ = 1 →
    μH[2] {x ∈ sph49 R | 0 < inner ℝ x e} = μH[2] {x ∈ sph49 R | inner ℝ x e < 0} ∧
    (∀ n : E3, ‖n‖ = 1 → inner ℝ n e ≠ 0 → n ≠ e → n ≠ -e →
      sInf ((fun x => inner ℝ x e) '' great49 R n) = -sSup ((fun x => inner ℝ x e) '' great49 R n) ∧
      0 < sSup ((fun x => inner ℝ x e) '' great49 R n) ∧ sSup ((fun x => inner ℝ x e) '' great49 R n) < R) ∧
    (∀ u u' : E3, ‖u‖ = 1 → ‖u'‖ = 1 → 0 < inner ℝ u e → inner ℝ u e < inner ℝ u' e →
      AV49 R e u ⊂ AV49 R e u') ∧
    (∀ u : E3, ‖u‖ = 1 → inner ℝ u e = 0 → AV49 R e u ⊆ {R • e, -(R • e)})

/-- **cleomedes-caelestia-i-2-antipodes** (Cleomedes, *Caelestia* I.2). Antipodes are diametrically opposite
(`x ↦ -x`); perioeci share our parallel on the other side of the axis (rotation by two right angles about the axis
`e`); antoeci share our meridian, mirrored in the equator. "Our perioeci are not our antipodes" (for us, off the
equator); our perioeci and our antoeci are antipodes of each other; our antipodes are antoeci of our perioeci;
each relation is mutual ("of our perioeci we are perioeci, of antipodes antipodes, of antoeci antoeci"). -/
def c03 : Prop :=
  ∀ (e : E3), ‖e‖ = 1 → ∀ x : E3,
    ((2 * inner ℝ ((2 * inner ℝ x e) • e - x) e) • e - ((2 * inner ℝ x e) • e - x) = x) ∧
    ((x - (2 * inner ℝ x e) • e) - (2 * inner ℝ (x - (2 * inner ℝ x e) • e) e) • e = x) ∧
    -(-x) = x ∧
    (2 * inner ℝ x e) • e - x = -(x - (2 * inner ℝ x e) • e) ∧
    -x = ((2 * inner ℝ x e) • e - x) - (2 * inner ℝ ((2 * inner ℝ x e) • e - x) e) • e ∧
    (inner ℝ x e ≠ 0 → (2 * inner ℝ x e) • e - x ≠ -x)

/-- **cleomedes-caelestia-i-4-equator-sky** (Cleomedes, *Caelestia* I.4). At the equator (axis in the horizon
plane) both poles lie on the horizon, there is no always-visible region (no arctic circle), and every star rises
and sets. -/
def c05 : Prop :=
  ∀ (R : ℝ) (e u : E3), 0 < R → ‖e‖ = 1 → ‖u‖ = 1 → inner ℝ u e = 0 →
    inner ℝ (R • e) u = 0 ∧ inner ℝ (-(R • e)) u = 0 ∧ AV49 R e u ⊆ {R • e, -(R • e)} ∧
    ∀ x ∈ sph49 R, x ≠ R • e → x ≠ -(R • e) →
      (∃ y ∈ par49 R e (inner ℝ x e), 0 < inner ℝ y u) ∧ (∃ y ∈ par49 R e (inner ℝ x e), inner ℝ y u < 0)

/-- **cleomedes-caelestia-i-5-parallels** (Cleomedes, *Caelestia* I.5). In the northern temperate zone
(`0 < ⟪u, e⟫ < 1`) the parallels toward the north pole have their greater segment above the earth, those toward
the south pole the greater below; the antarctic circle is wholly hidden, the arctic wholly visible. -/
def c07 : Prop :=
  ∀ (R : ℝ) (e u : E3), 0 < R → ‖e‖ = 1 → ‖u‖ = 1 → 0 < inner ℝ u e → inner ℝ u e < 1 →
    (∀ z, 0 < z → z < R →
      μH[1] {y ∈ par49 R e z | inner ℝ y u < 0} < μH[1] {y ∈ par49 R e z | 0 < inner ℝ y u}) ∧
    (∀ z, -R < z → z < 0 →
      μH[1] {y ∈ par49 R e z | 0 < inner ℝ y u} < μH[1] {y ∈ par49 R e z | inner ℝ y u < 0}) ∧
    (∀ y ∈ par49 R e (-(R * Real.sqrt (1 - inner ℝ u e ^ 2))), inner ℝ y u ≤ 0) ∧
    (∀ y ∈ par49 R e (R * Real.sqrt (1 - inner ℝ u e ^ 2)), 0 ≤ inner ℝ y u)

/-- **cleomedes-caelestia-i-7-pole-equator** (Cleomedes, *Caelestia* I.7). For those under the pole (zenith `e`)
the equator is horizon, arctic circle (it bounds the always-visible stars; nothing rises or sets) and equinoctial
(the horizon of every observer halves it); for all others it stays equinoctial but is neither horizon nor
arctic. -/
def c17 : Prop :=
  ∀ (R : ℝ) (e : E3), 0 < R → ‖e‖ = 1 →
    great49 R e = {x ∈ sph49 R | inner ℝ x e = 0} ∧
    AV49 R e e = {x ∈ sph49 R | 0 ≤ inner ℝ x e} ∧
    (∀ x ∈ sph49 R, (∀ y ∈ par49 R e (inner ℝ x e), 0 ≤ inner ℝ y e) ∨
      (∀ y ∈ par49 R e (inner ℝ x e), inner ℝ y e ≤ 0)) ∧
    (∀ u : E3, ‖u‖ = 1 →
      μH[1] {x ∈ great49 R e | 0 < inner ℝ x u} = μH[1] {x ∈ great49 R e | inner ℝ x u < 0}) ∧
    (∀ u : E3, ‖u‖ = 1 → |inner ℝ u e| < 1 →
      great49 R u ≠ great49 R e ∧ AV49 R e u ≠ {x ∈ sph49 R | 0 ≤ inner ℝ x e})

/-- **cleomedes-caelestia-i-9-half** (Cleomedes, *Caelestia* I.9). "If [the earth] were higher than the middle,
neither the half-cosmos would appear above the earth, nor the six signs and the 180 degrees, nor the half of the
equator, but less than all these ... If lower, the contrary, the hemisphere above being greater." The observer
at height `h` along the zenith `u`; "above" is `⟪x, u⟫ > h`; every great circle (zodiac, equator). The day/night
remark is the time consequence of the counterfactual and is not stated. -/
def c21 : Prop :=
  ∀ (R h : ℝ) (u : E3), 0 < R → ‖u‖ = 1 →
    (0 < h → h < R →
      μH[2] {x ∈ sph49 R | h < inner ℝ x u} < μH[2] (sph49 R) / 2 ∧
      ∀ n : E3, n ≠ 0 → μH[1] {x ∈ great49 R n | h < inner ℝ x u} < μH[1] (great49 R n) / 2) ∧
    (-R < h → h < 0 →
      μH[2] (sph49 R) / 2 < μH[2] {x ∈ sph49 R | h < inner ℝ x u} ∧
      ∀ n : E3, n ≠ 0 → μH[1] (great49 R n) / 2 < μH[1] {x ∈ great49 R n | h < inner ℝ x u})

private lemma c01_tri_mem {P Q R x : Pt} (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) (hx : x = a • P + b • Q + c • R) : x ∈ convexHull ℝ ({P, Q, R} : Set Pt) := by
  subst hx
  have := (convex_convexHull ℝ ({P, Q, R} : Set Pt)).sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![P, Q, R]) ?_ ?_ ?_
  · simpa [Fin.sum_univ_three, add_assoc] using this
  · intro i _; fin_cases i <;> simp [ha, hb, hc]
  · simp [Fin.sum_univ_three, hsum]
  · intro i _; fin_cases i <;> apply subset_convexHull <;> simp

private lemma c01_hull_sub (A u v : Pt) (s : ℝ) (hs : 0 < s) :
    convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt) ⊆
      convexHull ℝ {A, A + u, A + v} ∪ convexHull ℝ {A + u, A + v + s • u, A + v} := by
  have h1 : convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt) ⊆
      {x | ∃ a b c e : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ a + b + c + e = 1 ∧
        x = a • A + b • (A + u) + c • (A + v + s • u) + e • (A + v)} := by
    apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
      · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
    · intro x hx y hy p q hp hq hpq
      obtain ⟨a, b, c, e, ha, hb, hc, he, hsum, rfl⟩ := hx
      obtain ⟨a', b', c', e', ha', hb', hc', he', hsum', rfl⟩ := hy
      exact ⟨p * a + q * a', p * b + q * b', p * c + q * c', p * e + q * e', by positivity,
        by positivity, by positivity, by positivity,
        by linear_combination p * hsum + q * hsum' + hpq, by module⟩
  intro x hx
  obtain ⟨a, b, c, e, ha, hb, hc, he, hsum, rfl⟩ := h1 hx
  rcases le_or_gt (s * c) a with hac | hac
  · left
    exact c01_tri_mem (a - s * c) (b + s * c) (c + e) (by linarith) (by positivity) (by positivity)
      (by linarith) (by module)
  · right
    obtain ⟨t, rfl⟩ : ∃ t, a = s * t := ⟨a / s, by field_simp⟩
    have ht : 0 ≤ t := by nlinarith
    have htc : t ≤ c := by nlinarith
    exact c01_tri_mem (s * t + b) (c - t) (e + t) (by positivity) (by linarith) (by positivity)
      (by linarith) (by module)

private lemma c01_line_ne_top {A B : Pt} (hAB : A ≠ B) : line[ℝ, A, B] ≠ ⊤ := by
  intro h
  have h1 := congrArg AffineSubspace.direction h
  rw [AffineSubspace.direction_top, direction_affineSpan, vectorSpan_pair] at h1
  have h2 := finrank_span_singleton (K := ℝ) (vsub_ne_zero.mpr hAB)
  rw [h1, finrank_top, finrank_euclideanSpace_fin] at h2
  norm_num at h2

private lemma c01_area_trap (A u v : Pt) (s : ℝ) (hs : 0 < s) (hd : det2 u v ≠ 0) :
    area (convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt)) = (1 + s) / 2 * |det2 u v| := by
  have hEq : convexHull ℝ ({A, A + u, A + v + s • u, A + v} : Set Pt) =
      convexHull ℝ {A, A + u, A + v} ∪ convexHull ℝ {A + u, A + v + s • u, A + v} := by
    apply subset_antisymm (c01_hull_sub A u v s hs)
    apply Set.union_subset <;> apply convexHull_mono <;> intro x hx <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢ <;> tauto
  have e2 : det2 (A + v + s • u - (A + u)) (A + v - (A + u)) = s * det2 u v := by
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hT1 : area (convexHull ℝ ({A, A + u, A + v} : Set Pt)) = |det2 u v| / 2 := by
    rw [area_tri (affInd_iff.2 (by simpa using hd))]; simp
  have hT2 : area (convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt)) = s * |det2 u v| / 2 := by
    rw [area_tri (affInd_iff.2 (by rw [e2]; exact mul_ne_zero hs.ne' hd)), e2, abs_mul, abs_of_pos hs]
  have hlin : IsLinearMap ℝ (fun x : Pt => det2 x (v - u) * det2 u v) :=
    ⟨fun x y => by simp only [det2, PiLp.add_apply]; ring,
     fun c x => by simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring⟩
  have h1 : convexHull ℝ ({A, A + u, A + v} : Set Pt) ⊆
      {x | det2 x (v - u) * det2 u v ≤ det2 A (v - u) * det2 u v + det2 u v ^ 2} := by
    apply convexHull_min _ (convex_halfSpace_le hlin _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h <;> rw [h] <;>
      simp only [Set.mem_setOf_eq, det2, PiLp.add_apply, PiLp.sub_apply] <;>
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have h2 : convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt) ⊆
      {x | det2 A (v - u) * det2 u v + det2 u v ^ 2 ≤ det2 x (v - u) * det2 u v} := by
    apply convexHull_min _ (convex_halfSpace_ge hlin _)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h <;> rw [h] <;>
      simp only [Set.mem_setOf_eq, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] <;>
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
        mul_nonneg hs.le (sq_nonneg (u 0 * v 1 - u 1 * v 0))]
  have huv : A + u ≠ A + v := by
    intro h
    have : u = v := add_left_cancel h
    subst this
    apply hd; simp only [det2]; ring
  have hline : convexHull ℝ ({A, A + u, A + v} : Set Pt) ∩
      convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt) ⊆ (line[ℝ, A + u, A + v] : Set Pt) := by
    intro x hx
    have a1 := h1 hx.1
    have a2 := h2 hx.2
    simp only [Set.mem_setOf_eq] at a1 a2
    have heq := le_antisymm a1 a2
    rw [SetLike.mem_coe, mem_line_det huv]
    have key : det2 u v * det2 (A + v - (A + u)) (x - (A + u)) = 0 := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply] at heq ⊢
      linear_combination (-1 : ℝ) * heq
    exact (mul_eq_zero.1 key).resolve_left hd
  have hnull := MeasureTheory.measure_mono_null hline
    (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ (c01_line_ne_top huv))
  have hc1 : IsCompact (convexHull ℝ ({A, A + u, A + v} : Set Pt)) :=
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have hc2 : IsCompact (convexHull ℝ ({A + u, A + v + s • u, A + v} : Set Pt)) :=
    (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  have h := MeasureTheory.measure_union_add_inter₀ (μ := MeasureTheory.volume)
    (convexHull ℝ ({A, A + u, A + v} : Set Pt)) hc2.isClosed.measurableSet.nullMeasurableSet
  rw [hnull, add_zero] at h
  unfold area at hT1 hT2 ⊢
  rw [hEq, h, ENNReal.toReal_add hc1.measure_lt_top.ne hc2.measure_lt_top.ne, hT1, hT2]
  ring

private lemma c01_dist {X Y : Pt} {a : ℝ} (ha : 0 ≤ a) (h : (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 = a ^ 2) :
    dist X Y = a := by
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq ha, dist_sq2, h]

private lemma c01_det (A B C : Pt) : det2 (B - A) (C - A) ^ 2 =
    dist B A ^ 2 * dist C A ^ 2 - ((dist B A ^ 2 + dist C A ^ 2 - dist B C ^ 2) / 2) ^ 2 := by
  simp only [dist_sq2, det2, PiLp.sub_apply]; ring

private lemma c01_tri_area (A B C : Pt) (d : ℝ) (hd0 : 0 < d) (h : det2 (B - A) (C - A) ^ 2 = d ^ 2) :
    area (convexHull ℝ {A, B, C}) = d / 2 := by
  have hne : det2 (B - A) (C - A) ≠ 0 := by
    intro h0; rw [h0] at h; nlinarith
  rw [area_tri (affInd_iff.2 hne), ← Real.sqrt_sq_eq_abs, h, Real.sqrt_sq hd0.le]

private lemma c01_sq2 : (Real.sqrt 2 / 4) ^ 2 = 1 / 8 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

set_option maxHeartbeats 1000000 in
/-- The right trapezium with parallel boards `1/8`, `3/8`, height `1/4` has slanting side `√2/4` and area
`1/16`; the two triangles are right isosceles, of areas `1/32` and `1/64`. -/
theorem c01_true : c01 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨!₂[0, 0], !₂[1 / 8, 0], !₂[1 / 8, 1 / 4], !₂[-1 / 4, 1 / 4],
      affInd_iff.2 ?_, affInd_iff.2 ?_, affInd_iff.2 ?_, affInd_iff.2 ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [det2] <;> norm_num
    · simp [det2] <;> norm_num
    · simp [det2] <;> norm_num
    · simp [det2] <;> norm_num
    · refine ⟨!₂[1 / 32, 1 / 16], ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩,
        ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩⟩ <;>
        ext i <;> fin_cases i <;> simp <;> norm_num
    · exact c01_dist (by norm_num) (by simp <;> norm_num)
    · exact c01_dist (by norm_num) (by simp <;> norm_num)
    · exact c01_dist (by norm_num) (by simp <;> norm_num)
    · exact c01_dist (by positivity) (by rw [c01_sq2]; simp <;> norm_num)
    · have key := c01_area_trap (!₂[0, 0] : Pt) (!₂[1 / 8, 0] - !₂[0, 0]) (!₂[-1 / 4, 1 / 4] - !₂[0, 0]) 3
        (by norm_num) (by simp [det2])
      have e1 : (!₂[0, 0] : Pt) + (!₂[1 / 8, 0] - !₂[0, 0]) = !₂[1 / 8, 0] := by abel
      have e2 : (!₂[0, 0] : Pt) + (!₂[-1 / 4, 1 / 4] - !₂[0, 0]) = !₂[-1 / 4, 1 / 4] := by abel
      have e3 : (!₂[-1 / 4, 1 / 4] : Pt) + (3 : ℝ) • (!₂[1 / 8, 0] - !₂[0, 0]) =
          !₂[1 / 8, 1 / 4] := by
        ext i; fin_cases i <;> simp <;> norm_num
      rw [e1, e2, e3] at key
      rw [key]
      simp [det2] <;> norm_num
  · intro A B C h1 h2 h3
    refine (c01_tri_area A B C (1 / 16) (by norm_num) ?_).trans (by norm_num)
    have := c01_det A B C
    rw [dist_comm B A, dist_comm C A, h1, h2, h3, c01_sq2] at this
    rw [this]; norm_num
  · intro A B C h1 h2 h3
    refine (c01_tri_area A B C (1 / 32) (by norm_num) ?_).trans (by norm_num)
    have : (Real.sqrt 2 / 4 / 2) ^ 2 = 1 / 32 := by
      rw [div_pow, c01_sq2]; norm_num
    have h4 := c01_det A B C
    rw [dist_comm B A, dist_comm C A, h1, h2, h3, this] at h4
    rw [h4]; norm_num

theorem c03_true : c03 := by
  intro e he x
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h1 : inner ℝ ((2 * inner ℝ x e) • e - x) e = inner ℝ x e := by
    rw [inner_sub_left, real_inner_smul_left, hee]; ring
  have h2 : inner ℝ (x - (2 * inner ℝ x e) • e) e = -inner ℝ x e := by
    rw [inner_sub_left, real_inner_smul_left, hee]; ring
  refine ⟨?_, ?_, neg_neg x, ?_, ?_, ?_⟩
  · rw [h1]; abel
  · rw [h2]; module
  · abel
  · rw [h1]; abel
  · intro ha h
    have h0 : (2 * inner ℝ x e) • e = 0 := by
      have := congrArg (fun y => y + x) h
      simpa using this
    have := congrArg (fun y => inner ℝ y e) h0
    simp only [real_inner_smul_left, hee, inner_zero_left] at this
    exact ha (by linarith)

private lemma c05_norm {y : E3} {R : ℝ} (hR : 0 ≤ R) (h : inner ℝ y y = R ^ 2) : ‖y‖ = R := by
  rw [← Real.sqrt_sq (norm_nonneg y), ← real_inner_self_eq_norm_sq, h, Real.sqrt_sq hR]

/-- A point of the sphere that is not a pole is strictly between the poles' heights. -/
private lemma c05_lt {R : ℝ} {e x : E3} (hR : 0 < R) (he : inner ℝ e e = (1 : ℝ)) (hx : ‖x‖ = R)
    (h1 : x ≠ R • e) (h2 : x ≠ -(R • e)) : inner ℝ x e ^ 2 < R ^ 2 := by
  set z := inner ℝ x e
  have hz : inner ℝ e x = z := real_inner_comm x e
  have hxx : inner ℝ x x = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hx]
  have hw : inner ℝ (x - z • e) (x - z • e) = R ^ 2 - z ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, he, hxx, hz]
    ring
  have hle : z ^ 2 ≤ R ^ 2 := by
    have := real_inner_self_nonneg (x := x - z • e); linarith
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have h0 : x - z • e = 0 := by
      have h00 : inner ℝ (x - z • e) (x - z • e) = (0 : ℝ) := by rw [hw]; linarith
      exact inner_self_eq_zero.mp h00
    have hx' : x = z • e := sub_eq_zero.mp h0
    have : z = R ∨ z = -R := by
      have : (z - R) * (z + R) = 0 := by linear_combination heq
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · exact h1 (by rw [hx', h])
    · exact h2 (by rw [hx', h, neg_smul])

theorem c05_true : c05 := by
  intro R e u hR he hu hue
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have heu : inner ℝ e u = (0 : ℝ) := by rw [real_inner_comm]; exact hue
  have key : ∀ x ∈ sph49 R, x ≠ R • e → x ≠ -(R • e) →
      (∃ y ∈ par49 R e (inner ℝ x e), 0 < inner ℝ y u) ∧
        (∃ y ∈ par49 R e (inner ℝ x e), inner ℝ y u < 0) := by
    intro x hx h1 h2
    have hxn : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
    have hlt := c05_lt hR hee hxn h1 h2
    set z := inner ℝ x e
    set ρ := Real.sqrt (R ^ 2 - z ^ 2)
    have hρ : 0 < ρ := Real.sqrt_pos.2 (by linarith)
    have hρ2 : ρ ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt (by linarith)
    have mem : ∀ c : ℝ, c ^ 2 = 1 → z • e + (c * ρ) • u ∈ par49 R e z := by
      intro c hc
      refine ⟨?_, ?_⟩
      · show z • e + (c * ρ) • u ∈ Metric.sphere (0 : E3) R
        rw [mem_sphere_zero_iff_norm]
        apply c05_norm hR.le
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, hee, huu, heu, hue]
        linear_combination ρ ^ 2 * hc + hρ2
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hee, hue]; ring
    have val : ∀ c : ℝ, inner ℝ (z • e + (c * ρ) • u) u = c * ρ := by
      intro c
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, heu, huu]; ring
    exact ⟨⟨_, mem 1 (by norm_num), by rw [val]; linarith⟩,
      ⟨_, mem (-1) (by norm_num), by rw [val]; linarith⟩⟩
  refine ⟨?_, ?_, ?_, key⟩
  · rw [real_inner_smul_left, heu, mul_zero]
  · rw [inner_neg_left, real_inner_smul_left, heu, mul_zero, neg_zero]
  · intro x hx
    by_contra hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    obtain ⟨y, hy, hyu⟩ := (key x hx.1 hc.1 hc.2).2
    have := hx.2 y hy.1 hy.2
    linarith

theorem c17_true : c17 := by
  intro R e hR he
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, h x hx rfl⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, fun y _ hy => hy ▸ h⟩
  · intro x _
    rcases le_total 0 (inner ℝ x e) with h | h
    · left; rintro y ⟨_, hy⟩; rw [hy]; exact h
    · right; rintro y ⟨_, hy⟩; rw [hy]; exact h
  · intro u _
    set f : E3 → E3 := fun x => -x
    have hinv : Function.Involutive f := fun x => neg_neg x
    have hf : Isometry f := Isometry.of_dist_eq (fun x y => dist_neg_neg x y)
    have himg : f '' {x ∈ great49 R e | 0 < inner ℝ x u} = {x ∈ great49 R e | inner ℝ x u < 0} := by
      rw [hinv.image_eq_preimage_symm]
      ext x
      simp only [f, Set.mem_preimage, Set.mem_setOf_eq, great49, sph49, mem_sphere_zero_iff_norm,
        norm_neg, inner_neg_left, neg_eq_zero, Left.neg_pos_iff]
    rw [← himg, hf.hausdorffMeasure_image (Or.inl zero_le_one)]
  · intro u hu hs
    set s := inner ℝ u e with hsdef
    have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hs2 : s ^ 2 < 1 := by
      have := abs_lt.1 hs; nlinarith
    set v : E3 := u - s • e
    have hve : inner ℝ v e = 0 := by
      simp only [v, inner_sub_left, real_inner_smul_left, hee]; rw [← hsdef]; ring
    have hvu : inner ℝ v u = 1 - s ^ 2 := by
      simp only [v, inner_sub_left, real_inner_smul_left, huu, real_inner_comm u e]; rw [← hsdef]; ring
    have hv0 : v ≠ 0 := by
      intro h; rw [h, inner_zero_left] at hvu; linarith
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    set x : E3 := (R / ‖v‖) • v
    have hx : x ∈ sph49 R := by
      show x ∈ Metric.sphere (0 : E3) R
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hvn),
        div_mul_cancel₀ _ hvn.ne']
    have hxe : inner ℝ x e = 0 := by rw [real_inner_smul_left, hve, mul_zero]
    have hxu : 0 < inner ℝ x u := by
      rw [real_inner_smul_left, hvu]
      exact mul_pos (div_pos hR hvn) (by linarith)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : x ∈ great49 R u := h ▸ (⟨hx, hxe⟩ : x ∈ great49 R e)
      linarith [this.2]
    · have hxA : x ∈ AV49 R e u := h ▸ (⟨hx, hxe.symm ▸ le_rfl⟩ : x ∈ {x ∈ sph49 R | 0 ≤ inner ℝ x e})
      have hneg : -x ∈ sph49 R := by
        show -x ∈ Metric.sphere (0 : E3) R
        rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp hx
      have := hxA.2 (-x) hneg (by rw [inner_neg_left, hxe, neg_zero])
      rw [inner_neg_left] at this
      linarith

end Fix

end OldestOpen.Listed.r3u49
