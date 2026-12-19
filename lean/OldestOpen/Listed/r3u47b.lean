import Mathlib
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
# Unit r3u47, half b: Kātyāyana Śulbasūtra 3.11–6.7, Euclid *Catoptrica* 1–18

Conventions (beyond the rules):
* Plane figures live in `OldestOpen.Euclid.Pt`; areas are Lebesgue measure (`area`).
* A square `ABCD` (vertices in order) is `Hb.IsSq`: four equal sides and four right angles (the form used by
  `BookI.Prop47to48Aux.area_square_on` and `BookII.Prop14`); a rectangle (oblong) is `Hb.IsRect`. Positive sides
  are separate hypotheses. A circle's region is the closed disc.
* The praüga altar is an isosceles triangle (apex `P`, base `QR`); the double praüga is a rhombus, taken as an
  equilateral parallelogram (`C = B + (D - A)`, `AB = AD`, `A, B, D` not collinear).
* Catoptrica: everything is in the plane of the eye, the rays and the centre (Euclid's figures). A plane mirror
  is the line `{X | ⟪X - M, n⟫ = 0}` (`n ≠ 0`); a convex or concave mirror is a circle of centre `O`, whose normal
  at `X` is `X - O`; reflection "at equal angles" (Prop. 1) is the map `Hb.rdir n u = u - (2⟪u,n⟫/⟪n,n⟫) n` of the
  arriving direction `u` (mirror image in the tangent), and the reflected ray at the mirror point `X` of the visual
  ray from the eye `B` is `Hb.rray n X B = {X + t • rdir n (X - B) | t > 0}`.
* "The reflected rays meet" = the two reflected rays (half-lines) have a common point; "parallel" = the reflected
  directions are proportional (as lines). "Seen along the line ℓ" (Props. 16–18) = the visual ray, produced, meets
  `ℓ` (Euclid's proofs: the object appears where the two lines meet). "Appears inverted" (Props. 7, 8) = the
  produced rays to the top and to a lower point of the height meet the line of the height in reversed order.
-/

namespace OldestOpen.Listed.r3u47

open OldestOpen.Euclid EuclideanGeometry Real

namespace Hb

/-- A square `ABCD`, vertices in order: four equal sides and four right angles. -/
def IsSq (A B C D : Pt) : Prop :=
  dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- A rectangle (oblong) `ABCD`, vertices in order: opposite sides equal, four right angles. -/
def IsRect (A B C D : Pt) : Prop :=
  dist A B = dist C D ∧ dist B C = dist D A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- Direction after reflection at a mirror with normal `n` (equal angles). -/
noncomputable def rdir (n u : Pt) : Pt := u - (2 * inner ℝ u n / inner ℝ n n) • n

/-- The reflected ray at the mirror point `X` (normal `n`) of the visual ray from the eye `B`. -/
def rray (n X B : Pt) : Set Pt := {Y | ∃ t : ℝ, 0 < t ∧ Y = X + t • rdir n (X - B)}

/-- A plane mirror. -/
def pm (M n : Pt) : Set Pt := {X | inner ℝ (X - M) n = 0}

/-- Rotation of the plane by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (v : Pt) : Pt := !₂[cos θ * v 0 - sin θ * v 1, sin θ * v 0 + cos θ * v 1]

/-- Vertex `k` of the regular polygon of centre `Θ` with `m + 2` sides, starting at `B`, turning by `σ`. -/
noncomputable def poly (Θ B : Pt) (σ : ℝ) (m k : ℕ) : Pt :=
  Θ + rot (σ * (2 * π / ((m : ℝ) + 2)) * (k : ℝ)) (B - Θ)

lemma inner_c (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  try ring

lemma hd (a b : ℝ) : dist (!₂[a, b] : Pt) 0 = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

lemma dist_lit (a b c d : ℝ) : dist (!₂[a, b] : Pt) !₂[c, d] = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma inner_rdir (n u : Pt) (hn : n ≠ 0) : inner ℝ (rdir n u) n = - inner ℝ u n := by
  have : inner ℝ n n ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hn)
  unfold rdir
  rw [inner_sub_left, real_inner_smul_left]
  field_simp
  ring

lemma inner_rdir_tan (n u τ : Pt) (h : inner ℝ n τ = 0) : inner ℝ (rdir n u) τ = inner ℝ u τ := by
  unfold rdir
  rw [inner_sub_left, real_inner_smul_left, h, mul_zero, sub_zero]

lemma nn_pos (n : Pt) (hn : n ≠ 0) : 0 < inner ℝ n n := by
  rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 hn) 2

/-- The produced visual ray passes through the mirror image of any point of the reflected ray. -/
lemma img (M n X B Y : Pt) (hn : n ≠ 0) (hX : inner ℝ (X - M) n = 0) (hY : Y ∈ rray n X B) :
    ∃ t : ℝ, 0 < t ∧ X + t • (X - B) = Y - (2 * inner ℝ (Y - M) n / inner ℝ n n) • n := by
  obtain ⟨t, ht, rfl⟩ := hY
  refine ⟨t, ht, ?_⟩
  have e : inner ℝ (X + t • rdir n (X - B) - M) n = -(t * inner ℝ (X - B) n) := by
    rw [show X + t • rdir n (X - B) - M = (X - M) + t • rdir n (X - B) by abel, inner_add_left, hX,
      real_inner_smul_left, inner_rdir _ _ hn]
    ring
  rw [e]
  unfold rdir
  module

lemma sq_area {A B C D : Pt} (h : IsSq A B C D) :
    area (convexHull ℝ {A, B, C, D}) = dist A B ^ 2 := by
  rw [BookI.Prop47to48Aux.area_square_on h, dist_comm A D, ← h.2.2.1, ← h.2.1, ← h.1]

/-- A quadrilateral with `AB = CD` and right angles at `A`, `B` is a parallelogram. -/
lemma para_of {A B C D : Pt} (h1 : dist A B = dist C D) (hA : ∠ D A B = π / 2) (hB : ∠ A B C = π / 2) :
    C = B + (D - A) := by
  have hP' := (BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 hA
  have hQ' := (BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord _ _ _).1 hB
  have h1' : dist A B ^ 2 = dist C D ^ 2 := by rw [h1]
  rw [BookI.Prop47to48Aux.dist_sq_coord, BookI.Prop47to48Aux.dist_sq_coord] at h1'
  have key : (C 0 - B 0 - D 0 + A 0) ^ 2 + (C 1 - B 1 - D 1 + A 1) ^ 2 = 0 := by
    linear_combination (-1 : ℝ) * h1' + 2 * hQ' + 2 * hP'
  have k0 : C 0 - B 0 - D 0 + A 0 = 0 := by
    nlinarith [sq_nonneg (C 0 - B 0 - D 0 + A 0), sq_nonneg (C 1 - B 1 - D 1 + A 1)]
  have k1 : C 1 - B 1 - D 1 + A 1 = 0 := by
    nlinarith [sq_nonneg (C 0 - B 0 - D 0 + A 0), sq_nonneg (C 1 - B 1 - D 1 + A 1)]
  ext i
  fin_cases i
  · simp; linarith
  · simp; linarith

lemma area_disc (O : Pt) {ρ : ℝ} (hρ : 0 ≤ ρ) : area (Metric.closedBall O ρ) = ρ ^ 2 * π := by
  rw [area, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal pi_pos.le]

/-- Constructibility is transitive. -/
theorem cons_trans {S T : Set Pt} (hT : ∀ q ∈ T, Constructible S q) {p : Pt} (h : Constructible T p) :
    Constructible S p := by
  induction h with
  | base hp => exact hT _ hp
  | lineLine _ _ _ _ hab hcd hne hp1 hp2 iha ihb ihc ihd => exact .lineLine iha ihb ihc ihd hab hcd hne hp1 hp2
  | lineCircle _ _ _ _ hab hp hpc iha ihb ihc ihr => exact .lineCircle iha ihb ihc ihr hab hp hpc
  | circleCircle _ _ _ _ hc hp1 hp2 ih1 ih2 ih3 ih4 => exact .circleCircle ih1 ih2 ih3 ih4 hc hp1 hp2

/-- II.14 for one triangle: a constructible square equal to it. -/
lemma sq_of_tri {P Q R : Pt} (h : AffineIndependent ℝ ![P, Q, R]) :
    ∃ W X Y Z : Pt, Constructible {P, Q, R} W ∧ Constructible {P, Q, R} X ∧ Constructible {P, Q, R} Y ∧
      Constructible {P, Q, R} Z ∧ IsSq W X Y Z ∧
      area (convexHull ℝ {W, X, Y, Z}) = area (convexHull ℝ {P, Q, R}) := by
  obtain ⟨W, X, Y, Z, hW, hX, hY, hZ, h1, h2, h3, h4, h5, h6, h7, ha⟩ :=
    BookII.Prop14_true 1 (fun _ => P) (fun _ => Q) (fun _ => R) one_pos (fun _ => h)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hsub : Set.range (fun _ : Fin 1 => P) ∪ Set.range (fun _ : Fin 1 => Q) ∪ Set.range (fun _ : Fin 1 => R)
      ⊆ ({P, Q, R} : Set Pt) := by
    intro x hx
    simp only [Set.mem_union, Set.mem_range] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp
  refine ⟨W, X, Y, Z, hW.mono hsub, hX.mono hsub, hY.mono hsub, hZ.mono hsub,
    ⟨h1, h2, h3, h4, h5, h6, h7⟩, ?_⟩
  rw [ha, Set.iUnion_const]

/-- Rotating a vertex of a regular polygon: the next vertex is the reflection of the previous one. -/
lemma rot_refl (w : Pt) (θ α : ℝ) (hw : w ≠ 0) :
    rot (θ + α) w = rot θ w + rdir (rot θ w) (rot θ w - rot (θ - α) w) := by
  have hW : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
    intro h0
    apply hw
    have a0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have a1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    ext i; fin_cases i <;> simp [a0, a1]
  have hcs := sin_sq_add_cos_sq θ
  have r0 : ∀ φ : ℝ, (rot φ w) 0 = cos φ * w 0 - sin φ * w 1 := fun φ => by simp [rot]
  have r1 : ∀ φ : ℝ, (rot φ w) 1 = sin φ * w 0 + cos φ * w 1 := fun φ => by simp [rot]
  have hNN : inner ℝ (rot θ w) (rot θ w) = w 0 ^ 2 + w 1 ^ 2 := by
    rw [inner_c, r0, r1]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hcs
  have hI : inner ℝ (rot θ w - rot (θ - α) w) (rot θ w) = (w 0 ^ 2 + w 1 ^ 2) * (1 - cos α) := by
    rw [inner_c]
    simp only [PiLp.sub_apply, r0, r1, cos_sub, sin_sub]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * (1 - cos α) * hcs
  have hk : 2 * ((w 0 ^ 2 + w 1 ^ 2) * (1 - cos α)) / (w 0 ^ 2 + w 1 ^ 2) = 2 * (1 - cos α) := by
    field_simp
  unfold rdir
  rw [hI, hNN, hk]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, r0,
      cos_add, sin_add, cos_sub, sin_sub]
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, r1,
      cos_add, sin_add, cos_sub, sin_sub]
    ring

/-- Angles at a point `K` strictly between `P` and `Q`, in terms of `τ = Q - P`. -/
lemma angles_sbtw {P K Q : Pt} (hs : Sbtw ℝ P K Q) (x : Pt) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ P - K = l • (-(Q - P)) ∧
      ∠ (K + x) K P = InnerProductGeometry.angle x (-(Q - P)) ∧
      ∠ (K + x) K Q = InnerProductGeometry.angle x (Q - P) := by
  obtain ⟨⟨l, ⟨hl0, hl1⟩, hK⟩, hKP, hKQ⟩ := hs
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hK
  have l0 : l ≠ 0 := by rintro rfl; apply hKP; rw [← hK]; simp
  have l1 : l ≠ 1 := by rintro rfl; apply hKQ; rw [← hK]; simp
  have hl0' : 0 < l := lt_of_le_of_ne hl0 (Ne.symm l0)
  have hl1' : 0 < 1 - l := sub_pos.2 (lt_of_le_of_ne hl1 l1)
  have eP : P - K = l • (-(Q - P)) := by rw [← hK]; module
  have eQ : Q - K = (1 - l) • (Q - P) := by rw [← hK]; module
  refine ⟨l, hl0', by linarith, eP, ?_, ?_⟩
  · rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, eP,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl0']
  · rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, eQ,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hl1']

end Hb

open Hb

/-! ## Kātyāyana Śulbasūtra -/

/-- `katyayana-sulbasutra-3-11`: The closed disc about a square's centre with radius half-side plus a third of the excess has the square's area; refuted. -/
def c26 : Prop :=
  ∀ A B C D : Pt, A ≠ B → IsSq A B C D →
    area (Metric.closedBall (midpoint ℝ A C) (dist A B / 2 + (dist (midpoint ℝ A C) A - dist A B / 2) / 3)) =
      area (convexHull ℝ {A, B, C, D})

theorem c26_false : ¬ c26 := by
  intro h
  obtain ⟨X', Y', hsq⟩ := BookI.Prop47to48Aux.exists_square_on (0 : Pt) (!₂[1, 0])
  have hS : IsSq 0 X' Y' !₂[1, 0] := hsq
  have hs1 : dist (0 : Pt) X' = 1 := by
    rw [hS.1, hS.2.1, hS.2.2.1, hd]; norm_num
  have hAB : (0 : Pt) ≠ X' := by intro e; rw [← e, dist_self] at hs1; norm_num at hs1
  have H := h 0 X' Y' !₂[1, 0] hAB hS
  set s := dist (0 : Pt) X' with hsdef
  set O := midpoint ℝ (0 : Pt) Y'
  have hAC : dist (0 : Pt) Y' * dist (0 : Pt) Y' = s * s + s * s := by
    have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two (0 : Pt) X' Y').2 hS.2.2.2.2.1
    rw [this, dist_comm Y' X', ← hS.1]
  have hOA : dist O 0 ^ 2 = dist (0 : Pt) Y' ^ 2 / 4 := by
    rw [BookI.Prop47to48Aux.dist_sq_coord, BookI.Prop47to48Aux.dist_sq_coord]
    simp [O, midpoint_eq_smul_add, invOf_eq_inv]
    ring
  set d := dist O 0
  have hd0 : 0 ≤ d := dist_nonneg
  have hd2 : d ^ 2 = s ^ 2 / 2 := by rw [hOA]; nlinarith [hAC]
  have hspos : 0 < s := by rw [hs1]; norm_num
  have hd7 : 0.7 * s < d := by nlinarith
  have hρ : s / 2 + (d - s / 2) / 3 = (s + d) / 3 := by ring
  rw [hρ, area_disc _ (by positivity), sq_area hS] at H
  have h1 : (s + d) ^ 2 > 2.89 * s ^ 2 := by nlinarith
  have hpi := pi_gt_d2
  have h2 : π * (s + d) ^ 2 > 3.14 * (2.89 * s ^ 2) := by
    nlinarith [mul_pos (sub_pos.2 hpi) (by positivity : (0 : ℝ) < (s + d) ^ 2)]
  nlinarith

/-- `katyayana-sulbasutra-3-12`: Every square with side 13/15 of a diameter has the disc's area; refuted. -/
def c27 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ A B C D : Pt, IsSq A B C D → dist A B = 2 * r - 2 * (2 * r / 15) →
    area (convexHull ℝ {A, B, C, D}) = area (Metric.closedBall O r)

theorem c27_false : ¬ c27 := by
  intro h
  obtain ⟨X', Y', hsq⟩ := BookI.Prop47to48Aux.exists_square_on (0 : Pt) (!₂[26 / 15, 0])
  have hS : IsSq 0 X' Y' !₂[26 / 15, 0] := hsq
  have hs1 : dist (0 : Pt) X' = 26 / 15 := by
    rw [hS.1, hS.2.1, hS.2.2.1, hd, show ((26 : ℝ) / 15) ^ 2 + 0 ^ 2 = (26 / 15) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have H := h 0 1 one_pos 0 X' Y' !₂[26 / 15, 0] hS (by rw [hs1]; norm_num)
  rw [sq_area hS, area_disc _ zero_le_one, hs1] at H
  have := pi_gt_d2
  nlinarith

/-- `katyayana-sulbasutra-4-3`: For a square of area twice a, the triangle on the midpoint of the front side and the hind corners has area a. -/
def c28 : Prop :=
  ∀ (A B C D : Pt) (a : ℝ), 0 < a → A ≠ B → IsSq A B C D → area (convexHull ℝ {A, B, C, D}) = 2 * a →
    area (convexHull ℝ {midpoint ℝ A B, C, D}) = a

theorem c28_true : c28 := by
  intro A B C D a _ _ hS harea
  have hC := para_of (hS.1.trans hS.2.1) hS.2.2.2.1 hS.2.2.2.2.1
  obtain rfl : D = A + C - B := by rw [hC]; abel
  rw [BookI.Prop39to42Aux.area_para] at harea
  rw [BookI.Prop39to42Aux.area_tri]
  have e : BookI.Prop39to42Aux.cross (midpoint ℝ A B - C) (A + C - B - C) =
      BookI.Prop39to42Aux.cross (A - B) (C - B) := by
    simp [BookI.Prop39to42Aux.cross, midpoint_eq_smul_add, invOf_eq_inv]
    ring
  rw [e]
  linarith

/-- `katyayana-sulbasutra-4-4`: For a rectangle of area twice a, the figure on the side midpoints has area a. -/
def c29 : Prop :=
  ∀ (A B C D : Pt) (a : ℝ), 0 < a → A ≠ B → B ≠ C → IsRect A B C D → area (convexHull ℝ {A, B, C, D}) = 2 * a →
    area (convexHull ℝ {midpoint ℝ A B, midpoint ℝ B C, midpoint ℝ C D, midpoint ℝ D A}) = a

theorem c29_true : c29 := by
  intro A B C D a _ _ _ hR harea
  have hC := para_of hR.1 hR.2.2.1 hR.2.2.2.1
  rw [BookI.Prop43to46Aux.area_pgram hC] at harea
  have hM : midpoint ℝ C D = midpoint ℝ B C + (midpoint ℝ D A - midpoint ℝ A B) := by
    rw [hC]; simp only [midpoint_eq_smul_add]; module
  rw [BookI.Prop43to46Aux.area_pgram hM]
  have e : BookI.Prop43to46Aux.det2 (midpoint ℝ B C - midpoint ℝ A B) (midpoint ℝ D A - midpoint ℝ A B) =
      BookI.Prop43to46Aux.det2 (B - A) (D - A) / 2 := by
    rw [hC]
    simp [BookI.Prop43to46Aux.det2, midpoint_eq_smul_add, invOf_eq_inv]
    ring
  rw [e, abs_div, abs_two]
  linarith

/-- `katyayana-sulbasutra-4-5`: For every isosceles triangle PQR: the cut PM to the base midpoint is perpendicular, the oblong of the halves has the triangle's area, and some square with constructible corners has that area. -/
def c30 : Prop :=
  ∀ P Q R : Pt, AffineIndependent ℝ ![P, Q, R] → dist P Q = dist P R →
    ∠ P (midpoint ℝ Q R) R = π / 2 ∧
    area (convexHull ℝ {midpoint ℝ Q R, R, P + R - midpoint ℝ Q R, P}) = area (convexHull ℝ {P, Q, R}) ∧
    ∃ W X Y Z : Pt, Constructible {P, Q, R} W ∧ Constructible {P, Q, R} X ∧ Constructible {P, Q, R} Y ∧
      Constructible {P, Q, R} Z ∧ IsSq W X Y Z ∧
      area (convexHull ℝ {W, X, Y, Z}) = area (convexHull ℝ {P, Q, R})

theorem c30_true : c30 := by
  intro P Q R h hiso
  refine ⟨?_, ?_, sq_of_tri h⟩
  · rw [BookI.Prop47to48Aux.angle_eq_pi_div_two_iff_coord]
    have h2 : dist P Q ^ 2 = dist P R ^ 2 := by rw [hiso]
    rw [BookI.Prop47to48Aux.dist_sq_coord, BookI.Prop47to48Aux.dist_sq_coord] at h2
    simp [midpoint_eq_smul_add, invOf_eq_inv]
    linear_combination (1 / 4 : ℝ) * h2
  · rw [BookI.Prop43to46Aux.area_pgram (by abel), BookI.Prop43to46Aux.area_tri h]
    have e : BookI.Prop43to46Aux.det2 (R - midpoint ℝ Q R) (P - midpoint ℝ Q R) =
        BookI.Prop43to46Aux.det2 (Q - P) (R - P) / 2 := by
      simp [BookI.Prop43to46Aux.det2, midpoint_eq_smul_add, invOf_eq_inv]
      ring
    rw [e, abs_div, abs_two]

/-- `katyayana-sulbasutra-4-6`: For every rhombus ABCD there is a square with corners constructible from A,B,C,D with the rhombus's area. -/
def c31 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, D] → C = B + (D - A) → dist A B = dist A D →
    ∃ W X Y Z : Pt, Constructible {A, B, C, D} W ∧ Constructible {A, B, C, D} X ∧
      Constructible {A, B, C, D} Y ∧ Constructible {A, B, C, D} Z ∧ IsSq W X Y Z ∧
      area (convexHull ℝ {W, X, Y, Z}) = area (convexHull ℝ {A, B, C, D})

theorem c31_true : c31 := by
  intro A B C D h hC _
  have hdet := BookI.Prop43to46Aux.affInd_iff.1 h
  set E : Pt := AffineMap.lineMap A D (2 : ℝ) with hE
  have hE' : E = A + (2 : ℝ) • (D - A) := by
    rw [hE, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have e1 : BookI.Prop43to46Aux.det2 (A - B) (E - B) = -2 * BookI.Prop43to46Aux.det2 (B - A) (D - A) := by
    rw [hE']; simp [BookI.Prop43to46Aux.det2]; ring
  have hT : AffineIndependent ℝ ![B, A, E] := by
    rw [BookI.Prop43to46Aux.affInd_iff, e1]
    exact mul_ne_zero (by norm_num) hdet
  have hAD : A ≠ D := by
    intro e; apply hdet; rw [e, sub_self]; simp [BookI.Prop43to46Aux.det2]
  have hEc : Constructible {A, B, C, D} E := by
    refine Constructible.lineCircle (a := A) (b := D) (c := D) (r := A) (.base (by simp)) (.base (by simp))
      (.base (by simp)) (.base (by simp)) hAD (AffineMap.lineMap_mem_affineSpan_pair _ _ _) ?_
    rw [hE', dist_eq_norm, dist_eq_norm, show A + (2 : ℝ) • (D - A) - D = D - A by module, norm_sub_rev]
  have hsub : ∀ q ∈ ({B, A, E} : Set Pt), Constructible {A, B, C, D} q := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact .base (by simp)
    · exact .base (by simp)
    · exact hEc
  obtain ⟨W, X, Y, Z, hW, hX, hY, hZ, hS, ha⟩ := sq_of_tri hT
  refine ⟨W, X, Y, Z, cons_trans hsub hW, cons_trans hsub hX, cons_trans hsub hY, cons_trans hsub hZ, hS, ?_⟩
  rw [ha, BookI.Prop43to46Aux.area_tri hT, BookI.Prop43to46Aux.area_pgram hC, e1, abs_mul]
  norm_num

/-- `katyayana-sulbasutra-6-7`: For n >= 2 squares of side a, the square on the altitude of the isosceles triangle with base (n-1)a, sides (n+1)a/2 has n times their area. -/
def c32 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (a : ℝ), 0 < a → ∀ P Q R : Pt,
    dist Q R = ((n : ℝ) - 1) * a → dist P Q = ((n : ℝ) + 1) * a / 2 → dist P R = ((n : ℝ) + 1) * a / 2 →
    ∀ W X Y Z A B C D : Pt, IsSq W X Y Z → dist W X = dist P (midpoint ℝ Q R) → IsSq A B C D → dist A B = a →
      area (convexHull ℝ {W, X, Y, Z}) = (n : ℝ) * area (convexHull ℝ {A, B, C, D})

theorem c32_true : c32 := by
  intro n _ a _ P Q R hQR hPQ hPR W X Y Z A B C D hW hWX hA hAB
  rw [sq_area hW, sq_area hA, hWX, hAB]
  have hm : dist P (midpoint ℝ Q R) ^ 2 = (dist P Q ^ 2 + dist P R ^ 2) / 2 - dist Q R ^ 2 / 4 := by
    simp only [BookI.Prop47to48Aux.dist_sq_coord]
    simp [midpoint_eq_smul_add, invOf_eq_inv]
    ring
  rw [hm, hQR, hPQ, hPR]
  ring

/-! ## Euclid, *Catoptrica* -/

/-- `euclid-catoptrica-1` (Catoptrica 1). "From plane, convex and concave mirrors the visual rays are reflected at
equal angles." From postulate 3: with the eye `B` and the object `A` above the mirror line, `E`, `Z` the feet of
their heights `BE`, `AZ` (at right angles to the mirror), and the mirror point `K` between them with
`EK : KZ = BE : AZ`, the angles `BKE` and `AKZ` are equal. (For a curved mirror the line is its tangent plane at
`K`.) -/
def c33 : Prop :=
  ∀ B A E Z K : Pt, Sbtw ℝ E K Z → B ≠ E → A ≠ Z → ∠ B E K = π / 2 → ∠ A Z K = π / 2 →
    (line[ℝ, E, Z]).SSameSide B A → dist E K / dist K Z = dist B E / dist A Z → ∠ B K E = ∠ A K Z

theorem c33_true : c33 := by
  intro B A E Z K hs hBE hAZ hE hZ _ hr
  have hKE : K ≠ E := hs.ne_left
  have hKZ : K ≠ Z := hs.ne_right
  have h1 := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B E K).2 hE
  have h2 := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A Z K).2 hZ
  have c1 := cos_angle_mul_dist_of_angle_eq_pi_div_two hE
  have c2 := cos_angle_mul_dist_of_angle_eq_pi_div_two hZ
  have p0 : 0 < dist K E := dist_pos.2 hKE
  have q0 : 0 < dist K Z := dist_pos.2 hKZ
  have b0 : 0 < dist B E := dist_pos.2 hBE
  have a0 : 0 < dist A Z := dist_pos.2 hAZ
  have hBK : 0 < dist B K := by
    by_contra hc
    have h0 : dist B K = 0 := le_antisymm (not_lt.1 hc) dist_nonneg
    rw [h0] at h1; nlinarith
  have hAK : 0 < dist A K := by
    by_contra hc
    have h0 : dist A K = 0 := le_antisymm (not_lt.1 hc) dist_nonneg
    rw [h0] at h2; nlinarith
  rw [dist_comm E K] at hr
  have hr' : dist B E * dist K Z = dist A Z * dist K E := by
    field_simp at hr; linarith
  have key : dist K E * dist A K = dist K Z * dist B K := by
    have hsq : (dist K E * dist A K) ^ 2 = (dist K Z * dist B K) ^ 2 := by
      rw [mul_pow, mul_pow, sq (dist A K), sq (dist B K), h1, h2]
      have : (dist B E * dist K Z) ^ 2 = (dist A Z * dist K E) ^ 2 := by rw [hr']
      linear_combination (-1 : ℝ) * this
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have hcos : cos (∠ E K B) = cos (∠ Z K A) := by
    have e1 : cos (∠ E K B) = dist K E / dist B K := by field_simp; linarith
    have e2 : cos (∠ Z K A) = dist K Z / dist A K := by field_simp; linarith
    rw [e1, e2, div_eq_div_iff hBK.ne' hAK.ne']
    linarith
  have := injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hcos
  rw [angle_comm B K E, this, angle_comm]

/-- `euclid-catoptrica-2` (Catoptrica 2). "Whatever mirror a visual ray strikes making equal angles, it is
reflected back along itself." Mirror through `K` with normal `n` (the tangent line `PQ` at `K`): if the ray from `B`
makes equal angles with the two parts `KP`, `KQ`, its reflected ray passes back through `B`. -/
def c34 : Prop :=
  ∀ (n P Q K B : Pt), n ≠ 0 → inner ℝ (Q - P) n = 0 → Sbtw ℝ P K Q → B ≠ K → ∠ B K P = ∠ B K Q →
    B ∈ rray n K B

theorem c34_true : c34 := by
  intro n P Q K B hn hτ hs _ heq
  obtain ⟨l, hl0, hl1, eP, aP, aQ⟩ := angles_sbtw hs (B - K)
  rw [add_sub_cancel] at aP aQ
  rw [aP, aQ, InnerProductGeometry.angle_neg_right] at heq
  have hθ : InnerProductGeometry.angle (B - K) (Q - P) = π / 2 := by linarith
  have hx := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hθ
  have hPQ : Q - P ≠ 0 := by
    intro e; rw [e, neg_zero, smul_zero, sub_eq_zero] at eP; exact hs.ne_left eP.symm
  rw [inner_c] at hx hτ
  have hcr : (B 0 - K 0) * n 1 - (B 1 - K 1) * n 0 = 0 := by
    have t0 : (Q - P) 0 * ((B 0 - K 0) * n 1 - (B 1 - K 1) * n 0) = 0 := by
      simp only [PiLp.sub_apply] at hx hτ ⊢; linear_combination n 1 * hx - (B 1 - K 1) * hτ
    have t1 : (Q - P) 1 * ((B 0 - K 0) * n 1 - (B 1 - K 1) * n 0) = 0 := by
      simp only [PiLp.sub_apply] at hx hτ ⊢; linear_combination (B 0 - K 0) * hτ - n 0 * hx
    by_contra hne
    apply hPQ
    ext i; fin_cases i
    · simpa using (mul_eq_zero.1 t0).resolve_right hne
    · simpa using (mul_eq_zero.1 t1).resolve_right hne
  have hN0 : inner ℝ n n ≠ 0 := (nn_pos n hn).ne'
  set c := inner ℝ (B - K) n / inner ℝ n n with hc
  have hpar : B - K = c • n := by
    apply smul_right_injective Pt hN0
    simp only [smul_smul]
    rw [show inner ℝ n n * c = inner ℝ (B - K) n by rw [hc]; field_simp]
    rw [inner_c, inner_c]
    ext i; fin_cases i
    · simp; linear_combination n 1 * hcr
    · simp; linear_combination (-n 0) * hcr
  have hB : B = K + c • n := by rw [← hpar]; abel
  refine ⟨1, one_pos, ?_⟩
  rw [show K - B = -(B - K) by abel, hpar]
  unfold rdir
  rw [inner_neg_left, real_inner_smul_left, show 2 * -(c * inner ℝ n n) / inner ℝ n n = -(2 * c) by field_simp]
  rw [hB]
  module

/-- `euclid-catoptrica-3` (Catoptrica 3). "Whatever mirror a visual ray strikes making unequal angles, it will be
reflected neither back along itself nor on the side of the smaller angle." With the smaller angle `BKP`: the
reflected ray does not pass through `B`, and every point `Y` of it makes with `KP` an angle greater than `BKP`. -/
def c35 : Prop :=
  ∀ (n P Q K B : Pt), n ≠ 0 → inner ℝ (Q - P) n = 0 → Sbtw ℝ P K Q → B ≠ K → ∠ B K P < ∠ B K Q →
    B ∉ rray n K B ∧ ∀ Y ∈ rray n K B, ∠ B K P < ∠ Y K P

theorem c35_true : c35 := by
  intro n P Q K B hn hτ hs _ hlt
  have hall : ∀ Y ∈ rray n K B, ∠ B K P < ∠ Y K P := by
    intro Y hY
    obtain ⟨t, ht, rfl⟩ := hY
    obtain ⟨l, hl0, hl1, eP, aP, aQ⟩ := angles_sbtw hs (B - K)
    obtain ⟨-, -, -, -, aY, -⟩ := angles_sbtw hs (t • rdir n (K - B))
    rw [add_sub_cancel] at aP aQ
    rw [aP, aQ, InnerProductGeometry.angle_neg_right] at hlt
    rw [aP, aY, InnerProductGeometry.angle_smul_left_of_pos _ _ ht]
    have hlt2 : InnerProductGeometry.angle (B - K) (-(Q - P)) < π / 2 := by
      rw [InnerProductGeometry.angle_neg_right]; linarith
    have hneg : inner ℝ (B - K) (Q - P) < 0 := by
      apply InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.2
      rw [InnerProductGeometry.angle_neg_right] at hlt2; linarith
    have hr : inner ℝ (rdir n (K - B)) (-(Q - P)) < 0 := by
      rw [inner_neg_right, inner_rdir_tan n _ _ (by rw [real_inner_comm]; exact hτ),
        show K - B = -(B - K) by abel, inner_neg_left]
      linarith
    have := InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.1 hr
    linarith
  exact ⟨fun hB => lt_irrefl _ (hall B hB), hall⟩

/-- `euclid-catoptrica-4` (Catoptrica 4). "Visual rays reflected from plane and convex mirrors neither meet one
another nor are parallel." Plane mirror: eye `B` off it, rays falling at distinct points `A`, `G`; convex mirror
(circle of centre `O`): rays from `B` falling at distinct points `A`, `G` of the circle visible from `B`. In both,
the reflected rays have no common point and their directions are not proportional. -/
def c36 : Prop :=
  (∀ M n B A G : Pt, n ≠ 0 → inner ℝ (B - M) n ≠ 0 → inner ℝ (A - M) n = 0 → inner ℝ (G - M) n = 0 → A ≠ G →
    Disjoint (rray n A B) (rray n G B) ∧ ¬ ∃ c : ℝ, rdir n (A - B) = c • rdir n (G - B)) ∧
  (∀ (O B A G : Pt) (r : ℝ), 0 < r → dist A O = r → dist G O = r → A ≠ G →
    0 < inner ℝ (B - A) (A - O) → 0 < inner ℝ (B - G) (G - O) →
    Disjoint (rray (A - O) A B) (rray (G - O) G B) ∧ ¬ ∃ c : ℝ, rdir (A - O) (A - B) = c • rdir (G - O) (G - B))

theorem c36_false : ¬ c36 := by
  intro h
  have H := h.2 0 !₂[-487 / 171, 784 / 171] !₂[-5 / 13, 12 / 13] !₂[-24 / 25, -7 / 25] 1 one_pos
    (by rw [hd]; norm_num) (by rw [hd]; norm_num)
    (by intro e; have := congrArg (· 0) e; norm_num at this)
    (by rw [inner_c]; simp; norm_num) (by rw [inner_c]; simp; norm_num)
  apply H.2
  refine ⟨-148 / 175, ?_⟩
  unfold rdir
  rw [inner_c, inner_c, inner_c, inner_c]
  ext i; fin_cases i <;> simp <;> norm_num

/-- `euclid-catoptrica-5` (Catoptrica 5). "In concave mirrors, if you place the eye at the centre, or on the
circumference, or outside the circumference (that is, between the centre and the circumference), the reflected
visual rays will meet." For a circle of centre `O`: with the eye at `O`, on the circle, or outside it (rays reaching
the concave side), the reflected rays of any two visual rays falling at distinct points have a common point. -/
def c37 : Prop :=
  (∀ (O A G : Pt) (r : ℝ), 0 < r → dist A O = r → dist G O = r → A ≠ G →
    ∃ Y, Y ∈ rray (A - O) A O ∧ Y ∈ rray (G - O) G O) ∧
  (∀ (O B A G : Pt) (r : ℝ), 0 < r → dist B O = r → dist A O = r → dist G O = r → A ≠ B → G ≠ B → A ≠ G →
    ∃ Y, Y ∈ rray (A - O) A B ∧ Y ∈ rray (G - O) G B) ∧
  (∀ (O B A G : Pt) (r : ℝ), 0 < r → r < dist B O → dist A O = r → dist G O = r → A ≠ G →
    0 < inner ℝ (A - B) (A - O) → 0 < inner ℝ (G - B) (G - O) →
    ∃ Y, Y ∈ rray (A - O) A B ∧ Y ∈ rray (G - O) G B)

theorem c37_false : ¬ c37 := by
  intro h
  obtain ⟨Y, ⟨t, ht, hY1⟩, ⟨s, hs, hY2⟩⟩ := h.2.1 0 !₂[-1, 0] !₂[0, 1] !₂[-4 / 5, 3 / 5] 1 one_pos
    (by rw [hd]; norm_num) (by rw [hd]; norm_num) (by rw [hd]; norm_num)
    (by intro e; have := congrArg (· 0) e; norm_num at this)
    (by intro e; have := congrArg (· 1) e; norm_num at this)
    (by intro e; have := congrArg (· 0) e; norm_num at this)
  have e := hY1.symm.trans hY2
  unfold rdir at e
  rw [inner_c, inner_c, inner_c, inner_c] at e
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  simp at e0 e1
  norm_num at e0 e1
  linarith

/-- `euclid-catoptrica-6` (Catoptrica 6). "In concave mirrors, if you place the eye between the centre and the
circumference, the reflected visual rays sometimes meet and sometimes do not meet." For every eye strictly between
the centre and the circle there are two visual rays whose reflected rays meet, and two whose reflected rays do
not. -/
def c38 : Prop :=
  ∀ (O B : Pt) (r : ℝ), 0 < r → 0 < dist B O → dist B O < r →
    (∃ A G : Pt, dist A O = r ∧ dist G O = r ∧ A ≠ G ∧ ∃ Y, Y ∈ rray (A - O) A B ∧ Y ∈ rray (G - O) G B) ∧
    (∃ A G : Pt, dist A O = r ∧ dist G O = r ∧ A ≠ G ∧ Disjoint (rray (A - O) A B) (rray (G - O) G B))

/-- `euclid-catoptrica-7` (Catoptrica 7). "Heights and depths appear inverted in plane mirrors." A height `AE`
standing at right angles on the mirror at `A`, `K` a lower point of it, the eye `B` on the same side; the visual
rays reflected at `Γ`, `Δ` to `E`, `K`, produced beyond the mirror, meet the line `AE` at `Θ`, `Z` with `Θ` lower
than `Z` (the top appears below). (A depth is the same figure on the other side of the mirror's plane.) -/
def c39 : Prop :=
  ∀ (M n A E K B Γ Δ : Pt) (h : ℝ), n ≠ 0 → inner ℝ (A - M) n = 0 → 0 < h → E = A + h • n → Sbtw ℝ A K E →
    0 < inner ℝ (B - M) n → inner ℝ (Γ - M) n = 0 → inner ℝ (Δ - M) n = 0 → E ∈ rray n Γ B → K ∈ rray n Δ B →
    ∃ Θ Z : Pt, (∃ s : ℝ, 0 < s ∧ Θ = Γ + s • (Γ - B)) ∧ Θ ∈ line[ℝ, A, E] ∧
      (∃ s : ℝ, 0 < s ∧ Z = Δ + s • (Δ - B)) ∧ Z ∈ line[ℝ, A, E] ∧ 0 < inner ℝ (Z - Θ) (E - A)

theorem c39_true : c39 := by
  intro M n A E K B Γ Δ h hn hA hh hE hK _ hΓ hΔ hEr hKr
  obtain ⟨⟨l, ⟨hl0, hl1⟩, hKl⟩, -, hKE⟩ := hK
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hE, add_sub_cancel_left, smul_smul, add_comm] at hKl
  have l1 : l ≠ 1 := by rintro rfl; apply hKE; rw [← hKl, hE]; module
  have hN := nn_pos n hn
  have hYM : ∀ c : ℝ, inner ℝ (A + c • n - M) n = c * inner ℝ n n := by
    intro c
    rw [show A + c • n - M = (A - M) + c • n by abel, inner_add_left, hA, real_inner_smul_left, zero_add]
  have hcan : ∀ c : ℝ, A + c • n - (2 * (c * inner ℝ n n) / inner ℝ n n) • n = A + (-c) • n := by
    intro c
    rw [show 2 * (c * inner ℝ n n) / inner ℝ n n = 2 * c by field_simp]
    module
  obtain ⟨t, ht, ht'⟩ := img M n Γ B E hn hΓ hEr
  obtain ⟨u, hu, hu'⟩ := img M n Δ B K hn hΔ hKr
  rw [hE, hYM, hcan] at ht'
  rw [← hKl, hYM, hcan] at hu'
  refine ⟨A + (-h) • n, A + (-(l * h)) • n, ⟨t, ht, ht'.symm⟩, ?_, ⟨u, hu, hu'.symm⟩, ?_, ?_⟩
  · have := AffineMap.lineMap_mem_affineSpan_pair (-1 : ℝ) A E
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at this
    rwa [show A + (-h) • n = (-1 : ℝ) • (E - A) + A by rw [hE]; module]
  · have := AffineMap.lineMap_mem_affineSpan_pair (-l : ℝ) A E
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at this
    rwa [show A + (-(l * h)) • n = (-l) • (E - A) + A by rw [hE]; module]
  · rw [hE, show A + (-(l * h)) • n - (A + (-h) • n) = ((1 - l) * h) • n by module, add_sub_cancel_left,
      real_inner_smul_left, real_inner_smul_right]
    have : 0 < 1 - l := sub_pos.2 (lt_of_le_of_ne hl1 l1)
    positivity

/-- `euclid-catoptrica-8` (Catoptrica 8). "Heights and depths appear inverted in convex mirrors." Convex mirror
(circle of centre `O`), a height `AE` standing on it at `A` (`E` on `OA` produced), `K` a lower point of it, the eye
`B` seeing the mirror points `Γ`, `Δ` whose reflected rays reach `E`, `K`: the visual rays produced beyond `Γ`, `Δ`
meet the line `AE` at `Θ`, `Z` with `Θ` lower than `Z`. -/
def c40 : Prop :=
  ∀ (O A E K B Γ Δ : Pt) (r : ℝ), 0 < r → dist A O = r → Sbtw ℝ O A E → Sbtw ℝ A K E →
    dist Γ O = r → dist Δ O = r → 0 < inner ℝ (B - Γ) (Γ - O) → 0 < inner ℝ (B - Δ) (Δ - O) →
    E ∈ rray (Γ - O) Γ B → K ∈ rray (Δ - O) Δ B →
    ∃ Θ Z : Pt, (∃ s : ℝ, 0 < s ∧ Θ = Γ + s • (Γ - B)) ∧ Θ ∈ line[ℝ, A, E] ∧
      (∃ s : ℝ, 0 < s ∧ Z = Δ + s • (Δ - B)) ∧ Z ∈ line[ℝ, A, E] ∧ 0 < inner ℝ (Z - Θ) (E - A)

/-- Inner products for the two-mirror path of `c45`, `c47` (`e` is `d` turned by a right angle). -/
private lemma path_inner (d e : Pt) (hd : d ≠ 0) (he0 : e 0 = -(d 1)) (he1 : e 1 = d 0) :
    0 < inner ℝ d d ∧ inner ℝ e (e - d) = inner ℝ d d ∧ inner ℝ d (d + e) = inner ℝ d d ∧
      inner ℝ d (e - d) = -inner ℝ d d ∧ inner ℝ (e - d) (e - d) = 2 * inner ℝ d d ∧
      inner ℝ (d + e) (d + e) = 2 * inner ℝ d d := by
  refine ⟨nn_pos d hd, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [inner_c, PiLp.sub_apply, PiLp.add_apply, he0, he1]; ring

private lemma path_rdir (d e : Pt) (hd : d ≠ 0) (he0 : e 0 = -(d 1)) (he1 : e 1 = d 0) :
    rdir (e - d) e = d ∧ rdir (d + e) d = -e := by
  obtain ⟨hS, h1, h2, -, h4, h5⟩ := path_inner d e hd he0 he1
  have k : 2 * inner ℝ d d / (2 * inner ℝ d d) = 1 := div_self (by positivity)
  constructor
  · unfold rdir; rw [h1, h4, k, one_smul]; abel
  · unfold rdir; rw [h2, h5, k, one_smul]; abel

private lemma rdir_neg' (n u : Pt) : rdir (-n) u = rdir n u := by
  unfold rdir
  simp only [inner_neg_right, inner_neg_left, neg_neg, mul_neg, neg_div, neg_smul, smul_neg]

/-- `euclid-catoptrica-13` (Catoptrica 13). "It is possible to see the same object through several plane mirrors."
(Euclid shows it for three mirrors; the claim is for several.) For every eye `B` and object `A ≠ B` there are
`k ≥ 2` distinct plane mirrors (`pm (M i) (n i)`, `n i ≠ 0`) and mirror points `Q 1, …, Q k` such that the visual
ray from `Q 0 = B`, not grazing any mirror, is reflected at each `Q (i+1)` towards `Q (i+2)`, and so reaches
`Q (k+1) = A`. -/
def c45 : Prop :=
  ∀ A B : Pt, A ≠ B → ∃ k : ℕ, 2 ≤ k ∧ ∃ M n Q : ℕ → Pt, Q 0 = B ∧ Q (k + 1) = A ∧
    (∀ i < k, n i ≠ 0) ∧ (∀ i < k, ∀ j < k, i ≠ j → pm (M i) (n i) ≠ pm (M j) (n j)) ∧
    ∀ i < k, Q (i + 1) ∈ pm (M i) (n i) ∧ inner ℝ (Q (i + 1) - Q i) (n i) ≠ 0 ∧
      Q (i + 2) ∈ rray (n i) (Q (i + 1)) (Q i)

theorem c45_true : c45 := by
  intro A B hAB
  obtain ⟨d, rfl⟩ : ∃ d, A = B + d := ⟨A - B, by abel⟩
  have hd : d ≠ 0 := by rintro rfl; exact hAB (add_zero B)
  obtain ⟨e, he0, he1⟩ : ∃ e : Pt, e 0 = -(d 1) ∧ e 1 = d 0 := ⟨!₂[-(d 1), d 0], by simp, by simp⟩
  obtain ⟨hS, h1, h2, h3, h4, h5⟩ := path_inner d e hd he0 he1
  obtain ⟨r1, r2⟩ := path_rdir d e hd he0 he1
  have hn0 : e - d ≠ 0 := fun h => by rw [h, inner_zero_left] at h4; linarith
  have hn1 : d + e ≠ 0 := fun h => by rw [h, inner_zero_left] at h5; linarith
  have hp : pm (B + e) (e - d) ≠ pm (B + d + e) (d + e) := by
    intro h
    have hm : B + d + e ∈ pm (B + d + e) (d + e) := by simp [pm]
    rw [← h] at hm
    simp only [pm, Set.mem_setOf_eq] at hm
    rw [show B + d + e - (B + e) = d by abel, h3] at hm
    linarith
  refine ⟨2, le_rfl, fun i => if i = 0 then B + e else B + d + e, fun i => if i = 0 then e - d else d + e,
    fun i => if i = 0 then B else if i = 1 then B + e else if i = 2 then B + d + e else B + d,
    by simp, by simp, ?_, ?_, ?_⟩
  · intro i hi; interval_cases i
    · exact hn0
    · exact hn1
  · intro i hi j hj hij
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · exact hp
    · exact hp.symm
    · exact absurd rfl hij
  · intro i hi; interval_cases i
    · show B + e ∈ pm (B + e) (e - d) ∧ inner ℝ (B + e - B) (e - d) ≠ 0 ∧ B + d + e ∈ rray (e - d) (B + e) B
      refine ⟨by simp [pm], by rw [add_sub_cancel_left, h1]; exact hS.ne', 1, one_pos, ?_⟩
      rw [add_sub_cancel_left, r1, one_smul]; abel
    · show B + d + e ∈ pm (B + d + e) (d + e) ∧ inner ℝ (B + d + e - (B + e)) (d + e) ≠ 0 ∧
        B + d ∈ rray (d + e) (B + d + e) (B + e)
      refine ⟨by simp [pm], by rw [show B + d + e - (B + e) = d by abel, h2]; exact hS.ne', 1, one_pos, ?_⟩
      rw [show B + d + e - (B + e) = d by abel, r2, one_smul]; abel

/-- `euclid-catoptrica-14` (Catoptrica 14). "One can also see the same object through as many plane mirrors as one
prescribes; but one must set up a polygon, equilateral and equiangular, having two more sides than the mirrors."
For `m ≥ 1` mirrors: on the regular polygon `V 0 = B, V 1, …, V (m+1) = A` of `m + 2` sides about the centre `Θ`,
with a plane mirror at each `V k` (`1 ≤ k ≤ m`) at right angles to `ΘV k`, the visual ray from `B` to `V 1` is
reflected from each `V k` to `V (k+1)`, and so reaches `A`. -/
def c46 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (Θ B : Pt) (σ : ℝ), B ≠ Θ → (σ = 1 ∨ σ = -1) →
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      poly Θ B σ m (k + 1) ∈ rray (poly Θ B σ m k - Θ) (poly Θ B σ m k) (poly Θ B σ m (k - 1))

theorem c46_true : c46 := by
  intro m _ Θ B σ hB _ k hk _
  refine ⟨1, one_pos, ?_⟩
  set α : ℝ := σ * (2 * π / ((m : ℝ) + 2))
  have e1 : α * ((k + 1 : ℕ) : ℝ) = α * (k : ℝ) + α := by push_cast; ring
  have e2 : α * ((k - 1 : ℕ) : ℝ) = α * (k : ℝ) - α := by rw [Nat.cast_sub hk]; push_cast; ring
  have key := rot_refl (B - Θ) (α * (k : ℝ)) α (sub_ne_zero.2 hB)
  simp only [poly]
  rw [e1, e2, key, one_smul, add_sub_cancel_left, add_sub_add_left_eq_sub]
  abel

/-- `euclid-catoptrica-15` (Catoptrica 15). "One can also see the same object through convex and through concave
mirrors." (Euclid sets convex or concave mirrors at the places of the plane mirrors of Prop. 14.) For every eye `B`
and object `A ≠ B`: there are `k ≥ 2` distinct convex mirrors (circles of centre `C i`, radius `ρ i > 0`, the ray
arriving from outside) and mirror points such that the visual ray from `Q 0 = B`, reflected at each `Q (i+1)`
towards `Q (i+2)`, reaches `Q (k+1) = A`; and likewise with `k ≥ 2` distinct concave mirrors (the ray arriving from
inside). -/
def c47 : Prop :=
  ∀ A B : Pt, A ≠ B →
    (∃ k : ℕ, 2 ≤ k ∧ ∃ (C : ℕ → Pt) (ρ : ℕ → ℝ) (Q : ℕ → Pt), Q 0 = B ∧ Q (k + 1) = A ∧
      (∀ i < k, 0 < ρ i) ∧ (∀ i < k, ∀ j < k, i ≠ j → (C i, ρ i) ≠ (C j, ρ j)) ∧
      ∀ i < k, dist (Q (i + 1)) (C i) = ρ i ∧ inner ℝ (Q (i + 1) - Q i) (Q (i + 1) - C i) < 0 ∧
        Q (i + 2) ∈ rray (Q (i + 1) - C i) (Q (i + 1)) (Q i)) ∧
    (∃ k : ℕ, 2 ≤ k ∧ ∃ (C : ℕ → Pt) (ρ : ℕ → ℝ) (Q : ℕ → Pt), Q 0 = B ∧ Q (k + 1) = A ∧
      (∀ i < k, 0 < ρ i) ∧ (∀ i < k, ∀ j < k, i ≠ j → (C i, ρ i) ≠ (C j, ρ j)) ∧
      ∀ i < k, dist (Q (i + 1)) (C i) = ρ i ∧ 0 < inner ℝ (Q (i + 1) - Q i) (Q (i + 1) - C i) ∧
        Q (i + 2) ∈ rray (Q (i + 1) - C i) (Q (i + 1)) (Q i))

private lemma c47_cx (B d : Pt) (hd : d ≠ 0) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (C : ℕ → Pt) (ρ : ℕ → ℝ) (Q : ℕ → Pt), Q 0 = B ∧ Q (k + 1) = B + d ∧
      (∀ i < k, 0 < ρ i) ∧ (∀ i < k, ∀ j < k, i ≠ j → (C i, ρ i) ≠ (C j, ρ j)) ∧
      ∀ i < k, dist (Q (i + 1)) (C i) = ρ i ∧ inner ℝ (Q (i + 1) - Q i) (Q (i + 1) - C i) < 0 ∧
        Q (i + 2) ∈ rray (Q (i + 1) - C i) (Q (i + 1)) (Q i) := by
  obtain ⟨e, he0, he1⟩ : ∃ e : Pt, e 0 = -(d 1) ∧ e 1 = d 0 := ⟨!₂[-(d 1), d 0], by simp, by simp⟩
  obtain ⟨hS, h1, h2, h3, h4, h5⟩ := path_inner d e hd he0 he1
  obtain ⟨r1, r2⟩ := path_rdir d e hd he0 he1
  have hn0 : e - d ≠ 0 := fun h => by rw [h, inner_zero_left] at h4; linarith
  have hn1 : d + e ≠ 0 := fun h => by rw [h, inner_zero_left] at h5; linarith
  have q1 : B + d + e - (B + e) = d := by abel
  have hC : B + e + (e - d) ≠ B + d + e + (d + e) := by
    intro h
    have h3d : (3 : ℝ) • d = 0 := by
      calc (3 : ℝ) • d = (B + d + e + (d + e)) - (B + e + (e - d)) := by module
        _ = 0 := by rw [← h, sub_self]
    exact hd ((smul_eq_zero.1 h3d).resolve_left (by norm_num))
  obtain ⟨C, hC0, hC1⟩ : ∃ C : ℕ → Pt, C 0 = B + e + (e - d) ∧ C 1 = B + d + e + (d + e) :=
    ⟨fun i => if i = 0 then B + e + (e - d) else B + d + e + (d + e), by simp, by simp⟩
  obtain ⟨ρ, hρ0, hρ1⟩ : ∃ ρ : ℕ → ℝ, ρ 0 = ‖e - d‖ ∧ ρ 1 = ‖d + e‖ :=
    ⟨fun i => if i = 0 then ‖e - d‖ else ‖d + e‖, by simp, by simp⟩
  obtain ⟨Q, hQ0, hQ1, hQ2, hQ3⟩ : ∃ Q : ℕ → Pt, Q 0 = B ∧ Q 1 = B + e ∧ Q 2 = B + d + e ∧ Q 3 = B + d :=
    ⟨fun i => if i = 0 then B else if i = 1 then B + e else if i = 2 then B + d + e else B + d,
      by simp, by simp, by simp, by simp⟩
  refine ⟨2, le_rfl, C, ρ, Q, hQ0, hQ3, ?_, ?_, ?_⟩
  · intro i hi; interval_cases i
    · rw [hρ0]; exact norm_pos_iff.2 hn0
    · rw [hρ1]; exact norm_pos_iff.2 hn1
  · intro i hi j hj hij
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · rw [hC0, hC1]; exact fun h => hC (congrArg Prod.fst h)
    · rw [hC0, hC1]; exact fun h => hC (congrArg Prod.fst h).symm
    · exact absurd rfl hij
  · intro i hi; interval_cases i
    · simp only [zero_add, hQ0, hQ1, hQ2, hQ3, hC0, hC1, hρ0, hρ1]
      have k : B + e - (B + e + (e - d)) = -(e - d) := by abel
      refine ⟨by rw [dist_eq_norm, k, norm_neg], by rw [k, add_sub_cancel_left, inner_neg_right, h1]; linarith,
        1, one_pos, ?_⟩
      rw [k, rdir_neg', add_sub_cancel_left, r1, one_smul]; abel
    · simp only [zero_add, hQ0, hQ1, hQ2, hQ3, hC0, hC1, hρ0, hρ1]
      have k : B + d + e - (B + d + e + (d + e)) = -(d + e) := by abel
      refine ⟨by rw [dist_eq_norm, k, norm_neg], by rw [k, q1, inner_neg_right, h2]; linarith,
        1, one_pos, ?_⟩
      rw [k, rdir_neg', q1, r2, one_smul]; abel

private lemma c47_cv (B d : Pt) (hd : d ≠ 0) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (C : ℕ → Pt) (ρ : ℕ → ℝ) (Q : ℕ → Pt), Q 0 = B ∧ Q (k + 1) = B + d ∧
      (∀ i < k, 0 < ρ i) ∧ (∀ i < k, ∀ j < k, i ≠ j → (C i, ρ i) ≠ (C j, ρ j)) ∧
      ∀ i < k, dist (Q (i + 1)) (C i) = ρ i ∧ 0 < inner ℝ (Q (i + 1) - Q i) (Q (i + 1) - C i) ∧
        Q (i + 2) ∈ rray (Q (i + 1) - C i) (Q (i + 1)) (Q i) := by
  obtain ⟨e, he0, he1⟩ : ∃ e : Pt, e 0 = -(d 1) ∧ e 1 = d 0 := ⟨!₂[-(d 1), d 0], by simp, by simp⟩
  obtain ⟨hS, h1, h2, h3, h4, h5⟩ := path_inner d e hd he0 he1
  obtain ⟨r1, r2⟩ := path_rdir d e hd he0 he1
  have hn0 : e - d ≠ 0 := fun h => by rw [h, inner_zero_left] at h4; linarith
  have hn1 : d + e ≠ 0 := fun h => by rw [h, inner_zero_left] at h5; linarith
  have q1 : B + d + e - (B + e) = d := by abel
  have hC : B + e - (e - d) ≠ B + d + e - (d + e) := by
    rw [show B + e - (e - d) = B + d by abel, show B + d + e - (d + e) = B by abel]
    intro h; exact hd (by simpa using h)
  obtain ⟨C, hC0, hC1⟩ : ∃ C : ℕ → Pt, C 0 = B + e - (e - d) ∧ C 1 = B + d + e - (d + e) :=
    ⟨fun i => if i = 0 then B + e - (e - d) else B + d + e - (d + e), by simp, by simp⟩
  obtain ⟨ρ, hρ0, hρ1⟩ : ∃ ρ : ℕ → ℝ, ρ 0 = ‖e - d‖ ∧ ρ 1 = ‖d + e‖ :=
    ⟨fun i => if i = 0 then ‖e - d‖ else ‖d + e‖, by simp, by simp⟩
  obtain ⟨Q, hQ0, hQ1, hQ2, hQ3⟩ : ∃ Q : ℕ → Pt, Q 0 = B ∧ Q 1 = B + e ∧ Q 2 = B + d + e ∧ Q 3 = B + d :=
    ⟨fun i => if i = 0 then B else if i = 1 then B + e else if i = 2 then B + d + e else B + d,
      by simp, by simp, by simp, by simp⟩
  refine ⟨2, le_rfl, C, ρ, Q, hQ0, hQ3, ?_, ?_, ?_⟩
  · intro i hi; interval_cases i
    · rw [hρ0]; exact norm_pos_iff.2 hn0
    · rw [hρ1]; exact norm_pos_iff.2 hn1
  · intro i hi j hj hij
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · rw [hC0, hC1]; exact fun h => hC (congrArg Prod.fst h)
    · rw [hC0, hC1]; exact fun h => hC (congrArg Prod.fst h).symm
    · exact absurd rfl hij
  · intro i hi; interval_cases i
    · simp only [zero_add, hQ0, hQ1, hQ2, hQ3, hC0, hC1, hρ0, hρ1]
      have k : B + e - (B + e - (e - d)) = e - d := by abel
      refine ⟨by rw [dist_eq_norm, k], by rw [k, add_sub_cancel_left, h1]; exact hS, 1, one_pos, ?_⟩
      rw [k, add_sub_cancel_left, r1, one_smul]; abel
    · simp only [zero_add, hQ0, hQ1, hQ2, hQ3, hC0, hC1, hρ0, hρ1]
      have k : B + d + e - (B + d + e - (d + e)) = d + e := by abel
      refine ⟨by rw [dist_eq_norm, k], by rw [k, q1, h2]; exact hS, 1, one_pos, ?_⟩
      rw [k, q1, r2, one_smul]; abel

theorem c47_true : c47 := by
  intro A B hAB
  obtain ⟨d, rfl⟩ : ∃ d, A = B + d := ⟨A - B, by abel⟩
  have hd : d ≠ 0 := by rintro rfl; exact hAB (add_zero B)
  exact ⟨c47_cx B d hd, c47_cv B d hd⟩

/-- `euclid-catoptrica-16` (Catoptrica 16). "In plane mirrors each of the things seen is seen along the
perpendicular drawn from the thing seen." Plane mirror, eye `B` and object `A` above it, `A` seen by the ray
reflected at `Δ`, `Γ` the foot of the perpendicular from `A`: the visual ray `BΔ` produced meets the line `AΓ`. -/
def c48 : Prop :=
  ∀ (M n B A Δ Γ : Pt), n ≠ 0 → 0 < inner ℝ (B - M) n → 0 < inner ℝ (A - M) n → inner ℝ (Δ - M) n = 0 →
    A ∈ rray n Δ B → inner ℝ (Γ - M) n = 0 → (∃ a : ℝ, A - Γ = a • n) →
    ∃ s u : ℝ, Δ + s • (Δ - B) = A + u • (Γ - A)

theorem c48_true : c48 := by
  intro M n B A Δ Γ hn _ _ hΔ hA hΓ ⟨a, ha⟩
  obtain ⟨t, _, ht⟩ := img M n Δ B A hn hΔ hA
  have hN := nn_pos n hn
  have hAM : inner ℝ (A - M) n = a * inner ℝ n n := by
    rw [show A - M = (A - Γ) + (Γ - M) by abel, inner_add_left, hΓ, ha, real_inner_smul_left, add_zero]
  rw [hAM, show 2 * (a * inner ℝ n n) / inner ℝ n n = 2 * a by field_simp] at ht
  refine ⟨t, 2, ?_⟩
  rw [ht, show Γ = A - a • n by rw [← ha]; abel]
  module

/-- `euclid-catoptrica-17` (Catoptrica 17). "In convex mirrors each of the things seen is seen along the straight
line drawn from the thing seen to the centre of the sphere." Convex mirror of centre `O`, eye `B` seeing the
mirror point `Δ`, whose reflected ray reaches `A`: the visual ray `BΔ` produced meets the line `AO`. -/
def c49 : Prop :=
  ∀ (O Δ B A : Pt) (r : ℝ), 0 < r → dist Δ O = r → 0 < inner ℝ (B - Δ) (Δ - O) → A ∈ rray (Δ - O) Δ B →
    ∃ s u : ℝ, Δ + s • (Δ - B) = A + u • (O - A)

theorem c49_true : c49 := by
  intro O Δ B A r hr hΔ hB hA
  have hn : Δ - O ≠ 0 := by
    intro e; rw [sub_eq_zero] at e; rw [e, dist_self] at hΔ; linarith
  have hN := nn_pos _ hn
  obtain ⟨t, ht, rfl⟩ := hA
  set c := 2 * inner ℝ (Δ - B) (Δ - O) / inner ℝ (Δ - O) (Δ - O) with hc
  have hdn : inner ℝ (Δ - B) (Δ - O) < 0 := by
    rw [show Δ - B = -(B - Δ) by abel, inner_neg_left]; linarith
  have hc0 : c < 0 := div_neg_of_neg_of_pos (by linarith) hN
  have hk : 0 < 1 - t * c := by nlinarith
  refine ⟨t / (1 - t * c), -(t * c) / (1 - t * c), ?_⟩
  apply smul_right_injective Pt hk.ne'
  simp only [smul_add, smul_smul]
  rw [show (1 - t * c) * (t / (1 - t * c)) = t by field_simp,
    show (1 - t * c) * (-(t * c) / (1 - t * c)) = -(t * c) by field_simp]
  unfold rdir
  rw [← hc]
  module

/-- `euclid-catoptrica-18` (Catoptrica 18). "In concave mirrors each of the things seen is seen along the straight
line drawn from the thing seen to the centre of the sphere." Concave mirror of centre `O`, the visual ray from `B`
reaching the concave side at `Δ` and reflected to `A` (`A ≠ O`): the visual ray `BΔ` produced meets the line
`AO`. -/
def c50 : Prop :=
  ∀ (O Δ B A : Pt) (r : ℝ), 0 < r → dist Δ O = r → 0 < inner ℝ (Δ - B) (Δ - O) → A ∈ rray (Δ - O) Δ B →
    A ≠ O → ∃ s u : ℝ, Δ + s • (Δ - B) = A + u • (O - A)

theorem c50_false : ¬ c50 := by
  intro h
  obtain ⟨s, u, e⟩ := h 0 !₂[1, 0] !₂[3 / 5, -3 / 10] !₂[1 / 2, 3 / 8] 1 one_pos
    (by rw [hd]; norm_num) (by rw [inner_c]; simp; norm_num)
    (by refine ⟨5 / 4, by norm_num, ?_⟩; unfold rdir; rw [inner_c, inner_c]; ext i; fin_cases i <;> simp <;>
          norm_num)
    (by intro e; have := congrArg (· 0) e; norm_num at this)
  have e0 := congrArg (· 0) e
  have e1 := congrArg (· 1) e
  simp at e0 e1
  norm_num at e0 e1
  linarith

end OldestOpen.Listed.r3u47
