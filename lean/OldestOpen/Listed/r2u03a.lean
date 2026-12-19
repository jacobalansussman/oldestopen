import Mathlib
import OldestOpen.Euclid.BookI

/-!
Euclid, *Data* 32–56 (Menge 1896).

Conventions.
* "Given" (Data defs. 1–4) is read as "determined": a claim "if such-and-such is given, then X is given" says that
  any two configurations which agree in what is given agree in X. Given in position: the same line or point.
  Given in magnitude: the same length (area, angle). Given ratio: the same ratio. Given in form (def. 3): the angles
  are each the same and the ratios of the sides to one another are the same.
* A straight line given in position is `line[ℝ, a₁, a₂]` with `a₁ ≠ a₂`; two parallels are distinct and `∥`.
* The angles a drawn line (direction `u`) makes with a line of direction `d` are the pair `{∠(u,d), ∠(u,-d)}`
  (the angle and its supplement); "given angles" means this pair is the same.
* "Cut" means at a point strictly between the ends (`Sbtw`); a line "added" to a segment prolongs it beyond the
  given point (Data 36, as in Euclid's proof) or beyond one of the parallels (Data 38; the two parallels play the
  same part).
* Triangles are affinely independent triples; "given in form" for a triangle `ABC` is `SameFormTri`, with the vertex
  correspondence `A ↔ A'`, `B ↔ B'`, `C ↔ C'`.
* A rectilinear figure is a strictly convex polygon `P : Fin (n+3) → Pt` (consecutive vertices distinct, every
  other vertex strictly on one side of each side line); side `i` joins `P i` to `P (i+1)`, its angle at `i` is
  `∠ (P (i-1)) (P i) (P (i+1))`, and its region is the convex hull of its vertices. "Described on" a line means its
  side 0 is that line. Area is Lebesgue measure (`OldestOpen.Euclid.area`).
-/

open EuclideanGeometry Real AffineSubspace Affine
open OldestOpen.Euclid
open OldestOpen.Euclid.BookI.Prop43to46Aux

namespace OldestOpen.Listed.r2u03

/-- The two angles (an angle and its supplement) that a line of direction `u` makes with a line of direction `d`. -/
noncomputable def lineAngles (u d : Pt) : Set ℝ :=
  {InnerProductGeometry.angle u d, InnerProductGeometry.angle u (-d)}

/-- Triangles `ABC` and `A'B'C'` are the same in form (Data def. 3): their angles are each equal and the ratios of
their sides to one another are equal. -/
def SameFormTri (A B C A' B' C' : Pt) : Prop :=
  ∠ B A C = ∠ B' A' C' ∧ ∠ A B C = ∠ A' B' C' ∧ ∠ B C A = ∠ B' C' A' ∧
  dist A B / dist B C = dist A' B' / dist B' C' ∧ dist B C / dist C A = dist B' C' / dist C' A' ∧
  dist C A / dist A B = dist C' A' / dist A' B'

/-- Side `i` of a polygon. -/
noncomputable def side {n : ℕ} (P : Fin (n + 3) → Pt) (i : Fin (n + 3)) : ℝ := dist (P i) (P (i + 1))

/-- The angle of a polygon at vertex `i`. -/
noncomputable def vAngle {n : ℕ} (P : Fin (n + 3) → Pt) (i : Fin (n + 3)) : ℝ := ∠ (P (i - 1)) (P i) (P (i + 1))

/-- A strictly convex polygon (a rectilinear figure). -/
def ConvexPolygon {n : ℕ} (P : Fin (n + 3) → Pt) : Prop :=
  ∀ i, P i ≠ P (i + 1) ∧ ∀ j k, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P k)

/-- Two polygons are the same in form (Data def. 3): angles each equal, ratios of the sides to one another equal. -/
def SameForm {n : ℕ} (P Q : Fin (n + 3) → Pt) : Prop :=
  (∀ i, vAngle P i = vAngle Q i) ∧ ∀ i j, side P i / side P j = side Q i / side Q j

/-- The region of a (convex) polygon. -/
def region {n : ℕ} (P : Fin (n + 3) → Pt) : Set Pt := convexHull ℝ (Set.range P)

/-! ### Helpers -/

private lemma sin_of_pair {x y : ℝ} (h : ({x, π - x} : Set ℝ) = {y, π - y}) : sin x = sin y := by
  have hx : x ∈ ({y, π - y} : Set ℝ) := h ▸ Set.mem_insert x _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hx | hx
  · rw [hx]
  · rw [hx, Real.sin_pi_sub]

private lemma pair_of_sin {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ π) (hy0 : 0 ≤ y) (hy1 : y ≤ π)
    (h : sin x = sin y) : ({x, π - x} : Set ℝ) = {y, π - y} := by
  have hc : cos x ^ 2 = cos y ^ 2 := by rw [cos_sq', cos_sq', h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc with h1 | h1
  · rw [injOn_cos ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ h1]
  · have : x = π - y :=
      injOn_cos ⟨hx0, hx1⟩ ⟨by linarith, by linarith⟩ (by rw [h1, Real.cos_pi_sub])
    rw [this, sub_sub_cancel, Set.pair_comm]

private lemma lineAngles_eq (u d : Pt) :
    lineAngles u d = {InnerProductGeometry.angle u d, π - InnerProductGeometry.angle u d} := by
  rw [lineAngles, InnerProductGeometry.angle_neg_right]

private lemma not_mem_of_par {a₁ a₂ b₁ b₂ : Pt} (hpar : line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂])
    (hne : line[ℝ, a₁, a₂] ≠ line[ℝ, b₁, b₂]) : b₁ ∉ line[ℝ, a₁, a₂] := fun h =>
  hne (AffineSubspace.ext_of_direction_eq hpar.direction_eq ⟨b₁, h, left_mem_affineSpan_pair ℝ b₁ b₂⟩)

/-- Across parallels, `‖Q - P‖ ‖d‖ sin∠(Q - P, d)` is the constant `|det2 d (b₁ - a₁)|`. -/
private lemma cross_const {a₁ a₂ b₁ b₂ P Q : Pt} (hpar : line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂])
    (hP : P ∈ line[ℝ, a₁, a₂]) (hQ : Q ∈ line[ℝ, b₁, b₂]) :
    ‖Q - P‖ * ‖a₂ - a₁‖ * sin (InnerProductGeometry.angle (Q - P) (a₂ - a₁)) =
      |det2 (a₂ - a₁) (b₁ - a₁)| := by
  rw [norm_mul_sin]
  have hp := par_det hpar
  obtain ⟨r, rfl⟩ := mem_line_iff.1 hP
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hQ
  rw [← abs_neg]
  congr 1
  simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hp ⊢
  linear_combination t * hp

private lemma sbtw_param {E X P : Pt} (h : Sbtw ℝ E X P) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ X = E + k • (P - E) := by
  obtain ⟨⟨k, ⟨hk0, hk1⟩, hkX⟩, hXE, hXP⟩ := h
  subst hkX
  refine ⟨k, lt_of_le_of_ne hk0 ?_, lt_of_le_of_ne hk1 ?_, ?_⟩
  · rintro rfl; exact hXE (AffineMap.lineMap_apply_zero _ _)
  · rintro rfl; exact hXP (AffineMap.lineMap_apply_one _ _)
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

private lemma dist_p1 (E P : Pt) {k : ℝ} (hk : 0 ≤ k) : dist E (E + k • (P - E)) = k * dist E P := by
  rw [dist_eq_norm, dist_eq_norm, show E - (E + k • (P - E)) = k • (E - P) by module, norm_smul,
    Real.norm_of_nonneg hk]

private lemma dist_p2 (E P : Pt) {k : ℝ} (hk : k ≤ 1) :
    dist (E + k • (P - E)) P = (1 - k) * dist E P := by
  rw [dist_eq_norm, dist_eq_norm, show E + k • (P - E) - P = (1 - k) • (E - P) by module, norm_smul,
    Real.norm_of_nonneg (by linarith)]

private lemma mk'_eq_of {X X' : Pt} {D : Submodule ℝ Pt} (h : X' - X ∈ D) :
    AffineSubspace.mk' X D = AffineSubspace.mk' X' D := by
  apply AffineSubspace.ext_of_direction_eq (by simp [AffineSubspace.direction_mk'])
  exact ⟨X', AffineSubspace.mem_mk'.2 h, AffineSubspace.self_mem_mk' _ _⟩

private lemma ratio_k {k k' : ℝ} (hk : k < 1) (hk' : k' < 1) (h : k / (1 - k) = k' / (1 - k')) : k = k' := by
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  linear_combination h

private lemma tri_ne {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  rw [affInd_iff] at h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> simp [det2] <;> ring

private lemma ncol {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    ¬ Collinear ℝ {A, B, C} ∧ ¬ Collinear ℝ {B, A, C} ∧ ¬ Collinear ℝ {B, C, A} ∧
      ¬ Collinear ℝ {C, A, B} := by
  have h0 := affineIndependent_iff_not_collinear_set.1 h
  have e1 : ({B, A, C} : Set Pt) = {A, B, C} := Set.insert_comm _ _ _
  have e2 : ({B, C, A} : Set Pt) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have e3 : ({C, A, B} : Set Pt) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨h0, by rw [e1]; exact h0, by rw [e2]; exact h0, by rw [e3]; exact h0⟩

private lemma ang_scaled {p1 p2 p3 q1 q2 q3 : Pt} {l : ℝ} (hl : 0 < l) (h12 : p1 ≠ p2) (h32 : p3 ≠ p2)
    (e1 : dist q1 q2 = l * dist p1 p2) (e2 : dist q3 q2 = l * dist p3 p2)
    (e3 : dist q1 q3 = l * dist p1 p3) : ∠ p1 p2 p3 = ∠ q1 q2 q3 := by
  have L := law_cos p1 p2 p3
  have L' := law_cos q1 q2 q3
  rw [e1, e2, e3] at L'
  have h1 : 0 < dist p1 p2 := dist_pos.2 h12
  have h2 : 0 < dist p3 p2 := dist_pos.2 h32
  have hc : cos (∠ p1 p2 p3) = cos (∠ q1 q2 q3) := by
    have : (2 * l ^ 2 * dist p1 p2 * dist p3 p2) * (cos (∠ p1 p2 p3) - cos (∠ q1 q2 q3)) = 0 := by
      linear_combination l ^ 2 * L - L'
    rcases mul_eq_zero.1 this with h | h
    · exfalso; have : 0 < 2 * l ^ 2 * dist p1 p2 * dist p3 p2 := by positivity
      linarith
    · linarith
  exact injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩ hc

private lemma sf_of_scaled {A B C A' B' C' : Pt} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) {l : ℝ}
    (hl : 0 < l) (h1 : dist A' B' = l * dist A B) (h2 : dist B' C' = l * dist B C)
    (h3 : dist C' A' = l * dist C A) : SameFormTri A B C A' B' C' := by
  refine ⟨ang_scaled hl hAB.symm hCA (by rw [dist_comm B' A', dist_comm B A]; exact h1) h3 h2,
    ang_scaled hl hAB hBC.symm h1 (by rw [dist_comm C' B', dist_comm C B]; exact h2)
      (by rw [dist_comm A' C', dist_comm A C]; exact h3),
    ang_scaled hl hBC hCA.symm h2 (by rw [dist_comm A' C', dist_comm A C]; exact h3)
      (by rw [dist_comm B' A', dist_comm B A]; exact h1), ?_, ?_, ?_⟩
  · rw [h1, h2, mul_div_mul_left _ _ hl.ne']
  · rw [h2, h3, mul_div_mul_left _ _ hl.ne']
  · rw [h3, h1, mul_div_mul_left _ _ hl.ne']

private lemma ratio_of_sine {c a c' a' s t : ℝ} (hs : s ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0)
    (e1 : s * c = t * a) (e2 : s * c' = t * a') : c / a = c' / a' := by
  rw [div_eq_div_iff ha ha']
  apply mul_left_cancel₀ hs
  linear_combination a' * e1 - a * e2

private lemma sin_pos_of {p1 p2 p3 : Pt} (h : ¬ Collinear ℝ {p1, p2, p3}) : 0 < sin (∠ p1 p2 p3) :=
  sin_pos_of_pos_of_lt_pi (angle_pos_of_not_collinear h) (angle_lt_pi_of_not_collinear h)

private lemma area_sin {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) :
    area (convexHull ℝ {A, B, C}) = dist A B * dist A C * sin (∠ B A C) / 2 := by
  rw [area_tri h, ← norm_mul_sin, dist_comm A B, dist_comm A C, dist_eq_norm, dist_eq_norm]
  rfl

private lemma area_scale {A B C A' B' C' : Pt} (h : AffineIndependent ℝ ![A, B, C])
    (h' : AffineIndependent ℝ ![A', B', C']) (hs : SameFormTri A B C A' B' C') :
    area (convexHull ℝ {A', B', C'}) = (dist A' B' / dist A B) ^ 2 * area (convexHull ℝ {A, B, C}) := by
  obtain ⟨hA, -, -, -, -, h6⟩ := hs
  obtain ⟨hAB, -, hCA⟩ := tri_ne h
  have d1 := dist_pos.2 hAB
  have d2 := dist_pos.2 hCA
  rw [area_sin h, area_sin h', ← hA]
  have : dist A' C' = dist A' B' / dist A B * dist A C := by
    rw [div_eq_div_iff d1.ne' (dist_pos.2 (tri_ne h').1).ne'] at h6
    rw [dist_comm A' C', dist_comm A C]
    field_simp
    linear_combination -h6
  rw [this]; field_simp

/-! ### Data 32–38: lines across parallels -/

/-- euclid-data-prop32 (Data 32). "If a straight line is drawn across parallel straight lines given in position,
making given angles, the drawn line is given in magnitude." -/
def c01 : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Pt, a₁ ≠ a₂ → b₁ ≠ b₂ → line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂] →
    line[ℝ, a₁, a₂] ≠ line[ℝ, b₁, b₂] →
    ∀ P Q P' Q' : Pt, P ∈ line[ℝ, a₁, a₂] → Q ∈ line[ℝ, b₁, b₂] → P' ∈ line[ℝ, a₁, a₂] →
      Q' ∈ line[ℝ, b₁, b₂] → lineAngles (Q - P) (a₂ - a₁) = lineAngles (Q' - P') (a₂ - a₁) →
      dist P Q = dist P' Q'

theorem c01_true : c01 := by
  intro a₁ a₂ b₁ b₂ ha _ hpar hne P Q P' Q' hP hQ hP' hQ' hang
  have hK : det2 (a₂ - a₁) (b₁ - a₁) ≠ 0 := fun h => not_mem_of_par hpar hne ((mem_line_det ha).2 h)
  have k1 := cross_const hpar hP hQ
  have k2 := cross_const hpar hP' hQ'
  rw [lineAngles_eq, lineAngles_eq] at hang
  rw [← sin_of_pair hang] at k2
  have hpos : 0 < |det2 (a₂ - a₁) (b₁ - a₁)| := abs_pos.2 hK
  have hnz : ‖a₂ - a₁‖ * sin (InnerProductGeometry.angle (Q - P) (a₂ - a₁)) ≠ 0 := by
    intro h0; rw [mul_assoc, h0, mul_zero] at k1; linarith
  rw [mul_assoc] at k1 k2
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
  exact mul_right_cancel₀ hnz (k1.trans k2.symm)

/-- euclid-data-prop33 (Data 33). "If a straight line given in magnitude is drawn across parallel straight lines
given in position, it will make given angles." -/
def c02 : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Pt, a₁ ≠ a₂ → b₁ ≠ b₂ → line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂] →
    line[ℝ, a₁, a₂] ≠ line[ℝ, b₁, b₂] →
    ∀ P Q P' Q' : Pt, P ∈ line[ℝ, a₁, a₂] → Q ∈ line[ℝ, b₁, b₂] → P' ∈ line[ℝ, a₁, a₂] →
      Q' ∈ line[ℝ, b₁, b₂] → dist P Q = dist P' Q' →
      lineAngles (Q - P) (a₂ - a₁) = lineAngles (Q' - P') (a₂ - a₁)

theorem c02_true : c02 := by
  intro a₁ a₂ b₁ b₂ ha _ hpar hne P Q P' Q' hP hQ hP' hQ' hd
  have hK : det2 (a₂ - a₁) (b₁ - a₁) ≠ 0 := fun h => not_mem_of_par hpar hne ((mem_line_det ha).2 h)
  have k1 := cross_const hpar hP hQ
  have k2 := cross_const hpar hP' hQ'
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at hd
  rw [hd] at k1
  have hpos : 0 < |det2 (a₂ - a₁) (b₁ - a₁)| := abs_pos.2 hK
  have hnz : ‖Q' - P'‖ * ‖a₂ - a₁‖ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at k1; linarith
  have hs := mul_left_cancel₀ hnz (k1.trans k2.symm)
  rw [lineAngles_eq, lineAngles_eq]
  exact pair_of_sin (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
    (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _) hs

private lemma ratio_formula {a₁ a₂ b₁ b₂ E P Q : Pt} (ha : a₁ ≠ a₂) (hpar : line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂])
    (hne : line[ℝ, a₁, a₂] ≠ line[ℝ, b₁, b₂]) (hE : E ∉ line[ℝ, a₁, a₂])
    (hP : P ∈ line[ℝ, a₁, a₂]) (hQ : Q ∈ line[ℝ, b₁, b₂]) (hc : Collinear ℝ {E, P, Q}) :
    dist E P / dist P Q = |det2 (a₂ - a₁) (E - a₁)| / |det2 (a₂ - a₁) (b₁ - a₁)| := by
  have hEP : E ≠ P := fun h => hE (h ▸ hP)
  have hQ2 : Q ∈ line[ℝ, E, P] := hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hEP
  obtain ⟨s, rfl⟩ := mem_line_iff.1 hQ2
  have hD1 : det2 (a₂ - a₁) (E - a₁) ≠ 0 := fun h => hE ((mem_line_det ha).2 h)
  have hP0 : det2 (a₂ - a₁) (P - a₁) = 0 := (mem_line_det ha).1 hP
  have hp := par_det hpar
  obtain ⟨t, ht⟩ := mem_line_iff.1 hQ
  have key : s * det2 (a₂ - a₁) (E - a₁) = det2 (a₂ - a₁) (E - a₁) - det2 (a₂ - a₁) (b₁ - a₁) := by
    have e := congrArg (fun v => det2 (a₂ - a₁) (v - a₁)) ht
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e hp hP0 ⊢
    linear_combination -e - t * hp + s * hP0
  have hnP : ‖P - E‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hEP.symm)
  rw [dist_eq_norm, dist_eq_norm, show P - (E + s • (P - E)) = (1 - s) • (P - E) by module, norm_smul,
    norm_sub_rev E P, Real.norm_eq_abs]
  have h1s : (1 - s) * det2 (a₂ - a₁) (E - a₁) = det2 (a₂ - a₁) (b₁ - a₁) := by linear_combination -key
  rw [← h1s, abs_mul, mul_comm |1 - s|, div_mul_eq_div_div, div_self hnP, one_div, mul_comm, ← div_div,
    div_self (abs_ne_zero.2 hD1), one_div]

/-- euclid-data-prop34 (Data 34). "If a straight line is drawn from a given point across parallel straight lines
given in position, it will be cut in a given ratio." (The line `EZH` from the given point `E`; the ratio `EZ : ZH`.) -/
def c03 : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Pt, a₁ ≠ a₂ → b₁ ≠ b₂ → line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂] →
    line[ℝ, a₁, a₂] ≠ line[ℝ, b₁, b₂] → ∀ E : Pt, E ∉ line[ℝ, a₁, a₂] → E ∉ line[ℝ, b₁, b₂] →
    ∀ P Q P' Q' : Pt, P ∈ line[ℝ, a₁, a₂] → Q ∈ line[ℝ, b₁, b₂] → Collinear ℝ {E, P, Q} →
      P' ∈ line[ℝ, a₁, a₂] → Q' ∈ line[ℝ, b₁, b₂] → Collinear ℝ {E, P', Q'} →
      dist E P / dist P Q = dist E P' / dist P' Q'

theorem c03_true : c03 := by
  intro a₁ a₂ b₁ b₂ ha _ hpar hne E hE _ P Q P' Q' hP hQ hc hP' hQ' hc'
  rw [ratio_formula ha hpar hne hE hP hQ hc, ratio_formula ha hpar hne hE hP' hQ' hc']

/-- euclid-data-prop35 (Data 35). "If from a given point a straight line is drawn to a straight line given in
position and is cut in a given ratio, and through the point of section a straight line is drawn parallel to the
line given in position, the drawn line is given in position." -/
def c04 : Prop :=
  ∀ a₁ a₂ E : Pt, a₁ ≠ a₂ → E ∉ line[ℝ, a₁, a₂] →
    ∀ P X P' X' : Pt, P ∈ line[ℝ, a₁, a₂] → P' ∈ line[ℝ, a₁, a₂] → Sbtw ℝ E X P → Sbtw ℝ E X' P' →
      dist E X / dist X P = dist E X' / dist X' P' →
      AffineSubspace.mk' X (line[ℝ, a₁, a₂]).direction = AffineSubspace.mk' X' (line[ℝ, a₁, a₂]).direction

theorem c04_true : c04 := by
  intro a₁ a₂ E _ hE P X P' X' hP hP' hS hS' hr
  obtain ⟨k, hk0, hk1, rfl⟩ := sbtw_param hS
  obtain ⟨k', hk0', hk1', rfl⟩ := sbtw_param hS'
  have hEP : dist E P ≠ 0 := dist_ne_zero.2 (fun h => hE (h ▸ hP))
  have hEP' : dist E P' ≠ 0 := dist_ne_zero.2 (fun h => hE (h ▸ hP'))
  rw [dist_p1 _ _ hk0.le, dist_p2 _ _ hk1.le, dist_p1 _ _ hk0'.le, dist_p2 _ _ hk1'.le,
    mul_div_mul_right _ _ hEP, mul_div_mul_right _ _ hEP'] at hr
  obtain rfl := ratio_k hk1 hk1' hr
  apply mk'_eq_of
  rw [show E + k • (P' - E) - (E + k • (P - E)) = k • (P' - P) by module]
  exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hP' hP)

/-- euclid-data-prop36 (Data 36). "If from a given point a straight line is drawn to a straight line given in
position, and a straight line having a given ratio to it is added to it, and through the end of the added line a
straight line is drawn parallel to the line given in position, the drawn line is given in position." The added line
`AE` is attached at the given point `A` (prolonging `PA` beyond `A`), as in Euclid's own proof (`ΑΕ` added to `ΑΔ`). -/
def c05 : Prop :=
  ∀ a₁ a₂ A : Pt, a₁ ≠ a₂ → A ∉ line[ℝ, a₁, a₂] →
    ∀ P E P' E' : Pt, P ∈ line[ℝ, a₁, a₂] → P' ∈ line[ℝ, a₁, a₂] → Sbtw ℝ E A P → Sbtw ℝ E' A P' →
      dist A E / dist A P = dist A E' / dist A P' →
      AffineSubspace.mk' E (line[ℝ, a₁, a₂]).direction = AffineSubspace.mk' E' (line[ℝ, a₁, a₂]).direction

theorem c05_true : c05 := by
  intro a₁ a₂ A _ _ P E P' E' hP hP' hS hS' hr
  obtain ⟨k, hk0, hk1, hAk⟩ := sbtw_param hS.symm
  obtain ⟨k', hk0', hk1', hAk'⟩ := sbtw_param hS'.symm
  have hPE : dist P E ≠ 0 := dist_ne_zero.2 hS.symm.left_ne_right
  have hPE' : dist P' E' ≠ 0 := dist_ne_zero.2 hS'.symm.left_ne_right
  have d1 : dist A E / dist A P = (1 - k) / k := by
    rw [hAk, dist_p2 _ _ hk1.le, dist_comm (P + k • (E - P)) P, dist_p1 _ _ hk0.le, mul_div_mul_right _ _ hPE]
  have d2 : dist A E' / dist A P' = (1 - k') / k' := by
    rw [hAk', dist_p2 _ _ hk1'.le, dist_comm (P' + k' • (E' - P')) P', dist_p1 _ _ hk0'.le,
      mul_div_mul_right _ _ hPE']
  rw [d1, d2, div_eq_div_iff hk0.ne' hk0'.ne'] at hr
  have hkk : k = k' := by linear_combination -hr
  subst hkk
  apply mk'_eq_of
  have key : k • (E' - E) = (k - 1) • (P' - P) := by
    rw [show k • (E' - E) = (P' + k • (E' - P')) - (P + k • (E - P)) + (k - 1) • (P' - P) by module,
      ← hAk, ← hAk', sub_self, zero_add]
  rw [show E' - E = k⁻¹ • (k • (E' - E)) by rw [smul_smul, inv_mul_cancel₀ hk0.ne', one_smul], key, smul_smul]
  exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hP' hP)

/-- euclid-data-prop37 (Data 37). "If a straight line is drawn across parallel straight lines given in position
and is cut in a given ratio, and through the point of section a straight line is drawn parallel to the lines given
in position, the drawn line is given in position." -/
def c06 : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Pt, a₁ ≠ a₂ → b₁ ≠ b₂ → line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂] →
    line[ℝ, a₁, a₂] ≠ line[ℝ, b₁, b₂] →
    ∀ P Q X P' Q' X' : Pt, P ∈ line[ℝ, a₁, a₂] → Q ∈ line[ℝ, b₁, b₂] → Sbtw ℝ P X Q →
      P' ∈ line[ℝ, a₁, a₂] → Q' ∈ line[ℝ, b₁, b₂] → Sbtw ℝ P' X' Q' →
      dist P X / dist X Q = dist P' X' / dist X' Q' →
      AffineSubspace.mk' X (line[ℝ, a₁, a₂]).direction = AffineSubspace.mk' X' (line[ℝ, a₁, a₂]).direction

theorem c06_true : c06 := by
  intro a₁ a₂ b₁ b₂ _ _ hpar _ P Q X P' Q' X' hP hQ hS hP' hQ' hS' hr
  have hPQ : dist P Q ≠ 0 := dist_ne_zero.2 hS.left_ne_right
  have hPQ' : dist P' Q' ≠ 0 := dist_ne_zero.2 hS'.left_ne_right
  obtain ⟨k, hk0, hk1, rfl⟩ := sbtw_param hS
  obtain ⟨k', hk0', hk1', rfl⟩ := sbtw_param hS'
  rw [dist_p1 _ _ hk0.le, dist_p2 _ _ hk1.le, dist_p1 _ _ hk0'.le, dist_p2 _ _ hk1'.le,
    mul_div_mul_right _ _ hPQ, mul_div_mul_right _ _ hPQ'] at hr
  obtain rfl := ratio_k hk1 hk1' hr
  apply mk'_eq_of
  rw [show P' + k • (Q' - P') - (P + k • (Q - P)) = k • (Q' - Q) + (1 - k) • (P' - P) by module]
  have hQQ : Q' - Q ∈ (line[ℝ, a₁, a₂]).direction := by
    rw [hpar.direction_eq]; exact AffineSubspace.vsub_mem_direction hQ' hQ
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hQQ)
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hP' hP))

/-- euclid-data-prop38 (Data 38). "If a straight line is drawn across parallel straight lines given in position,
and a straight line having a given ratio to it is added to it, and through the end a parallel straight line is drawn
to the lines given in position, the drawn line is given in position." (Menge, after the editors, wants "of the
added line" after "the end"; the written words say only "the end", which is the end of the added line.) -/
def c07 : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Pt, a₁ ≠ a₂ → b₁ ≠ b₂ → line[ℝ, a₁, a₂] ∥ line[ℝ, b₁, b₂] →
    line[ℝ, a₁, a₂] ≠ line[ℝ, b₁, b₂] →
    ∀ P Q X P' Q' X' : Pt, P ∈ line[ℝ, a₁, a₂] → Q ∈ line[ℝ, b₁, b₂] → Sbtw ℝ P Q X →
      P' ∈ line[ℝ, a₁, a₂] → Q' ∈ line[ℝ, b₁, b₂] → Sbtw ℝ P' Q' X' →
      dist Q X / dist P Q = dist Q' X' / dist P' Q' →
      AffineSubspace.mk' X (line[ℝ, a₁, a₂]).direction = AffineSubspace.mk' X' (line[ℝ, a₁, a₂]).direction

theorem c07_true : c07 := by
  intro a₁ a₂ b₁ b₂ _ _ hpar _ P Q X P' Q' X' hP hQ hS hP' hQ' hS' hr
  have hPX : dist P X ≠ 0 := dist_ne_zero.2 hS.left_ne_right
  have hPX' : dist P' X' ≠ 0 := dist_ne_zero.2 hS'.left_ne_right
  obtain ⟨k, hk0, hk1, rfl⟩ := sbtw_param hS
  obtain ⟨k', hk0', hk1', rfl⟩ := sbtw_param hS'
  rw [dist_p1 _ _ hk0.le, dist_p2 _ _ hk1.le, dist_p1 _ _ hk0'.le, dist_p2 _ _ hk1'.le,
    mul_div_mul_right _ _ hPX, mul_div_mul_right _ _ hPX'] at hr
  have hkk : k = k' := by
    rw [div_eq_div_iff hk0.ne' hk0'.ne'] at hr; linear_combination -hr
  subst hkk
  apply mk'_eq_of
  have hQQ : (P' + k • (X' - P')) - (P + k • (X - P)) ∈ (line[ℝ, a₁, a₂]).direction := by
    rw [hpar.direction_eq]; exact AffineSubspace.vsub_mem_direction hQ' hQ
  have hPP : P' - P ∈ (line[ℝ, a₁, a₂]).direction := AffineSubspace.vsub_mem_direction hP' hP
  rw [show X' - X = (P' - P) + k⁻¹ • (((P' + k • (X' - P')) - (P + k • (X - P))) - (P' - P)) by
    rw [show (P' + k • (X' - P')) - (P + k • (X - P)) - (P' - P) = k • ((X' - X) - (P' - P)) by module,
      smul_smul, inv_mul_cancel₀ hk0.ne', one_smul]; abel]
  exact Submodule.add_mem _ hPP (Submodule.smul_mem _ _ (Submodule.sub_mem _ hQQ hPP))

/-! ### Data 39–46: triangles given in form -/

/-- euclid-data-prop39 (Data 39). "If each of the sides of a triangle is given in magnitude, the triangle is given
in form." -/
def c08 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    dist A B = dist A' B' → dist B C = dist B' C' → dist C A = dist C' A' → SameFormTri A B C A' B' C'

theorem c08_true : c08 := by
  intro A B C A' B' C' h _ e1 e2 e3
  obtain ⟨hAB, hBC, hCA⟩ := tri_ne h
  exact sf_of_scaled hAB hBC hCA one_pos (by rw [e1, one_mul]) (by rw [e2, one_mul]) (by rw [e3, one_mul])

/-- euclid-data-prop40 (Data 40). "If each of the angles of a triangle is given in magnitude, the triangle is given
in form." -/
def c09 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    ∠ B A C = ∠ B' A' C' → ∠ A B C = ∠ A' B' C' → ∠ B C A = ∠ B' C' A' → SameFormTri A B C A' B' C'

theorem c09_true : c09 := by
  intro A B C A' B' C' h h' e1 e2 e3
  obtain ⟨hAB, hBC, hCA⟩ := tri_ne h
  obtain ⟨hAB', hBC', hCA'⟩ := tri_ne h'
  obtain ⟨n1, n2, n3, n4⟩ := ncol h
  have sA := sin_pos_of n2
  have sB := sin_pos_of n1
  have sC := sin_pos_of n3
  have s1 := sin_angle_mul_dist_eq_sin_angle_mul_dist A B C
  have s2 := sin_angle_mul_dist_eq_sin_angle_mul_dist B C A
  have s3 := sin_angle_mul_dist_eq_sin_angle_mul_dist C A B
  have s1' := sin_angle_mul_dist_eq_sin_angle_mul_dist A' B' C'
  have s2' := sin_angle_mul_dist_eq_sin_angle_mul_dist B' C' A'
  have s3' := sin_angle_mul_dist_eq_sin_angle_mul_dist C' A' B'
  rw [angle_comm C A B] at s1 s3
  simp only [angle_comm C' A' B', ← e1, ← e2, ← e3] at s1' s2' s3'
  refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
  · exact ratio_of_sine sA.ne' (dist_ne_zero.2 hBC) (dist_ne_zero.2 hBC') s3 s3'
  · exact ratio_of_sine sB.ne' (dist_ne_zero.2 hCA) (dist_ne_zero.2 hCA') s1 s1'
  · exact ratio_of_sine sC.ne' (dist_ne_zero.2 hAB) (dist_ne_zero.2 hAB') s2 s2'

/-- euclid-data-prop41 (Data 41). "If a triangle has one angle given, and the sides about the given angle have a
given ratio to one another, the triangle is given in form." -/
def c10 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    ∠ B A C = ∠ B' A' C' → dist A B / dist A C = dist A' B' / dist A' C' → SameFormTri A B C A' B' C'

theorem c10_true : c10 := by
  intro A B C A' B' C' h h' ha hr
  obtain ⟨hAB, hBC, hCA⟩ := tri_ne h
  obtain ⟨hAB', hBC', hCA'⟩ := tri_ne h'
  have d1 := dist_pos.2 hAB
  have d1' := dist_pos.2 hAB'
  have d3 := dist_pos.2 hCA.symm
  have d3' := dist_pos.2 hCA'.symm
  have hl : 0 < dist A' B' / dist A B := div_pos d1' d1
  have h1 : dist A' B' = dist A' B' / dist A B * dist A B := by field_simp
  have h3 : dist A' C' = dist A' B' / dist A B * dist A C := by
    rw [div_eq_div_iff d3.ne' d3'.ne'] at hr
    field_simp
    linear_combination hr
  have h2 := dist_mul_of_eq_angle_of_dist_mul B A C B' A' C' _ ha.symm
    (by rw [dist_comm B' A', dist_comm B A]; exact h1) (by rw [dist_comm C' A', dist_comm C A]; exact h3)
  exact sf_of_scaled hAB hBC hCA hl h1 h2 (by rw [dist_comm C' A', dist_comm C A]; exact h3)

/-- euclid-data-prop42 (Data 42). "If the sides of a triangle have a given ratio to one another, the triangle is
given in form." -/
def c11 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    dist A B / dist B C = dist A' B' / dist B' C' → dist B C / dist C A = dist B' C' / dist C' A' →
    dist C A / dist A B = dist C' A' / dist A' B' → SameFormTri A B C A' B' C'

theorem c11_true : c11 := by
  intro A B C A' B' C' h h' r1 _ r3
  obtain ⟨hAB, hBC, hCA⟩ := tri_ne h
  obtain ⟨hAB', hBC', hCA'⟩ := tri_ne h'
  have d1 := dist_pos.2 hAB
  have d1' := dist_pos.2 hAB'
  have d2 := dist_pos.2 hBC
  have d2' := dist_pos.2 hBC'
  have hl : 0 < dist A' B' / dist A B := div_pos d1' d1
  refine sf_of_scaled hAB hBC hCA hl (by field_simp) ?_ ?_
  · rw [div_eq_div_iff d2.ne' d2'.ne'] at r1
    field_simp
    linear_combination r1
  · rw [div_eq_div_iff d1.ne' d1'.ne'] at r3
    field_simp
    linear_combination -r3

/-- euclid-data-prop43 (Data 43). "If in a right-angled triangle the sides about one of the acute angles have a
given ratio to one another, the triangle is given in form." (Right angle at `A`, acute angle at `B`.) -/
def c12 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    ∠ B A C = π / 2 → ∠ B' A' C' = π / 2 →
    dist B A / dist B C = dist B' A' / dist B' C' → SameFormTri A B C A' B' C'

theorem c12_true : c12 := by
  intro A B C A' B' C' h h' hr hr' hq
  obtain ⟨hAB, hBC, hCA⟩ := tri_ne h
  obtain ⟨hAB', hBC', hCA'⟩ := tri_ne h'
  have d2 := dist_pos.2 hBC
  have d2' := dist_pos.2 hBC'
  have hl : 0 < dist B' C' / dist B C := div_pos d2' d2
  have h2 : dist B' C' = dist B' C' / dist B C * dist B C := by field_simp
  have hBA : dist B' A' = dist B' C' / dist B C * dist B A := by
    rw [div_eq_div_iff d2.ne' d2'.ne'] at hq
    field_simp
    linear_combination -hq
  have L := law_cos B A C
  have L' := law_cos B' A' C'
  rw [hr, cos_pi_div_two] at L
  rw [hr', cos_pi_div_two, h2, hBA] at L'
  have h3 : dist C' A' = dist B' C' / dist B C * dist C A := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hl.le dist_nonneg)).1
    linear_combination (dist B' C' / dist B C) ^ 2 * L - L'
  exact sf_of_scaled hAB hBC hCA hl (by rw [dist_comm A' B', dist_comm A B]; exact hBA) h2 h3

private noncomputable def pA : Pt := !₂[0, 0]
private noncomputable def pB : Pt := !₂[8, 6]
private noncomputable def pC : Pt := !₂[7 / 2, 0]
private noncomputable def pC' : Pt := !₂[25 / 2, 0]

/-- euclid-data-prop44 (Data 44). "If a triangle has one angle given, and the sides about another angle have a
given ratio to one another, the triangle is given in form." (Given angle at `A`; the sides `BA`, `BC` about `B`.) -/
def c13 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    ∠ B A C = ∠ B' A' C' → dist B A / dist B C = dist B' A' / dist B' C' → SameFormTri A B C A' B' C'

theorem c13_false : ¬ c13 := by
  intro h
  have t1 : AffineIndependent ℝ ![pA, pB, pC] := by
    rw [affInd_iff]; simp [det2, pA, pB, pC]
  have t2 : AffineIndependent ℝ ![pA, pB, pC'] := by
    rw [affInd_iff]; simp [det2, pA, pB, pC']
  have hv : pC' -ᵥ pA = (25 / 7 : ℝ) • (pC -ᵥ pA) := by
    apply ext2 <;> simp [pA, pC, pC'] <;> norm_num
  have hang : ∠ pB pA pC = ∠ pB pA pC' := by
    simp only [EuclideanGeometry.angle]
    rw [hv, InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num)]
  have hBC : dist pB pC = dist pB pC' :=
    dist_eq_of_sq (by rw [dist_sq2, dist_sq2]; simp [pB, pC, pC']; norm_num)
  have hAB : dist pA pB ≠ 0 := by
    rw [dist_ne_zero]; intro e; have := congrArg (fun v : Pt => v 0) e; simp [pA, pB] at this
  obtain ⟨-, -, -, -, -, h6⟩ := h pA pB pC pA pB pC' t1 t2 hang (by rw [hBC])
  rw [div_left_inj₀ hAB] at h6
  have := congrArg (· ^ 2) h6
  simp only [dist_sq2] at this
  simp [pA, pC, pC'] at this
  norm_num at this

/-- euclid-data-prop45 (Data 45). "If a triangle has one angle given, and the sides about the given angle, both
together as one, have a given ratio to the remaining side, the triangle is given in form." -/
def c14 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    ∠ B A C = ∠ B' A' C' → (dist A B + dist A C) / dist B C = (dist A' B' + dist A' C') / dist B' C' →
    SameFormTri A B C A' B' C' ∨ SameFormTri A B C A' C' B'

theorem c14_true : c14 := by
  intro A B C A' B' C' h h' hang hr
  obtain ⟨hAB, hBC, hCA⟩ := tri_ne h
  obtain ⟨hAB', hBC', hCA'⟩ := tri_ne h'
  have pa := dist_pos.2 hBC
  have pa' := dist_pos.2 hBC'
  have hl : 0 < dist B' C' / dist B C := div_pos pa' pa
  have ha : dist B' C' = dist B' C' / dist B C * dist B C := by field_simp
  have hs : dist A' B' + dist A' C' = dist B' C' / dist B C * (dist A B + dist A C) := by
    rw [(div_eq_iff pa'.ne').1 hr.symm]; ring
  have L := law_cos B A C
  have L' := law_cos B' A' C'
  rw [← hang] at L'
  rw [dist_comm B A, dist_comm C A] at L
  rw [dist_comm B' A', dist_comm C' A', ha] at L'
  have hcos : 0 < 1 + cos (∠ B A C) := by
    have h0 := angle_lt_pi_of_not_collinear (ncol h).2.1
    have : cos π < cos (∠ B A C) := Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg _ _ _) le_rfl h0
    rw [Real.cos_pi] at this; linarith
  have hcb : dist A' B' * dist A' C' = (dist B' C' / dist B C) ^ 2 * (dist A B * dist A C) := by
    apply mul_left_cancel₀ hcos.ne'
    linear_combination (1 / 2) * L' - ((dist B' C' / dist B C) ^ 2 / 2) * L +
      ((dist A' B' + dist A' C' + dist B' C' / dist B C * (dist A B + dist A C)) / 2) * hs
  have hq : (dist A' B' - dist B' C' / dist B C * dist A B) *
      (dist A' B' - dist B' C' / dist B C * dist A C) = 0 := by
    linear_combination dist A' B' * hs - hcb
  rcases mul_eq_zero.1 hq with e | e
  · left
    refine sf_of_scaled hAB hBC hCA hl (by linarith) ha ?_
    rw [dist_comm C' A', dist_comm C A]; linarith
  · right
    refine sf_of_scaled hAB hBC hCA hl (by linarith) (by rw [dist_comm C' B']; exact ha) ?_
    rw [dist_comm B' A', dist_comm C A]; linarith

/-- euclid-data-prop46 (Data 46). "If a triangle has one angle given, and the sides about another angle, both
together as one, have a given ratio to the remaining side, the triangle is given in form." (Given angle at `A`;
the sides `BA`, `BC` about `B`; the remaining side `AC`.) -/
def c15 : Prop :=
  ∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    ∠ B A C = ∠ B' A' C' → (dist B A + dist B C) / dist A C = (dist B' A' + dist B' C') / dist A' C' →
    SameFormTri A B C A' B' C'

theorem c15_true : c15 := by
  intro A B C A' B' C' h h' hang hr
  obtain ⟨hAB, hBC, hCA⟩ := tri_ne h
  obtain ⟨hAB', hBC', hCA'⟩ := tri_ne h'
  have pb := dist_pos.2 hCA.symm
  have pb' := dist_pos.2 hCA'.symm
  set l := dist A' C' / dist A C with hl_def
  have hl : 0 < l := div_pos pb' pb
  have hb : dist A' C' = l * dist A C := by rw [hl_def]; field_simp
  rw [dist_comm B A, dist_comm B' A'] at hr
  have hs : dist B' C' = l * (dist A B + dist B C) - dist A' B' := by
    have := (div_eq_iff pb'.ne').1 hr.symm
    rw [hl_def]; linear_combination this
  have L := law_cos B A C
  have L' := law_cos B' A' C'
  rw [← hang] at L'
  rw [dist_comm B A, dist_comm C A] at L
  rw [dist_comm B' A', dist_comm C' A', hb, hs] at L'
  have hcos : cos (∠ B A C) < 1 := by
    have h0 := angle_pos_of_not_collinear (ncol h).2.1
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (angle_le_pi _ _ _) h0
    rwa [Real.cos_zero] at this
  have htri := dist_triangle A B C
  have hpos : 0 < dist A B + dist B C - dist A C * cos (∠ B A C) := by
    have : dist A C * cos (∠ B A C) < dist A C * 1 := mul_lt_mul_of_pos_left hcos pb
    linarith
  have hq : (dist A' B' - l * dist A B) * (l * (dist A B + dist B C - dist A C * cos (∠ B A C))) = 0 := by
    linear_combination (-1 / 2) * L' + (l ^ 2 / 2) * L
  rcases mul_eq_zero.1 hq with e | e
  · have h1 : dist A' B' = l * dist A B := by linarith
    refine sf_of_scaled hAB hBC hCA hl h1 (by rw [hs, h1]; ring) ?_
    rw [dist_comm C' A', dist_comm C A]; exact hb
  · exfalso; have : 0 < l * (dist A B + dist B C - dist A C * cos (∠ B A C)) := mul_pos hl hpos
    linarith

/-! ### Data 47–56: figures given in form -/

/-- euclid-data-prop47 (Data 47). "Rectilinear figures given in form are divided into triangles given in form."
(The division by the lines from one vertex, `P 0`, to the others.) -/
def c16 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt), ConvexPolygon P → ConvexPolygon P' → SameForm P P' →
    ∀ i : Fin (n + 3), 1 ≤ i.val → i.val + 1 < n + 3 →
      SameFormTri (P 0) (P i) (P (i + 1)) (P' 0) (P' i) (P' (i + 1))

/-- euclid-data-prop48 (Data 48). "If two triangles given in form are described on the same straight line, they
will have a given ratio to one another." -/
def c17 : Prop :=
  ∀ A B X Y A' B' X' Y' : Pt, AffineIndependent ℝ ![A, B, X] → AffineIndependent ℝ ![A, B, Y] →
    AffineIndependent ℝ ![A', B', X'] → AffineIndependent ℝ ![A', B', Y'] →
    SameFormTri A B X A' B' X' → SameFormTri A B Y A' B' Y' →
    area (convexHull ℝ {A, B, X}) / area (convexHull ℝ {A, B, Y}) =
      area (convexHull ℝ {A', B', X'}) / area (convexHull ℝ {A', B', Y'})

theorem c17_true : c17 := by
  intro A B X Y A' B' X' Y' h1 h2 h1' h2' s1 s2
  rw [area_scale h1 h1' s1, area_scale h2 h2' s2]
  have hne : (dist A' B' / dist A B) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (dist_ne_zero.2 (tri_ne h1').1) (dist_ne_zero.2 (tri_ne h1).1))
  rw [mul_div_mul_left _ _ hne]

/-- euclid-data-prop49 (Data 49). "If two rectilinear figures, whatever they may be, given in form are described on
the same straight line, they will have a given ratio to one another." -/
def c18 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPolygon P → ConvexPolygon P' → ConvexPolygon Q → ConvexPolygon Q' →
    P 0 = Q 0 → P 1 = Q 1 → P' 0 = Q' 0 → P' 1 = Q' 1 → SameForm P P' → SameForm Q Q' →
    area (region P) / area (region Q) = area (region P') / area (region Q')

/-- euclid-data-prop50 (Data 50). "If two straight lines have a given ratio to one another, the similar and
similarly described rectilinear figures on them will also have a given ratio to one another." -/
def c19 : Prop :=
  ∀ (n m : ℕ) (P Q : Fin (n + 3) → Pt) (P' Q' : Fin (m + 3) → Pt),
    ConvexPolygon P → ConvexPolygon Q → ConvexPolygon P' → ConvexPolygon Q' →
    SameForm P Q → SameForm P' Q' → side P 0 / side Q 0 = side P' 0 / side Q' 0 →
    area (region P) / area (region Q) = area (region P') / area (region Q')

/-- euclid-data-prop51 (Data 51). "If two straight lines have a given ratio to one another and rectilinear figures,
whatever they may be, given in form are described on them, they will have a given ratio to one another." -/
def c20 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPolygon P → ConvexPolygon P' → ConvexPolygon Q → ConvexPolygon Q' →
    SameForm P P' → SameForm Q Q' → side P 0 / side Q 0 = side P' 0 / side Q' 0 →
    area (region P) / area (region Q) = area (region P') / area (region Q')

/-- euclid-data-prop52 (Data 52). "If a figure given in form is described on a straight line given in magnitude,
the described figure is given in magnitude." -/
def c21 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt), ConvexPolygon P → ConvexPolygon P' → SameForm P P' →
    side P 0 = side P' 0 → area (region P) = area (region P')

/-- euclid-data-prop53 (Data 53). "If two figures are given in form and one side of the one has a given ratio to
one side of the other, the remaining sides will also have given ratios to the remaining sides." -/
def c22 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPolygon P → ConvexPolygon P' → ConvexPolygon Q → ConvexPolygon Q' →
    SameForm P P' → SameForm Q Q' → ∀ i j, side P i / side Q j = side P' i / side Q' j →
    ∀ k l, side P k / side Q l = side P' k / side Q' l

theorem c22_true : c22 := by
  intro n m P P' Q Q' hP hP' hQ hQ' hPP hQQ i j hij k l
  have nz : ∀ {N : ℕ} (R : Fin (N + 3) → Pt), ConvexPolygon R → ∀ t, side R t ≠ 0 :=
    fun R hR t => dist_ne_zero.2 (hR t).1
  have e : side P k / side Q l = side P k / side P i * (side P i / side Q j) * (side Q j / side Q l) := by
    have := nz P hP i; have := nz Q hQ j; have := nz Q hQ l; field_simp
  have e' : side P' k / side Q' l =
      side P' k / side P' i * (side P' i / side Q' j) * (side Q' j / side Q' l) := by
    have := nz P' hP' i; have := nz Q' hQ' j; have := nz Q' hQ' l; field_simp
  rw [e, e', hPP.2 k i, hij, hQQ.2 j l]

/-- euclid-data-prop54 (Data 54). "If two figures given in form have a given ratio to one another, their sides also
will have given ratios to one another." -/
def c23 : Prop :=
  ∀ (n m : ℕ) (P P' : Fin (n + 3) → Pt) (Q Q' : Fin (m + 3) → Pt),
    ConvexPolygon P → ConvexPolygon P' → ConvexPolygon Q → ConvexPolygon Q' →
    SameForm P P' → SameForm Q Q' → area (region P) / area (region Q) = area (region P') / area (region Q') →
    ∀ k l, side P k / side Q l = side P' k / side Q' l

/-- euclid-data-prop55 (Data 55). "If an area is given in form and in magnitude, its sides also will be given in
magnitude." -/
def c24 : Prop :=
  ∀ (n : ℕ) (P P' : Fin (n + 3) → Pt), ConvexPolygon P → ConvexPolygon P' → SameForm P P' →
    area (region P) = area (region P') → ∀ i, side P i = side P' i

private lemma pg_area {A B C D : Pt} (hC : C = B + (D - A)) :
    area (convexHull ℝ {A, B, C, D}) = dist A B * dist A D * sin (∠ B A D) := by
  rw [area_pgram hC, ← norm_mul_sin, dist_comm A B, dist_comm A D, dist_eq_norm, dist_eq_norm]
  rfl

/-- euclid-data-prop56 (Data 56). "If two equiangular parallelograms have a given ratio to one another, then as
the side of the first is to the side of the second, so will the remaining side of the second be to the line to which
the other side of the first has the given ratio, the ratio which the parallelogram has to the parallelogram." -/
def c25 : Prop :=
  ∀ A B C D A' B' C' D' : Pt, AffineIndependent ℝ ![A, B, D] → C = B + (D - A) →
    AffineIndependent ℝ ![A', B', D'] → C' = B' + (D' - A') → ∠ D A B = ∠ D' A' B' →
    ∀ x : ℝ, 0 < x →
      dist A D / x = area (convexHull ℝ {A, B, C, D}) / area (convexHull ℝ {A', B', C', D'}) →
      dist A B / dist A' B' = dist A' D' / x

theorem c25_true : c25 := by
  intro A B C D A' B' C' D' h hC h' hC' hang x hx hr
  obtain ⟨hAB, -, hDA⟩ := tri_ne h
  obtain ⟨hAB', -, hDA'⟩ := tri_ne h'
  rw [angle_comm D A B, angle_comm D' A' B'] at hang
  have hs := sin_pos_of (ncol h).2.1
  rw [pg_area hC, pg_area hC', ← hang] at hr
  have d1 := dist_pos.2 hAB
  have d1' := dist_pos.2 hAB'
  have d2 := dist_pos.2 hDA.symm
  have d2' := dist_pos.2 hDA'.symm
  rw [div_eq_div_iff hx.ne' (mul_pos (mul_pos d1' d2') hs).ne'] at hr
  rw [div_eq_div_iff d1'.ne' hx.ne']
  apply mul_left_cancel₀ (mul_pos d2 hs).ne'
  linear_combination -hr

end OldestOpen.Listed.r2u03
