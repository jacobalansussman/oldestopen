import Mathlib
import OldestOpen.Euclid.BookI

/-!
Conventions (half a of unit r3u26).
* Plane geometry is in `OldestOpen.Euclid.Pt`; area is Lebesgue measure (`OldestOpen.Euclid.area`).
* A "four-sided field" is a convex quadrilateral `ABCD` (vertices in order, no three on a line,
  diagonals crossing); its sides in order are `AB, BC, CD, DA`. A triangle taken as a four-sided
  field with one side nothing is `ABCD` with `D = A`, so its sides in order are `AB, BC, CA, 0`.
* A quadrilateral `ABCD` is four points, no three on a line, sides `AB, BC, CD, DA`. "Right-angled"
  means all four angles right, "equilateral" all four sides equal. The "sides joining the
  parallels" of a trapezium with `AB ∥ CD` are `BC` and `DA`.
* A perpendicular from `X` to the line `PQ` is `XF` with `F` on the line and `XF ⊥ PQ`; its length
  is `dist X F`. Two lines "converge on a side" when they meet on that side.
* Folding a circle about its diameter `AB` sends `X` to `X'`, where `XX'` is perpendicular to `AB`
  and the midpoint of `XX'` is on `AB`.
* Times in c24 are reckoned from midnight; sunrise is half the night after midnight.
-/

namespace OldestOpen.Listed.r3u26

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry Real
open scoped Affine

namespace Ha

/-- `ABCD` is a quadrilateral: no three of its vertices on a line. -/
def Quad (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ AffineIndependent ℝ ![B, C, D] ∧
  AffineIndependent ℝ ![C, D, A] ∧ AffineIndependent ℝ ![D, A, B]

/-- `ABCD` is a convex quadrilateral: a quadrilateral whose diagonals cross. -/
def ConvexQuad (A B C D : Pt) : Prop :=
  Quad A B C D ∧ ∃ P : Pt, Sbtw ℝ A P C ∧ Sbtw ℝ B P D

/-- Exactly one proposition of the list holds. -/
def ExactlyOne (l : List Prop) : Prop :=
  l.foldr Or False ∧ l.Pairwise (fun p q => ¬ (p ∧ q))

/-- Both pairs of opposite sides parallel. -/
def Par (A B C D : Pt) : Prop := line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ line[ℝ, B, C] ∥ line[ℝ, D, A]
/-- All four sides equal. -/
def Equi (A B C D : Pt) : Prop := dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A
/-- All four angles right. -/
def Rect (A B C D : Pt) : Prop :=
  ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2
/-- One pair of opposite sides parallel and not the other. -/
def OnePair (A B C D : Pt) : Prop :=
  (line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ ¬ line[ℝ, B, C] ∥ line[ℝ, D, A]) ∨
  (line[ℝ, B, C] ∥ line[ℝ, D, A] ∧ ¬ line[ℝ, A, B] ∥ line[ℝ, C, D])
/-- The sides joining the (only) parallel sides are equal. -/
def LegsEq (A B C D : Pt) : Prop :=
  (line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ ¬ line[ℝ, B, C] ∥ line[ℝ, D, A] ∧ dist B C = dist D A) ∨
  (line[ℝ, B, C] ∥ line[ℝ, D, A] ∧ ¬ line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ dist A B = dist C D)

def Square (A B C D : Pt) : Prop := Par A B C D ∧ Equi A B C D ∧ Rect A B C D
def Oblong (A B C D : Pt) : Prop := Par A B C D ∧ Rect A B C D ∧ ¬ Equi A B C D
def Rhombus (A B C D : Pt) : Prop := Par A B C D ∧ Equi A B C D ∧ ¬ Rect A B C D
def Rhomboid (A B C D : Pt) : Prop := Par A B C D ∧ ¬ Equi A B C D ∧ ¬ Rect A B C D
def IsoscelesTrapezium (A B C D : Pt) : Prop := OnePair A B C D ∧ LegsEq A B C D
def ScaleneTrapezium (A B C D : Pt) : Prop := OnePair A B C D ∧ ¬ LegsEq A B C D
def Trapezoid (A B C D : Pt) : Prop :=
  ¬ line[ℝ, A, B] ∥ line[ℝ, C, D] ∧ ¬ line[ℝ, B, C] ∥ line[ℝ, D, A]

lemma seven (p1 p2 e r l1 l2 : Prop) :
    ExactlyOne [(p1 ∧ p2) ∧ e ∧ r, (p1 ∧ p2) ∧ r ∧ ¬ e, (p1 ∧ p2) ∧ e ∧ ¬ r,
      (p1 ∧ p2) ∧ ¬ e ∧ ¬ r,
      ((p1 ∧ ¬ p2) ∨ (p2 ∧ ¬ p1)) ∧ ((p1 ∧ ¬ p2 ∧ l1) ∨ (p2 ∧ ¬ p1 ∧ l2)),
      ((p1 ∧ ¬ p2) ∨ (p2 ∧ ¬ p1)) ∧ ¬ ((p1 ∧ ¬ p2 ∧ l1) ∨ (p2 ∧ ¬ p1 ∧ l2)),
      ¬ p1 ∧ ¬ p2] := by
  by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : e <;> by_cases h4 : r <;>
    by_cases h5 : l1 <;> by_cases h6 : l2 <;>
    simp [ExactlyOne, List.pairwise_cons, h1, h2, h3, h4, h5, h6]

/-- Distances from the apex of an equilateral triangle on `PQ` (as in Elements I.1). -/
lemma apex_dist {P Q w : Pt} (hw : inner ℝ w (Q - P) = 0) (hn : ‖w‖ ^ 2 = 3 / 4 * ‖Q - P‖ ^ 2) :
    dist (midpoint ℝ P Q + w) P = dist Q P ∧ dist (midpoint ℝ P Q + w) Q = dist P Q := by
  have e1 : midpoint ℝ P Q + w - P = (1 / 2 : ℝ) • (Q - P) + w := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have e2 : midpoint ℝ P Q + w - Q = (-(1 / 2 : ℝ)) • (Q - P) + w := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  constructor
  · rw [dist_eq_norm, dist_eq_norm, e1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      norm_smul, real_inner_smul_left, real_inner_comm, hw]
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hn]; ring
  · rw [dist_eq_norm, dist_eq_norm, e2, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real,
      norm_smul, real_inner_smul_left, real_inner_comm, hw, norm_sub_rev P Q]
    rw [Real.norm_eq_abs, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)]
    rw [hn]; ring

end Ha

/-- edfu-donation-text-rule (Edfu donation texts). The area of a four-sided field is the mean of
one pair of opposite sides times the mean of the other pair; a triangle is reckoned as a
four-sided field one of whose sides is nothing. -/
def c01 : Prop :=
  (∀ A B C D : Pt, Ha.ConvexQuad A B C D →
    area (convexHull ℝ {A, B, C, D}) = (dist A B + dist C D) / 2 * ((dist B C + dist D A) / 2)) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    area (convexHull ℝ {A, B, C}) = (dist A B + dist C A) / 2 * ((dist B C + 0) / 2))

theorem c01_false : ¬ c01 := by
  intro h
  have hai : AffineIndependent ℝ ![(!₂[0, 1] : Pt), !₂[0, 0], !₂[1, 0]] := by
    rw [Prop43to46Aux.affInd_iff]; simp [Prop43to46Aux.det2]
  have h2 := h.2 _ _ _ hai
  rw [Prop43to46Aux.area_tri hai] at h2
  simp [Prop43to46Aux.det2, EuclideanSpace.dist_eq, Fin.sum_univ_two] at h2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- demetrius-laco-on-geometry-c8 (Demetrius Laco, On Geometry col. 8). "If we cut the given
straight line in half, and again the half of the half, and so on to infinity ... the diminution
proceeding to infinity, the cutting will be to infinity": every piece obtained by halving a
segment is positive and smaller than the one before. -/
def c06 : Prop :=
  ∀ L : ℝ, 0 < L → ∀ n : ℕ, 0 < L / 2 ^ (n + 1) ∧ L / 2 ^ (n + 1) < L / 2 ^ n

theorem c06_true : c06 := by
  intro L hL n
  refine ⟨by positivity, div_lt_div_of_pos_left hL (by positivity) ?_⟩
  exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self n)

/-- demetrius-laco-on-geometry-c10-presup (Demetrius Laco, On Geometry col. 10). Bisecting a given
angle "presupposes that, two unequal straight lines being given, it is possible to take away from
the greater a line equal to the less" (Elements I.3). -/
def c07 : Prop :=
  ∀ A B C D : Pt, C ≠ D → dist C D < dist A B →
    ∃ E : Pt, Constructible {A, B, C, D} E ∧ Wbtw ℝ A E B ∧ dist A E = dist C D

theorem c07_true : c07 := by
  intro A B C D hCD hlt
  have hAB : A ≠ B := by
    intro h; rw [h, dist_self] at hlt; exact absurd hlt (not_lt.2 dist_nonneg)
  exact Prop03_true A B C D hAB hCD hlt

/-- demetrius-laco-on-geometry-c11-angle (Demetrius Laco, On Geometry cols. 10-12). The geometers'
bisection of a given angle `BAC`, with a given point `D` of the side `AB`: `AE` is cut off on `AC`
equal to `AD`, the equilateral triangle `DEZ` is constructed on `DE`, "and since `AD` is equal to
`AE` and `AZ` is common, the two are equal to the two, and the base `DZ` to `EZ`", so the angle is
bisected by `AZ`. -/
def c08 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → Wbtw ℝ A D B → D ≠ A →
    ∃ E Z : Pt, Constructible {A, B, C, D} E ∧ Constructible {A, B, C, D} Z ∧
      SameRay ℝ (E - A) (C - A) ∧ E ≠ A ∧
      dist A D = dist A E ∧ dist Z D = dist D E ∧ dist Z E = dist D E ∧ Z ≠ A ∧
      ∠ B A Z = ∠ Z A C ∧ ∠ B A Z + ∠ Z A C = ∠ B A C

/-- The construction of the angle bisection on a chosen point `D` of one arm. -/
private lemma c08_core (S : Set Pt) (A D C : Pt) (hAB : A ≠ D) (hAC : A ≠ C) (hpos : 0 < ∠ D A C)
    (hlt : ∠ D A C < π) (hA : Constructible S A) (hB : Constructible S D) (hC : Constructible S C) :
    ∃ E Z : Pt, Constructible S E ∧ Constructible S Z ∧ SameRay ℝ (E - A) (C - A) ∧ E ≠ A ∧
      dist A D = dist A E ∧ dist Z D = dist D E ∧ dist Z E = dist D E ∧ Z ≠ A ∧
      ∠ D A Z = ∠ Z A C ∧ ∠ D A Z + ∠ Z A C = ∠ D A C := by
  have hu : 0 < ‖D - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hc : 0 < ‖C - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAC.symm)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖D - A‖ / ‖C - A‖ := ⟨_, rfl⟩
  have htpos : 0 < t := ht ▸ div_pos hu hc
  obtain ⟨E, hE⟩ : ∃ E : Pt, E = AffineMap.lineMap A C t := ⟨_, rfl⟩
  have hEA : E - A = t • (C - A) := by
    rw [hE, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel
  have hnE : ‖E - A‖ = ‖D - A‖ := by
    rw [hEA, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ht, div_mul_cancel₀ _ hc.ne']
  have hEc : Constructible S E :=
    Constructible.lineCircle hA hC hA hB hAC (hE ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)
      (by rw [dist_eq_norm, dist_eq_norm, hnE])
  have hw0 : E - A ≠ 0 := by rw [← norm_pos_iff, hnE]; exact hu
  have hDAC : ∠ D A C = InnerProductGeometry.angle (D - A) (E - A) := by
    rw [hEA, InnerProductGeometry.angle_smul_right_of_pos _ _ htpos]; rfl
  have hDE : D ≠ E := by
    intro h
    rw [hDAC, ← h, InnerProductGeometry.angle_self (sub_ne_zero.mpr hAB.symm)] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨s, hs⟩ : ∃ s : Pt, s = (D - A) + (E - A) := ⟨_, rfl⟩
  have hsum := InnerProductGeometry.angle_eq_angle_add_add_angle_add (D - A) hw0
  rw [← hs] at hsum
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, InnerProductGeometry.angle_zero_right, InnerProductGeometry.angle_zero_right, ← hDAC]
      at hsum
    linarith
  have hED : inner ℝ s (E - D) = 0 := by
    have key : inner ℝ ((D - A) + (E - A)) ((E - A) - (D - A)) = ‖E - A‖ ^ 2 - ‖D - A‖ ^ 2 := by
      rw [inner_add_left, inner_sub_right (D - A) (E - A) (D - A),
        inner_sub_right (E - A) (E - A) (D - A), real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm (D - A) (E - A)]
      ring
    rw [hs, show E - D = (E - A) - (D - A) by abel, key, hnE, sub_self]
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hEDn : 0 < ‖E - D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hDE.symm)
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = Real.sqrt (3 / 4 * ‖E - D‖ ^ 2) / ‖s‖ := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc']; positivity
  have hw : inner ℝ (c • s) (E - D) = 0 := by rw [real_inner_smul_left, hED, mul_zero]
  have hn : ‖c • s‖ ^ 2 = 3 / 4 * ‖E - D‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, hc', div_mul_cancel₀ _ hsn.ne',
      Real.sq_sqrt (by positivity)]
  have hZc := Prop09to12Aux.constructible_apex hB hEc hDE hw hn
  obtain ⟨hd1, hd2⟩ := Ha.apex_dist hw hn
  have hZA : midpoint ℝ D E + c • s - A = (1 / 2 + c) • s := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, hs]; module
  have hk : 0 < 1 / 2 + c := by positivity
  have hiso : InnerProductGeometry.angle (D - A) s = InnerProductGeometry.angle (E - A) s := by
    unfold InnerProductGeometry.angle
    rw [hs, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (D - A) (E - A), hnE, add_comm (‖D - A‖ ^ 2)]
  have h1 : ∠ D A (midpoint ℝ D E + c • s) = InnerProductGeometry.angle (D - A) s := by
    show InnerProductGeometry.angle (D -ᵥ A) ((midpoint ℝ D E + c • s) -ᵥ A) = _
    rw [vsub_eq_sub, vsub_eq_sub, hZA, InnerProductGeometry.angle_smul_right_of_pos _ _ hk]
  have h2 : ∠ (midpoint ℝ D E + c • s) A C = InnerProductGeometry.angle (E - A) s := by
    show InnerProductGeometry.angle ((midpoint ℝ D E + c • s) -ᵥ A) (C -ᵥ A) = _
    rw [vsub_eq_sub, vsub_eq_sub, hZA, InnerProductGeometry.angle_smul_left_of_pos _ _ hk,
      ← InnerProductGeometry.angle_smul_right_of_pos s (C - A) htpos, ← hEA,
      InnerProductGeometry.angle_comm]
  refine ⟨E, midpoint ℝ D E + c • s, hEc, hZc, ?_, ?_,
    ?_, ?_, hd2, ?_, ?_, ?_⟩
  · rw [hEA]; exact SameRay.sameRay_pos_smul_left _ htpos
  · intro h; apply hw0; rw [h, sub_self]
  · rw [dist_comm A D, dist_comm A E, dist_eq_norm, dist_eq_norm, hnE]
  · rw [hd1, dist_comm]
  · intro h
    have h' := hZA
    rw [h, sub_self] at h'
    exact hs0 ((smul_eq_zero.mp h'.symm).resolve_left hk.ne')
  · rw [h1, h2, hiso]
  · rw [h1, h2, hDAC, hsum]

theorem c08_true : c08 := by
  intro A B C D hind hDB hDA
  have hcol : ¬ Collinear ℝ ({A, B, C} : Set Pt) := affineIndependent_iff_not_collinear_set.mp hind
  have hcol' : ¬ Collinear ℝ ({B, A, C} : Set Pt) := by rwa [Set.insert_comm]
  have hpos : 0 < ∠ B A C := angle_pos_of_not_collinear hcol'
  have hlt : ∠ B A C < π := angle_lt_pi_of_not_collinear hcol'
  have hAC : A ≠ C := ne₁₃_of_not_collinear hcol
  obtain ⟨t, ⟨ht0, -⟩, htD⟩ := hDB
  have hDA' : D - A = t • (B - A) := by
    rw [← htD, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hDA; rw [← htD, ← h, AffineMap.lineMap_apply_zero]
  have hang : ∀ X : Pt, ∠ D A X = ∠ B A X := by
    intro X
    show InnerProductGeometry.angle (D -ᵥ A) (X -ᵥ A) = InnerProductGeometry.angle (B -ᵥ A) (X -ᵥ A)
    rw [vsub_eq_sub, vsub_eq_sub, hDA', InnerProductGeometry.angle_smul_left_of_pos _ _ htpos]
    rfl
  have hS : ∀ X ∈ ({A, B, C, D} : Set Pt), Constructible {A, B, C, D} X := fun X h => .of_mem h
  obtain ⟨E, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    c08_core {A, B, C, D} A D C hDA.symm hAC (by rw [hang]; exact hpos) (by rw [hang]; exact hlt)
      (hS A (by simp)) (hS D (by simp)) (hS C (by simp))
  refine ⟨E, Z, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · rw [← hang]; exact h9
  · rw [← hang, ← hang]; exact h10

/-- demetrius-laco-on-geometry-c13-line (Demetrius Laco, On Geometry cols. 13-14). To bisect a given
straight line `MN`: an equilateral triangle is constructed on `MN` with apex `X`; "since `XM` is
equal to `XN` and the angle O to the angle P", `MR` equals `RN` and `MN` is bisected (the angles O, P
being the two parts of the angle at `X` cut off by `XR`). -/
def c09 : Prop :=
  ∀ M N : Pt, M ≠ N →
    ∃ X R : Pt, Constructible {M, N} X ∧ Constructible {M, N} R ∧
      dist X M = dist M N ∧ dist X N = dist M N ∧ Wbtw ℝ M R N ∧
      ∠ M X R = ∠ R X N ∧ dist M R = dist R N

theorem c09_true : c09 := by
  intro M N hMN
  have hM : Constructible {M, N} M := .of_mem (by simp)
  have hN : Constructible {M, N} N := .of_mem (by simp)
  obtain ⟨w, hw, hn⟩ := Prop09to12Aux.exists_apex_vector M N
  obtain ⟨hd1, hd2⟩ := Ha.apex_dist hw hn
  refine ⟨midpoint ℝ M N + w, midpoint ℝ M N, Prop09to12Aux.constructible_apex hM hN hMN hw hn,
    Prop09to12Aux.constructible_midpoint hM hN hMN, by rw [hd1, dist_comm], hd2,
    wbtw_midpoint ℝ M N, ?_, ?_⟩
  · have hmid : midpoint ℝ M N = (1 / 2 : ℝ) • (M + N) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; norm_num
    obtain ⟨h, hh⟩ : ∃ h : Pt, h = (1 / 2 : ℝ) • (N - M) := ⟨_, rfl⟩
    have hi : inner ℝ h w = 0 := by
      rw [hh, real_inner_smul_left, real_inner_comm, hw, mul_zero]
    have hiw : inner ℝ w h = 0 := by rw [real_inner_comm]; exact hi
    have e1 : M - (midpoint ℝ M N + w) = -(h + w) := by rw [hmid, hh]; module
    have e2 : midpoint ℝ M N - (midpoint ℝ M N + w) = -w := by abel
    have e3 : N - (midpoint ℝ M N + w) = -(w - h) := by rw [hmid, hh]; module
    show InnerProductGeometry.angle (M -ᵥ (midpoint ℝ M N + w)) (midpoint ℝ M N -ᵥ (midpoint ℝ M N + w))
      = InnerProductGeometry.angle (midpoint ℝ M N -ᵥ (midpoint ℝ M N + w)) (N -ᵥ (midpoint ℝ M N + w))
    simp only [vsub_eq_sub]
    rw [e1, e2, e3, InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_neg_neg,
      InnerProductGeometry.angle_comm w (w - h)]
    have hn1 : ‖h + w‖ = ‖w - h‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, norm_sub_sq_real,
        real_inner_comm w h, hiw]
      ring
    have hi2 : inner ℝ (h + w) w = inner ℝ (w - h) w := by
      rw [inner_add_left, inner_sub_left, hi]; ring
    unfold InnerProductGeometry.angle
    rw [hn1, hi2]
  · rw [dist_left_midpoint, dist_midpoint_right]

/-- posidonius-geometrical-fragments-and-reply-to-zeno-ex-i-20 (Proclus 80.25). "Every triangle has
two sides greater than the remaining one" (Elements I.20): any two sides together. -/
def c12 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    dist B C < dist B A + dist A C ∧ dist A C < dist A B + dist B C ∧ dist A B < dist B C + dist C A

theorem c12_true : c12 := Prop20_true

/-- posidonius-geometrical-fragments-and-reply-to-zeno-ex-i-5 (Proclus 80.26). "In every isosceles
triangle the angles at the base are equal." -/
def c13 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → dist a b = dist a c → ∠ a b c = ∠ a c b

theorem c13_true : c13 := fun a b c h hab => (Prop05_true a b c h hab).1

/-- posidonius-geometrical-fragments-and-reply-to-zeno-quadrilaterals (Proclus 170.13-171). Of
parallelograms (both pairs of opposite sides parallel) some are square, oblong, rhombus, rhomboid;
of the others some have two sides only parallel (trapezia), some none (trapezoids); of trapezia some
have equal the sides joining the parallels (isosceles), some unequal (scalene). "So the quadrilateral
will be of seven kinds": every rectilinear quadrilateral (a simple four-sided figure: no three
vertices on a line, opposite sides not meeting) is of exactly one of the seven. -/
def c14 : Prop :=
  ∀ A B C D : Pt, Ha.Quad A B C D → segment ℝ A B ∩ segment ℝ C D = ∅ →
    segment ℝ B C ∩ segment ℝ D A = ∅ →
    Ha.ExactlyOne [Ha.Square A B C D, Ha.Oblong A B C D, Ha.Rhombus A B C D, Ha.Rhomboid A B C D,
      Ha.IsoscelesTrapezium A B C D, Ha.ScaleneTrapezium A B C D, Ha.Trapezoid A B C D]

theorem c14_true : c14 := fun A B C D _ _ _ =>
  Ha.seven (line[ℝ, A, B] ∥ line[ℝ, C, D]) (line[ℝ, B, C] ∥ line[ℝ, D, A]) (Ha.Equi A B C D)
    (Ha.Rect A B C D) (dist B C = dist D A) (dist A B = dist C D)

/-- posidonius-geometrical-fragments-and-reply-to-zeno-converge (Proclus 176.10-17). "Lines that make
the perpendiculars ever smaller converge on one another ... Therefore when the perpendiculars are
equal the distances of the straight lines are equal, and when they become greater and smaller ...
they converge towards the parts where the perpendiculars are smaller." With perpendiculars `XF`, `YG`
from points `X`, `Y` of one line to the other line `PQ`: if `YG` is smaller than `XF`, the lines meet
on the ray from `X` through `Y`; if they are equal (and on the same side), every point of the line
`XY` has a perpendicular to `PQ` equal to `XF`. -/
def c16 : Prop :=
  ∀ P Q X Y F G : Pt, P ≠ Q → X ≠ Y → F ∈ line[ℝ, P, Q] → G ∈ line[ℝ, P, Q] →
    inner ℝ (X - F) (Q - P) = 0 → inner ℝ (Y - G) (Q - P) = 0 →
      (dist Y G < dist X F → ∃ Z ∈ line[ℝ, P, Q], ∃ t : ℝ, 0 < t ∧ Z = AffineMap.lineMap X Y t) ∧
      (dist Y G = dist X F → SameRay ℝ (X - F) (Y - G) →
        ∀ Z ∈ line[ℝ, X, Y], ∃ H ∈ line[ℝ, P, Q], inner ℝ (Z - H) (Q - P) = 0 ∧ dist Z H = dist X F)

private lemma c16_conv : ∀ P Q X Y F G : Pt, P ≠ Q → X ≠ Y → F ∈ line[ℝ, P, Q] → G ∈ line[ℝ, P, Q] →
    inner ℝ (X - F) (Q - P) = 0 → inner ℝ (Y - G) (Q - P) = 0 → dist Y G < dist X F →
      ∃ Z ∈ line[ℝ, P, Q], ∃ t : ℝ, 0 < t ∧ Z = AffineMap.lineMap X Y t := by
  intro P Q X Y F G hPQ _ hF hG hXF hYG hlt
  obtain ⟨a, ha⟩ : ∃ a : Pt, a = X - F := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Pt, b = Y - G := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Pt, u = Q - P := ⟨_, rfl⟩
  rw [← ha, ← hu, Prop43to46Aux.inner2] at hXF
  rw [← hb, ← hu, Prop43to46Aux.inner2] at hYG
  rw [dist_eq_norm, dist_eq_norm, ← ha, ← hb] at hlt
  have hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hPQ
    have : u = 0 := by ext i; fin_cases i <;> simp [hc.1, hc.2]
    rw [hu] at this
    exact (sub_eq_zero.mp this).symm
  have hcross : a 0 * b 1 - a 1 * b 0 = 0 := by
    rcases hu0 with h | h
    · apply mul_left_cancel₀ h
      linear_combination b 1 * hXF - a 1 * hYG
    · apply mul_left_cancel₀ h
      linear_combination a 0 * hYG - b 0 * hXF
  have ha0 : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hnn : a 0 ^ 2 + a 1 ^ 2 ≠ 0 := by
    intro h0
    have a0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have a1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have : a = 0 := by ext i; fin_cases i <;> simp [a0, a1]
    rw [this, norm_zero] at ha0
    exact lt_irrefl _ ha0
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = (a 0 * b 0 + a 1 * b 1) / (a 0 ^ 2 + a 1 ^ 2) := ⟨_, rfl⟩
  have hbl : b = lam • a := by
    ext i; fin_cases i
    · show b 0 = lam * a 0
      rw [hlam, div_mul_eq_mul_div, eq_div_iff hnn]
      linear_combination (-(a 1)) * hcross
    · show b 1 = lam * a 1
      rw [hlam, div_mul_eq_mul_div, eq_div_iff hnn]
      linear_combination (a 0) * hcross
  have hl : |lam| < 1 := by
    rw [hbl, norm_smul, Real.norm_eq_abs] at hlt
    by_contra hc
    push_neg at hc
    nlinarith
  have hl1 : lam < 1 := (abs_lt.mp hl).2
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = 1 / (1 - lam) := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [htdef]; exact one_div_pos.mpr (sub_pos.mpr hl1)
  have ht : t * (lam - 1) + 1 = 0 := by
    rw [htdef]; field_simp [(sub_pos.mpr hl1).ne']; ring
  refine ⟨AffineMap.lineMap F G t, AffineMap.lineMap_mem t hF hG, t, htpos, ?_⟩
  have hY : Y = G + lam • a := by rw [← hbl, hb]; abel
  have hX : X = F + a := by rw [ha]; abel
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [hY, hX]
  have e : t • (G + lam • a - (F + a)) + (F + a) = t • (G - F) + F + (t * (lam - 1) + 1) • a := by
    module
  rw [e, ht, zero_smul, add_zero]

theorem c16_true : c16 := by
  intro P Q X Y F G hPQ hXY hF hG hXF hYG
  refine ⟨c16_conv P Q X Y F G hPQ hXY hF hG hXF hYG, fun heq hsr Z hZ => ?_⟩
  have hab : X - F = Y - G :=
    hsr.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, heq])
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hZ
  obtain ⟨r, rfl⟩ := hZ
  have e : AffineMap.lineMap X Y r - AffineMap.lineMap F G r = X - F := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [show Y = G + (X - F) by rw [hab]; abel]
    module
  refine ⟨AffineMap.lineMap F G r, AffineMap.lineMap_mem r hF hG, by rw [e, hXF], ?_⟩
  rw [dist_eq_norm, e, ← dist_eq_norm]

/-- posidonius-geometrical-fragments-and-reply-to-zeno-pos-arcs (Proclus 216.20-217.9). Posidonius:
the proof that the diameter bisects the circle goes through even if the arcs fit only in part;
where they do not fit one would be inside and the other outside, and the radii would be unequal,
which is absurd. So the folded circumference falls wholly on the circumference: folding about the
diameter `AB` sends every point of the circle to a point of the circle. -/
def c19 : Prop :=
  ∀ O A B : Pt, A ≠ B → O = midpoint ℝ A B → ∀ X X' : Pt,
    midpoint ℝ X X' ∈ line[ℝ, A, B] → inner ℝ (X' - X) (B - A) = 0 →
      dist X O = dist A O → dist X' O = dist A O

theorem c19_true : c19 := by
  intro O A B _ hO X X' hM hperp hX
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hM
  obtain ⟨r, hr⟩ := hM
  rw [AffineMap.lineMap_apply, midpoint_eq_smul_add, invOf_eq_inv] at hr
  simp only [vsub_eq_sub, vadd_eq_add] at hr
  have hr' : r • (B - A) = (2⁻¹ : ℝ) • (X + X') - A := by rw [← hr]; abel
  obtain ⟨v, hv⟩ : ∃ v : Pt, v = (r - 1 / 2) • (B - A) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Pt, d = (1 / 2 : ℝ) • (X - X') := ⟨_, rfl⟩
  have hOe : O = (1 / 2 : ℝ) • (A + B) := by
    rw [hO, midpoint_eq_smul_add, invOf_eq_inv]; norm_num
  have e1 : X - O = v + d := by
    rw [hv, hd, hOe, sub_smul, hr']; module
  have e2 : X' - O = v - d := by
    rw [hv, hd, hOe, sub_smul, hr']; module
  have hvd : inner ℝ v d = 0 := by
    rw [hv, hd, real_inner_smul_left, real_inner_smul_right]
    have : X - X' = -(X' - X) := by abel
    rw [this, inner_neg_right, real_inner_comm, hperp]; ring
  rw [← hX, dist_eq_norm, dist_eq_norm, e1, e2, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_add_sq_real, norm_sub_sq_real, hvd]
  ring

/-- posidonius-geometrical-fragments-and-reply-to-zeno-common-segment (Proclus 217.10-21). "Let `AB`
be a common segment of the two straight lines `AC`, `AD` ... which is impossible": two straight
lines cannot have a common segment, i.e. straight lines `AC`, `AD` sharing the segment `AB` are one
line. -/
def c20 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A B C → Sbtw ℝ A B D → line[ℝ, A, C] = line[ℝ, A, D]

theorem c20_true : c20 := by
  intro A B C D hC hD
  have key : ∀ X : Pt, Sbtw ℝ A B X → X ∈ line[ℝ, A, B] := by
    intro X hX
    obtain ⟨⟨s, -, hsB⟩, hBA, -⟩ := hX
    have hs : s ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hsB
      exact hBA hsB.symm
    have : X = AffineMap.lineMap A B (1 / s) := by
      rw [← hsB, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      rw [add_sub_cancel_right, smul_smul, one_div, inv_mul_cancel₀ hs, one_smul, sub_add_cancel]
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hle1 : line[ℝ, A, B] ≤ line[ℝ, A, D] :=
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A D) hD.wbtw.mem_affineSpan
  have hle2 : line[ℝ, A, B] ≤ line[ℝ, A, C] :=
    affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A C) hC.wbtw.mem_affineSpan
  apply le_antisymm
  · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A D) (hle1 (key C hC))
  · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ A C) (hle2 (key D hD))

/-- posidonius-geometrical-fragments-and-reply-to-zeno-pos-perp (Proclus 217.24-218.11). Posidonius:
"there is in any case some line at right angles to each of the straight lines": at any point of a
straight line some straight line stands at right angles to it. -/
def c21 : Prop :=
  ∀ A B : Pt, A ≠ B → ∀ C ∈ line[ℝ, A, B], ∃ F : Pt, F ≠ C ∧ inner ℝ (F - C) (B - A) = 0

theorem c21_true : c21 := by
  intro A B hAB C hC
  obtain ⟨F, -, hF, hperp⟩ := Prop11_true A B C hAB hC
  exact ⟨F, hF, hperp⟩

/-- bmapt-no-93-oim-a3413-s4 (BMAPT 93, obv. 12'-14'). "If half of the computed night exceeds the
duration (from midnight to the lunation), you deduct the duration from half the night; what remains
is the time until sunrise. If half the night is less than the duration, you deduct half the night
from the duration; what remains is the time since sunrise." With midnight at 0, sunrise at `h`
(half the night) and the lunation at `d`. -/
def c24 : Prop :=
  ∀ h d : ℝ, 0 < h → 0 < d →
    (d < h → 0 < h - d ∧ d + (h - d) = h) ∧ (h < d → 0 < d - h ∧ h + (d - h) = d)

theorem c24_true : c24 := by
  intro h d _ _
  exact ⟨fun hlt => ⟨by linarith, by ring⟩, fun hlt => ⟨by linarith, by ring⟩⟩

end OldestOpen.Listed.r3u26
