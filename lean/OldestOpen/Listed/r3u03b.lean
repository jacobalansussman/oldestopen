import Mathlib
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
Unit r3u03, half b: Euclid, Elements XIII.18 (end and lemma), the Euclid papyri (P.Oxy. I 29, P.Fay. 9), and
Euclid, On Divisions of Figures, Text A (Hogendijk 1993), props. 1 - 17 (claims c26 - c50).

Conventions (beyond rules R1 - R18).
* The plane is `Pt`; areas are Lebesgue measure (`area`) of the actual region; the region of a triangle,
  parallelogram, trapezium or (convex) quadrilateral is the convex hull of its vertices.
* Solid angle (Elements XI, Def. 11): a figure contained by more than two plane angles, not in one plane, set up at
  one point. It is taken convex, as in Euclid's use (XI.21): vertex `O`, points `P 0, ..., P (n-1)` (`n > 2`), each
  face plane `O P i P (i+1)` non-degenerate and leaving all the other `P j` strictly on one side.
* A pentagon is convex: each side line leaves the other three vertices strictly on one side.
* Parallelogram `ABCD` (vertices in order): `A, B, C` not on a line and `D = A + (C - B)` (Elements I.34 setting).
* Trapezium `ABCD` (On Divisions): base `BC`, upper ("highest") side `AD` parallel to it, pointing the same way and
  shorter (`D - A = t (C - B)`, `0 < t < 1`), so the two legs meet beyond the upper side, as props. 11 - 12 require.
* Quadrilateral (On Divisions 13 - 16): convex, i.e. each diagonal separates the other two vertices.
* A straight line through `P ≠ Q` cuts the plane into the open half-planes `Hb.left P Q` and `Hb.left Q P`. To
  "bisect" a figure `F` by it: `area (F ∩ left P Q) = area (F ∩ left Q P)`. To "cut off an assigned part" `r`:
  `area (F ∩ left P Q) = (1 / n) * area F`. The assigned part ("any part we wish") is a part in Euclid's sense
  (Elements V def. 1), one `n`-th with `n ≥ 2` (rule R18).
  "Into three equal parts by two parallels": the two outer pieces and the middle piece each have a third of the
  area.
* Constructions (R6): the new points are `Constructible` from the vertices and the given point; "a point on one of
  its sides" is any point of the closed segment of one side (by relabelling, a fixed side).
-/

open EuclideanGeometry OldestOpen.Euclid MeasureTheory Affine

namespace OldestOpen.Listed.r3u03

namespace Hb

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Convex solid angle (Elements XI, Def. 11): `n > 2` plane angles `P i O P (i+1)` (indices mod `n`), each face
non-degenerate, every face plane leaving the remaining points strictly on one side. -/
def IsSolidAngle (n : ℕ) (O : E3) (P : ℕ → E3) : Prop :=
  2 < n ∧ ∀ i < n, AffineIndependent ℝ ![O, P i, P ((i + 1) % n)] ∧
    ∀ j < n, ∀ k < n, j ≠ i → j ≠ (i + 1) % n → k ≠ i → k ≠ (i + 1) % n →
      (affineSpan ℝ {O, P i, P ((i + 1) % n)}).SSameSide (P j) (P k)

/-- Convex pentagon `P 0 P 1 P 2 P 3 P 4`. -/
def IsConvexPentagon (P : Fin 5 → Pt) : Prop :=
  ∀ i : Fin 5, P i ≠ P (i + 1) ∧ ∀ j k : Fin 5, j ≠ i → j ≠ i + 1 → k ≠ i → k ≠ i + 1 →
    (line[ℝ, P i, P (i + 1)]).SSameSide (P j) (P k)

/-- Cross product of plane vectors. -/
def det2 (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Open half-plane to the left of the directed line `P → Q`. -/
def left (P Q : Pt) : Set Pt := {x | 0 < det2 (Q - P) (x - P)}

/-- Parallelogram `ABCD`. -/
def IsPgram (A B C D : Pt) : Prop := AffineIndependent ℝ ![A, B, C] ∧ D = A + (C - B)

/-- Trapezium `ABCD`, base `BC`, upper side `AD`. -/
def IsTrap (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ D - A = t • (C - B)

/-- Convex quadrilateral `ABCD`. -/
def IsQuad (A B C D : Pt) : Prop :=
  (line[ℝ, A, C]).SOppSide B D ∧ (line[ℝ, B, D]).SOppSide A C

/-- Area is invariant under isometries. -/
lemma area_isometry (f : Pt ≃ᵢ Pt) (S : Set Pt) : area (f '' S) = area S := by
  set g := f.toRealAffineIsometryEquiv with hg
  set L := g.linearIsometryEquiv
  have hfx : ∀ x : Pt, f x = L x + g 0 := by
    intro x
    have h := g.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    rw [← h, hg, IsometryEquiv.coeFn_toRealAffineIsometryEquiv]
  have himg : f '' S = (fun y => y + g 0) '' (L '' S) := by
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hfx x
  have hL : volume (L '' S) = volume S := by
    have hpre : L '' S = L.symm ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨L.symm x, hx, by simp⟩
    rw [hpre]
    have hmp : MeasurePreserving L.symm.toHomeomorph.toMeasurableEquiv volume volume :=
      L.symm.measurePreserving
    exact hmp.measure_preimage_equiv S
  unfold area
  rw [himg, Set.image_add_right, measure_preimage_add_right, hL]

/-- A line through the centre of a parallelogram bisects it (point reflection in the centre). -/
lemma pgram_bisect {A B C D E : Pt} (hP : IsPgram A B C D) (hE : E ≠ midpoint ℝ A C) :
    area (convexHull ℝ {A, B, C, D} ∩ left E (midpoint ℝ A C)) =
      area (convexHull ℝ {A, B, C, D} ∩ left (midpoint ℝ A C) E) := by
  obtain ⟨-, hD⟩ := hP
  set M := midpoint ℝ A C with hM
  have hMB : M = midpoint ℝ B D := by
    rw [hM, midpoint_eq_smul_add, midpoint_eq_smul_add, hD]
    congr 1; abel
  let g := AffineIsometryEquiv.pointReflection ℝ M
  let f := g.toIsometryEquiv
  have hf : ∀ y, f y = (M - y) + M := by
    intro y
    show g y = _
    rw [AffineIsometryEquiv.pointReflection_apply]; rfl
  have hfA : f A = C := by
    show AffineIsometryEquiv.pointReflection ℝ M A = C; rw [hM]; exact AffineIsometryEquiv.pointReflection_midpoint_left A C
  have hfC : f C = A := by
    show AffineIsometryEquiv.pointReflection ℝ M C = A; rw [hM]; exact AffineIsometryEquiv.pointReflection_midpoint_right A C
  have hfB : f B = D := by
    show AffineIsometryEquiv.pointReflection ℝ M B = D; rw [hMB]; exact AffineIsometryEquiv.pointReflection_midpoint_left B D
  have hfD : f D = B := by
    show AffineIsometryEquiv.pointReflection ℝ M D = B; rw [hMB]; exact AffineIsometryEquiv.pointReflection_midpoint_right B D
  have key1 : f '' convexHull ℝ {A, B, C, D} = convexHull ℝ {A, B, C, D} := by
    have hcoe : (f : Pt → Pt) = (g.toAffineEquiv.toAffineMap : Pt → Pt) := rfl
    rw [hcoe, AffineMap.image_convexHull, ← hcoe]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, hfA, hfB, hfC, hfD]
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have key2 : f '' left E M = left M E := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [left, Set.mem_setOf_eq] at hy ⊢
      rw [hf]
      have : det2 (E - M) (M - y + M - M) = det2 (M - E) (y - E) := by
        simp only [det2, PiLp.sub_apply, PiLp.add_apply]; ring
      linarith
    · intro hx
      refine ⟨f x, ?_, ?_⟩
      · simp only [left, Set.mem_setOf_eq] at hx ⊢
        rw [hf]
        have : det2 (M - E) (M - x + M - E) = det2 (E - M) (x - M) := by
          simp only [det2, PiLp.sub_apply, PiLp.add_apply]; ring
        linarith
      · rw [hf, hf]; abel
  rw [← key1, ← key2, ← Set.image_inter f.injective, area_isometry, key1]

/-- The vertices of a non-degenerate triangle are distinct. -/
lemma ne01 {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ≠ B := by
  intro e
  have := h.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  simp [e] at this

lemma ne02 {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ≠ C := by
  intro e
  have := h.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  simp [e] at this

end Hb

/-! ## Elements XIII.18 -/

/-- **euclid-elements-xiii-18-c5** (Heiberg XIII.18, ll. 1458 - 1468 of the packet).
"For a solid angle is not constituted by two triangles, or planes at all ... for every solid angle is contained by
(plane angles) less than four right angles."
Both clauses: no solid angle has two faces, and the face angles of every (convex) solid angle sum to less than four
right angles (XI.21). -/
def c26 : Prop :=
  (∀ (O : Hb.E3) (P : ℕ → Hb.E3), ¬ Hb.IsSolidAngle 2 O P) ∧
  ∀ (n : ℕ) (O : Hb.E3) (P : ℕ → Hb.E3), Hb.IsSolidAngle n O P →
    ∑ i ∈ Finset.range n, ∠ (P i) O (P ((i + 1) % n)) < 4 * (Real.pi / 2)

/-- **euclid-elements-xiii-18-c6** (Heiberg XIII.18).
"the angle of the equilateral triangle being two thirds of a right angle, the six will be equal to four right
angles." -/
def c27 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C → dist B C = dist C A →
    ∠ B A C = 2 / 3 * (Real.pi / 2) ∧ 6 * ∠ B A C = 4 * (Real.pi / 2)

theorem c27_true : c27 := by
  intro A B C hT h1 h2
  have hs : 0 < dist A B := dist_pos.mpr (Hb.ne01 hT)
  have hcos := EuclideanGeometry.law_cos B A C
  have e1 : dist B A = dist A B := dist_comm _ _
  have e2 : dist C A = dist A B := by rw [← h2, ← h1]
  rw [e1, e2, ← h1] at hcos
  have hss : 0 < dist A B * dist A B := mul_pos hs hs
  have h0 : dist A B * dist A B * (2 * Real.cos (∠ B A C) - 1) = 0 := by linarith
  have hc : Real.cos (∠ B A C) = 1 / 2 := by
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · linarith
  have hang : ∠ B A C = Real.pi / 3 :=
    Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (hc.trans Real.cos_pi_div_three.symm)
  rw [hang]
  constructor <;> ring

/-- **euclid-elements-xiii-18-lemma** (Heiberg XIII.18, lemma).
"That the angle of the equilateral and equiangular pentagon is a right angle and a fifth is to be shown thus." -/
def c28 : Prop :=
  ∀ P : Fin 5 → Pt, Hb.IsConvexPentagon P →
    (∀ i : Fin 5, dist (P i) (P (i + 1)) = dist (P 0) (P 1)) →
    (∀ i : Fin 5, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P 4) (P 0) (P 1)) →
    ∀ i : Fin 5, ∠ (P (i - 1)) (P i) (P (i + 1)) = Real.pi / 2 + 1 / 5 * (Real.pi / 2)

/-! ## The Euclid papyri -/

/-- **euclid-elements-papyrus-fragments-ii-5** (P.Oxy. I 29, ll. 2 - 9; Elements II.5).
"If a straight line be cut into equal and unequal (segments), the rectangle contained by the unequal segments of the
whole together with the square on the (straight line) between the points of section is equal to the square on the
half." `AB` cut equally at `C` and unequally at `D`: `AD·DB + CD² = CB²`. -/
def c29 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A C B → dist A C = dist C B → Sbtw ℝ A D B → D ≠ C →
    dist A D * dist D B + dist C D ^ 2 = dist C B ^ 2

theorem c29_true : c29 := OldestOpen.Euclid.BookII.Prop05_true

/-- **euclid-elements-papyrus-fragments-i-39** (P.Fay. 9, ll. 1 - 14; Elements I.39).
"[Equal triangles which are on the same base and] on the same side [are also] in the same parallels." -/
def c30 : Prop :=
  ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, B, C] →
    (line[ℝ, B, C]).SSameSide A D →
    area (convexHull ℝ {A, B, C}) = area (convexHull ℝ {D, B, C}) →
    ∃ l : AffineSubspace ℝ Pt, A ∈ l ∧ D ∈ l ∧ l ∥ line[ℝ, B, C] ∧ l ≠ line[ℝ, B, C]

theorem c30_true : c30 := OldestOpen.Euclid.BookI.Prop39_true

/-- **euclid-elements-papyrus-fragments-i-41** (P.Fay. 9, ll. 15 - 27; Elements I.41).
"If a parallelogram have the same base with a triangle and be in the same parallels, the parallelogram will be
double of the triangle." -/
def c31 : Prop :=
  ∀ A B C D E : Pt, AffineIndependent ℝ ![A, B, C] →
    line[ℝ, A, B] ∥ line[ℝ, D, C] → line[ℝ, A, D] ∥ line[ℝ, B, C] →
    E ∈ line[ℝ, A, D] →
    area (convexHull ℝ {A, B, C, D}) = 2 * area (convexHull ℝ {E, B, C})

theorem c31_true : c31 := OldestOpen.Euclid.BookI.Prop41_true

/-! ## On Divisions of Figures, Text A -/

/-- `euclid-on-divisions-of-figures-p01`: For every triangle ABC there are points P ≠ Q constructible from A, B, C with PQ parallel to BC such that line PQ divides the triangle into two parts of equal area. -/
def c32 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ P Q : Pt, Constructible {A, B, C} P ∧ Constructible {A, B, C} Q ∧ P ≠ Q ∧
      line[ℝ, P, Q] ∥ line[ℝ, B, C] ∧
      area (convexHull ℝ {A, B, C} ∩ Hb.left P Q) = area (convexHull ℝ {A, B, C} ∩ Hb.left Q P)

/-- `euclid-on-divisions-of-figures-p02`: Every triangle can be cut into three equal-area parts by two constructible lines parallel to its base. -/
def c33 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ P Q P' Q' : Pt, Constructible {A, B, C} P ∧ Constructible {A, B, C} Q ∧
      Constructible {A, B, C} P' ∧ Constructible {A, B, C} Q' ∧ P ≠ Q ∧ P' ≠ Q' ∧
      line[ℝ, P, Q] ∥ line[ℝ, B, C] ∧ line[ℝ, P', Q'] ∥ line[ℝ, B, C] ∧
      area (convexHull ℝ {A, B, C} ∩ Hb.left P Q) = area (convexHull ℝ {A, B, C}) / 3 ∧
      area (convexHull ℝ {A, B, C} ∩ Hb.left Q P ∩ Hb.left P' Q') = area (convexHull ℝ {A, B, C}) / 3 ∧
      area (convexHull ℝ {A, B, C} ∩ Hb.left Q' P') = area (convexHull ℝ {A, B, C}) / 3

/-- `euclid-on-divisions-of-figures-p03`: For every triangle ABC and point E on side BC there is a constructible point Z ≠ E such that line EZ divides the triangle into two parts of equal area. -/
def c34 : Prop :=
  ∀ A B C E : Pt, AffineIndependent ℝ ![A, B, C] → Wbtw ℝ B E C →
    ∃ Z : Pt, Constructible {A, B, C, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C} ∩ Hb.left E Z) = area (convexHull ℝ {A, B, C} ∩ Hb.left Z E)

/-- `euclid-on-divisions-of-figures-p04`: Every trapezium can be bisected by a constructible line parallel to its base. -/
def c35 : Prop :=
  ∀ A B C D : Pt, Hb.IsTrap A B C D →
    ∃ P Q : Pt, Constructible {A, B, C, D} P ∧ Constructible {A, B, C, D} Q ∧ P ≠ Q ∧
      line[ℝ, P, Q] ∥ line[ℝ, B, C] ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left P Q) = area (convexHull ℝ {A, B, C, D} ∩ Hb.left Q P)

/-- `euclid-on-divisions-of-figures-p04c`: Every trapezium can be cut into three equal-area parts by two constructible lines parallel to its base. -/
def c36 : Prop :=
  ∀ A B C D : Pt, Hb.IsTrap A B C D →
    ∃ P Q P' Q' : Pt, Constructible {A, B, C, D} P ∧ Constructible {A, B, C, D} Q ∧
      Constructible {A, B, C, D} P' ∧ Constructible {A, B, C, D} Q' ∧ P ≠ Q ∧ P' ≠ Q' ∧
      line[ℝ, P, Q] ∥ line[ℝ, B, C] ∧ line[ℝ, P', Q'] ∥ line[ℝ, B, C] ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left P Q) = area (convexHull ℝ {A, B, C, D}) / 3 ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left Q P ∩ Hb.left P' Q') = area (convexHull ℝ {A, B, C, D}) / 3 ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left Q' P') = area (convexHull ℝ {A, B, C, D}) / 3

/-- `euclid-on-divisions-of-figures-p05`: For every parallelogram ABCD and point E on side AB there is a point Z ≠ E constructible from A, B, C, D, E such that line EZ divides the parallelogram into two parts of equal area. -/
def c37 : Prop :=
  ∀ A B C D E : Pt, Hb.IsPgram A B C D → Wbtw ℝ A E B →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = area (convexHull ℝ {A, B, C, D} ∩ Hb.left Z E)

theorem c37_true : c37 := by
  intro A B C D E hP hE
  have hAC : A ≠ C := Hb.ne02 hP.1
  have hEM : E ≠ midpoint ℝ A C := by
    intro h
    apply (affineIndependent_iff_not_collinear_set.mp hP.1)
    have hEl : E ∈ line[ℝ, A, B] := hE.mem_affineSpan
    have hCl : C ∈ line[ℝ, A, B] := by
      have hC : C = (E -ᵥ A) +ᵥ E := by
        rw [h, vsub_eq_sub, vadd_eq_add, midpoint_eq_smul_add]
        ext i; simp; ring
      rw [hC]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (AffineSubspace.vsub_mem_direction hEl (left_mem_affineSpan_pair ℝ A B)) hEl
    exact collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ A B)
      (right_mem_affineSpan_pair ℝ A B) hCl
  refine ⟨midpoint ℝ A C, ?_, hEM.symm, Hb.pgram_bisect hP hEM⟩
  exact OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_midpoint (.of_mem (by simp))
    (.of_mem (by simp)) hAC

/-- `euclid-on-divisions-of-figures-p06`: For every n >= 2, parallelogram ABCD and point E on side AB, there is a point Z constructible from A,B,C,D,E, Z != E, such that line EZ cuts off from the parallelogram one side of area 1/n of the whole. -/
def c38 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D E : Pt, Hb.IsPgram A B C D → Wbtw ℝ A E B →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = (1 / (n : ℝ)) * area (convexHull ℝ {A, B, C, D})

/-- `euclid-on-divisions-of-figures-p07`: For every trapezium and point E on its upper side there is a constructible Z != E with line EZ bisecting the area. -/
def c39 : Prop :=
  ∀ A B C D E : Pt, Hb.IsTrap A B C D → Wbtw ℝ A E D →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = area (convexHull ℝ {A, B, C, D} ∩ Hb.left Z E)

/-- `euclid-on-divisions-of-figures-p08`: For every n >= 2, trapezium ABCD (base BC, shorter parallel upper side AD) and point E on AD, there is a constructible Z != E such that line EZ cuts off 1/n of the trapezium's area. -/
def c40 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D E : Pt, Hb.IsTrap A B C D → Wbtw ℝ A E D →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = (1 / (n : ℝ)) * area (convexHull ℝ {A, B, C, D})

/-- `euclid-on-divisions-of-figures-p09`: For every parallelogram ABCD and point E outside it there is a constructible Z ≠ E such that line EZ divides the parallelogram into two parts of equal area. -/
def c41 : Prop :=
  ∀ A B C D E : Pt, Hb.IsPgram A B C D → E ∉ convexHull ℝ {A, B, C, D} →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = area (convexHull ℝ {A, B, C, D} ∩ Hb.left Z E)

theorem c41_true : c41 := by
  intro A B C D E hP hE
  have hAC : A ≠ C := Hb.ne02 hP.1
  have hEM : E ≠ midpoint ℝ A C := by
    intro h
    apply hE
    rw [h]
    exact segment_subset_convexHull (by simp) (by simp) (midpoint_mem_segment A C)
  refine ⟨midpoint ℝ A C, ?_, hEM.symm, Hb.pgram_bisect hP hEM⟩
  exact OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_midpoint (.of_mem (by simp))
    (.of_mem (by simp)) hAC

/-- `euclid-on-divisions-of-figures-p10`: For every n >= 2, parallelogram ABCD and point E outside it, there is a constructible Z != E such that line EZ cuts off 1/n of the parallelogram's area. -/
def c42 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D E : Pt, Hb.IsPgram A B C D → E ∉ convexHull ℝ {A, B, C, D} →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = (1 / (n : ℝ)) * area (convexHull ℝ {A, B, C, D})

/-- `euclid-on-divisions-of-figures-p11`: For every trapezium ABCD (base BC, upper side AD) and point E strictly beyond line AD whose height above the base is at most that of the meeting point O of the legs, there is a constructible Z != E such that line EZ bisects the trapezium's area. -/
def c43 : Prop :=
  ∀ A B C D E O : Pt, Hb.IsTrap A B C D → O ∈ line[ℝ, A, B] → O ∈ line[ℝ, D, C] →
    (line[ℝ, A, D]).SOppSide E B →
    Hb.det2 (C - B) (E - B) / Hb.det2 (C - B) (A - B) ≤ Hb.det2 (C - B) (O - B) / Hb.det2 (C - B) (A - B) →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = area (convexHull ℝ {A, B, C, D} ∩ Hb.left Z E)

/-- `euclid-on-divisions-of-figures-p12`: For every n >= 2, trapezium ABCD and point E strictly beyond line AD whose height is at most that of the legs' meeting point, there is a constructible Z != E such that line EZ cuts off 1/n of the trapezium's area. -/
def c44 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D E O : Pt, Hb.IsTrap A B C D → O ∈ line[ℝ, A, B] →
    O ∈ line[ℝ, D, C] → (line[ℝ, A, D]).SOppSide E B →
    Hb.det2 (C - B) (E - B) / Hb.det2 (C - B) (A - B) ≤ Hb.det2 (C - B) (O - B) / Hb.det2 (C - B) (A - B) →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = (1 / (n : ℝ)) * area (convexHull ℝ {A, B, C, D})

/-- `euclid-on-divisions-of-figures-p13`: For every convex quadrilateral ABCD there is a constructible Z != A with line AZ bisecting the area. -/
def c45 : Prop :=
  ∀ A B C D : Pt, Hb.IsQuad A B C D →
    ∃ Z : Pt, Constructible {A, B, C, D} Z ∧ Z ≠ A ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left A Z) = area (convexHull ℝ {A, B, C, D} ∩ Hb.left Z A)

/-- `euclid-on-divisions-of-figures-p14`: For every n >= 2 and convex quadrilateral ABCD there is a point Z constructible from A,B,C,D, Z != A, such that line AZ cuts off 1/n of the quadrilateral's area. -/
def c46 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D : Pt, Hb.IsQuad A B C D →
    ∃ Z : Pt, Constructible {A, B, C, D} Z ∧ Z ≠ A ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left A Z) = (1 / (n : ℝ)) * area (convexHull ℝ {A, B, C, D})

/-- `euclid-on-divisions-of-figures-p15`: For every convex quadrilateral ABCD and E on side AB there is a constructible Z != E with line EZ bisecting the area. -/
def c47 : Prop :=
  ∀ A B C D E : Pt, Hb.IsQuad A B C D → Wbtw ℝ A E B →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = area (convexHull ℝ {A, B, C, D} ∩ Hb.left Z E)

/-- `euclid-on-divisions-of-figures-p16`: For every n >= 2, convex quadrilateral ABCD and point E on side AB, there is a constructible Z != E such that line EZ cuts off 1/n of the quadrilateral's area. -/
def c48 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A B C D E : Pt, Hb.IsQuad A B C D → Wbtw ℝ A E B →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Z ≠ E ∧
      area (convexHull ℝ {A, B, C, D} ∩ Hb.left E Z) = (1 / (n : ℝ)) * area (convexHull ℝ {A, B, C, D})

/-- `euclid-on-divisions-of-figures-p17`: For all points A ≠ B and G ≠ A there is a point E strictly inside AB, constructible from A, B, G, with AE·EB = AB·AG. -/
def c49 : Prop :=
  ∀ A B G : Pt, A ≠ B → A ≠ G →
    ∃ E : Pt, Constructible {A, B, G} E ∧ Sbtw ℝ A E B ∧ dist A E * dist E B = dist A B * dist A G

theorem c49_false : ¬ c49 := by
  intro h
  obtain ⟨B, hB⟩ := exists_ne (0 : Pt)
  obtain ⟨E, -, hE, hEq⟩ := h 0 B B hB.symm hB.symm
  have hsum := hE.wbtw.dist_add_dist
  have hpos : 0 < dist (0 : Pt) B := dist_pos.mpr hB.symm
  nlinarith [sq_nonneg (dist (0 : Pt) E - dist E B), dist_nonneg (x := (0 : Pt)) (y := E),
    dist_nonneg (x := E) (y := B)]

/-- `euclid-on-divisions-of-figures-p17r`: For E strictly between A and B and AE < AG: BE < AB, AE*EB < BA*AG, and so AE*EB != AB*AG. -/
def c50 : Prop :=
  ∀ A B E G : Pt, Sbtw ℝ A E B → dist A E < dist A G →
    dist B E < dist A B ∧ dist A E * dist E B < dist B A * dist A G ∧
      dist A E * dist E B ≠ dist A B * dist A G

theorem c50_true : c50 := by
  intro A B E G hE hG
  have hsum := hE.wbtw.dist_add_dist
  have hAE : 0 < dist A E := dist_pos.mpr hE.left_ne
  have hEB : 0 < dist E B := dist_pos.mpr hE.ne_right
  have h1 : dist B E < dist A B := by rw [dist_comm B E]; linarith
  have h2 : dist A E * dist E B < dist B A * dist A G := by
    rw [dist_comm B A]
    have : dist E B < dist A B := by linarith
    nlinarith
  exact ⟨h1, h2, by rw [← dist_comm B A]; exact ne_of_lt h2⟩

end OldestOpen.Listed.r3u03
