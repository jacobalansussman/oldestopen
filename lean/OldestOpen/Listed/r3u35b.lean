import Mathlib
import OldestOpen.Euclid.BookI
import OldestOpen.Archimedes.QuadratureParabola

/-!
Unit r3u35, half b: Heron, *Metrica*.

Conventions:
* The plane is `OldestOpen.Euclid.Pt`; space is `Hb.E3 = EuclideanSpace ℝ (Fin 3)`. Plane area is
  `OldestOpen.Euclid.area` (Lebesgue measure); solid volume is `Hb.vol` (Lebesgue measure on `E3`).
* A parallelogram `ABCD` is given by three vertices `A B C`, its fourth vertex being `A + C - B`.
* A (convex) quadrilateral `ABCD` (`Hb.Quad`): `A B C` not on a line and the diagonals `AC`, `BD` cut one another
  strictly inside both; its area is that of `convexHull {A, B, C, D}`.
* "The triangle whose sides are `a b c`" (Metrica II.6) is measured by its area `Hb.heron a b c`, which is the area
  of any triangle with those sides (Metrica I.8, record c28).
* A segment of a circle on the chord `AC` is the part of the closed disc on the side of line `AC` where the arc
  point `B` lies (`B` on the perpendicular from the middle of `AC`).
* Parabola, its segments, heights: as in `OldestOpen.Archimedes.QuadratureParabola`.
* A "given ratio" in a construction is the ratio of two given segments `PQ : RT`; their end points are among the
  data of the construction.
* A plane figure placed in space is the image of a plane set under `Hb.emb O u w` with `u, w` orthonormal.
-/

open EuclideanGeometry OldestOpen.Euclid

namespace OldestOpen.Listed.r3u35

namespace Hb

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid (Lebesgue measure). -/
noncomputable def vol (s : Set E3) : ℝ := (MeasureTheory.volume s).toReal

/-- Area of the triangle whose sides are `a`, `b`, `c` (Heron's rule). -/
noncomputable def heron (a b c : ℝ) : ℝ :=
  √((a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c))

/-- Twice the signed area of the triangle `P Q X`. -/
def cr (P Q X : Pt) : ℝ := (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)

/-- A convex quadrilateral `ABCD`. -/
def Quad (A B C D : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∃ P, Sbtw ℝ A P C ∧ Sbtw ℝ B P D

/-- An acute-angled triangle. -/
def Acute (A B C : Pt) : Prop := ∠ B A C < Real.pi / 2 ∧ ∠ A B C < Real.pi / 2 ∧ ∠ A C B < Real.pi / 2

/-- An obtuse-angled triangle. -/
def Obtuse (A B C : Pt) : Prop := Real.pi / 2 < ∠ B A C ∨ Real.pi / 2 < ∠ A B C ∨ Real.pi / 2 < ∠ A C B

/-- A rectilineal figure: a finite union of triangles with disjoint interiors. -/
def Rectilineal (F : Set Pt) : Prop :=
  ∃ (n : ℕ) (P Q R : Fin n → Pt), (∀ i, AffineIndependent ℝ ![P i, Q i, R i]) ∧
    (∀ i j, i ≠ j → interior (convexHull ℝ {P i, Q i, R i}) ∩ interior (convexHull ℝ {P j, Q j, R j}) = ∅) ∧
    F = ⋃ i, convexHull ℝ {P i, Q i, R i}

/-- Right circular cone with apex `V` over the disc of centre `O`, radius `ρ`, perpendicular to `VO`. -/
def cone (V O : E3) (ρ : ℝ) : Set E3 :=
  {X | ∃ Y : E3, inner ℝ (Y - O) (O - V) = 0 ∧ dist Y O ≤ ρ ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, X = AffineMap.lineMap V Y t}

/-- Frustum of a right circular cone with axis `AB`, radius `r` at `A`, radius `R` at `B`. -/
def frustum (A B : E3) (r R : ℝ) : Set E3 :=
  {X | ∃ t ∈ Set.Icc (0 : ℝ) 1, inner ℝ (X - AffineMap.lineMap A B t) (B - A) = 0 ∧
    dist X (AffineMap.lineMap A B t) ≤ r + t * (R - r)}

/-- A plane in space through `O` spanned by `u, w`; the figure `p` of `Pt` placed in it. -/
def emb (O u w : E3) (p : Pt) : E3 := O + (p 0) • u + (p 1) • w

/-- Two orthonormal vectors. -/
def Ortho (u w : E3) : Prop := ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ u w = 0

/-- Pyramid on the base `S` with apex `H`. -/
def pyr (S : Set E3) (H : E3) : Set E3 :=
  {y | ∃ x ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = AffineMap.lineMap H x t}

/-- The frustum of `pyr S H` cut off by the plane at ratio `k` from the apex. -/
def pfrustum (S : Set E3) (H : E3) (k : ℝ) : Set E3 :=
  {y | ∃ x ∈ S, ∃ t ∈ Set.Icc k 1, y = AffineMap.lineMap H x t}

/-- The cube `[0, a]³` and the two cylinders inscribed in it, with axes along the first two coordinates. -/
def cube0 (a : ℝ) : Set E3 := {x | ∀ i, x i ∈ Set.Icc 0 a}
def cylX (a : ℝ) : Set E3 := {x ∈ cube0 a | (x 1 - a / 2) ^ 2 + (x 2 - a / 2) ^ 2 ≤ (a / 2) ^ 2}
def cylY (a : ℝ) : Set E3 := {x ∈ cube0 a | (x 0 - a / 2) ^ 2 + (x 2 - a / 2) ^ 2 ≤ (a / 2) ^ 2}

lemma dist_sq (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma inner2 (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

lemma no_rat_sq5 : ¬ ∃ q : ℚ, q ^ 2 = 5 := by
  rintro ⟨q, hq⟩
  have hirr : Irrational (√(5 : ℝ)) := by simpa using Nat.prime_five.irrational_sqrt
  apply hirr
  refine ⟨|q|, ?_⟩
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  exact_mod_cast hq

lemma c35_aux (a : ℕ → ℝ) : ∀ n : ℕ, (∀ i < n, a i = 4 * a (i + 1)) →
    a 0 / 3 = ∑ i ∈ Finset.Icc 1 n, a i + a n / 3
  | 0 => fun _ => by simp
  | n + 1 => fun h => by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := c35_aux a n (fun i hi => h i (by omega))
    have := h n (by omega)
    linarith

lemma c36_alg (s t k L : ℝ) (hs : 0 < s) (ht : 0 < t) (hL : 0 < L)
    (h1 : s ^ 2 - 2 * s * k = L ^ 2 / 4) (h2 : t ^ 2 - 2 * t * k = 3 * L ^ 2 / 16) : 3 * s < 4 * t := by
  by_contra hc
  push_neg at hc
  have hf : s * t ^ 2 - s ^ 2 * t + L ^ 2 * t / 4 - 3 * L ^ 2 * s / 16 = 0 := by
    linear_combination s * h2 - t * h1
  have key : 3 * s * (s * t ^ 2 - s ^ 2 * t + L ^ 2 * t / 4 - 3 * L ^ 2 * s / 16)
      = 3 * s ^ 2 * t * (t - 3 * s / 4) + (3 * s - 4 * t) * (-3 * L ^ 2 * s / 16)
        + 4 * t * (-3 * s ^ 3 / 16) := by ring
  rw [hf, mul_zero] at key
  have e1 : 0 ≤ s ^ 2 * t * (3 * s / 4 - t) := by
    apply mul_nonneg (by positivity); linarith
  have e2 : 0 ≤ (3 * s - 4 * t) * (L ^ 2 * s) := mul_nonneg (by linarith) (by positivity)
  have e3 : 0 < t * s ^ 3 := by positivity
  nlinarith

lemma c36_poly (u0 u1 w0 w1 v0 v1 m0 m1 : ℝ) (hu : 0 < u0 ^ 2 + u1 ^ 2)
    (hiw : w0 * u0 + w1 * u1 = 0) (hiv : v0 * u0 + v1 * u1 = 0)
    (hC : (u0 / 2 - m0) ^ 2 + (u1 / 2 - m1) ^ 2 = (-u0 / 2 - m0) ^ 2 + (-u1 / 2 - m1) ^ 2)
    (hB : (w0 - m0) ^ 2 + (w1 - m1) ^ 2 = (-u0 / 2 - m0) ^ 2 + (-u1 / 2 - m1) ^ 2)
    (hZ : (v0 - u0 / 4 - m0) ^ 2 + (v1 - u1 / 4 - m1) ^ 2 = (-u0 / 2 - m0) ^ 2 + (-u1 / 2 - m1) ^ 2)
    (hside : 0 < (u0 * w1 - u1 * w0) * (u0 * v1 - u1 * v0)) :
    9 * (w0 ^ 2 + w1 ^ 2) < 16 * (v0 ^ 2 + v1 ^ 2) := by
  have him : u0 * m0 + u1 * m1 = 0 := by linear_combination (-1 / 2 : ℝ) * hC
  have h1 : (u0 * w1 - u1 * w0) ^ 2 - 2 * (u0 * w1 - u1 * w0) * (u0 * m1 - u1 * m0) =
      (u0 ^ 2 + u1 ^ 2) ^ 2 / 4 := by
    linear_combination (u0 ^ 2 + u1 ^ 2) * hB + ((u0 * m0 + u1 * m1) - (w0 * u0 + w1 * u1)) * hiw +
      ((w0 * u0 + w1 * u1) + (u0 ^ 2 + u1 ^ 2)) * him
  have h2 : (u0 * v1 - u1 * v0) ^ 2 - 2 * (u0 * v1 - u1 * v0) * (u0 * m1 - u1 * m0) =
      3 * (u0 ^ 2 + u1 ^ 2) ^ 2 / 16 := by
    linear_combination (u0 ^ 2 + u1 ^ 2) * hZ +
      (-(v0 * u0 + v1 * u1) + (u0 * m0 + u1 * m1) + (u0 ^ 2 + u1 ^ 2) / 2) * hiv +
      ((v0 * u0 + v1 * u1) + (u0 ^ 2 + u1 ^ 2) / 2) * him
  have hsB : (u0 ^ 2 + u1 ^ 2) * (w0 ^ 2 + w1 ^ 2) = (u0 * w1 - u1 * w0) ^ 2 := by
    linear_combination (w0 * u0 + w1 * u1) * hiw
  have hsZ : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) = (u0 * v1 - u1 * v0) ^ 2 := by
    linear_combination (v0 * u0 + v1 * u1) * hiv
  generalize u0 * w1 - u1 * w0 = s at *
  generalize u0 * v1 - u1 * v0 = t at *
  generalize u0 * m1 - u1 * m0 = k at *
  generalize u0 ^ 2 + u1 ^ 2 = L at *
  have k2 : 9 * s ^ 2 < 16 * t ^ 2 := by
    rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; simp at hside) with hs | hs
    · have ht : t < 0 := by nlinarith
      have := c36_alg (-s) (-t) (-k) L (by linarith) (by linarith) hu (by linear_combination h1)
        (by linear_combination h2)
      nlinarith
    · have ht : 0 < t := by nlinarith
      have := c36_alg s t k L hs ht hu h1 h2
      nlinarith
  have : L * (9 * (w0 ^ 2 + w1 ^ 2)) < L * (16 * (v0 ^ 2 + v1 ^ 2)) := by nlinarith
  exact lt_of_mul_lt_mul_left this hu.le

end Hb

open Hb

/-! ### Records -/

/-- hero-metrica-i-7 (Metrica I.7): "If there are two numbers AB, BC, the number contained by AB, BC will be the
side of the square on AB times the square on BC. For since as AB is to BC, so is the square on AB to the number
contained by AB, BC and that number to the square on BC, ..." -/
def c26 : Prop :=
  ∀ ab bc : ℕ, 0 < ab → 0 < bc →
    (ab * (ab * bc) = bc * ab ^ 2 ∧ ab * bc ^ 2 = bc * (ab * bc)) ∧
    ab ^ 2 * bc ^ 2 = (ab * bc) * (ab * bc) ∧ (ab * bc) ^ 2 = ab ^ 2 * bc ^ 2

theorem c26_true : c26 := by
  intro ab bc _ _
  refine ⟨⟨by ring, by ring⟩, by ring, by ring⟩

/-- hero-metrica-i-8b (Metrica I.8): "Since 720 has no rational side, we take the side with a very small
difference thus: since the square nearest to 720 is 729 with side 27, divide 720 by 27: 26 2/3; add 27: 53 2/3;
half of this: 26 1/2 1/3. So the side of 720 is very nearly 26 1/2 1/3, for 26 1/2 1/3 times itself is 720 1/36,
so the difference is 1/36 of a unit. If we want the difference to be smaller than 1/36, we put 720 1/36 in place
of 729 and doing the same we shall find the difference much smaller than 1/36." -/
def c27 : Prop :=
  (¬ ∃ q : ℚ, q ^ 2 = 720) ∧
  ((729 : ℤ) = 27 ^ 2 ∧ ∀ n : ℕ, |(720 : ℤ) - 729| ≤ |(720 : ℤ) - (n : ℤ) ^ 2|) ∧
  (720 : ℚ) / 27 = 26 + 2 / 3 ∧ (26 + 2 / 3 : ℚ) + 27 = 53 + 2 / 3 ∧ (53 + 2 / 3 : ℚ) / 2 = 26 + 1 / 2 + 1 / 3 ∧
  (26 + 1 / 2 + 1 / 3 : ℚ) ^ 2 = 720 + 1 / 36 ∧ (720 + 1 / 36 : ℚ) - 720 = 1 / 36 ∧
  |(((26 + 1 / 2 + 1 / 3 : ℚ) + 720 / (26 + 1 / 2 + 1 / 3)) / 2) ^ 2 - 720| < 1 / 36

theorem c27_true : c27 := by
  refine ⟨?_, ⟨by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · rintro ⟨q, hq⟩
    exact no_rat_sq5 ⟨q / 12, by rw [div_pow, hq]; norm_num⟩
  · intro n
    rcases le_or_gt n 26 with h | h
    · have h' : (n : ℤ) ≤ 26 := by exact_mod_cast h
      have : (n : ℤ) ^ 2 ≤ 676 := by nlinarith [(Int.natCast_nonneg n)]
      rw [abs_of_pos (by linarith : (0 : ℤ) < 720 - (n : ℤ) ^ 2)]
      norm_num; linarith
    · have h' : (27 : ℤ) ≤ n := by exact_mod_cast h
      have : (729 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      rw [abs_of_nonpos (by linarith : (720 : ℤ) - (n : ℤ) ^ 2 ≤ 0)]
      norm_num; linarith
  · norm_num [abs_lt]

/-- hero-metrica-i-8c (Metrica I.8): "The geometric proof of this is as follows: given the sides of a triangle,
to find its area. ... [the area is the side of the product of the half perimeter and its three excesses over the
sides]." -/
def c28 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    area (convexHull ℝ {A, B, C}) ^ 2 =
      (dist A B + dist B C + dist C A) / 2 * ((dist A B + dist B C + dist C A) / 2 - dist A B) *
        ((dist A B + dist B C + dist C A) / 2 - dist B C) * ((dist A B + dist B C + dist C A) / 2 - dist C A)

theorem c28_true : c28 := by
  intro A B C h
  rw [BookI.Prop43to46Aux.area_tri h]
  have hc : (dist A B + dist B C + dist C A) / 2 * ((dist A B + dist B C + dist C A) / 2 - dist A B) *
        ((dist A B + dist B C + dist C A) / 2 - dist B C) * ((dist A B + dist B C + dist C A) / 2 - dist C A)
      = (2 * dist A B ^ 2 * dist B C ^ 2 + 2 * dist B C ^ 2 * dist C A ^ 2 + 2 * dist C A ^ 2 * dist A B ^ 2
          - (dist A B ^ 2) ^ 2 - (dist B C ^ 2) ^ 2 - (dist C A ^ 2) ^ 2) / 16 := by ring
  rw [hc, dist_sq, dist_sq, dist_sq, div_pow, sq_abs]
  simp only [BookI.Prop43to46Aux.det2, PiLp.sub_apply]
  ring

/-- hero-metrica-i-14a (Metrica I.14): "The rhombus and the rhomboid have an evident measurement. For the sides of
each must be given and one diagonal; these being given, the rhombus will be composed of two isosceles triangles, the
rhomboid of two triangles either acute-angled or obtuse-angled, and therefore their area will be given."
(Parallelogram `ABCD` with `D = A + C - B`, diagonal `AC`; rhomboid as in Elements I def. 22.) -/
def c29 : Prop :=
  (∀ A B C A' B' C' : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![A', B', C'] →
    dist A B = dist A' B' → dist B C = dist B' C' → dist A C = dist A' C' →
    area (convexHull ℝ {A, B, C, A + C - B}) = area (convexHull ℝ {A', B', C', A' + C' - B'})) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist B C →
    dist B A = dist B C ∧ dist (A + C - B) A = dist (A + C - B) C) ∧
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B ≠ dist B C → ∠ A B C ≠ Real.pi / 2 →
    (Acute A B C ∨ Obtuse A B C) ∧ (Acute A (A + C - B) C ∨ Obtuse A (A + C - B) C))

theorem c29_false : ¬ c29 := by
  rintro ⟨-, -, h⟩
  set A : Pt := !₂[0, 0]
  set B : Pt := !₂[2, 0]
  set C : Pt := !₂[1, 1]
  have hind : AffineIndependent ℝ ![A, B, C] := by
    rw [BookI.Prop43to46Aux.affInd_iff]
    simp [BookI.Prop43to46Aux.det2, A, B, C]
  have hAB : dist A B ≠ dist B C := by
    intro he
    have := congrArg (· ^ 2) he
    simp only [dist_sq, A, B, C] at this
    norm_num at this
  have hang : ∠ A B C ≠ Real.pi / 2 := by
    rw [Ne, EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [inner2, A, B, C]
    norm_num
  have hC : ∠ A C B = Real.pi / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [inner2, A, B, C]
    norm_num
  have hBA : B ≠ A := by
    intro he; have := congrArg (· 0) he; simp [A, B] at this
  have hCA : C ≠ A := by
    intro he; have := congrArg (· 0) he; simp [A, C] at this
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C hBA
  rw [EuclideanGeometry.angle_comm B C A, EuclideanGeometry.angle_comm C A B] at hsum
  have n1 := EuclideanGeometry.angle_nonneg B A C
  have n2 := EuclideanGeometry.angle_nonneg A B C
  rcases (h A B C hind hAB hang).1 with ⟨-, -, h3⟩ | h3 | h3 | h3
  · linarith
  · linarith
  · linarith
  · linarith

/-- hero-metrica-i-16b (Metrica I.16 end): "If we must also state the area of an arbitrary quadrilateral, taking its
sides, we shall have to take one diagonal as well ... Without one diagonal it will be impossible to state the area of
the quadrilateral; for with the same sides given the area of the quadrilateral changes as it is pushed into a rhombus
shape and drawn aside on the same sides." Both asserted clauses (R10): every convex quadrilateral can be changed into
one with the same sides and a different area; and the sides with one diagonal determine the area. -/
def c30 : Prop :=
  (∀ a b c d : Pt, Quad a b c d → ∃ a' b' c' d' : Pt, Quad a' b' c' d' ∧
    dist a' b' = dist a b ∧ dist b' c' = dist b c ∧ dist c' d' = dist c d ∧ dist d' a' = dist d a ∧
    area (convexHull ℝ {a', b', c', d'}) ≠ area (convexHull ℝ {a, b, c, d})) ∧
  (∀ a b c d a' b' c' d' : Pt, Quad a b c d → Quad a' b' c' d' →
    dist a' b' = dist a b → dist b' c' = dist b c → dist c' d' = dist c d → dist d' a' = dist d a →
    dist a' c' = dist a c → area (convexHull ℝ {a', b', c', d'}) = area (convexHull ℝ {a, b, c, d}))

/-- hero-metrica-l-i-18 (Metrica, lemma to I.17): "Let ABC be a right-angled triangle having the angle at C right
and the angle at A two fifths of a right angle. To show that the square on BA, AC together is five times the
square on AC." -/
def c31 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B C A = Real.pi / 2 → ∠ B A C = 2 / 5 * (Real.pi / 2) →
    (dist B A + dist A C) ^ 2 = 5 * dist A C ^ 2

theorem c31_true : c31 := by
  intro A B C _ hC hA
  have h := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two hC
  rw [EuclideanGeometry.angle_comm C A B, hA, show 2 / 5 * (Real.pi / 2) = Real.pi / 5 by ring,
    Real.cos_pi_div_five] at h
  rw [← h]
  have hs : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (-(dist B A) ^ 2 / 4) * hs

/-- hero-metrica-i-18a (Metrica I.18): "But since in numbers it is not possible to find a square five times a
square, ..." -/
def c32 : Prop := ¬ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ^ 2 = 5 * n ^ 2

theorem c32_true : c32 := by
  rintro ⟨m, n, _, hn, h⟩
  apply no_rat_sq5
  refine ⟨(m : ℚ) / n, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by positivity
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hn')]
  exact_mod_cast h

/-- hero-metrica-i-26b (Metrica I.26): "The same Archimedes shows in the work on plinthides and cylinders that the
perimeter of every circle has to the diameter a ratio greater than that of 211875 to 67441 and less than that of
197888 to 62351." (Numbers as transmitted; the ratio of perimeter to diameter is `π`.) -/
def c34 : Prop := (211875 : ℝ) / 67441 < Real.pi ∧ Real.pi < 197888 / 62351

theorem c34_false : ¬ c34 := by
  rintro ⟨h, -⟩
  have := Real.pi_lt_d4
  norm_num at this h
  linarith

/-- hero-metrica-i-27 (Metrica I.27): "Let there be any number of magnitudes A, B, C, D, or even more, each four
times the next, beginning from the greatest A; I say that the third of A is equal to B, C, D together with the
third of D." (Magnitudes `a 0, ..., a n`, at least four.) -/
def c35 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℕ → ℝ, (∀ i ≤ n, 0 < a i) → (∀ i < n, a i = 4 * a (i + 1)) →
    a 0 / 3 = ∑ i ∈ Finset.Icc 1 n, a i + a n / 3

theorem c35_true : c35 := fun n _ a _ h => c35_aux a n h

/-- hero-metrica-i-28 (Metrica I.28): "Let ABC be a segment of a circle, and from the middle of AC let DB be at
right angles, and from the middle of AD let EZ be at right angles. [I say] that BD is less than four thirds of EZ."
(`O` the centre; `B`, `Z` on the arc, on the same side of `AC`.) -/
def c36 : Prop :=
  ∀ O A C B Z D E : Pt, A ≠ C → dist C O = dist A O → dist B O = dist A O → dist Z O = dist A O →
    D = midpoint ℝ A C → E = midpoint ℝ A D →
    inner ℝ (B - D) (C - A) = 0 → inner ℝ (Z - E) (C - A) = 0 → line[ℝ, A, C].SSameSide B Z →
    dist B D < 4 / 3 * dist Z E

set_option maxHeartbeats 1000000 in
theorem c36_true : c36 := by
  intro O A C B Z D E hAC hC hB hZ hD hE hiB hiZ hside
  have hss := BookI.Prop39to42Aux.sameSide_cross hAC hside
  simp only [BookI.Prop39to42Aux.cross, PiLp.sub_apply] at hss
  have d0 : D 0 = (A 0 + C 0) / 2 := by rw [hD, midpoint_eq_smul_add]; simp; ring
  have d1 : D 1 = (A 1 + C 1) / 2 := by rw [hD, midpoint_eq_smul_add]; simp; ring
  have e0 : E 0 = (3 * A 0 + C 0) / 4 := by rw [hE, midpoint_eq_smul_add]; simp [d0]; ring
  have e1 : E 1 = (3 * A 1 + C 1) / 4 := by rw [hE, midpoint_eq_smul_add]; simp [d1]; ring
  rw [inner2] at hiB hiZ
  simp only [PiLp.sub_apply] at hiB hiZ
  have hC2 := congrArg (· ^ 2) hC
  have hB2 := congrArg (· ^ 2) hB
  have hZ2 := congrArg (· ^ 2) hZ
  simp only [dist_sq] at hC2 hB2 hZ2
  have hu : 0 < (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
    by_contra hc
    apply hAC
    have h0 : C 0 - A 0 = 0 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
    have h1 : C 1 - A 1 = 0 := by nlinarith [sq_nonneg (C 0 - A 0), sq_nonneg (C 1 - A 1)]
    ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  have key := c36_poly (C 0 - A 0) (C 1 - A 1) (B 0 - D 0) (B 1 - D 1) (Z 0 - E 0) (Z 1 - E 1)
    (O 0 - D 0) (O 1 - D 1) hu hiB hiZ
    (by simp only [d0, d1]; linear_combination hC2)
    (by simp only [d0, d1]; linear_combination hB2)
    (by simp only [d0, d1, e0, e1]; linear_combination hZ2)
    (by simp only [d0, d1, e0, e1]; convert hss using 1; ring)
  rw [← dist_sq, ← dist_sq] at key
  have hBD := dist_nonneg (x := B) (y := D)
  have hZE := dist_nonneg (x := Z) (y := E)
  by_contra hc
  push_neg at hc
  have := mul_self_le_mul_self (by positivity) hc
  nlinarith

/-- hero-metrica-i-29 (Metrica I.29): "Let there be a segment on AC, and from the middle of AC let DB be at right
angles, and let the arcs AB, BC be bisected at E, Z, and let AB, BC, AE, EB, BZ, ZC be joined. [I say] that the
triangle ABC is less than four times the triangles AEB, BZC." -/
def c37 : Prop :=
  ∀ O A C B E Z D : Pt, A ≠ C → dist C O = dist A O → dist B O = dist A O → dist E O = dist A O →
    dist Z O = dist A O → D = midpoint ℝ A C → inner ℝ (B - D) (C - A) = 0 → B ∉ line[ℝ, A, C] →
    dist E A = dist E B → line[ℝ, A, B].SOppSide E C → dist Z B = dist Z C → line[ℝ, B, C].SOppSide Z A →
    area (convexHull ℝ {A, B, C}) < 4 * (area (convexHull ℝ {A, E, B}) + area (convexHull ℝ {B, Z, C}))

/-- hero-metrica-i-32a (Metrica I.32): "Every segment of a circle is greater than four thirds of the triangle
having the same base as it and equal height. Let ABC be a segment of a circle and from the middle of AC let DB be
drawn at right angles and AB, BC be joined. I say that the segment ABC is greater than four thirds of the triangle
ABC." -/
def c38 : Prop :=
  ∀ O A C B D : Pt, A ≠ C → dist C O = dist A O → dist B O = dist A O → D = midpoint ℝ A C →
    inner ℝ (B - D) (C - A) = 0 → B ∉ line[ℝ, A, C] →
    4 / 3 * area (convexHull ℝ {A, B, C}) < area {X : Pt | dist X O ≤ dist A O ∧ line[ℝ, A, C].WSameSide X B}

/-- hero-metrica-i-32c (Metrica I.32): "For Archimedes showed in the Method that every segment bounded by a straight
line and a section of a right-angled cone, that is a parabola, is four thirds of the triangle having the same base
as it and equal height." -/
def c39 : Prop :=
  ∀ (P : OldestOpen.Archimedes.QP.Parabola) (s t : ℝ) (X : Pt), s < t →
    OldestOpen.Archimedes.QP.perp X (P.base s t) = P.height s t →
    area (P.region s t) = 4 / 3 * area (convexHull ℝ {P.pt s, P.pt t, X})

theorem c39_true : c39 := OldestOpen.Archimedes.QP.Prop24_true

/-- hero-metrica-l-i-32 (Metrica, lemma to I.32): "Let AB be equal to H, and BC to Θ, K, Λ, N, M, Ξ, and let AB be
less than three times BC; how, by conversion, is AC, that is H with Θ, K, Λ, N, M, Ξ, greater than four thirds of
AB, that is of H?" -/
def c40 : Prop := ∀ ab bc : ℝ, 0 < ab → 0 < bc → ab < 3 * bc → 4 / 3 * ab < ab + bc

theorem c40_true : c40 := by
  intro ab bc _ _ h
  linarith

/-- hero-metrica-ii-3 (Metrica II.3): "Let it be required to measure a parallelepiped solid having its height not at
right angles to the base; for the sake of argument let its base be the equilateral and equiangular hexagon ABCDEZ,
AB being 10 units, and the perpendicular drawn from the top to the plane of the base 8 units ... Since parallelepiped
solids on the same base and under the same height are equal to one another, ... so one must take the area of the
hexagon and multiply by the said perpendicular ... And whatever base the solid has, it is measured in the same way."
(The base `R` placed in the plane `emb O u w`, the top its translate by `v`, `v` not at right angles to the
base, as the source supposes, R17.) -/
def c41 : Prop :=
  ∀ (O u w v : E3) (R : Set Pt), Ortho u w → Rectilineal R →
    0 < Metric.infDist (O + v) (Set.range (emb O u w)) → (inner ℝ v u ≠ 0 ∨ inner ℝ v w ≠ 0) →
      vol {y | ∃ p ∈ R, ∃ t ∈ Set.Icc (0 : ℝ) 1, y = emb O u w p + t • v} =
        area R * Metric.infDist (O + v) (Set.range (emb O u w))

/-- hero-metrica-ii-6b (Metrica II.6): "Since the solid of the frustum of the pyramid is composed of ... the solid
of the frustum is the area of the triangle ΞΛΓ [whose sides are the halves of AC + DZ, AB + DE, BC + EZ] together
with the twelfth part of the triangle BHΘ [whose sides are the differences] multiplied by the perpendicular."
(Frustum `ABC DEZ` of the pyramid with apex `G`, top cut at ratio `k`.) -/
def c42 : Prop :=
  ∀ (A B C G : E3) (k : ℝ), AffineIndependent ℝ ![A, B, C, G] → 0 < k → k < 1 →
    let D := AffineMap.lineMap G A k
    let E := AffineMap.lineMap G B k
    let Z := AffineMap.lineMap G C k
    vol (convexHull ℝ {A, B, C, D, E, Z}) =
      Metric.infDist D (affineSpan ℝ {A, B, C}) *
        (heron ((dist A B + dist D E) / 2) ((dist B C + dist E Z) / 2) ((dist C A + dist Z D) / 2) +
          heron (dist A B - dist D E) (dist B C - dist E Z) (dist C A - dist Z D) / 12)

/-- hero-metrica-ii-7 (Metrica II.7): "To measure a solid bounded by planes having triangular bases. Let the solid
have base the triangle ABC, top DEZ parallel to ABC, and planes ABDE, BCEZ, ACDZ ... Since BC is greater [than EZ],
BE, CZ produced will meet; let them meet at H. I say that AD produced will also meet at H ... as BC is to EZ, so is
CH to HZ, that is ΘH to HK ... so measuring the whole pyramid we shall subtract the one cut off, and declare the rest
the solid of the frustum. And in general every frustum of a pyramid having any base whatever is measured in the
same way ... measuring the whole pyramid we shall take away the one cut off." (Second clause: the base a rectilineal
figure `R` in a plane, apex `H`, cut at ratio `k` from the apex.) -/
def c43 : Prop :=
  (∀ A B C D E Z : E3, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, Z] →
    (affineSpan ℝ {D, E, Z}).Parallel (affineSpan ℝ {A, B, C}) → D ∉ affineSpan ℝ {A, B, C} →
    D ∈ affineSpan ℝ {A, B, E} → Z ∈ affineSpan ℝ {B, C, E} → Z ∈ affineSpan ℝ {A, C, D} →
    (∃ P, Sbtw ℝ A P E ∧ Sbtw ℝ B P D) → dist E Z < dist B C →
    ∃ H : E3, H ∈ line[ℝ, B, E] ∧ H ∈ line[ℝ, C, Z] ∧ H ∈ line[ℝ, A, D] ∧
      dist B C / dist E Z = dist C H / dist H Z ∧
      dist C H / dist H Z = Metric.infDist H (affineSpan ℝ {A, B, C}) / Metric.infDist H (affineSpan ℝ {D, E, Z}) ∧
      vol (convexHull ℝ {A, B, C, D, E, Z}) = vol (convexHull ℝ {H, A, B, C}) - vol (convexHull ℝ {H, D, E, Z})) ∧
  (∀ (O u w H : E3) (R : Set Pt) (k : ℝ), Ortho u w → Rectilineal R →
    0 < Metric.infDist H (Set.range (emb O u w)) → 0 < k → k < 1 →
    vol (pfrustum (emb O u w '' R) H k) =
      vol (pyr (emb O u w '' R) H) - vol (pyr ((fun x => AffineMap.lineMap H x k) '' (emb O u w '' R)) H))

/-- hero-metrica-ii-8b (Metrica II.8): "Let it be required to measure a solid bounded by rectilineal planes, whose
base is the rectangle ABCD and top the rectangle EZHΘ, similar to ABCD or not ... the said solid will be cut into a
parallelepiped whose base is the rectangle on the half-sums ... and the third of the [rectangle on the
half-differences] ... the height of the solid is given; so the original solid is given." (Base `ABCD`, `C = B + (D - A)`; top `EFGH` with `EF = s·AB`, `EH = t·AD`, `0 < s, t < 1` (strictly
smaller: Hero's proof bisects `BK` and `ΓΛ`, R17), its sides parallel to the base's.) -/
def c44 : Prop :=
  ∀ (A B D E : E3) (s t : ℝ), A ≠ B → A ≠ D → inner ℝ (B - A) (D - A) = 0 → 0 < s → s < 1 → 0 < t → t < 1 →
    E ∉ affineSpan ℝ {A, B, D} →
    let C := B + (D - A)
    let F := E + s • (B - A)
    let H := E + t • (D - A)
    let G := F + (H - E)
    vol (convexHull ℝ {A, B, C, D, E, F, G, H}) =
      ((dist A B + dist E F) / 2 * ((dist B C + dist F G) / 2) +
        1 / 3 * ((dist A B - dist E F) / 2 * ((dist B C - dist F G) / 2))) *
      Metric.infDist E (affineSpan ℝ {A, B, D} : Set E3)

/-- hero-metrica-ii-10 (Metrica II.10): "It is also possible to measure the frustum of a cone otherwise ... Let there
be a frustum of a cone with A, B the centres of the bases and AB the axis, and let the axis and the diameters of the
bases be given. I say that the solid of the frustum is given. Let C be the apex of the cone; it is on a straight line
with A, B ... the ratio of DE to ZH is given, so also of DC to CZ, that is BC to CA, and separando of BA to AC ...
measure the cone with base the circle about B and apex C, and subtract the cone with base the circle about A and
apex C, and declare the rest the solid of the frustum." (Radius `R` at `B`, `r` at `A`.) -/
def c45 : Prop :=
  ∀ (A B : E3) (r R : ℝ), A ≠ B → 0 < r → r < R →
    ∃ C : E3, Sbtw ℝ C A B ∧ dist B C / dist C A = (2 * R) / (2 * r) ∧
      dist B A / dist A C = (2 * R - 2 * r) / (2 * r) ∧
      vol (frustum A B r R) = vol (cone C B R) - vol (cone C A r)

/-- hero-metrica-ii-15 (Metrica II.15): "The same Archimedes shows in the same book that if two cylinders are thrust
into a cube, having their bases touching the sides of the cube, the common part of the cylinders will be two thirds
of the cube ... The cube has an evident measurement: one must cube the given units of its side and declare that its
solid." (The cube of side `a` and the cylinders, moved anywhere by a rigid motion `f`.) -/
def c46 : Prop :=
  ∀ (a : ℝ) (f : E3 ≃ᵃⁱ[ℝ] E3), 0 < a →
    vol (f '' (cylX a ∩ cylY a)) = 2 / 3 * vol (f '' cube0 a) ∧ vol (f '' cube0 a) = a ^ 3

/-- hero-metrica-iii-4a (Metrica III.4): "Given a triangle ABC, to take from it a triangle DEZ given in magnitude,
so that the remaining triangles ADE, BDZ, CEZ are equal to one another. If AB, BC, CA are cut at D, Z, E so that as
AD is to DB, so is BZ to ZC and CE to EA, the triangles ADE, BDZ, ZCE will be equal to one another." -/
def c47 : Prop :=
  ∀ A B C D Z E : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A D B → Sbtw ℝ B Z C → Sbtw ℝ C E A →
    dist A D / dist D B = dist B Z / dist Z C → dist B Z / dist Z C = dist C E / dist E A →
    area (convexHull ℝ {A, D, E}) = area (convexHull ℝ {B, D, Z}) ∧
      area (convexHull ℝ {B, D, Z}) = area (convexHull ℝ {Z, C, E})

theorem c47_true : c47 := by
  intro A B C D Z E _ hD hZ hE r1 r2
  obtain ⟨⟨p, ⟨hp0, hp1⟩, rfl⟩, hDA, hDB⟩ := hD
  obtain ⟨⟨q, ⟨hq0, hq1⟩, rfl⟩, hZB, hZC⟩ := hZ
  obtain ⟨⟨w, ⟨hw0, hw1⟩, rfl⟩, hEC, hEA⟩ := hE
  have np0 : p ≠ 0 := by rintro rfl; simp at hDA
  have np1 : p ≠ 1 := by rintro rfl; simp at hDB
  have nq0 : q ≠ 0 := by rintro rfl; simp at hZB
  have nq1 : q ≠ 1 := by rintro rfl; simp at hZC
  have nw0 : w ≠ 0 := by rintro rfl; simp at hEC
  have nw1 : w ≠ 1 := by rintro rfl; simp at hEA
  have hAB : A ≠ B := by rintro rfl; simp at hDA
  have hBC : B ≠ C := by rintro rfl; simp at hZB
  have hCA : C ≠ A := by rintro rfl; simp at hEC
  have ratio : ∀ (X Y : Pt) (c : ℝ), X ≠ Y → 0 < c → c < 1 →
      dist X (AffineMap.lineMap X Y c) / dist (AffineMap.lineMap X Y c) Y = c / (1 - c) := by
    intro X Y c hXY h0 h1
    rw [dist_comm X, dist_lineMap_left, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos h0, abs_of_pos (by linarith)]
    have : 0 < dist X Y := dist_pos.mpr hXY
    field_simp
  rw [ratio A B p hAB (lt_of_le_of_ne hp0 (Ne.symm np0)) (lt_of_le_of_ne hp1 np1),
    ratio B C q hBC (lt_of_le_of_ne hq0 (Ne.symm nq0)) (lt_of_le_of_ne hq1 nq1)] at r1
  rw [ratio B C q hBC (lt_of_le_of_ne hq0 (Ne.symm nq0)) (lt_of_le_of_ne hq1 nq1),
    ratio C A w hCA (lt_of_le_of_ne hw0 (Ne.symm nw0)) (lt_of_le_of_ne hw1 nw1)] at r2
  have e1 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm np1)
  have e2 : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm nq1)
  have e3 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm nw1)
  rw [div_eq_div_iff e1 e2] at r1
  rw [div_eq_div_iff e2 e3] at r2
  have hpq : q = p := by linarith
  have hqw : w = p := by linarith
  rw [hpq, hqw]
  simp only [BookI.Prop39to42Aux.area_tri]
  have k1 : BookI.Prop39to42Aux.cross (A - AffineMap.lineMap A B p) (AffineMap.lineMap C A p - AffineMap.lineMap A B p)
      = -(p * (1 - p)) * BookI.Prop39to42Aux.cross (B - A) (C - A) := by
    simp [BookI.Prop39to42Aux.cross, AffineMap.lineMap_apply]; ring
  have k2 : BookI.Prop39to42Aux.cross (B - AffineMap.lineMap A B p) (AffineMap.lineMap B C p - AffineMap.lineMap A B p)
      = p * (1 - p) * BookI.Prop39to42Aux.cross (B - A) (C - A) := by
    simp [BookI.Prop39to42Aux.cross, AffineMap.lineMap_apply]; ring
  have k3 : BookI.Prop39to42Aux.cross (AffineMap.lineMap B C p - C) (AffineMap.lineMap C A p - C)
      = -(p * (1 - p)) * BookI.Prop39to42Aux.cross (B - A) (C - A) := by
    simp [BookI.Prop39to42Aux.cross, AffineMap.lineMap_apply]; ring
  rw [k1, k2, k3, neg_mul, abs_neg]
  exact ⟨rfl, rfl⟩

/-- hero-metrica-iii-10 (Metrica III.10): "Given a triangle ABC and one of its sides BC produced, from a given point
D to draw DE dividing the triangle ABC in a given ratio. ... for the ratio of the triangle AEZ to the quadrilateral
ZEBC is given ... this has been shown in the second book of the Cutting off of an Area." (`E` on `AB`, `Z` on `AC`,
on one straight line with `D`; ratio `PQ : RT`.) -/
def c48 : Prop :=
  ∀ A B C D P Q R T : Pt, AffineIndependent ℝ ![A, B, C] → (Sbtw ℝ B C D ∨ Sbtw ℝ C B D) → P ≠ Q → R ≠ T →
    ∃ E Z : Pt, Constructible {A, B, C, D, P, Q, R, T} E ∧ Constructible {A, B, C, D, P, Q, R, T} Z ∧
      Wbtw ℝ A E B ∧ Wbtw ℝ A Z C ∧ Z ∈ line[ℝ, D, E] ∧ D ≠ E ∧
      area (convexHull ℝ {A, E, Z}) / (area (convexHull ℝ {A, B, C}) - area (convexHull ℝ {A, E, Z})) =
        dist P Q / dist R T

/-- hero-metrica-iii-11 (Metrica III.11): "Given a quadrilateral ABCD and AD cut at E, to draw EZ cutting the
quadrilateral ABCD in the ratio of AE to DE ... and the whole quadrilateral ABZE has to EZDC the same ratio as AE to
ED." (`Z` on `BC`.) -/
def c49 : Prop :=
  ∀ A B C D E : Pt, Quad A B C D → Sbtw ℝ A E D →
    ∃ Z : Pt, Constructible {A, B, C, D, E} Z ∧ Wbtw ℝ B Z C ∧
      area (convexHull ℝ {A, B, Z, E}) / area (convexHull ℝ {E, Z, C, D}) = dist A E / dist E D

/-- hero-metrica-iii-12 (Metrica III.12): "With the same suppositions let any point E be given, and let it be
required to draw EZ dividing the quadrilateral in the given ratio." (`E` on `AD`, as "the same being supposed" of III.11 and Hero's construction (dividing `AD` at `H`, `HZ`
parallel to `EΘ`) require, R17; `Z` on another side; the part on `A`'s side of `EZ` is to the rest in the given ratio
`KL : MN`, as in III.11.) -/
def c50 : Prop :=
  ∀ A B C D E K L M N : Pt, Quad A B C D → Sbtw ℝ A E D → K ≠ L → M ≠ N →
    ∃ Z : Pt, Constructible {A, B, C, D, E, K, L, M, N} Z ∧
      (Wbtw ℝ A Z B ∨ Wbtw ℝ B Z C ∨ Wbtw ℝ C Z D) ∧ Z ∉ line[ℝ, A, D] ∧
      area (convexHull ℝ {A, B, C, D} ∩ {X | X ∈ line[ℝ, E, Z] ∨ (line[ℝ, E, Z]).SSameSide X A}) /
        area (convexHull ℝ {A, B, C, D} ∩ {X | X ∈ line[ℝ, E, Z] ∨ (line[ℝ, E, Z]).SOppSide X A}) =
        dist K L / dist M N

end OldestOpen.Listed.r3u35
