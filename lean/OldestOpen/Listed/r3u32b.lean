import Mathlib
import OldestOpen.Euclid.BookI

/-!
Unit r3u32, half b.

Conventions:
* Plane geometry in `OldestOpen.Euclid.Pt`; area is Lebesgue measure (`OldestOpen.Euclid.area`).
* A circle of radius `r` has circumference `2 π r`; the disk it bounds is `Metric.closedBall O r`.
* A square `X X' Y' Y` on the side `XY` is as in `BookI.area_square_on` (equilateral, four right angles),
  with `X ≠ Y`; its region is the convex hull of its vertices. A rectangle `PQRS` (`Hb.IsRect`) has
  `P ≠ Q`, `P ≠ S`, `PQ = RS` and right angles at `P` and `Q`; perimeter `2 (PQ + PS)`.
* A triangle is three affinely independent points; its region is their convex hull.
* A polygon (a field's boundary, Frontinus) is a simple polygon `P : Fin n → Pt` (`Hb.SimplePoly`), its region
  the boundary together with the bounded complementary components (`Hb.region`).
* Quintilian's "places" in I.10.39-40 and I.10.45 are polygons (strictly convex, counterclockwise); his
  comparisons in I.10.41 use squares and triangles.
-/

namespace OldestOpen.Listed.r3u32

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Euclid.BookI.Prop47to48Aux
open scoped Real

namespace Hb

/-- A rectangle `PQRS`. -/
def IsRect (P Q R S : Pt) : Prop :=
  P ≠ Q ∧ P ≠ S ∧ dist P Q = dist R S ∧ ∠ S P Q = π / 2 ∧ ∠ P Q R = π / 2

/-- A square `X X' Y' Y` on the side `XY`. -/
def IsSq (X X' Y' Y : Pt) : Prop :=
  X ≠ Y ∧ (dist X X' = dist X' Y' ∧ dist X' Y' = dist Y' Y ∧ dist Y' Y = dist Y X ∧
      ∠ Y X X' = π / 2 ∧ ∠ X X' Y' = π / 2 ∧ ∠ X' Y' Y = π / 2 ∧ ∠ Y' Y X = π / 2)

/-- A triangle. -/
def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

/-- Perimeter of a triangle. -/
noncomputable def perim3 (a b c : Pt) : ℝ := dist a b + dist b c + dist c a

/-- A simple polygon with `n ≥ 3` vertices. -/
def SimplePoly {n : ℕ} (P : Fin n → Pt) : Prop :=
  3 ≤ n ∧ Function.Injective P ∧
    (∀ i, ¬ Collinear ℝ {P ((finRotate n).symm i), P i, P (finRotate n i)}) ∧
    ∀ i j, i ≠ j → segment ℝ (P i) (P (finRotate n i)) ∩ segment ℝ (P j) (P (finRotate n j)) ⊆
      ({P i, P (finRotate n i)} : Set Pt) ∩ {P j, P (finRotate n j)}

/-- Boundary of a polygon. -/
def bdry {n : ℕ} (P : Fin n → Pt) : Set Pt := ⋃ i, segment ℝ (P i) (P (finRotate n i))

/-- Region enclosed by a polygon: its boundary and the bounded components of the complement. -/
def region {n : ℕ} (P : Fin n → Pt) : Set Pt :=
  bdry P ∪ {x | x ∉ bdry P ∧ Bornology.IsBounded (connectedComponentIn (bdry P)ᶜ x)}

/-- Angle of a polygon at vertex `i`. -/
noncomputable def ang {n : ℕ} (P : Fin n → Pt) (i : Fin n) : ℝ :=
  ∠ (P ((finRotate n).symm i)) (P i) (P (finRotate n i))

/-- A point by coordinates. -/
def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

lemma pt0 (x y : ℝ) : pt x y 0 = x := rfl
lemma pt1 (x y : ℝ) : pt x y 1 = y := rfl

lemma dist_pt {x y x' y' a : ℝ} (ha : 0 ≤ a) (h : (x - x') ^ 2 + (y - y') ^ 2 = a ^ 2) :
    dist (pt x y) (pt x' y') = a := by
  have h2 := dist_sq_coord (pt x y) (pt x' y')
  rw [pt0, pt0, pt1, pt1, h] at h2
  exact (pow_left_inj₀ dist_nonneg ha two_ne_zero).1 h2

lemma axis_rect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRect (pt 0 0) (pt a 0) (pt a b) (pt 0 b) ∧ dist (pt 0 0) (pt a 0) = a ∧
      dist (pt 0 0) (pt 0 b) = b := by
  have d1 : dist (pt 0 0) (pt a 0) = a := dist_pt ha.le (by ring)
  have d2 : dist (pt 0 0) (pt 0 b) = b := dist_pt hb.le (by ring)
  have d3 : dist (pt a b) (pt 0 b) = a := dist_pt ha.le (by ring)
  refine ⟨⟨?_, ?_, by rw [d1, d3], ?_, ?_⟩, d1, d2⟩
  · intro h; have := congrArg (fun p : Pt => p 0) h; simp only [pt0] at this; linarith
  · intro h; have := congrArg (fun p : Pt => p 1) h; simp only [pt1] at this; linarith
  · rw [angle_eq_pi_div_two_iff_coord]; simp only [pt0, pt1]; ring
  · rw [angle_eq_pi_div_two_iff_coord]; simp only [pt0, pt1]; ring

lemma rect_area {P Q R S : Pt} (h : IsRect P Q R S) :
    area (convexHull ℝ {P, Q, R, S}) = dist P Q * dist P S :=
  area_rectangle h.2.2.1 h.2.2.2.1 h.2.2.2.2

lemma area_disk (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall O r) = π * r ^ 2 := by
  unfold area
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma area_nonneg (s : Set Pt) : 0 ≤ area s := ENNReal.toReal_nonneg

/-- Heron's formula, in the form `16 A² = p (-a+b+c)(a-b+c)(a+b-c)`. -/
lemma heron {a b c : Pt} (h : Tri a b c) :
    16 * area (convexHull ℝ {a, b, c}) ^ 2 =
      (dist b c + dist c a + dist a b) * ((-dist b c + dist c a + dist a b) *
        (dist b c - dist c a + dist a b) * (dist b c + dist c a - dist a b)) := by
  rw [BookI.Prop43to46Aux.area_tri h, div_pow, sq_abs]
  have hx := dist_sq_coord b c
  have hy := dist_sq_coord c a
  have hz := dist_sq_coord a b
  set x := dist b c
  set y := dist c a
  set z := dist a b
  have e : (x + y + z) * ((-x + y + z) * (x - y + z) * (x + y - z)) =
      2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2 - (x ^ 2) ^ 2 - (y ^ 2) ^ 2 - (z ^ 2) ^ 2 := by
    ring
  rw [e, hx, hy, hz]
  simp only [BookI.Prop43to46Aux.det2, PiLp.sub_apply]
  ring

lemma sos3 (α β γ : ℝ) : (α + β + γ) ^ 3 - 27 * (α * β * γ) =
    ((α + β + 7 * γ) * (α - β) ^ 2 + (β + γ + 7 * α) * (β - γ) ^ 2 + (γ + α + 7 * β) * (γ - α) ^ 2) / 2 := by
  ring

lemma amgm3 {α β γ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) : 27 * (α * β * γ) ≤ (α + β + γ) ^ 3 := by
  have := sos3 α β γ
  nlinarith [mul_nonneg (by linarith : 0 ≤ α + β + 7 * γ) (sq_nonneg (α - β)),
    mul_nonneg (by linarith : 0 ≤ β + γ + 7 * α) (sq_nonneg (β - γ)),
    mul_nonneg (by linarith : 0 ≤ γ + α + 7 * β) (sq_nonneg (γ - α))]

lemma amgm3_lt {α β γ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (hne : α ≠ β ∨ β ≠ γ) :
    27 * (α * β * γ) < (α + β + γ) ^ 3 := by
  have := sos3 α β γ
  have n1 := mul_nonneg (by linarith : 0 ≤ α + β + 7 * γ) (sq_nonneg (α - β))
  have n2 := mul_nonneg (by linarith : 0 ≤ β + γ + 7 * α) (sq_nonneg (β - γ))
  have n3 := mul_nonneg (by linarith : 0 ≤ γ + α + 7 * β) (sq_nonneg (γ - α))
  rcases hne with h | h
  · have hs : 0 < α + β := by
      rcases lt_or_eq_of_le ha with h' | h'
      · linarith
      · have : 0 < β := lt_of_le_of_ne hb (fun e => h (h'.symm.trans e)); linarith
    have := mul_pos (by linarith : 0 < α + β + 7 * γ) (pow_pos_of_ne_zero (sub_ne_zero.2 h))
    nlinarith
  · have hs : 0 < β + γ := by
      rcases lt_or_eq_of_le hb with h' | h'
      · linarith
      · have : 0 < γ := lt_of_le_of_ne hc (fun e => h (h'.symm.trans e)); linarith
    have := mul_pos (by linarith : 0 < β + γ + 7 * α) (pow_pos_of_ne_zero (sub_ne_zero.2 h))
    nlinarith
where
  pow_pos_of_ne_zero {t : ℝ} (ht : t ≠ 0) : 0 < t ^ 2 := by positivity

/-- Triangle inequalities for the three sides. -/
lemma tri_ineq (a b c : Pt) :
    0 ≤ -dist b c + dist c a + dist a b ∧ 0 ≤ dist b c - dist c a + dist a b ∧
      0 ≤ dist b c + dist c a - dist a b := by
  have t1 := dist_triangle b a c
  have t2 := dist_triangle c b a
  have t3 := dist_triangle a c b
  rw [dist_comm b a, dist_comm a c] at t1
  rw [dist_comm c b, dist_comm b a] at t2
  rw [dist_comm a c, dist_comm c b] at t3
  refine ⟨by linarith, by linarith, by linarith⟩

lemma tri_ne {a b c : Pt} (h : Tri a b c) : a ≠ b := by
  have := h.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
  simpa using this

/-- `27 · 16 A² ≤ p⁴` for every triangle. -/
lemma tri_bound {a b c : Pt} (h : Tri a b c) :
    27 * (16 * area (convexHull ℝ {a, b, c}) ^ 2) ≤ perim3 a b c ^ 4 := by
  rw [heron h]
  obtain ⟨h1, h2, h3⟩ := tri_ineq a b c
  have hm := amgm3 h1 h2 h3
  have hp : (-dist b c + dist c a + dist a b) + (dist b c - dist c a + dist a b) +
      (dist b c + dist c a - dist a b) = perim3 a b c := by unfold perim3; ring
  have hp' : dist b c + dist c a + dist a b = perim3 a b c := by unfold perim3; ring
  rw [hp] at hm
  rw [hp']
  have hp0 : 0 ≤ perim3 a b c := by rw [← hp]; linarith
  have := mul_le_mul_of_nonneg_left hm hp0
  nlinarith

/-- `27 · 16 A² < p⁴` for every non-equilateral triangle. -/
lemma tri_bound_lt {a b c : Pt} (h : Tri a b c) (hne : ¬ (dist a b = dist b c ∧ dist b c = dist c a)) :
    27 * (16 * area (convexHull ℝ {a, b, c}) ^ 2) < perim3 a b c ^ 4 := by
  rw [heron h]
  obtain ⟨h1, h2, h3⟩ := tri_ineq a b c
  have hne' : (-dist b c + dist c a + dist a b) ≠ (dist b c - dist c a + dist a b) ∨
      (dist b c - dist c a + dist a b) ≠ (dist b c + dist c a - dist a b) := by
    by_contra hc
    push Not at hc
    exact hne ⟨by linarith [hc.1, hc.2], by linarith [hc.1, hc.2]⟩
  have hm := amgm3_lt h1 h2 h3 hne'
  have hp : (-dist b c + dist c a + dist a b) + (dist b c - dist c a + dist a b) +
      (dist b c + dist c a - dist a b) = perim3 a b c := by unfold perim3; ring
  have hp' : dist b c + dist c a + dist a b = perim3 a b c := by unfold perim3; ring
  rw [hp] at hm
  rw [hp']
  have hp0 : 0 < perim3 a b c := by
    unfold perim3; have := dist_pos.2 (tri_ne h); linarith [dist_nonneg (x := b) (y := c),
      dist_nonneg (x := c) (y := a)]
  have := mul_lt_mul_of_pos_left hm hp0
  nlinarith

/-- `27 · 16 A² = p⁴` for an equilateral triangle. -/
lemma tri_eq {a b c : Pt} (h : Tri a b c) (e1 : dist a b = dist b c) (e2 : dist b c = dist c a) :
    27 * (16 * area (convexHull ℝ {a, b, c}) ^ 2) = perim3 a b c ^ 4 := by
  rw [heron h]
  unfold perim3
  rw [← e2, ← e1]
  ring

lemma sq_lt_of_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 < B ^ 2) : A < B := by
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul hc hc hB hA]

/-- Cross product of plane vectors. -/
private def cross2 (u v : Pt) : ℝ := u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

/-- A strictly convex polygon, vertices counterclockwise. -/
private def cvxPoly {n : ℕ} (P : Fin n → Pt) : Prop :=
  3 ≤ n ∧ ∀ i j, j ≠ i → j ≠ finRotate n i → 0 < cross2 (P (finRotate n i) - P i) (P j - P i)

/-- Perimeter of a polygon. -/
private noncomputable def perim {n : ℕ} (P : Fin n → Pt) : ℝ := ∑ i, dist (P i) (P (finRotate n i))

/-- Region of a convex polygon. -/
private def hull {n : ℕ} (P : Fin n → Pt) : Set Pt := convexHull ℝ (Set.range P)

private lemma rect_poly {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cvxPoly ![pt 0 0, pt a 0, pt a b, pt 0 b] ∧ perim ![pt 0 0, pt a 0, pt a b, pt 0 b] = 2 * (a + b) ∧
      area (hull ![pt 0 0, pt a 0, pt a b, pt 0 b]) = a * b := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩
  · intro i j h1 h2
    fin_cases i <;> fin_cases j <;>
      simp_all [cross2, finRotate_apply, pt] <;> nlinarith [mul_pos ha hb]
  · have d1 : dist (pt 0 0) (pt a 0) = a := dist_pt ha.le (by ring)
    have d2 : dist (pt a 0) (pt a b) = b := dist_pt hb.le (by ring)
    have d3 : dist (pt a b) (pt 0 b) = a := dist_pt ha.le (by ring)
    have d4 : dist (pt 0 b) (pt 0 0) = b := dist_pt hb.le (by ring)
    simp only [perim, Fin.sum_univ_four, finRotate_apply]
    simp [d1, d2, d3, d4]
    ring
  · obtain ⟨hr, d1, d2⟩ := axis_rect ha hb
    have hR : Set.range ![pt 0 0, pt a 0, pt a b, pt 0 b] = {pt 0 0, pt a 0, pt a b, pt 0 b} := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons_cons_empty]
      simp only [Set.singleton_union]
    rw [hull, hR, rect_area hr, d1, d2]
end Hb

open Hb

/-- `pliny-natural-history-mathematical-passages-ii-86a` (Pliny, NH II.86): "since the circle along which
the sun's orb moves extends about 366 parts, and the diameter always takes a third of the circumference and a
little less than a seventh of the third ..." Stated as written (R7): for every circle the diameter is a third
of the circumference plus a fraction, less than a seventh, of that third. False: that makes the circumference
less than three diameters (Pliny inverts the Archimedean 3 1/7). -/
def c28 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ x : ℝ, 0 < x ∧ x < 1 / 7 ∧ 2 * r = 2 * π * r / 3 + x * (2 * π * r / 3)

theorem c28_false : ¬ c28 := by
  intro h
  obtain ⟨x, hx0, _, he⟩ := h 1 one_pos
  have h1 := Real.pi_gt_three
  nlinarith [mul_pos hx0 (sub_pos.2 h1)]

/-- `pliny-natural-history-mathematical-passages-ii-87` (Pliny, NH II.87): "for they make the circle to have
as many twenty-seconds as the diameter has sevenths, as if the measure of the heavens were settled by a
plumb-line." Stated: for every circle, the circumference in twenty-seconds equals the diameter in sevenths. -/
def c30 : Prop :=
  ∀ r : ℝ, 0 < r → 2 * π * r / 22 = 2 * r / 7

theorem c30_false : ¬ c30 := by
  intro h
  have h1 := h 1 one_pos
  have h2 := Real.pi_lt_d4
  have : π = 22 / 7 := by linarith
  linarith

/-- `frontinus-gromatic-treatises-ars-1` (Frontinus, De arte mensoria): "the boundary of every field is
closed by a winding and unequal limit, which, because of the multitude of dissimilar angles, can be both drawn
in and extended while its numbers stay the same: for the lines alone have a movable area and an uncertain
statement of iugera." Stated: every simple polygon with many (at least four) sides and not all angles equal
can be re-formed, with the same sides in the same order, into a simple polygon of different area. -/
def c33 : Prop :=
  ∀ (n : ℕ) (P : Fin n → Pt), 4 ≤ n → SimplePoly P → (∃ i j, ang P i ≠ ang P j) →
    ∃ Q : Fin n → Pt, SimplePoly Q ∧
      (∀ i, dist (Q i) (Q (finRotate n i)) = dist (P i) (P (finRotate n i))) ∧
      area (region Q) ≠ area (region P)

/-- `hanshu-luli-zhi-numbers-and-measures-rods` (Hanshu 21A, Bei shu): "Its calculating rods are of bamboo,
1 fen in diameter and 6 cun long; 271 of them form a hexagon, which is one handful." Stated: 271 is a centred
hexagonal number, a centre rod with rings of 6, 12, ..., 6n rods round it. -/
def c34 : Prop :=
  ∃ n : ℕ, 1 + ∑ k ∈ Finset.range n, 6 * (k + 1) = 271

theorem c34_true : c34 := ⟨9, by simp [Finset.sum_range_succ]⟩

/-- `hanshu-luli-zhi-numbers-and-measures-three-tong` (Hanshu 21A, san tong): "Huangzhong is the line of
heaven, the pipe 9 cun long ... Linzhong the line of earth, the pipe 6 cun long ... Taicu the line of man, the
pipe 8 cun long ... Set one and obtain 3 and 6/25; set it 25 times, ending the number of heaven, and obtain 81;
multiplied by ten ... 810 fen, the substance of Huangzhong. ... Set one and obtain 2; set it 30 times, ending
the number of earth, and obtain 60; multiplied by the middle number of earth, 6, it is 360 fen, the substance
of Linzhong. ... eight eights are sixty-four; multiplied by ten, 640 fen, the substance of Taicu. ... The
three lines communicate, so the lengths of Huangzhong, Linzhong and Taicu are all whole cun with no remainder
of fen." Stated: the computations, and that 9, 6, 8 cun (90, 60, 80 fen) are whole cun. -/
def c35 : Prop :=
  ((3 : ℚ) + 6 / 25) * 25 = 81 ∧ (81 : ℚ) * 10 = 810 ∧ (2 : ℚ) * 30 = 60 ∧ (60 : ℚ) * 6 = 360 ∧
    (8 : ℚ) * 8 = 64 ∧ (64 : ℚ) * 10 = 640 ∧ (10 ∣ 90 ∧ 10 ∣ 60 ∧ 10 ∣ 80)

theorem c35_true : c35 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

/-- `quintilian-institutio-oratoria-geometry-passage-39` (Quintilian I.10.39-40): "Who would not believe one
who proposes: of places whose bounding lines add up to the same measure, the space enclosed by those lines
must also be equal? But that is false ... and historians have been censured by geometers for believing the
size of islands sufficiently shown by the length of the voyage round them." Stated: it is not true that any
two (convex) polygons of equal perimeter have equal area. -/
def c37 : Prop :=
  ¬ ∀ (n m : ℕ) (P : Fin n → Pt) (Q : Fin m → Pt), cvxPoly P → cvxPoly Q →
      perim P = perim Q → area (hull P) = area (hull Q)

theorem c37_true : c37 := by
  intro h
  obtain ⟨p1, q1, a1⟩ := rect_poly (a := 3) (b := 1) (by norm_num) (by norm_num)
  obtain ⟨p2, q2, a2⟩ := rect_poly (a := 2) (b := 2) (by norm_num) (by norm_num)
  have := h _ _ _ _ p1 p2 (by rw [q1, q2]; norm_num)
  rw [a1, a2] at this
  norm_num at this

/-- `quintilian-institutio-oratoria-geometry-passage-41` (Quintilian I.10.40-41): "for as each form is most
perfect, so it is most capacious. And so that bounding line, if it makes a circle, the form most perfect among
plane figures, will enclose more space than if it makes a square of equal sides, and squares more than
triangles, and triangles themselves more with equal sides than with unequal." Stated: of equal perimeter, a
circle encloses more than a square; a square more than any triangle; an equilateral triangle more than any
triangle whose sides are not all equal. -/
def c38 : Prop :=
  (∀ (O X X' Y' Y : Pt) (r : ℝ), 0 < r → IsSq X X' Y' Y → 2 * π * r = 4 * dist X Y →
      area (convexHull ℝ {X, X', Y', Y}) < area (Metric.closedBall O r)) ∧
    (∀ X X' Y' Y a b c : Pt, IsSq X X' Y' Y → Tri a b c → perim3 a b c = 4 * dist X Y →
      area (convexHull ℝ {a, b, c}) < area (convexHull ℝ {X, X', Y', Y})) ∧
    (∀ a b c a' b' c' : Pt, Tri a b c → Tri a' b' c' → dist a b = dist b c → dist b c = dist c a →
      ¬ (dist a' b' = dist b' c' ∧ dist b' c' = dist c' a') → perim3 a' b' c' = perim3 a b c →
      area (convexHull ℝ {a', b', c'}) < area (convexHull ℝ {a, b, c}))

theorem c38_true : c38 := by
  refine ⟨?_, ?_, ?_⟩
  · intro O X X' Y' Y r hr hsq hper
    rw [area_square_on hsq.2, area_disk O hr.le]
    have hs : dist X Y = π * r / 2 := by linarith
    rw [hs]
    have h4 := Real.pi_lt_d2
    have : 0 < π * r ^ 2 * (4 - π) := mul_pos (mul_pos Real.pi_pos (by positivity)) (by linarith)
    nlinarith
  · intro X X' Y' Y a b c hsq ht hper
    rw [area_square_on hsq.2]
    have hb := tri_bound ht
    rw [hper] at hb
    have hs : 0 < dist X Y := dist_pos.2 hsq.1
    have hA := area_nonneg (convexHull ℝ {a, b, c})
    apply sq_lt_of_sq hA (by positivity)
    have : 0 < (dist X Y ^ 2) ^ 2 := by positivity
    nlinarith
  · intro a b c a' b' c' ht ht' e1 e2 hne hper
    have h1 := tri_eq ht e1 e2
    have h2 := tri_bound_lt ht' hne
    rw [hper] at h2
    apply sq_lt_of_sq (area_nonneg _) (area_nonneg _)
    nlinarith

/-- `quintilian-institutio-oratoria-geometry-passage-45` (Quintilian I.10.45): "Therefore it can even happen
that a smaller area of ground is enclosed by a greater circuit. This holds in plane figures; for on hills and
valleys it is plain even to the unskilled that there is more ground than sky." Stated: there are (convex)
polygons, the one of greater perimeter having smaller area; and the mathematics of the hills (R9): over a
bounded connected open region, the graph of a non-constant C¹ function has more surface (2-dimensional
Hausdorff measure) than the flat region beneath it. -/
def c39 : Prop :=
  (∃ (n m : ℕ) (P : Fin n → Pt) (Q : Fin m → Pt), cvxPoly P ∧ cvxPoly Q ∧
    perim Q < perim P ∧ area (hull P) < area (hull Q)) ∧
  ∀ (R : Set Pt) (f : Pt → ℝ), IsOpen R → IsConnected R → Bornology.IsBounded R →
    ContDiff ℝ 1 f → (∃ x ∈ R, ∃ y ∈ R, f x ≠ f y) →
    MeasureTheory.Measure.hausdorffMeasure 2
        ((fun x : Pt => (!₂[x.ofLp 0, x.ofLp 1, 0] : EuclideanSpace ℝ (Fin 3))) '' R) <
      MeasureTheory.Measure.hausdorffMeasure 2
        ((fun x : Pt => (!₂[x.ofLp 0, x.ofLp 1, f x] : EuclideanSpace ℝ (Fin 3))) '' R)

/-- `wang-chong-lunheng-cosmology-c26` (Lunheng, Shuo ri): "Set a pole under a house: the house is 3 zhang
high; set the pole upright under the ridge, its top touches the ridge and its foot rests on the ground, so the
ridge is 3 zhang from the ground. If it is leaned aslant, its end slips aside and cannot touch the ridge: this
is being more than 3 zhang from the ground." Stated: if the ridge `R` is 3 above its foot `F` on the ground,
every other point `G` of the ground line through `F` is more than 3 from `R`. -/
def c47 : Prop :=
  ∀ F G R : Pt, G ≠ F → ∠ R F G = π / 2 → dist R F = 3 → 3 < dist R G

theorem c47_true : c47 := by
  intro F G R hGF hang hRF
  have h := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two R F G).2 hang
  have hg := dist_pos.2 hGF
  rw [hRF] at h
  nlinarith [dist_nonneg (x := R) (y := G)]

end OldestOpen.Listed.r3u32
