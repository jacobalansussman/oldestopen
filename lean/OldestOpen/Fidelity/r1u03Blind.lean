import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r1u03: independent (blind) statements

Conventions beyond `OldestOpen.Euclid.Basic`:
- Old Babylonian circle problems (c01–c04): "circle" (GUR₂) is the circumference `c`, the "dividing line" (DAL) is
  the diameter `c / 3`, and the area is `c ^ 2 / 12`. Sexagesimal numbers are read with the absolute values
  8.28.20 = 508 + 1/3 (c01), 1 = 60 (c02), 1.55 = 115 (c03), 3.06.40 = 186 + 2/3 (c04); the difference "10" in c01
  is 10. A problem text is read as claiming that the problem has a solution in (positive) rational numbers.
- Shadows (c15–c17): object top `T`, foot `F`, shadow tip `S`; the sun's rays are parallel, expressed as equal
  angles of elevation at the shadow tips; objects stand at right angles to the ground.
- Achilles (c39): uniform motion on a line, pursuer at `v * t`, pursued at `d + u * t`.
- Months (c44): a full month has 30 days, a hollow month 29.
- Lunes (c49, c50): a lune on a chord `XY` of a circle is the disk on diameter `XY` minus the big disk; the
  semicircle on `AB` in c50 is taken with its area `π (AB/2)^2 / 2`.
- Statements only; no proofs.
-/

namespace OldestOpen.Listed.r1u03.Blind

open EuclideanGeometry OldestOpen.Euclid
open scoped RealInnerProductSpace

/-- Two circles: areas summed 8.28.20, one circumference exceeds the other by 10. -/
def c01 : Prop :=
  ∃ a b : ℚ, 0 < b ∧ a - b = 10 ∧ a ^ 2 / 12 + b ^ 2 / 12 = 508 + 1 / 3

/-- Area, diameter and circumference of a circle summed: 1 (= 60). -/
def c02 : Prop := ∃ c : ℚ, 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 60

/-- Area, diameter and circumference of a circle summed: 1.55 (= 115). -/
def c03 : Prop := ∃ c : ℚ, 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 115

/-- Area, diameter and circumference of a circle summed: 3.06.40 (= 186 2/3). -/
def c04 : Prop := ∃ c : ℚ, 0 < c ∧ c ^ 2 / 12 + c / 3 + c = 186 + 2 / 3

/-- A circle is bisected by its diameter. -/
def c10 : Prop :=
  ∀ (o : Pt) (r : ℝ) (v : Pt), 0 < r → v ≠ 0 →
    area {x : Pt | dist x o ≤ r ∧ 0 ≤ @inner ℝ _ _ (x - o) v} = area (Metric.closedBall o r) / 2

/-- The base angles of every isosceles triangle are equal. -/
def c11 : Prop :=
  ∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → dist a b = dist a c → ∠ a b c = ∠ a c b

/-- When two straight lines cut one another, the vertically opposite angles are equal. -/
def c12 : Prop :=
  ∀ a b c d o : Pt, Sbtw ℝ a o c → Sbtw ℝ b o d → ∠ a o b = ∠ c o d

/-- Two triangles with two angles equal and one side equal (the side between them, or one opposite an equal
angle) are equal in all respects (Elements I.26). -/
def c13 : Prop :=
  ∀ a b c a' b' c' : Pt, AffineIndependent ℝ ![a, b, c] → AffineIndependent ℝ ![a', b', c'] →
    ∠ a b c = ∠ a' b' c' → ∠ b c a = ∠ b' c' a' →
    (dist b c = dist b' c' ∨ dist a b = dist a' b') →
    dist a b = dist a' b' ∧ dist b c = dist b' c' ∧ dist a c = dist a' c' ∧ ∠ b a c = ∠ b' a' c'

/-- To inscribe a right-angled triangle in a (given) circle. -/
def c14 : Prop :=
  ∀ o p : Pt, o ≠ p → ∃ a b c : Pt,
    Constructible {o, p} a ∧ Constructible {o, p} b ∧ Constructible {o, p} c ∧
    dist a o = dist p o ∧ dist b o = dist p o ∧ dist c o = dist p o ∧
    AffineIndependent ℝ ![a, b, c] ∧ ∠ b a c = Real.pi / 2

/-- When our shadow equals our height (same sun), the pyramid's shadow equals its height. -/
def c15 : Prop :=
  ∀ T F S t f s : Pt, T ≠ F → F ≠ S → t ≠ f → f ≠ s →
    ∠ T F S = Real.pi / 2 → ∠ t f s = Real.pi / 2 → ∠ T S F = ∠ t s f →
    dist t f = dist f s → dist T F = dist F S

/-- Height of pyramids from the shadow at the hour when shadow equals body (same content as c15). -/
def c16 : Prop :=
  ∀ T F S t f s : Pt, T ≠ F → F ≠ S → t ≠ f → f ≠ s →
    ∠ T F S = Real.pi / 2 → ∠ t f s = Real.pi / 2 → ∠ T S F = ∠ t s f →
    dist t f = dist f s → dist T F = dist F S

/-- Staff at the end of the pyramid's shadow: pyramid is to staff as shadow to shadow. -/
def c17 : Prop :=
  ∀ T F S t s : Pt, T ≠ F → F ≠ S → t ≠ S → S ≠ s →
    ∠ T F S = Real.pi / 2 → ∠ t S s = Real.pi / 2 → ∠ T S F = ∠ t s S →
    dist T F / dist t S = dist F S / dist S s

/-- 1 Kings 7:23: a circle ten cubits across has a circumference of thirty cubits. -/
def c18 : Prop := Real.pi * 10 = 30

/-- 2 Chronicles 4:2: same figures, ten across and thirty round. -/
def c19 : Prop := Real.pi * 10 = 30

/-- LXX 3 Kingdoms 7:10: ten across, thirty-three round. -/
def c20 : Prop := Real.pi * 10 = 33

/-- LXX 2 Chronicles 4:2: diameter ten, circuit thirty. -/
def c21 : Prop := Real.pi * 10 = 30

/-- Prajapati with 720 bricks: the divisions into 6, 8, 9, 10, 12, 15, 16, 18, 20 bodies work (120, 90, 80, 72, 60,
48, 45, 40, 36 bricks each), and 720 cannot be divided 7, 11, 13, 14, 17, 19, 21, 22 or 23 ways. -/
def c22 : Prop :=
  6 * 120 = 720 ∧ 8 * 90 = 720 ∧ 9 * 80 = 720 ∧ 10 * 72 = 720 ∧ 12 * 60 = 720 ∧ 15 * 48 = 720 ∧
    16 * 45 = 720 ∧ 18 * 40 = 720 ∧ 20 * 36 = 720 ∧
    ∀ n ∈ ({7, 11, 13, 14, 17, 19, 21, 22, 23} : Finset ℕ), ¬ n ∣ 720

/-- In right-angled triangles the square on the side opposite the right angle equals the squares on the others. -/
def c24 : Prop :=
  ∀ a b c : Pt, ∠ a b c = Real.pi / 2 → dist a c ^ 2 = dist a b ^ 2 + dist b c ^ 2

/-- The hypotenuse is equal in square to the sides containing the right angle. -/
def c25 : Prop :=
  ∀ a b c : Pt, ∠ a b c = Real.pi / 2 → dist a c ^ 2 = dist a b ^ 2 + dist b c ^ 2

/-- The side subtending the right angle is equal in square to the sides containing it. -/
def c26 : Prop :=
  ∀ a b c : Pt, ∠ a b c = Real.pi / 2 → dist a c ^ 2 = dist a b ^ 2 + dist b c ^ 2

/-- The diagram: the hypotenuse is equal in square to the sides about the right angle. -/
def c27 : Prop :=
  ∀ a b c : Pt, ∠ a b c = Real.pi / 2 → dist a c ^ 2 = dist a b ^ 2 + dist b c ^ 2

/-- Given two (rectilinear) figures, with vertex sets `A` and `B`, to construct a third equal (in area) to the one
and similar to the other. -/
def c28 : Prop :=
  ∀ A B : Finset Pt, 0 < area (convexHull ℝ (B : Set Pt)) →
    ∃ (f : Pt → Pt) (k : ℝ), 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧
      (∀ b ∈ B, Constructible ((A : Set Pt) ∪ B) (f b)) ∧
      area (convexHull ℝ (f '' (B : Set Pt))) = area (convexHull ℝ (A : Set Pt))

/-- Achilles: the slower runner is never overtaken by the faster. -/
def c39 : Prop :=
  ∀ v u d : ℝ, 0 < u → u < v → 0 < d → ∀ t : ℝ, 0 ≤ t → v * t < d + u * t

/-- Full months must outnumber hollow ones in any period, because the month exceeds 29 1/2 days (with exactly
29 1/2 they would be equal). -/
def c44 : Prop :=
  (∀ m : ℚ, 59 / 2 < m → ∀ F H : ℕ, 0 < F + H → (30 * F + 29 * H : ℚ) = m * (F + H) → H < F) ∧
    ∀ F H : ℕ, (30 * F + 29 * H : ℚ) = 59 / 2 * (F + H) → F = H

/-- Elements I.12: to a given infinite straight line, from a given point not on it, to draw a perpendicular. -/
def c45 : Prop :=
  ∀ a b p : Pt, a ≠ b → p ∉ line[ℝ, a, b] →
    ∃ q : Pt, Constructible {a, b, p} q ∧ q ∈ line[ℝ, a, b] ∧ @inner ℝ _ _ (p - q) (b - a) = 0

/-- Elements I.23: on a given straight line at a given point on it, to construct an angle equal to a given
rectilinear angle. -/
def c46 : Prop :=
  ∀ a b c d e : Pt, a ≠ b → c ≠ d → e ≠ d →
    ∃ g : Pt, Constructible {a, b, c, d, e} g ∧ g ≠ a ∧ ∠ g a b = ∠ c d e

/-- Hippocrates: the lune on the side of the square inscribed in a semicircle equals the triangle ACD. -/
def c49 : Prop :=
  ∀ A B C D : Pt, A ≠ B → D = midpoint ℝ A B → dist C D = dist A D → ∠ A D C = Real.pi / 2 →
    area ({p : Pt | dist p (midpoint ℝ A C) ≤ dist A (midpoint ℝ A C)} \ Metric.closedBall D (dist A D)) =
      area (convexHull ℝ {A, C, D})

/-- Hippocrates: with CD twice AB and three hexagon sides CE, EZ, ZD in the semicircle on CD, the three lunes on
the hexagon sides together with the semicircle on AB equal the trapezium CEZD. -/
def c50 : Prop :=
  ∀ A B C D E Z : Pt, A ≠ B → dist C D = 2 * dist A B →
    dist E (midpoint ℝ C D) = dist C (midpoint ℝ C D) → dist Z (midpoint ℝ C D) = dist C (midpoint ℝ C D) →
    dist C E = dist C (midpoint ℝ C D) → dist E Z = dist C (midpoint ℝ C D) →
    dist Z D = dist C (midpoint ℝ C D) →
    let big := Metric.closedBall (midpoint ℝ C D) (dist C (midpoint ℝ C D))
    let lune := fun X Y : Pt => {p : Pt | dist p (midpoint ℝ X Y) ≤ dist X (midpoint ℝ X Y)} \ big
    area (lune C E) + area (lune E Z) + area (lune Z D) + Real.pi * (dist A B / 2) ^ 2 / 2 =
      area (convexHull ℝ {C, E, Z, D})

end OldestOpen.Listed.r1u03.Blind
