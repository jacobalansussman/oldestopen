import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r1u09, half a: Baudhayana, Manava and Apastamba Sulbasutras

Conventions.
* Plane points are `Pt` (the Euclidean plane of `OldestOpen.Euclid.Basic`).
* A rectangle with sides `AB`, `BC` and diagonal `AC` is represented by the right
  triangle `A B C` with `∠ A B C = π / 2`; a square is the case `dist A B = dist B C`.
* "A cord makes (an area)" means the square on that cord has that area.
* Lengths of cords and circles are real numbers; a circle of radius `r` has area `π r²`
  and circumference `2 π r`.
-/

open EuclideanGeometry Real OldestOpen.Euclid

namespace OldestOpen.Listed.r1u09

private lemma pyth {A B C : Pt} (h : ∠ A B C = π / 2) :
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 := by
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at this
  nlinarith [this]

private lemma pyth_conv {A B C : Pt} (h : dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2) :
    ∠ A B C = π / 2 := by
  apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).1
  rw [dist_comm C B]; nlinarith [h]

/-- `baudhayana-sulbasutra-5-6`: For every positive real excess k, 7 1/2 units each enlarged by 2/15 of k make 7 1/2 + k. -/
def c02 : Prop :=
  ∀ k : ℝ, 0 < k → (15 / 2 : ℝ) * (1 + 2 * (k / 15)) = 15 / 2 + k

theorem c02_true : c02 := by
  intro k _; ring

/-- `manava-sulbasutra-1-8a`: For every square of side a, the circle of radius a/2 + (a*sqrt2/2 - a/2)/3 has area a^2. Refuted: for a = 1 this would need pi(6+4 sqrt2) = 36, but the left side exceeds 36.4. -/
def c05 : Prop :=
  ∀ a : ℝ, 0 < a → π * (a / 2 + (a * √2 / 2 - a / 2) / 3) ^ 2 = a ^ 2

private lemma circling_false : ¬ (π * (1 / 2 + (1 * √2 / 2 - 1 / 2) / 3) ^ 2 = (1:ℝ) ^ 2) := by
  intro h
  have hs : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.pi_gt_d2
  have h' : π * (6 + 4 * √2) = 36 := by nlinarith [h, hs2]
  nlinarith [mul_pos (sub_pos.2 hp) (sub_pos.2 hs)]

theorem c05_false : ¬ c05 := fun h => circling_false (h 1 one_pos)

/-- `manava-sulbasutra-3-5`: In a right triangle with legs 3 and 1, the square of the hypotenuse is 10. -/
def c06 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A B = 3 → dist B C = 1 → dist A C ^ 2 = 10

theorem c06_true : c06 := by
  intro A B C h h1 h2; rw [pyth h, h1, h2]; norm_num

/-- `manava-sulbasutra-10-10`: In every right triangle ABC (right angle at B), AC equals the square root of AB*AB + BC*BC. -/
def c07 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 →
    dist A C = √(dist A B * dist A B + dist B C * dist B C)

theorem c07_true : c07 := by
  intro A B C h
  rw [← sq, ← sq, ← pyth h, Real.sqrt_sq dist_nonneg]

/-- `manava-sulbasutra-11-11`: For a square of side AB, the diagonal AC has square 2 AB^2; a square on side AC has diagonal DF with DF^2 = 4 AB^2; and (2 AB)^2 = 4 AB^2. -/
def c08 : Prop :=
  ∀ A B C D E F : Pt, ∠ A B C = π / 2 → dist A B = dist B C →
    ∠ D E F = π / 2 → dist D E = dist A C → dist E F = dist A C →
    dist A C ^ 2 = 2 * dist A B ^ 2 ∧ dist D F ^ 2 = 4 * dist A B ^ 2 ∧
      (2 * dist A B) ^ 2 = 4 * dist A B ^ 2

theorem c08_true : c08 := by
  intro A B C D E F h1 h2 h3 h4 h5
  have e1 : dist A C ^ 2 = 2 * dist A B ^ 2 := by rw [pyth h1, ← h2]; ring
  refine ⟨e1, ?_, by ring⟩
  rw [pyth h3, h4, h5]; linarith

/-- `manava-sulbasutra-11-13`: For every diameter d > 0, pi*d = 3d + d/5. Refuted since pi < 3.15 < 3.2. -/
def c09 : Prop :=
  ∀ d : ℝ, 0 < d → π * d = 3 * d + d / 5

theorem c09_false : ¬ c09 := by
  intro h
  have := h 1 one_pos
  have := Real.pi_lt_d2
  norm_num at *; linarith

/-- `manava-sulbasutra-12-1`: For every side a > 0, the diagonal a*sqrt2 equals a + (a/2 - (a/2)/6) = 17a/12. Refuted: it would make sqrt2 = 17/12, but (17/12)^2 = 289/144, not 2. -/
def c12 : Prop :=
  ∀ a : ℝ, 0 < a → a * √2 = a + (a / 2 - (a / 2) / 6)

theorem c12_false : ¬ c12 := by
  intro h
  have h1 := h 1 one_pos
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  norm_num at h1
  rw [h1] at hs2; norm_num at hs2

/-- apastamba-sulbasutra-1-2. "The measure is as long as the length; add its half, and on
the last third, less a sixth [of it], make a mark; fixing the ends at the ends of the
east-west line, stretch southward by the mark and make a sign."
Stated: a triangle with sides `L` (the east-west line), `5L/12` and `13L/12` (the two
pieces of the cord of length `3L/2`) has a right angle between the first two. -/
def c13 : Prop :=
  ∀ L : ℝ, 0 < L → ∀ A B C : Pt, dist A B = L → dist B C = 5 * L / 12 →
    dist A C = 13 * L / 12 → ∠ A B C = π / 2

theorem c13_true : c13 := by
  intro L _ A B C h1 h2 h3
  apply pyth_conv; rw [h1, h2, h3]; ring

/-- apastamba-sulbasutra-1-3. "Or, taking the length with a fourth added: the length, the
diagonal cord, the transverse side the rest; the layout is explained."
Stated (3-4-5 reading): a triangle with sides `L`, `3L/4`, `5L/4` has a right angle
between the first two. -/
def c14 : Prop :=
  ∀ L : ℝ, 0 < L → ∀ A B C : Pt, dist A B = L → dist B C = 3 * L / 4 →
    dist A C = 5 * L / 4 → ∠ A B C = π / 2

theorem c14_true : c14 := by
  intro L _ A B C h1 h2 h3
  apply pyth_conv; rw [h1, h2, h3]; ring

/-- apastamba-sulbasutra-1-4. "The diagonal cord of an oblong makes both [areas] that the
long side and the cross side make separately." -/
def c15 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c15_true : c15 := fun _ _ _ h => pyth h

/-- apastamba-sulbasutra-1-5. "The diagonal cord of a square makes twice the area; it is
the double-maker of the square." -/
def c16 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A B = dist B C → dist A C ^ 2 = 2 * dist A B ^ 2

theorem c16_true : c16 := by
  intro A B C h h2; rw [pyth h, ← h2]; ring

/-- apastamba-sulbasutra-2-2. "The measure as breadth, the double-maker as length: its
diagonal cord is the triple-maker." -/
def c18 : Prop :=
  ∀ A B C D E F : Pt, ∠ A B C = π / 2 → dist A B = dist B C →
    ∠ D E F = π / 2 → dist D E = dist A B → dist E F = dist A C →
    dist D F ^ 2 = 3 * dist A B ^ 2

theorem c18_true : c18 := by
  intro A B C D E F h1 h2 h3 h4 h5
  rw [pyth h3, h4, h5, pyth h1, ← h2]; ring

/-- apastamba-sulbasutra-2-3. "The third-maker is explained by this; but the division is
ninefold."
Stated: with the triple-maker `DF` built as in 2.2 on a square of side `AB`, a ninth part of
the square on `DF` has area one third of the square on `AB`. -/
def c19 : Prop :=
  ∀ A B C D E F : Pt, ∠ A B C = π / 2 → dist A B = dist B C →
    ∠ D E F = π / 2 → dist D E = dist A B → dist E F = dist A C →
    dist D F ^ 2 / 9 = dist A B ^ 2 / 3

theorem c19_true : c19 := by
  intro A B C D E F h1 h2 h3 h4 h5
  rw [c18_true A B C D E F h1 h2 h3 h4 h5]; ring

/-- apastamba-sulbasutra-2-4. "The combining of two squares of different sizes: with the
side of the smaller one cut off an oblong from the larger; the diagonal cord of the
oblong combines both." -/
def c20 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist B C ≤ dist A B →
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2

theorem c20_true : c20 := fun _ _ _ h _ => pyth h

/-- apastamba-sulbasutra-2-5. "Wishing to remove a square from a square, cut off an oblong
from the larger with the side of the one to be removed; draw the long side of the oblong
diagonally across to the other side; where it falls, cut that off; by the cut-off part
[the difference] is removed."
Stated: in the right triangle with leg `BC` (the side of the smaller square, positive and
less than the larger side) and hypotenuse `AC` (the swung long side), the cut-off leg `AB`
makes the difference of the two squares. -/
def c21 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → 0 < dist B C → dist B C < dist A C →
    dist A B ^ 2 = dist A C ^ 2 - dist B C ^ 2

theorem c21_true : c21 := by
  intro A B C h _ _; rw [pyth h]; ring

/-- apastamba-sulbasutra-2-6. "The drawn-in diagonal cord is the four-maker; the cut-off
part and the other make together what they make separately; the cross side [makes] one
purusa, the rest three."
Stated (lengths in purusa): in a right triangle with cross side `1` and swung hypotenuse `2`
(the four-maker), the rest makes `3`. -/
def c22 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist B C = 1 → dist A C = 2 → dist A B ^ 2 = 3

theorem c22_true : c22 := by
  intro A B C h h1 h2
  have := pyth h; rw [h1, h2] at this; linarith

/-- apastamba-sulbasutra-2-7. "Wishing to make an oblong into a square, cut off [a square]
with the cross side, divide the rest and place [the halves] on both sides; fill the
[corner] piece with an added piece; its removal has been stated."
Stated: for an oblong `b × a` (`0 < a < b`), the square on the cross side `a` with the two
halves of the rest placed on both sides makes `b a`, and this equals the square on
`a + (b-a)/2` less the corner square on `(b-a)/2`. -/
def c23 : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    a ^ 2 + 2 * (a * ((b - a) / 2)) = b * a ∧ (a + (b - a) / 2) ^ 2 - ((b - a) / 2) ^ 2 = b * a

theorem c23_true : c23 := by
  intro a b _ _; exact ⟨by ring, by ring⟩

/-- apastamba-sulbasutra-3-2. "Wishing to make a square into a circle, bring [the cord]
from the centre down to a corner; swinging it round to the side, draw the circle with
[the half-side] together with a third of the excess; that is exactly the circle; as much
as is lost [at the corners] is added." -/
def c24 : Prop :=
  ∀ a : ℝ, 0 < a → π * (a / 2 + (a * √2 / 2 - a / 2) / 3) ^ 2 = a ^ 2

theorem c24_false : ¬ c24 := fun h => circling_false (h 1 one_pos)

/-- apastamba-sulbasutra-3-3. "Wishing to make a circle into a square, make the diameter
fifteen parts and remove two; thirteen remain: that is exactly the square." -/
def c25 : Prop :=
  ∀ d : ℝ, 0 < d → (13 * d / 15) ^ 2 = π * (d / 2) ^ 2

theorem c25_false : ¬ c25 := by
  intro h
  have := h 1 one_pos
  have := Real.pi_gt_d2
  norm_num at *; linarith

end OldestOpen.Listed.r1u09
