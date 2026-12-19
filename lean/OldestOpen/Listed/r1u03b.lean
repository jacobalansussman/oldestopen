import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Pythagorean, Eleatic, calendrical and early geometric testimonia (unit r1u03, half b)

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`; area is Lebesgue measure (`OldestOpen.Euclid.area`).
* A semicircle "described about" a chord of a larger circle is taken on the side away from the larger
  circle's centre; its lune is the part of its disk outside the larger circle. (The other half of the
  small disk lies inside the larger circle, so a lune is the small closed disk minus the large closed disk.)
* The Achilles (c39) is read with uniform motions on a line: the pursued starts `d > 0` ahead, the
  pursuer is faster.
* Geminus' periods (c44): a hollow month has 29 days, a full one 30; a period agrees with the moon when
  its days equal its number of months times the mean month `m`.
* Plutarch's problem (c28): a figure is a rectilineal figure given by its triangles; "similar" means the
  image under a map multiplying all distances by one `k > 0`; the new figure's vertices must be
  constructible from the vertices of the two given figures.
-/

namespace OldestOpen.Listed.r1u03

open EuclideanGeometry OldestOpen.Euclid

/-- `pythagoras-testimonia-athen-10-13` (Athenaeus X.13, 418f): "Apollodorus the arithmetician says that
he [Pythagoras] sacrificed a hecatomb on discovering that in a right-angled triangle the side subtending
the right angle is equal in square to the sides containing it." -/
def c26 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C = Real.pi / 2 →
    dist B C ^ 2 = dist A B ^ 2 + dist A C ^ 2

theorem c26_true : c26 := by
  intro A B C _ h
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two B A C).2 h
  rw [dist_comm C A, dist_comm B A] at this
  linear_combination this

/-- `pythagoras-testimonia-plut-nonposse` (Plutarch, Non posse 11, 1094b): "Pythagoras sacrificed an ox over
the diagram ... whether it was the one about the hypotenuse, that it is equal in square to the sides containing
the right angle, or a problem about the application of an area." The theorem the passage names. -/
def c27 : Prop :=
  ∀ a b c : Pt, ∠ a b c = Real.pi / 2 → dist a c ^ 2 = dist a b ^ 2 + dist b c ^ 2

theorem c27_true : c27 := by
  intro A B C h
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at this
  nlinarith [this]

/-- `pythagoras-testimonia-plut-qc` (Plutarch, Quaest. conv. VIII.2.4, 720a): "among the most geometrical
theorems, or rather problems, is this: two figures being given, to apply a third, equal to the one and
similar to the other; on finding which they say Pythagoras sacrificed." -/
def c28 : Prop :=
  ∀ L₁ L₂ : List (Pt × Pt × Pt), L₁ ≠ [] → L₂ ≠ [] →
    (∀ t ∈ L₁, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]) →
    (∀ t ∈ L₂, AffineIndependent ℝ ![t.1, t.2.1, t.2.2]) →
    ∃ f : Pt → Pt, ∃ k : ℝ, 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧
      (∀ t ∈ L₂,
        Constructible {p | ∃ s ∈ L₁ ++ L₂, p = s.1 ∨ p = s.2.1 ∨ p = s.2.2} (f t.1) ∧
        Constructible {p | ∃ s ∈ L₁ ++ L₂, p = s.1 ∨ p = s.2.1 ∨ p = s.2.2} (f t.2.1) ∧
        Constructible {p | ∃ s ∈ L₁ ++ L₂, p = s.1 ∨ p = s.2.1 ∨ p = s.2.2} (f t.2.2)) ∧
      area (f '' ⋃ t ∈ L₂, convexHull ℝ {t.1, t.2.1, t.2.2}) =
        area (⋃ t ∈ L₁, convexHull ℝ {t.1, t.2.1, t.2.2})

/-- `zeno-of-elea-paradoxes-achilles` (Aristotle, Physics VI.9, 239b14-18): "the slowest will never be
overtaken in running by the swiftest; for the pursuer must first reach the point whence the pursued
started, so that the slower must always be some way ahead." -/
def c39 : Prop :=
  ∀ vf vs d : ℝ, 0 ≤ vs → vs < vf → 0 < d → ∀ t : ℝ, 0 ≤ t → vf * t < d + vs * t

theorem c39_false : ¬ c39 := by
  intro h
  have := h 2 1 1 (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
  norm_num at this

/-- `cleostratus-octaeteris-early-greek-calendar-cycles-gem8-44` (Geminus 8.44-45): "hence in no period
should the hollow months be made equal to the full, but the full must exceed the hollow. For if the
monthly time were only 29 1/2 days, the full and hollow months would have to be equal; but as it is
there is a perceptible part in the monthly time ... for which reason the full months must exceed the
hollow." -/
def c44 : Prop :=
  (∀ H F : ℕ, (29 * H + 30 * F : ℚ) = (H + F) * (59 / 2) → H = F) ∧
  ∀ m : ℚ, 59 / 2 < m → ∀ H F : ℕ, 0 < H + F → (29 * H + 30 * F : ℚ) = (H + F) * m → H < F

theorem c44_true : c44 := by
  refine ⟨fun H F h => ?_, fun m hm H F hHF h => ?_⟩
  · have : (H : ℚ) = F := by linarith
    exact_mod_cast this
  · have hpos : (0 : ℚ) < H + F := by exact_mod_cast hHF
    have : (H : ℚ) < F := by nlinarith
    exact_mod_cast this

/-- `oenopides-of-chios-testimonia-c01` (Proclus, In Eucl. 283.4-10; Euclid I.12): "to a given infinite
straight line, from a given point which is not on it, to draw a perpendicular straight line"; Oenopides
first investigated this problem. -/
def c45 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ∉ line[ℝ, A, B] →
    ∃ H : Pt, Constructible {A, B, C} H ∧ H ∈ line[ℝ, A, B] ∧ inner ℝ (C -ᵥ H) (B -ᵥ A) = 0

theorem c45_true : c45 := OldestOpen.Euclid.BookI.Prop12_true

/-- `oenopides-of-chios-testimonia-c02` (Proclus, In Eucl. 333.1-9; Euclid I.23): "on a given straight
line and at a point on it, to construct a rectilineal angle equal to a given rectilineal angle"; Eudemus
says this was Oenopides' discovery. -/
def c46 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → AffineIndependent ℝ ![D, C, E] →
    ∃ F : Pt, Constructible {A, B, C, D, E} F ∧ F ≠ A ∧ ∠ B A F = ∠ D C E

theorem c46_true : c46 := OldestOpen.Euclid.BookI.Prop23_true

/-- `hippocrates-of-chios-quadrature-of-lunes-a1` (Simplicius, In Phys. 55.27-56.21, Alexander's report):
"Let a semicircle ACB be described about the straight line AB, bisect AB at D, draw DC at right angles to
AB from D, and join CA, which is the side of the square inscribed in the circle; describe the semicircle
AEC about AC ... the remaining lune AEC is equal to the triangle ACD." -/
def c49 : Prop :=
  ∀ A B C : Pt, A ≠ B → dist C (midpoint ℝ A B) = dist A (midpoint ℝ A B) →
    ∠ A (midpoint ℝ A B) C = Real.pi / 2 →
    area {p : Pt | dist p (midpoint ℝ A C) ≤ dist A (midpoint ℝ A C) ∧
        dist A (midpoint ℝ A B) < dist p (midpoint ℝ A B)} =
      area (convexHull ℝ {A, C, midpoint ℝ A B})

/-- `hippocrates-of-chios-quadrature-of-lunes-a2` (Simplicius, In Phys. 56.22-57.17, Alexander's report):
"Let AB be a straight line with a semicircle about it; let CD be double AB with a semicircle about it,
and let the sides CE, EF, FD of the hexagon inscribed in the circle be inscribed in the semicircle, and
semicircles described about them ... the remaining lunes on the hexagon sides together with the
semicircle on AB are equal to the trapezium CEFD." Here `X` fixes the side of AB on which its semicircle
lies. -/
def c50 : Prop :=
  ∀ A B C D E F X : Pt, A ≠ B → C ≠ D → dist C D = 2 * dist A B → X ∉ line[ℝ, A, B] →
    dist E (midpoint ℝ C D) = dist C (midpoint ℝ C D) →
    dist F (midpoint ℝ C D) = dist C (midpoint ℝ C D) →
    dist C E = dist C (midpoint ℝ C D) → dist E F = dist C (midpoint ℝ C D) →
    dist F D = dist C (midpoint ℝ C D) → (line[ℝ, C, D]).SSameSide E F →
    area {p : Pt | dist p (midpoint ℝ C E) ≤ dist C (midpoint ℝ C E) ∧
        dist C (midpoint ℝ C D) < dist p (midpoint ℝ C D)} +
      area {p : Pt | dist p (midpoint ℝ E F) ≤ dist E (midpoint ℝ E F) ∧
        dist C (midpoint ℝ C D) < dist p (midpoint ℝ C D)} +
      area {p : Pt | dist p (midpoint ℝ F D) ≤ dist F (midpoint ℝ F D) ∧
        dist C (midpoint ℝ C D) < dist p (midpoint ℝ C D)} +
      area {p : Pt | dist p (midpoint ℝ A B) ≤ dist A (midpoint ℝ A B) ∧
        ((line[ℝ, A, B]).SSameSide p X ∨ p ∈ line[ℝ, A, B])} =
      area (convexHull ℝ {C, E, F, D})

end OldestOpen.Listed.r1u03
