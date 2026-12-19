import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
# Unit r2u05, half a: Euclid, *Elements* III.33 – IV.16

Conventions (beyond the shared rules).
* The plane is `Pt` with Mathlib's distance and unoriented angle `∠` (radians); a right angle is `π / 2`.
* A *given circle* is given by its centre `O` and a point `P` on it (`O ≠ P`), so the given points of a
  construction on it are `O` and `P` (its centre is constructible from any three of its points by III.1, so this
  loses nothing). Its radius is `dist P O`. In the theorems of Book III a circle is a centre `O` and a radius
  `ρ > 0`.
* A *constructed circle* is a constructible centre `K` and a constructible point `Q` on it (radius `dist Q K > 0`).
* "The rectangle contained by `XY`, `ZW`" is taken by its size `dist X Y * dist Z W`, "the square on `XY`" by
  `dist X Y ^ 2`, as in `OldestOpen.Euclid.BookII`.
* A straight line *touches* a circle (III Def. 2) when it meets the circle and, produced, does not cut it: no point
  of the line lies inside. A side `XY` of a figure touches the circle (IV Defs. 4, 5) when, in addition, the point
  of meeting lies on the side `XY` itself (`Touches`).
* A figure is *inscribed in* a circle (IV Def. 3), or a circle *circumscribed about* a figure (IV Def. 6), when each
  vertex lies on the circumference; a figure is *circumscribed about* a circle (IV Def. 4), or a circle *inscribed
  in* a figure (IV Def. 5), when each side touches the circle.
* A triangle is three affinely independent points; a given rectilinear angle is an angle `∠ D E F` of a triangle
  `D E F` (neither zero nor straight, R1).
* A square (I Def. 22) is an equilateral, right-angled quadrilateral `A B C D` with positive side (`IsSquare`).
* An "equilateral and equiangular" `n`-gon is `V : Fin n → Pt` (vertices in order, indices mod `n`) with positive,
  equal sides, equal angles `∠ V(i-1) V(i) V(i+1)`, and convex in this order: for each side, all the other vertices
  lie strictly on one side of its line (`RegularPolygon`). The convexity clause excludes star figures, which are not
  "pentagons" in Euclid's sense of a figure contained by five straight lines.
* "A segment of a circle admitting an angle" (III Def. 8) is an arc on one side of its base `AB` such that every
  angle `A X B` with `X` on that arc equals the given angle.
-/

namespace OldestOpen.Listed.r2u05

open EuclideanGeometry OldestOpen.Euclid Real

/-- The side `XY` touches the circle with centre `O` and radius `ρ`: it meets the circle at a point of the side, and
no point of the line `XY` lies inside the circle. -/
def Touches (O : Pt) (ρ : ℝ) (X Y : Pt) : Prop :=
  ∃ T : Pt, Wbtw ℝ X T Y ∧ dist T O = ρ ∧ ∀ Z ∈ line[ℝ, X, Y], ρ ≤ dist Z O

/-- `A B C D` is a square: equal positive sides and four right angles. -/
def IsSquare (A B C D : Pt) : Prop :=
  A ≠ B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- `V` is an equilateral and equiangular convex `n`-gon (vertices in order, indices mod `n`). -/
def RegularPolygon {n : ℕ} [NeZero n] (V : Fin n → Pt) : Prop :=
  V 0 ≠ V 1 ∧ (∀ i, dist (V i) (V (i + 1)) = dist (V 0) (V 1)) ∧
    (∀ i, ∠ (V (i - 1)) (V i) (V (i + 1)) = ∠ (V (-1)) (V 0) (V 1)) ∧
    (∀ i j, j ≠ i → j ≠ i + 1 → (line[ℝ, V i, V (i + 1)]).SSameSide (V j) (V (i + 2)))

/-! ## Statements -/

/-- `euclid-elements-iii-33` (III.33): "On a given straight line to describe a segment of a circle admitting an angle
equal to a given rectilinear angle." The segment is the arc of the circle with constructible centre `K` through the
constructible point `C`, on the side of `AB` where `C` lies. -/
def c01 : Prop :=
  ∀ A B D E F : Pt, A ≠ B → AffineIndependent ℝ ![D, E, F] →
    ∃ K C : Pt, Constructible {A, B, D, E, F} K ∧ Constructible {A, B, D, E, F} C ∧
      C ∉ line[ℝ, A, B] ∧ dist A K = dist C K ∧ dist B K = dist C K ∧
      ∀ X : Pt, dist X K = dist C K → (line[ℝ, A, B]).SSameSide X C → ∠ A X B = ∠ D E F

/-- `euclid-elements-iii-34` (III.34): "From a given circle to cut off a segment admitting an angle equal to a given
rectilinear angle." The segment is cut off by the chord `AB` and lies on the side of `AB` where `C` lies. -/
def c02 : Prop :=
  ∀ O P D E F : Pt, O ≠ P → AffineIndependent ℝ ![D, E, F] →
    ∃ A B C : Pt, Constructible {O, P, D, E, F} A ∧ Constructible {O, P, D, E, F} B ∧
      Constructible {O, P, D, E, F} C ∧ A ≠ B ∧ dist A O = dist P O ∧ dist B O = dist P O ∧
      dist C O = dist P O ∧ C ∉ line[ℝ, A, B] ∧
      ∀ X : Pt, dist X O = dist P O → (line[ℝ, A, B]).SSameSide X C → ∠ A X B = ∠ D E F

/-- `euclid-elements-iii-35` (III.35): "If in a circle two straight lines cut one another, the rectangle contained by
the segments of the one is equal to the rectangle contained by the segments of the other." The chords `AB`, `CD`
(on distinct lines) cut at `E`. -/
def c03 : Prop :=
  ∀ O A B C D E : Pt, dist A O = dist B O → dist C O = dist B O → dist D O = dist B O →
    Sbtw ℝ A E B → Sbtw ℝ C E D → line[ℝ, A, B] ≠ line[ℝ, C, D] →
    dist A E * dist E B = dist C E * dist E D

/-- `euclid-elements-iii-36` (III.36): "If a point be taken outside a circle and from it there fall on the circle two
straight lines, and if one of them cut the circle and the other touch it, the rectangle contained by the whole of
the straight line which cuts the circle and the straight line intercepted on it outside between the point and the
convex circumference will be equal to the square on the tangent." The cutting line meets the circle at `C` (near)
and `A` (far); the touching line `DB` meets it at `B`. -/
def c04 : Prop :=
  ∀ (O : Pt) (ρ : ℝ) (D A C B : Pt), 0 < ρ → ρ < dist D O →
    dist A O = ρ → dist C O = ρ → C ≠ A → Sbtw ℝ D C A →
    dist B O = ρ → (∀ Z ∈ line[ℝ, D, B], ρ ≤ dist Z O) →
    dist D A * dist D C = dist D B ^ 2

/-- `euclid-elements-iii-37` (III.37): "If a point be taken outside a circle and from the point there fall on the
circle two straight lines, if one of them cut the circle and the other fall on it, and if further the rectangle
contained by the whole of the straight line which cuts the circle and the straight line intercepted on it outside
between the point and the convex circumference be equal to the square on the straight line which falls on the
circle, the straight line which falls on it will touch the circle." -/
def c05 : Prop :=
  ∀ (O : Pt) (ρ : ℝ) (D A C B : Pt), 0 < ρ → ρ < dist D O →
    dist A O = ρ → dist C O = ρ → C ≠ A → Sbtw ℝ D C A →
    dist B O = ρ → dist D A * dist D C = dist D B ^ 2 →
    ∀ Z ∈ line[ℝ, D, B], ρ ≤ dist Z O

/-- `euclid-elements-iv-1` (IV.1): "Into a given circle to fit a straight line equal to a given straight line which
is not greater than the diameter of the circle." -/
def c06 : Prop :=
  ∀ O P D E : Pt, O ≠ P → D ≠ E → dist D E ≤ 2 * dist P O →
    ∃ A B : Pt, Constructible {O, P, D, E} A ∧ Constructible {O, P, D, E} B ∧
      dist A O = dist P O ∧ dist B O = dist P O ∧ dist A B = dist D E

/-- `euclid-elements-iv-2` (IV.2): "In a given circle to inscribe a triangle equiangular with a given triangle." -/
def c07 : Prop :=
  ∀ O P D E F : Pt, O ≠ P → AffineIndependent ℝ ![D, E, F] →
    ∃ A B C : Pt, Constructible {O, P, D, E, F} A ∧ Constructible {O, P, D, E, F} B ∧
      Constructible {O, P, D, E, F} C ∧ AffineIndependent ℝ ![A, B, C] ∧
      dist A O = dist P O ∧ dist B O = dist P O ∧ dist C O = dist P O ∧
      ∠ B A C = ∠ E D F ∧ ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-- `euclid-elements-iv-3` (IV.3): "About a given circle to circumscribe a triangle equiangular with a given
triangle." -/
def c08 : Prop :=
  ∀ O P D E F : Pt, O ≠ P → AffineIndependent ℝ ![D, E, F] →
    ∃ A B C : Pt, Constructible {O, P, D, E, F} A ∧ Constructible {O, P, D, E, F} B ∧
      Constructible {O, P, D, E, F} C ∧ AffineIndependent ℝ ![A, B, C] ∧
      Touches O (dist P O) A B ∧ Touches O (dist P O) B C ∧ Touches O (dist P O) C A ∧
      ∠ B A C = ∠ E D F ∧ ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E

/-- `euclid-elements-iv-4` (IV.4): "In a given triangle to inscribe a circle." -/
def c09 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ K Q : Pt, Constructible {A, B, C} K ∧ Constructible {A, B, C} Q ∧ 0 < dist Q K ∧
      Touches K (dist Q K) A B ∧ Touches K (dist Q K) B C ∧ Touches K (dist Q K) C A

/-- `euclid-elements-iv-5` (IV.5): "About a given triangle to circumscribe a circle." The circle has centre `K` and
passes through `A`. -/
def c10 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ K : Pt, Constructible {A, B, C} K ∧ dist A K = dist B K ∧ dist C K = dist B K

/-- `euclid-elements-iv-5c` (IV.5, porism): "when the centre of the circle falls within the triangle, the angle
`BAC`, being in a segment greater than the semicircle, is less than a right angle; when the centre falls on the
straight line `BC`, the angle `BAC`, being in a semicircle, is right; and when the centre of the circle falls
outside the triangle, the angle `BAC`, being in a segment less than the semicircle, is greater than a right angle."
"Outside the triangle" is read as Euclid's figure and proof have it, beyond `BC` (on the other side of `BC` from
`A`) (R8). -/
def c11 : Prop :=
  ∀ A B C O : Pt, AffineIndependent ℝ ![A, B, C] → dist A O = dist B O → dist C O = dist B O →
    (O ∈ interior (convexHull ℝ {A, B, C}) → ∠ B A C < π / 2) ∧
    (O ∈ line[ℝ, B, C] → ∠ B A C = π / 2) ∧
    ((line[ℝ, B, C]).SOppSide A O → π / 2 < ∠ B A C)

/-- `euclid-elements-iv-6` (IV.6): "In a given circle to inscribe a square." -/
def c12 : Prop :=
  ∀ O P : Pt, O ≠ P →
    ∃ A B C D : Pt, Constructible {O, P} A ∧ Constructible {O, P} B ∧ Constructible {O, P} C ∧
      Constructible {O, P} D ∧ IsSquare A B C D ∧
      dist A O = dist P O ∧ dist B O = dist P O ∧ dist C O = dist P O ∧ dist D O = dist P O

/-- `euclid-elements-iv-7` (IV.7): "About a given circle to circumscribe a square." -/
def c13 : Prop :=
  ∀ O P : Pt, O ≠ P →
    ∃ A B C D : Pt, Constructible {O, P} A ∧ Constructible {O, P} B ∧ Constructible {O, P} C ∧
      Constructible {O, P} D ∧ IsSquare A B C D ∧
      Touches O (dist P O) A B ∧ Touches O (dist P O) B C ∧ Touches O (dist P O) C D ∧
      Touches O (dist P O) D A

/-- `euclid-elements-iv-8` (IV.8): "In a given square to inscribe a circle." -/
def c14 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D →
    ∃ K Q : Pt, Constructible {A, B, C, D} K ∧ Constructible {A, B, C, D} Q ∧ 0 < dist Q K ∧
      Touches K (dist Q K) A B ∧ Touches K (dist Q K) B C ∧ Touches K (dist Q K) C D ∧
      Touches K (dist Q K) D A

/-- `euclid-elements-iv-9` (IV.9): "About a given square to circumscribe a circle." The circle has centre `K` and
passes through `A`. -/
def c15 : Prop :=
  ∀ A B C D : Pt, IsSquare A B C D →
    ∃ K : Pt, Constructible {A, B, C, D} K ∧
      dist B K = dist A K ∧ dist C K = dist A K ∧ dist D K = dist A K

/-- `euclid-elements-iv-10` (IV.10): "To construct an isosceles triangle having each of the angles at the base double
of the remaining one." As in Euclid's proof, the construction starts from an arbitrary straight line `AB`; the
triangle `X Y Z` has apex `X`. -/
def c16 : Prop :=
  ∀ A B : Pt, A ≠ B →
    ∃ X Y Z : Pt, Constructible {A, B} X ∧ Constructible {A, B} Y ∧ Constructible {A, B} Z ∧
      AffineIndependent ℝ ![X, Y, Z] ∧ dist X Y = dist X Z ∧
      ∠ X Y Z = 2 * ∠ Y X Z ∧ ∠ X Z Y = 2 * ∠ Y X Z

/-- `euclid-elements-iv-11` (IV.11): "In a given circle to inscribe an equilateral and equiangular pentagon." -/
def c17 : Prop :=
  ∀ O P : Pt, O ≠ P →
    ∃ V : Fin 5 → Pt, (∀ i, Constructible {O, P} (V i)) ∧ RegularPolygon V ∧ ∀ i, dist (V i) O = dist P O

/-- `euclid-elements-iv-12` (IV.12): "About a given circle to circumscribe an equilateral and equiangular
pentagon." -/
def c18 : Prop :=
  ∀ O P : Pt, O ≠ P →
    ∃ V : Fin 5 → Pt, (∀ i, Constructible {O, P} (V i)) ∧ RegularPolygon V ∧
      ∀ i, Touches O (dist P O) (V i) (V (i + 1))

/-- `euclid-elements-iv-13` (IV.13): "In a given pentagon, which is equilateral and equiangular, to inscribe a
circle." -/
def c19 : Prop :=
  ∀ V : Fin 5 → Pt, RegularPolygon V →
    ∃ K Q : Pt, Constructible (Set.range V) K ∧ Constructible (Set.range V) Q ∧ 0 < dist Q K ∧
      ∀ i, Touches K (dist Q K) (V i) (V (i + 1))

/-- `euclid-elements-iv-14` (IV.14): "About a given pentagon, which is equilateral and equiangular, to circumscribe
a circle." The circle has centre `K` and passes through `V 0`. -/
def c20 : Prop :=
  ∀ V : Fin 5 → Pt, RegularPolygon V →
    ∃ K : Pt, Constructible (Set.range V) K ∧ ∀ i, dist (V i) K = dist (V 0) K

/-- `euclid-elements-iv-15` (IV.15): "In a given circle to inscribe an equilateral and equiangular hexagon." -/
def c21 : Prop :=
  ∀ O P : Pt, O ≠ P →
    ∃ V : Fin 6 → Pt, (∀ i, Constructible {O, P} (V i)) ∧ RegularPolygon V ∧ ∀ i, dist (V i) O = dist P O

/-- `euclid-elements-iv-15c` (IV.15, porism): "From this it is manifest that the side of the hexagon is equal to the
radius of the circle." Stated for every equilateral and equiangular hexagon inscribed in a circle. -/
def c22 : Prop :=
  ∀ (O : Pt) (ρ : ℝ) (V : Fin 6 → Pt), 0 < ρ → RegularPolygon V → (∀ i, dist (V i) O = ρ) →
    dist (V 0) (V 1) = ρ

/-- `euclid-elements-iv-15-add` (IV.15, addition): "And in like manner to the case of the pentagon, if through the
points of division on the circle we draw tangents to the circle, there will be circumscribed about the circle an
equilateral and equiangular hexagon ... And further by means of similar considerations to those explained in the case
of the pentagon we shall both inscribe a circle in a given hexagon and circumscribe one about it." Three
constructions. -/
def c23 : Prop :=
  (∀ O P : Pt, O ≠ P →
    ∃ V : Fin 6 → Pt, (∀ i, Constructible {O, P} (V i)) ∧ RegularPolygon V ∧
      ∀ i, Touches O (dist P O) (V i) (V (i + 1))) ∧
  (∀ V : Fin 6 → Pt, RegularPolygon V →
    ∃ K Q : Pt, Constructible (Set.range V) K ∧ Constructible (Set.range V) Q ∧ 0 < dist Q K ∧
      ∀ i, Touches K (dist Q K) (V i) (V (i + 1))) ∧
  (∀ V : Fin 6 → Pt, RegularPolygon V →
    ∃ K : Pt, Constructible (Set.range V) K ∧ ∀ i, dist (V i) K = dist (V 0) K)

/-- `euclid-elements-iv-16` (IV.16): "In a given circle to inscribe a fifteen-angled figure which shall be both
equilateral and equiangular." -/
def c24 : Prop :=
  ∀ O P : Pt, O ≠ P →
    ∃ V : Fin 15 → Pt, (∀ i, Constructible {O, P} (V i)) ∧ RegularPolygon V ∧ ∀ i, dist (V i) O = dist P O

/-- `euclid-elements-iv-16-add` (IV.16, addition): "And in like manner to the case of the pentagon, if through the
points of division on the circle we draw tangents to the circle, there will be circumscribed about the circle a
fifteen-angled figure which is equilateral and equiangular. And further, by proofs similar to those in the case of
the pentagon, we shall both inscribe a circle in the given fifteen-angled figure and circumscribe one about it."
Three constructions. -/
def c25 : Prop :=
  (∀ O P : Pt, O ≠ P →
    ∃ V : Fin 15 → Pt, (∀ i, Constructible {O, P} (V i)) ∧ RegularPolygon V ∧
      ∀ i, Touches O (dist P O) (V i) (V (i + 1))) ∧
  (∀ V : Fin 15 → Pt, RegularPolygon V →
    ∃ K Q : Pt, Constructible (Set.range V) K ∧ Constructible (Set.range V) Q ∧ 0 < dist Q K ∧
      ∀ i, Touches K (dist Q K) (V i) (V (i + 1))) ∧
  (∀ V : Fin 15 → Pt, RegularPolygon V →
    ∃ K : Pt, Constructible (Set.range V) K ∧ ∀ i, dist (V i) K = dist (V 0) K)

/-! ## Helpers -/

private lemma inner2 (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- In the plane, two vectors perpendicular to the same nonzero vector are parallel. -/
private lemma perp2 {u v w : Pt} (hu : u ≠ 0) (hv0 : v ≠ 0) (hv : inner ℝ u v = 0)
    (hw : inner ℝ u w = 0) : w = (inner ℝ v w / ‖v‖ ^ 2) • v := by
  rw [inner2] at hv hw
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hcross : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hu' with h | h
    · apply mul_left_cancel₀ h
      linear_combination w 1 * hv - v 1 * hw
    · apply mul_left_cancel₀ h
      linear_combination v 0 * hw - w 0 * hv
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner2]; ring
  have hpos : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by rw [← hn]; positivity
  rw [inner2, hn]
  have h0 : w 0 = (v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2) * v 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff hpos]; linear_combination (-(v 1)) * hcross
  have h1 : w 1 = (v 0 * w 0 + v 1 * w 1) / (v 0 ^ 2 + v 1 ^ 2) * v 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff hpos]; linear_combination (v 0) * hcross
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private lemma tri_ne {A B C : Pt} (h : AffineIndependent ℝ ![A, B, C]) : A ≠ B ∧ B ≠ C ∧ A ≠ C := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact absurd (h.injective (a₁ := 0) (a₂ := 1) (by simp [e])) (by decide)
  · exact absurd (h.injective (a₁ := 1) (a₂ := 2) (by simp [e])) (by decide)
  · exact absurd (h.injective (a₁ := 0) (a₂ := 2) (by simp [e])) (by decide)

private lemma not_indep_of {A B C : Pt} (k : ℝ) (h : C - B = k • (B - A)) :
    ¬ AffineIndependent ℝ ![A, B, C] := by
  rw [affineIndependent_iff_not_collinear_set, not_not, collinear_iff_of_mem (p₀ := A) (by simp)]
  refine ⟨B - A, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h1 | h1 | h1 <;> rw [h1]
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨1 + k, ?_⟩
    rw [vadd_eq_add, add_smul, one_smul, ← h]; abel

private lemma ang_right {a b c : Pt} (h : inner ℝ (a - b) (c - b) = 0) : ∠ a b c = π / 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  exact h

private lemma inner_of_ang_right {a b c : Pt} (h : ∠ a b c = π / 2) : inner ℝ (a - b) (c - b) = 0 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
  exact h

private lemma nrm_eq {x y : Pt} (h : inner ℝ x x = inner ℝ y y) : ‖x‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, h]

/-- The square of the distance from `O` to a point of the line through `B` and `D`. -/
private lemma dist_sq_lineMap (B D O : Pt) (t : ℝ) :
    dist (AffineMap.lineMap B D t) O ^ 2 =
      dist B O ^ 2 + 2 * t * inner ℝ (D - B) (B - O) + t ^ 2 * ‖D - B‖ ^ 2 := by
  have e : AffineMap.lineMap B D t - O = (B - O) + t • (D - B) := by
    rw [AffineMap.lineMap_apply_module]; module
  rw [dist_eq_norm, e, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    dist_eq_norm, real_inner_comm]
  ring

/-- A line through a point `B` of a circle that does not enter the circle is perpendicular to the radius `OB`. -/
private lemma tangent_inner {O B D : Pt} {ρ : ℝ} (hB : dist B O = ρ) (hDB : D ≠ B)
    (h : ∀ Z ∈ line[ℝ, D, B], ρ ≤ dist Z O) : inner ℝ (D - B) (B - O) = 0 := by
  have hρ : 0 ≤ ρ := hB ▸ dist_nonneg
  have key : ∀ t : ℝ, ρ ^ 2 ≤ ρ ^ 2 + 2 * t * inner ℝ (D - B) (B - O) + t ^ 2 * ‖D - B‖ ^ 2 := by
    intro t
    have hZ := h (AffineMap.lineMap B D t) (by
      have := AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) t B D
      rwa [Set.pair_comm] at this)
    rw [← hB, ← dist_sq_lineMap, hB]
    exact pow_le_pow_left₀ hρ hZ 2
  set a := inner ℝ (D - B) (B - O)
  have hb : 0 < ‖D - B‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hDB)) 2
  have h1 := key (-a / ‖D - B‖ ^ 2)
  have e : 2 * (-a / ‖D - B‖ ^ 2) * a + (-a / ‖D - B‖ ^ 2) ^ 2 * ‖D - B‖ ^ 2 = -(a ^ 2 / ‖D - B‖ ^ 2) := by
    field_simp; ring
  have h2 : a ^ 2 / ‖D - B‖ ^ 2 ≤ 0 := by linarith
  have h3 : a ^ 2 ≤ 0 := by rwa [div_le_iff₀ hb, zero_mul] at h2
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h3 (sq_nonneg a))

/-- The power of an outside point `D` on a secant `D C A`. -/
private lemma power_secant {O D A C : Pt} {ρ : ℝ} (hD : ρ < dist D O) (hA : dist A O = ρ)
    (hC : dist C O = ρ) (hCA : C ≠ A) (hDCA : Sbtw ℝ D C A) :
    dist D A * dist D C = dist D O ^ 2 - ρ ^ 2 := by
  have hmem : D ∈ line[ℝ, A, C] :=
    hDCA.wbtw.collinear.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hCA.symm
  have := mul_dist_eq_abs_sub_sq_dist hmem (hA.trans hC.symm)
  rw [dist_comm A D, dist_comm C D, hC] at this
  rw [this, abs_sub_comm, abs_of_pos]
  have hρ : 0 ≤ ρ := hA ▸ dist_nonneg
  nlinarith

private lemma perp_of_eq_dist {K A B : Pt} (hK : dist K A = dist K B) :
    inner ℝ (B - A) (K - midpoint ℝ A B) = 0 := by
  have e1 : K - A = (K - midpoint ℝ A B) + (1 / 2 : ℝ) • (B - A) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have e2 : K - B = (K - midpoint ℝ A B) - (1 / 2 : ℝ) • (B - A) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have h2 : ‖K - A‖ ^ 2 = ‖K - B‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hK]
  rw [e1, e2] at h2
  rw [real_inner_comm]
  generalize K - midpoint ℝ A B = x at h2 ⊢
  generalize B - A = y at h2 ⊢
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right] at h2
  linarith

/-- The perpendicular bisector of a constructed segment is a line through two constructed points. -/
private lemma perpBis {S : Set Pt} {A B : Pt} (hA : Constructible S A) (hB : Constructible S B) (hAB : A ≠ B) :
    ∃ P Q : Pt, Constructible S P ∧ Constructible S Q ∧ P ≠ Q ∧ inner ℝ (Q - P) (B - A) = 0 ∧
      ∀ K : Pt, dist K A = dist K B → K ∈ line[ℝ, P, Q] := by
  obtain ⟨w, hw, hn⟩ := BookI.Prop09to12Aux.exists_apex_vector A B
  have hBA : 0 < ‖B - A‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB.symm)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hn
    nlinarith
  have hw' : inner ℝ (-w) (B - A) = 0 := by rw [inner_neg_left, hw, neg_zero]
  have hn' : ‖-w‖ ^ 2 = 3 / 4 * ‖B - A‖ ^ 2 := by rw [norm_neg, hn]
  refine ⟨midpoint ℝ A B + w, midpoint ℝ A B + -w, BookI.Prop09to12Aux.constructible_apex hA hB hAB hw hn,
    BookI.Prop09to12Aux.constructible_apex hA hB hAB hw' hn', ?_, ?_, ?_⟩
  · intro h
    apply hw0
    have h' := add_left_cancel h
    have : (2 : ℝ) • w = 0 := by rw [two_smul]; nth_rewrite 2 [h']; abel
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  · have : midpoint ℝ A B + -w - (midpoint ℝ A B + w) = (-2 : ℝ) • w := by module
    rw [this, real_inner_smul_left, hw, mul_zero]
  · intro K hK
    have hK' := perp_of_eq_dist hK
    have eq := perp2 (sub_ne_zero.2 hAB.symm) hw0 (by rw [real_inner_comm, hw]) hK'
    set k := inner ℝ w (K - midpoint ℝ A B) / ‖w‖ ^ 2
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(1 - k) / 2, ?_⟩
    have hKM : K = midpoint ℝ A B + k • w := by rw [← eq]; abel
    rw [AffineMap.lineMap_apply_module, hKM]
    module

/-- The circumcentre of a triangle is constructible. -/
private lemma circumcentre {S : Set Pt} {A B C : Pt} (hA : Constructible S A) (hB : Constructible S B)
    (hC : Constructible S C) (hT : AffineIndependent ℝ ![A, B, C]) :
    ∃ K : Pt, Constructible S K ∧ dist A K = dist B K ∧ dist C K = dist B K := by
  obtain ⟨hAB, hBC, -⟩ := tri_ne hT
  obtain ⟨P1, Q1, hP1, hQ1, hPQ1, hi1, hl1⟩ := perpBis hA hB hAB
  obtain ⟨P2, Q2, hP2, hQ2, hPQ2, hi2, hl2⟩ := perpBis hB hC hBC
  let s : Affine.Simplex ℝ Pt 2 := ⟨![A, B, C], hT⟩
  have dA : dist A s.circumcenter = s.circumradius := s.dist_circumcenter_eq_circumradius 0
  have dB : dist B s.circumcenter = s.circumradius := s.dist_circumcenter_eq_circumradius 1
  have dC : dist C s.circumcenter = s.circumradius := s.dist_circumcenter_eq_circumradius 2
  have hne : line[ℝ, P1, Q1] ≠ line[ℝ, P2, Q2] := by
    intro hl
    have m1 : P2 ∈ line[ℝ, P1, Q1] := hl ▸ left_mem_affineSpan_pair ℝ P2 Q2
    have m2 : Q2 ∈ line[ℝ, P1, Q1] := hl ▸ right_mem_affineSpan_pair ℝ P2 Q2
    obtain ⟨r1, hr1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 m1
    obtain ⟨r2, hr2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 m2
    have e : Q2 - P2 = (r2 - r1) • (Q1 - P1) := by
      rw [← hr1, ← hr2, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module
    have hr : r2 - r1 ≠ 0 := by
      intro h0; apply hPQ2; rw [h0, zero_smul] at e; exact (sub_eq_zero.1 e).symm
    have h3 : inner ℝ (Q1 - P1) (C - B) = 0 := by
      rw [e, real_inner_smul_left] at hi2
      exact (mul_eq_zero.1 hi2).resolve_left hr
    have := perp2 (sub_ne_zero.2 hPQ1.symm) (sub_ne_zero.2 hAB.symm) hi1 h3
    exact not_indep_of _ this hT
  refine ⟨s.circumcenter, .lineLine hP1 hQ1 hP2 hQ2 hPQ1 hPQ2 hne
    (hl1 _ (by rw [dist_comm, dA, dist_comm, dB])) (hl2 _ (by rw [dist_comm, dB, dist_comm, dC])),
    by rw [dA, dB], by rw [dC, dB]⟩

/-- Four points `O ± u`, `O ± w` with `u ⊥ w`, `‖u‖ = ‖w‖ ≠ 0` form a square. -/
private lemma frame_sq {O u w A B C D : Pt} (hn : ‖u‖ = ‖w‖) (h0 : inner ℝ u w = 0) (hu : u ≠ 0)
    (hA : A = O + u) (hB : B = O + w) (hC : C = O + -u) (hD : D = O + -w) : IsSquare A B C D := by
  subst hA hB hC hD
  have h0' : inner ℝ w u = 0 := by rw [real_inner_comm]; exact h0
  have hn2 : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by rw [hn]
  have hu2 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  simp only [IsSquare, dist_add_left, dist_eq_norm]
  refine ⟨?_, ?_, ?_, ?_, ang_right ?_, ang_right ?_, ang_right ?_, ang_right ?_⟩
  · intro h
    have := add_left_cancel h
    subst this
    rw [real_inner_self_eq_norm_sq] at h0
    linarith
  all_goals first
    | (apply nrm_eq
       simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
         inner_neg_right, real_inner_self_eq_norm_sq, h0, h0']
       linarith)
    | (simp only [add_sub_add_left_eq_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
         inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq, h0, h0']
       linarith)

/-- The side from `O + (w + u)` to `O + (w - u)` (with `u ⊥ w`, `‖u‖ = ‖w‖`) touches the circle of radius `‖w‖`
about `O`, at `O + w`. -/
private lemma frame_touch {O u w X Y : Pt} {ρ : ℝ} (h0 : inner ℝ u w = 0) (hX : X = O + (w + u))
    (hY : Y = O + (w - u)) (hρ : ρ = ‖w‖) : Touches O ρ X Y := by
  subst hX hY hρ
  have h0' : inner ℝ w u = 0 := by rw [real_inner_comm]; exact h0
  refine ⟨O + w, ?_, by rw [dist_eq_norm, add_sub_cancel_left], ?_⟩
  · have : O + w = midpoint ℝ (O + (w + u)) (O + (w - u)) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [this]; exact wbtw_midpoint _ _ _
  · intro Z hZ
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hZ
    have e : AffineMap.lineMap (O + (w + u)) (O + (w - u)) r - O = w + (1 - 2 * r) • u := by
      rw [AffineMap.lineMap_apply_module]; module
    rw [dist_eq_norm, e]
    have h : ‖w‖ ^ 2 ≤ ‖w + (1 - 2 * r) • u‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, h0', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (1 - 2 * r), sq_nonneg ‖u‖]
    nlinarith [norm_nonneg w, norm_nonneg (w + (1 - 2 * r) • u)]

private lemma pm (u v : Pt) (h : inner ℝ u v = 0) : ‖u - v‖ = ‖u + v‖ ∧ ‖v - u‖ = ‖u + v‖ := by
  have h' : inner ℝ v u = 0 := by rw [real_inner_comm]; exact h
  constructor <;> apply nrm_eq <;>
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, h, h'] <;> ring

private lemma inner_aux (u v : Pt) (k : ℝ) (huv : inner ℝ v u = 0) :
    inner ℝ (-(k • v)) ((1 - k) • v - u) = -(k * (1 - k)) * ‖v‖ ^ 2 := by
  simp only [inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, huv]
  ring

/-- A square `A B C D` is `A`, `A + u`, `A + u + v`, `A + v` with `u ⊥ v`, `‖u‖ = ‖v‖ ≠ 0`. -/
private lemma sq_struct {A B C D : Pt} (h : IsSquare A B C D) :
    C = B + (D - A) ∧ inner ℝ (B - A) (D - A) = 0 ∧ ‖B - A‖ = ‖D - A‖ ∧ B - A ≠ 0 := by
  obtain ⟨hAB, d1, d2, d3, a1, a2, a3, -⟩ := h
  have hu : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
  have huv : inner ℝ (B - A) (D - A) = 0 := by rw [real_inner_comm]; exact inner_of_ang_right a1
  have hn : ‖B - A‖ = ‖D - A‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, d1, d2, d3]
  have hv : D - A ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact hu (norm_eq_zero.1 hn)
  have h2 : inner ℝ (B - A) (C - B) = 0 := by
    have := inner_of_ang_right a2
    rw [show A - B = -(B - A) by abel, inner_neg_left, neg_eq_zero] at this
    exact this
  have hk := perp2 hu hv huv h2
  set k := inner ℝ (D - A) (C - B) / ‖D - A‖ ^ 2
  have hCB : ‖C - B‖ = ‖D - A‖ := by
    rw [← hn, ← dist_eq_norm, ← dist_eq_norm, dist_comm C B, ← d1, dist_comm]
  have hvpos : 0 < ‖D - A‖ := norm_pos_iff.2 hv
  have habs : |k| = 1 := by
    rw [hk, norm_smul, Real.norm_eq_abs] at hCB
    calc |k| = |k| * ‖D - A‖ / ‖D - A‖ := by field_simp
      _ = 1 := by rw [hCB, div_self hvpos.ne']
  have h3 := inner_of_ang_right a3
  have e1 : B - C = -(k • (D - A)) := by rw [← hk]; abel
  have e2 : D - C = (1 - k) • (D - A) - (B - A) := by
    rw [show D - C = (D - A) - (B - A) - (C - B) by abel, hk]; module
  rw [e1, e2, inner_aux _ _ _ (by rw [real_inner_comm]; exact huv)] at h3
  have hk1 : k * (1 - k) = 0 := by
    have : k * (1 - k) * ‖D - A‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have hk' : k = 1 := by
    rcases mul_eq_zero.1 hk1 with h | h
    · rw [h, abs_zero] at habs; norm_num at habs
    · linarith
  refine ⟨?_, huv, hn, hu⟩
  rw [hk', one_smul] at hk
  rw [← hk]; abel

/-! ## Proofs -/

theorem c03_true : c03 := by
  intro O A B C D E hA hC hD hAEB hCED _
  have hcos : Cospherical ({A, B, C, D} : Set Pt) := by
    refine ⟨O, dist B O, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h | h | h | h <;> rw [h] <;> assumption
  have := mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_pi hcos hAEB.angle₁₂₃_eq_pi hCED.angle₁₂₃_eq_pi
  rw [dist_comm B E, dist_comm D E] at this
  exact this

theorem c04_true : c04 := by
  intro O ρ D A C B hρ hD hA hC hCA hDCA hB htan
  rw [power_secant hD hA hC hCA hDCA]
  have hDB : D ≠ B := by rintro rfl; linarith
  have hi := tangent_inner hB hDB htan
  have e : D - O = (D - B) + (B - O) := by abel
  rw [dist_eq_norm D O, e, norm_add_sq_real, hi, ← dist_eq_norm, ← dist_eq_norm, hB]
  ring

theorem c05_true : c05 := by
  intro O ρ D A C B hρ hD hA hC hCA hDCA hB hpow Z hZ
  rw [power_secant hD hA hC hCA hDCA] at hpow
  have e : D - O = (D - B) + (B - O) := by abel
  rw [dist_eq_norm D O, e, norm_add_sq_real, ← dist_eq_norm, ← dist_eq_norm, hB] at hpow
  have hi : inner ℝ (D - B) (B - O) = 0 := by nlinarith
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hZ
  have hρ0 : 0 ≤ ρ := hρ.le
  have h2 : ρ ^ 2 ≤ dist (AffineMap.lineMap D B r) O ^ 2 := by
    have : AffineMap.lineMap D B r = AffineMap.lineMap B D (1 - r) := by
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module
    rw [this, dist_sq_lineMap, hi, hB]
    nlinarith [sq_nonneg (1 - r), sq_nonneg ‖D - B‖]
  nlinarith [dist_nonneg (x := AffineMap.lineMap D B r) (y := O)]

theorem c06_true : c06 := by
  intro O P D E hOP hDE hle
  have hO : Constructible {O, P, D, E} O := .base (by simp)
  have hP : Constructible {O, P, D, E} P := .base (by simp)
  have hD : Constructible {O, P, D, E} D := .base (by simp)
  have hE : Constructible {O, P, D, E} E := .base (by simp)
  have hr : 0 < dist P O := dist_pos.2 hOP.symm
  have hd : 0 < dist D E := dist_pos.2 hDE
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨L, hL, hPL⟩ := BookI.Prop20to23Aux.constructible_transfer hP hD hE
    obtain ⟨X, hXP, hXO⟩ := BookI.Prop20to23Aux.exists_dist_eq_dist_eq P O (a := dist D E) (c := dist P O)
      (by linarith) (by linarith) (by linarith)
    refine ⟨P, X, hP, .circleCircle hP hL hO hP hOP.symm (by rw [hXP, dist_comm L P, hPL]) hXO, rfl, hXO, ?_⟩
    rw [dist_comm, hXP]
  · have hQ : Constructible {O, P, D, E} (AffineMap.lineMap P O (2 : ℝ)) :=
      .lineCircle hP hO hO hP hOP.symm (AffineMap.lineMap_mem_affineSpan_pair _ _ _) (by
        rw [dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module,
          show (1 - (2 : ℝ)) • P + (2 : ℝ) • O - O = -(P - O) by module, norm_neg])
    refine ⟨P, AffineMap.lineMap P O (2 : ℝ), hP, hQ, rfl, ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module,
        show (1 - (2 : ℝ)) • P + (2 : ℝ) • O - O = -(P - O) by module, norm_neg]
    · rw [heq, dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module,
        show P - ((1 - (2 : ℝ)) • P + (2 : ℝ) • O) = (2 : ℝ) • (P - O) by module, norm_smul]
      norm_num

theorem c10_true : c10 := by
  intro A B C hT
  exact circumcentre (.base (by simp)) (.base (by simp)) (.base (by simp)) hT

private lemma mid_mem_line (B C : Pt) : midpoint ℝ B C ∈ line[ℝ, B, C] :=
  mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1 / 2, by
    rw [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]; module⟩

private lemma line_sub_mid {p B C : Pt} (h : p ∈ line[ℝ, B, C]) :
    ∃ t : ℝ, p - midpoint ℝ B C = t • (C - B) := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
  exact ⟨r - 1 / 2, by rw [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]; module⟩

private lemma key11 (A B C O : Pt) (hA : dist A O = dist B O) (hC : dist C O = dist B O) :
    inner ℝ (B - A) (C - A) = 2 * inner ℝ (O - midpoint ℝ B C) (A - midpoint ℝ B C) := by
  have e1 : B - A = (B - O) - (A - O) := by abel
  have e2 : C - A = (C - O) - (A - O) := by abel
  have e3 : O - midpoint ℝ B C = -((1 / 2 : ℝ) • ((B - O) + (C - O))) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have e4 : A - midpoint ℝ B C = (A - O) - (1 / 2 : ℝ) • ((B - O) + (C - O)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [dist_eq_norm, dist_eq_norm] at hA hC
  have hA2 : ‖A - O‖ ^ 2 = ‖B - O‖ ^ 2 := by rw [hA]
  have hC2 : ‖C - O‖ ^ 2 = ‖B - O‖ ^ 2 := by rw [hC]
  rw [e1, e2, e3, e4]
  generalize A - O = a at hA2 ⊢
  generalize B - O = b at hA2 hC2 ⊢
  generalize C - O = c at hC2 ⊢
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right]
  linarith [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c, real_inner_self_eq_norm_sq a,
    real_inner_self_eq_norm_sq b, real_inner_self_eq_norm_sq c]

theorem c11_true : c11 := by
  intro A B C O hT hA hC
  have hk := key11 A B C O hA hC
  have hperp : inner ℝ (O - midpoint ℝ B C) (C - B) = 0 := by
    rw [real_inner_comm]; exact perp_of_eq_dist (by rw [dist_comm, ← hC, dist_comm])
  have hlineperp : ∀ p ∈ line[ℝ, B, C], inner ℝ (O - midpoint ℝ B C) (p - midpoint ℝ B C) = 0 := by
    intro p hp
    obtain ⟨t, ht⟩ := line_sub_mid hp
    rw [ht, real_inner_smul_right, hperp, mul_zero]
  have hang : ∠ B A C = InnerProductGeometry.angle (B - A) (C - A) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  refine ⟨fun hin => ?_, fun hon => ?_, fun hopp => ?_⟩
  · obtain ⟨α, β, γ, hα, hβ, hγ, hs, hO⟩ := BookI.Prop20to23Aux.barycentric_of_mem_interior hT hin
    have e : O - midpoint ℝ B C = α • (A - midpoint ℝ B C) + ((β - γ) / 2) • (B - C) := by
      rw [hO, midpoint_eq_smul_add, invOf_eq_inv]
      rw [show α = 1 - β - γ by linarith]; module
    have hOM : O - midpoint ℝ B C ≠ 0 := by
      intro h0
      have e' : α • (A - midpoint ℝ B C) = ((β - γ) / 2) • (C - B) := by
        rw [show C - B = -(B - C) by abel, smul_neg, eq_neg_iff_add_eq_zero, ← e]; exact h0
      have hA'' : A - midpoint ℝ B C = ((β - γ) / (2 * α)) • (C - B) := by
        rw [show (β - γ) / (2 * α) = α⁻¹ * ((β - γ) / 2) by field_simp, mul_smul, ← e', smul_smul,
          inv_mul_cancel₀ hα.ne', one_smul]
      have hmem : A ∈ line[ℝ, B, C] := by
        refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨1 / 2 + (β - γ) / (2 * α), ?_⟩
        rw [AffineMap.lineMap_apply_module,
          show A = midpoint ℝ B C + ((β - γ) / (2 * α)) • (C - B) by rw [← hA'']; abel,
          midpoint_eq_smul_add, invOf_eq_inv]
        module
      exact (affineIndependent_iff_not_collinear_set.1 hT) (collinear_insert_of_mem_affineSpan_pair hmem)
    have h1 : inner ℝ (O - midpoint ℝ B C) (O - midpoint ℝ B C) =
        α * inner ℝ (O - midpoint ℝ B C) (A - midpoint ℝ B C) := by
      nth_rewrite 2 [e]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        show B - C = -(C - B) by abel, inner_neg_right, hperp]
      ring
    rw [real_inner_self_eq_norm_sq] at h1
    have hpos : 0 < inner ℝ (O - midpoint ℝ B C) (A - midpoint ℝ B C) := by
      have : 0 < ‖O - midpoint ℝ B C‖ ^ 2 := pow_pos (norm_pos_iff.2 hOM) 2
      nlinarith
    rw [hang]
    by_contra hle
    push Not at hle
    have := InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.2 hle
    linarith
  · obtain ⟨t, ht⟩ := line_sub_mid hon
    have h0 : O - midpoint ℝ B C = 0 := by
      rw [ht, real_inner_smul_left] at hperp
      have hCB : inner ℝ (C - B) (C - B) ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2
          (sub_ne_zero.2 (tri_ne hT).2.1.symm))
      rw [ht, (mul_eq_zero.1 hperp).resolve_right hCB, zero_smul]
    rw [hang, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, hk, h0, inner_zero_left, mul_zero]
  · obtain ⟨⟨p1, hp1, p2, hp2, hray⟩, hAn, hOn⟩ := hopp
    have hOM : O - midpoint ℝ B C ≠ 0 := by
      intro h0; apply hOn; rw [sub_eq_zero.1 h0]; exact mid_mem_line B C
    have hx : A -ᵥ p1 ≠ 0 := by
      rw [vsub_ne_zero]; rintro rfl; exact hAn hp1
    have hy : p2 -ᵥ O ≠ 0 := by
      rw [vsub_ne_zero]; rintro rfl; exact hOn hp2
    obtain ⟨r1, r2, hr1, hr2, hr⟩ := hray.exists_pos hx hy
    rw [vsub_eq_sub, vsub_eq_sub] at hr
    have i1 : inner ℝ (O - midpoint ℝ B C) (A - midpoint ℝ B C) =
        inner ℝ (O - midpoint ℝ B C) (A - p1) := by
      rw [show A - midpoint ℝ B C = (A - p1) + (p1 - midpoint ℝ B C) by abel, inner_add_right,
        hlineperp p1 hp1, add_zero]
    have i2 : inner ℝ (O - midpoint ℝ B C) (p2 - O) = -‖O - midpoint ℝ B C‖ ^ 2 := by
      rw [show p2 - O = (p2 - midpoint ℝ B C) - (O - midpoint ℝ B C) by abel, inner_sub_right,
        hlineperp p2 hp2, real_inner_self_eq_norm_sq]; ring
    have i3 : r1 * inner ℝ (O - midpoint ℝ B C) (A - p1) = r2 * inner ℝ (O - midpoint ℝ B C) (p2 - O) := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, hr]
    have hneg : inner ℝ (O - midpoint ℝ B C) (A - midpoint ℝ B C) < 0 := by
      have : 0 < ‖O - midpoint ℝ B C‖ ^ 2 := pow_pos (norm_pos_iff.2 hOM) 2
      rw [i1]
      rw [i2] at i3
      nlinarith
    rw [hang]
    exact InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.1 (by rw [hk]; linarith)

private lemma ip (u v : Pt) (α β γ δ : ℝ) :
    inner ℝ (α • u + β • v) (γ • u + δ • v) =
      α * γ * ‖u‖ ^ 2 + (α * δ + β * γ) * inner ℝ u v + β * δ * ‖v‖ ^ 2 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u v]
  ring

/-- A side `XY` touches the circle about `I` of radius `ρ` when the foot `T` of the perpendicular from `I` lies on
the side at distance `ρ`. -/
private lemma touch_of_perp {I T X Y : Pt} {ρ : ℝ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hT : T = AffineMap.lineMap X Y t) (hperp : inner ℝ (T - I) (Y - X) = 0) (hρ : dist T I = ρ) :
    Touches I ρ X Y := by
  refine ⟨T, ⟨t, ⟨ht0, ht1⟩, hT.symm⟩, hρ, fun Z hZ => ?_⟩
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hZ
  have e : AffineMap.lineMap X Y r - I = (T - I) + (r - t) • (Y - X) := by
    rw [hT]; simp only [AffineMap.lineMap_apply_module]; module
  have hρ0 : 0 ≤ ρ := hρ ▸ dist_nonneg
  have hTI : ‖T - I‖ = ρ := by rw [← dist_eq_norm]; exact hρ
  have h2 : ρ ^ 2 ≤ dist (AffineMap.lineMap X Y r) I ^ 2 := by
    rw [dist_eq_norm, e, norm_add_sq_real, real_inner_smul_right, hperp, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hTI]
    nlinarith [sq_nonneg (r - t), sq_nonneg ‖Y - X‖]
  nlinarith [dist_nonneg (x := AffineMap.lineMap X Y r) (y := I)]

/-- The point on the ray from `O` towards `Q` at the distance `OP` from `O` is constructible. -/
private lemma ray_point {S : Set Pt} {O P Q : Pt} (hO : Constructible S O) (hP : Constructible S P)
    (hQ : Constructible S Q) (hQO : Q ≠ O) :
    Constructible S (O + (dist P O / dist Q O) • (Q - O)) := by
  obtain ⟨X, hX, hXs, hXr⟩ := BookI.circle_meets_ray O P Q hQO
  have hX' : Constructible S X := BookII.constr_trans (by
    intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hO
    · exact hP
    · exact hQ) hX
  rw [Metric.mem_sphere] at hXs
  rw [vsub_eq_sub, vsub_eq_sub] at hXr
  obtain ⟨k, hk0, hk⟩ := hXr.exists_nonneg_left (sub_ne_zero.2 hQO)
  have hQO' : 0 < dist Q O := dist_pos.2 hQO
  have hkv : k = dist P O / dist Q O := by
    rw [eq_div_iff hQO'.ne', ← hXs, dist_eq_norm X O, ← hk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0,
      dist_eq_norm]
  rw [← hkv, hk, add_sub_cancel]
  exact hX'

theorem c09_true : c09 := by
  intro A B C hT
  obtain ⟨hAB, -, -⟩ := tri_ne hT
  obtain ⟨u, rfl⟩ : ∃ u, B = A + u := ⟨B - A, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, C = A + v := ⟨C - A, by abel⟩
  have hcol : ∀ k : ℝ, v ≠ k • u := by
    intro k hk
    exact not_indep_of (k - 1) (by rw [hk]; module) hT
  have hu : u ≠ 0 := fun h => hAB (by rw [h, add_zero])
  have hv : v ≠ 0 := fun h => hcol 0 (by rw [h, zero_smul])
  have hvu : v - u ≠ 0 := fun h => hcol 1 (by rw [one_smul]; exact sub_eq_zero.1 h)
  obtain ⟨a, ha⟩ : ∃ a, ‖v - u‖ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ‖v‖ = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, ‖u‖ = c := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ norm_pos_iff.2 hvu
  have hb0 : 0 < b := hb ▸ norm_pos_iff.2 hv
  have hc0 : 0 < c := hc ▸ norm_pos_iff.2 hu
  have hp : inner ℝ u v = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by
    have := norm_sub_sq_real v u
    rw [ha, hb, hc, real_inner_comm] at this
    linarith
  have t1 : a ≤ b + c := by rw [← ha, ← hb, ← hc]; exact norm_sub_le v u
  have t2 : b ≤ a + c := by
    have := norm_add_le (v - u) u; rwa [sub_add_cancel, ha, hb, hc] at this
  have t3 : c ≤ a + b := by
    have := norm_sub_le v (v - u); rwa [sub_sub_cancel, ha, hb, hc, add_comm] at this
  have hs0 : 0 < a + b + c := by positivity
  set S : Set Pt := {A, A + u, A + v} with hS
  have hA : Constructible S A := .base (by simp [hS])
  have hB : Constructible S (A + u) := .base (by simp [hS])
  have hC : Constructible S (A + v) := .base (by simp [hS])
  have hBA : A + u ≠ A := fun h => hu (by simpa using h)
  have hCB : A + v ≠ A + u := fun h => hvu (by rw [add_left_cancel h, sub_self])
  -- the bisector of the angle at `A`
  have hXA : Constructible S (A + (b / c) • u) := by
    have := ray_point hA hC hB hBA
    rwa [dist_eq_norm (A + v), dist_eq_norm (A + u), add_sub_cancel_left, add_sub_cancel_left, hb, hc] at this
  have hXB : Constructible S (A + u + (a / c) • (-u)) := by
    have := ray_point hB hC hA hBA.symm
    rwa [dist_eq_norm (A + v), dist_eq_norm A, show A + v - (A + u) = v - u by abel,
      show A - (A + u) = -u by abel, norm_neg, ha, hc] at this
  have hMA := BookI.Prop09to12Aux.constructible_midpoint hXA hC (fun h => hcol (b / c) (add_left_cancel h).symm)
  have hMB := BookI.Prop09to12Aux.constructible_midpoint hXB hC (fun h => hcol (1 - a / c) (by
    have h' : u + (a / c) • -u = v := by rw [← add_left_cancel_iff (a := A), ← add_assoc]; exact h
    rw [← h']; module))
  set MA := midpoint ℝ (A + (b / c) • u) (A + v) with hMA_def
  set MB := midpoint ℝ (A + u + (a / c) • -u) (A + v) with hMB_def
  have hAMA : A ≠ MA := by
    intro h
    apply hcol (-(b / c))
    have : MA - A = (1 / 2 : ℝ) • ((b / c) • u + v) := by
      rw [hMA_def, midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [← h, sub_self] at this
    have h2 := (smul_eq_zero.1 this.symm).resolve_left (by norm_num)
    rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact h2
  have hBMB : A + u ≠ MB := by
    intro h
    apply hcol (1 + a / c)
    have : MB - (A + u) = (1 / 2 : ℝ) • (v - (1 + a / c) • u) := by
      rw [hMB_def, midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [← h, sub_self] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  set I : Pt := A + (b / (a + b + c)) • u + (c / (a + b + c)) • v with hI
  have hIA : I ∈ line[ℝ, A, MA] := mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨2 * c / (a + b + c), by
    rw [AffineMap.lineMap_apply_module, hMA_def, midpoint_eq_smul_add, invOf_eq_inv, hI]
    match_scalars <;> field_simp <;> ring⟩
  have hIB : I ∈ line[ℝ, A + u, MB] := mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨2 * c / (a + b + c), by
    rw [AffineMap.lineMap_apply_module, hMB_def, midpoint_eq_smul_add, invOf_eq_inv, hI]
    match_scalars <;> field_simp <;> ring⟩
  have hne : line[ℝ, A, MA] ≠ line[ℝ, A + u, MB] := by
    intro hl
    have m : A + u ∈ line[ℝ, A, MA] := hl ▸ left_mem_affineSpan_pair ℝ (A + u) MB
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 m
    rw [AffineMap.lineMap_apply_module, hMA_def, midpoint_eq_smul_add, invOf_eq_inv] at ht
    have e : (t / 2) • v = (1 - t * b / (2 * c)) • u := by
      have : (t / 2) • v - (1 - t * b / (2 * c)) • u =
          ((1 - t) • A + t • (2⁻¹ : ℝ) • (A + (b / c) • u + (A + v))) - (A + u) := by module
      rw [ht, sub_self] at this
      exact sub_eq_zero.1 this
    have ht0 : t / 2 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at e
      have : t = 0 := by linarith
      rw [this] at e
      apply hu
      simpa using e.symm
    apply hcol ((1 - t * b / (2 * c)) / (t / 2))
    rw [div_eq_mul_inv, mul_comm _ (t / 2)⁻¹, mul_smul, ← e, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hIc : Constructible S I := .lineLine hA hMA hB hMB hAMA hBMB hne hIA hIB
  -- the foot of the perpendicular from `I` to `AB`
  have hInot : I ∉ line[ℝ, A, A + u] := by
    intro h
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
    apply hcol ((r - b / (a + b + c)) / (c / (a + b + c)))
    have e : (c / (a + b + c)) • v = (r - b / (a + b + c)) • u := by
      have : (c / (a + b + c)) • v - (r - b / (a + b + c)) • u = I - AffineMap.lineMap A (A + u) r := by
        rw [AffineMap.lineMap_apply_module, hI]; module
      rw [hr, sub_self] at this
      exact sub_eq_zero.1 this
    have hc' : c / (a + b + c) ≠ 0 := by positivity
    rw [div_eq_mul_inv, mul_comm _ (c / (a + b + c))⁻¹, mul_smul, ← e, smul_smul, inv_mul_cancel₀ hc', one_smul]
  obtain ⟨H, hH, hHl, hHi⟩ := BookI.Prop12_true A (A + u) I hBA.symm hInot
  have hHc : Constructible S H := BookII.constr_trans (by
    intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hIc) hH
  set tc := (b + c - a) / (2 * c) with htc
  set tb := (b + c - a) / (2 * b) with htb
  set ta := (a + c - b) / (2 * a) with hta
  have hHe : H = A + tc • u := by
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hHl
    rw [vsub_eq_sub, vsub_eq_sub] at hHi
    rw [show I - AffineMap.lineMap A (A + u) r = (b / (a + b + c) - r) • u + (c / (a + b + c)) • v by
        rw [AffineMap.lineMap_apply_module, hI]; module,
      show A + u - A = (1 : ℝ) • u + (0 : ℝ) • v by module, ip, hc, hb, hp] at hHi
    have hr : r = tc := by
      have h1 : r * c ^ 2 = b / (a + b + c) * c ^ 2 + c / (a + b + c) * ((b ^ 2 + c ^ 2 - a ^ 2) / 2) := by
        linarith
      have h2 : b / (a + b + c) * c ^ 2 + c / (a + b + c) * ((b ^ 2 + c ^ 2 - a ^ 2) / 2) = tc * c ^ 2 := by
        rw [htc]; field_simp; ring
      exact mul_right_cancel₀ (pow_ne_zero 2 hc0.ne') (h1.trans h2)
    rw [AffineMap.lineMap_apply_module, hr]; module
  -- the three feet and the equal radii
  have eC : A + tc • u - I = (tc - b / (a + b + c)) • u + (-(c / (a + b + c))) • v := by rw [hI]; module
  have eB : A + tb • v - I = (-(b / (a + b + c))) • u + (tb - c / (a + b + c)) • v := by rw [hI]; module
  have eA : A + u + ta • (v - u) - I =
      (1 - ta - b / (a + b + c)) • u + (ta - c / (a + b + c)) • v := by rw [hI]; module
  have hρ0 : 0 < dist (A + tc • u) I := by
    apply dist_pos.2
    intro h; apply hInot; rw [← h]
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨tc, by rw [AffineMap.lineMap_apply_module]; module⟩
  have rB : dist (A + tb • v) I = dist (A + tc • u) I := by
    rw [dist_eq_norm, dist_eq_norm]; apply nrm_eq
    rw [eB, eC, ip, ip, hc, hb, hp, htb, htc]
    field_simp; ring
  have rA : dist (A + u + ta • (v - u)) I = dist (A + tc • u) I := by
    rw [dist_eq_norm, dist_eq_norm]; apply nrm_eq
    rw [eA, eC, ip, ip, hc, hb, hp, hta, htc]
    field_simp; ring
  refine ⟨I, H, hIc, hHc, by rw [hHe]; exact hρ0, ?_, ?_, ?_⟩ <;> rw [hHe]
  · refine touch_of_perp tc (by rw [htc]; apply div_nonneg <;> linarith)
      (by rw [htc, div_le_one (by positivity)]; linarith)
      (by rw [AffineMap.lineMap_apply_module]; module) ?_ rfl
    rw [eC, show A + u - A = (1 : ℝ) • u + (0 : ℝ) • v by module, ip, hc, hb, hp, htc]
    field_simp; ring
  · refine touch_of_perp ta (by rw [hta]; apply div_nonneg <;> linarith)
      (by rw [hta, div_le_one (by positivity)]; linarith)
      (by rw [AffineMap.lineMap_apply_module]; module) ?_ rA
    rw [eA, show A + v - (A + u) = (-1 : ℝ) • u + (1 : ℝ) • v by module, ip, hc, hb, hp, hta]
    field_simp; ring
  · refine touch_of_perp (1 - tb) (by rw [htb, sub_nonneg, div_le_one (by positivity)]; linarith)
      (by rw [htb]; have : 0 ≤ (b + c - a) / (2 * b) := by apply div_nonneg <;> linarith
          linarith)
      (by rw [AffineMap.lineMap_apply_module]; module) ?_ rB
    rw [eB, show A - (A + v) = (0 : ℝ) • u + (-1 : ℝ) • v by module, ip, hc, hb, hp, htb]
    field_simp; ring

/-- The image of a constructed point under the translation carrying `K` to `O` is constructible. -/
private lemma translate {S : Set Pt} {O K X : Pt} (hO : Constructible S O) (hK : Constructible S K)
    (hX : Constructible S X) : Constructible S (X + (O - K)) := by
  by_cases hOK : O = K
  · rw [hOK, sub_self, add_zero]; exact hX
  by_cases hXO : X = O
  · subst hXO
    exact .lineCircle hK hX hX hK (Ne.symm hOK)
      (mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨2, by rw [AffineMap.lineMap_apply_module]; module⟩)
      (by rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_sub_rev])
  obtain ⟨L1, hL1, h1⟩ := BookI.Prop20to23Aux.constructible_transfer hO hX hK
  obtain ⟨L2, hL2, h2⟩ := BookI.Prop20to23Aux.constructible_transfer hX hO hK
  refine .circleCircle hO hL1 hX hL2 (Ne.symm hXO) ?_ ?_
  · rw [dist_comm L1 O, h1, dist_eq_norm, dist_eq_norm, show X + (O - K) - O = X - K by abel]
  · rw [dist_comm L2 X, h2, dist_eq_norm, dist_eq_norm, add_sub_cancel_left]

private lemma ang_scale {k : ℝ} (hk : k ≠ 0) (f : Pt → Pt) (hf : ∀ X Y, f X - f Y = k • (X - Y))
    (a b c : Pt) : ∠ (f a) (f b) (f c) = ∠ a b c := by
  rw [EuclideanGeometry.angle, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, hf, hf,
    InnerProductGeometry.angle_smul_smul hk]

theorem c07_true : c07 := by
  intro O P D E F hOP hT
  have mem : ∀ X ∈ ({O, P, D, E, F} : Set Pt), Constructible {O, P, D, E, F} X := fun X h => .base h
  have hO := mem O (by simp)
  have hP := mem P (by simp)
  obtain ⟨K, hK, dD, dF⟩ := circumcentre (mem D (by simp)) (mem E (by simp)) (mem F (by simp)) hT
  obtain ⟨hDE, -, -⟩ := tri_ne hT
  have hR : 0 < dist E K := by
    rcases (dist_nonneg (x := E) (y := K)).lt_or_eq with h | h
    · exact h
    · exfalso; apply hDE
      rw [← h] at dD
      rw [dist_eq_zero.1 dD, dist_eq_zero.1 h.symm]
  have hr : 0 < dist P O := dist_pos.2 hOP.symm
  obtain ⟨L, hL, hKL⟩ := BookI.Prop20to23Aux.constructible_transfer hK hP hO
  set k := dist P O / dist E K with hk
  have hk0 : 0 < k := div_pos hr hR
  have ray : ∀ X, Constructible {O, P, D, E, F} X → dist X K = dist E K →
      Constructible {O, P, D, E, F} (K + k • (X - K)) := by
    intro X hX hXK
    have hXK' : X ≠ K := fun h => by rw [h, dist_self] at hXK; linarith
    have := ray_point hK hL hX hXK'
    rwa [dist_comm L K, hKL, hXK] at this
  set f : Pt → Pt := fun X => K + k • (X - K) + (O - K) with hf
  have fsub : ∀ X Y, f X - f Y = k • (X - Y) := by intro X Y; simp only [hf]; module
  have finj : ∀ X Y, f X = f Y → X = Y := by
    intro X Y h
    have := fsub X Y
    rw [h, sub_self, eq_comm, smul_eq_zero] at this
    exact sub_eq_zero.1 (this.resolve_left hk0.ne')
  have fO : ∀ X, dist X K = dist E K → dist (f X) O = dist P O := by
    intro X hX
    rw [dist_eq_norm, show f X - O = k • (X - K) by simp only [hf]; abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos hk0, ← dist_eq_norm, hX, hk, div_mul_cancel₀ _ hR.ne']
  have hang := ang_scale hk0.ne' f fsub
  refine ⟨f D, f E, f F, translate hO hK (ray D (mem D (by simp)) dD),
    translate hO hK (ray E (mem E (by simp)) rfl), translate hO hK (ray F (mem F (by simp)) dF), ?_,
    fO D dD, fO E rfl, fO F dF, hang _ _ _, hang _ _ _, hang _ _ _⟩
  rw [affineIndependent_iff_not_collinear_set] at hT ⊢
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at hT ⊢
  rw [hang]
  intro h; apply hT
  rcases h with h | h | h
  · exact Or.inl (finj _ _ h)
  · exact Or.inr (Or.inl (finj _ _ h))
  · exact Or.inr (Or.inr h)

/-- In a given circle, the ends of two perpendicular diameters are constructible. -/
private lemma diameters (O P : Pt) (hOP : O ≠ P) :
    ∃ w : Pt, Constructible {O, P} (O + (P - O)) ∧ Constructible {O, P} (O + w) ∧
      Constructible {O, P} (O + -(P - O)) ∧ Constructible {O, P} (O + -w) ∧
      ‖P - O‖ = ‖w‖ ∧ inner ℝ (P - O) w = 0 := by
  have hO : Constructible {O, P} O := .base (by simp)
  have hP : Constructible {O, P} P := .base (by simp)
  obtain ⟨F, hF, hFO, hFi⟩ := BookI.Prop11_true P O O hOP.symm (right_mem_affineSpan_pair ℝ P O)
  have hF' : Constructible {O, P} F := hF.mono (by intro x hx; simp at hx ⊢; tauto)
  obtain ⟨X, hX, hXs, hXr⟩ := BookI.circle_meets_ray O P F hFO
  have hX' : Constructible {O, P} X := BookII.constr_trans (by
    intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hO
    · exact hP
    · exact hF') hX
  rw [Metric.mem_sphere] at hXs
  have hXO : X ≠ O := by
    rintro rfl; rw [dist_self] at hXs; exact hOP (dist_eq_zero.1 hXs.symm).symm
  rw [vsub_eq_sub, vsub_eq_sub] at hXr
  obtain ⟨c, hc⟩ : ∃ c : ℝ, X - O = c • (F - O) := by
    rcases hXr.exists_nonneg_left (sub_ne_zero.2 hFO) with ⟨c, -, hc⟩
    exact ⟨c, hc.symm⟩
  refine ⟨X - O, by rw [add_sub_cancel]; exact hP, by rw [add_sub_cancel]; exact hX', ?_, ?_, ?_, ?_⟩
  · exact .lineCircle hP hO hO hP hOP.symm
      (mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨2, by rw [AffineMap.lineMap_apply_module]; module⟩)
      (by rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_neg])
  · exact .lineCircle hX' hO hO hP hXO
      (mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨2, by rw [AffineMap.lineMap_apply_module]; module⟩)
      (by rw [dist_eq_norm, add_sub_cancel_left, norm_neg, ← dist_eq_norm, hXs])
  · rw [← dist_eq_norm, ← dist_eq_norm, hXs]
  · rw [vsub_eq_sub, vsub_eq_sub] at hFi
    rw [hc, real_inner_smul_right, real_inner_comm, show P - O = -(O - P) by abel, inner_neg_right, hFi]
    simp

theorem c12_true : c12 := by
  intro O P hOP
  obtain ⟨w, hA, hB, hC, hD, hn, h0⟩ := diameters O P hOP
  have hu : P - O ≠ 0 := sub_ne_zero.2 hOP.symm
  refine ⟨_, _, _, _, hA, hB, hC, hD, frame_sq hn h0 hu rfl rfl rfl rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [dist_eq_norm, add_sub_cancel_left, norm_neg, ← hn]

theorem c13_true : c13 := by
  intro O P hOP
  obtain ⟨w, hA, hB, hC, hD, hn, h0⟩ := diameters O P hOP
  set u := P - O with hu_def
  have hu : u ≠ 0 := sub_ne_zero.2 hOP.symm
  have h0' : inner ℝ w u = 0 := by rw [real_inner_comm]; exact h0
  have hn2 : ‖u‖ ^ 2 = ‖w‖ ^ 2 := by rw [hn]
  have hO : Constructible {O, P} O := .base (by simp)
  -- the corners, each where two of the circles of radius `ρ` about consecutive diameter ends meet
  have cc : ∀ a b : Pt, ‖a‖ = ‖u‖ → ‖b‖ = ‖u‖ → a ≠ b → Constructible {O, P} (O + a) →
      Constructible {O, P} (O + b) → Constructible {O, P} (O + (a + b)) := by
    intro a b ha hb hab h1 h2
    refine .circleCircle h1 hO h2 hO (fun h => hab (add_left_cancel h)) ?_ ?_
    · rw [dist_eq_norm, dist_eq_norm, show O + (a + b) - (O + a) = b by abel,
        show O - (O + a) = -a by abel, norm_neg, ha, hb]
    · rw [dist_eq_norm, dist_eq_norm, show O + (a + b) - (O + b) = a by abel,
        show O - (O + b) = -b by abel, norm_neg, ha, hb]
  have hw : ‖w‖ = ‖u‖ := hn.symm
  have hne : ∀ a b : Pt, inner ℝ a b = 0 → a ≠ 0 → a ≠ b := by
    intro a b hab ha h; subst h; rw [real_inner_self_eq_norm_sq] at hab
    exact ha (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hab))
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact hu (norm_eq_zero.1 hw.symm)
  have nneg : ∀ a : Pt, ‖-a‖ = ‖a‖ := fun a => norm_neg a
  have E1 := cc u w rfl hw (hne u w h0 hu) hA hB
  have E2 := cc w (-u) hw (by rw [nneg]) (hne w (-u) (by rw [inner_neg_right, h0', neg_zero]) hw0) hB hC
  have E3 := cc (-u) (-w) (by rw [nneg]) (by rw [nneg, hw])
    (hne (-u) (-w) (by rw [inner_neg_left, inner_neg_right, h0, neg_zero, neg_zero]) (neg_ne_zero.2 hu)) hC hD
  have E4 := cc (-w) u (by rw [nneg, hw]) rfl
    (hne (-w) u (by rw [inner_neg_left, h0', neg_zero]) (neg_ne_zero.2 hw0)) hD hA
  have hρ : dist P O = ‖u‖ := dist_eq_norm P O
  have hsq : inner ℝ (u + w) (w + -u) = 0 := by
    simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, h0, h0']
    linarith
  have hsn : ‖u + w‖ = ‖w + -u‖ := by
    apply nrm_eq
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_self_eq_norm_sq,
      h0, h0']
    ring
  have hs0 : u + w ≠ 0 := by
    intro h
    have : inner ℝ (u + w) (u + w) = 0 := by rw [h, inner_zero_left]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, h0, h0'] at this
    have : ‖u‖ ^ 2 = 0 := by linarith [sq_nonneg ‖w‖, sq_nonneg ‖u‖]
    exact hu (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this))
  refine ⟨_, _, _, _, E1, E2, E3, E4, frame_sq hsn hsq hs0 rfl rfl (by abel) (by abel), ?_, ?_, ?_, ?_⟩
  · exact frame_touch (u := u) (w := w) h0 (by abel) (by abel) (by rw [hρ, hw])
  · exact frame_touch (u := w) (w := -u) (by rw [inner_neg_right, h0', neg_zero]) (by abel)
      (by abel) (by rw [hρ, nneg])
  · exact frame_touch (u := -u) (w := -w) (by rw [inner_neg_left, inner_neg_right, h0, neg_neg]) (by abel)
      (by abel) (by rw [hρ, nneg, hw])
  · exact frame_touch (u := -w) (w := u) (by rw [inner_neg_left, h0', neg_zero]) (by abel)
      (by abel) (by rw [hρ])

theorem c14_true : c14 := by
  intro A B C D hsq
  obtain ⟨hC, huv, hn, hu⟩ := sq_struct hsq
  have hS : ∀ X ∈ ({A, B, C, D} : Set Pt), Constructible {A, B, C, D} X := fun X hX => .base hX
  have hAC : A ≠ C := by
    intro h
    rw [← h] at hC
    have : (B - A) + (D - A) = 0 := by rw [show (B - A) + (D - A) = B + (D - A) - A by abel, ← hC, sub_self]
    have hv : D - A = -(B - A) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact this
    rw [hv, inner_neg_right, real_inner_self_eq_norm_sq, neg_eq_zero] at huv
    exact hu (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 huv))
  have hK := BookI.Prop09to12Aux.constructible_midpoint (hS A (by simp)) (hS C (by simp)) hAC
  have hQ := BookI.Prop09to12Aux.constructible_midpoint (hS A (by simp)) (hS B (by simp)) hsq.1
  set u := B - A with hu_def
  set v := D - A with hv_def
  have hKe : midpoint ℝ A C = A + (1 / 2 : ℝ) • (u + v) := by
    rw [hC, midpoint_eq_smul_add, invOf_eq_inv, hu_def, hv_def]; module
  have hQK : dist (midpoint ℝ A B) (midpoint ℝ A C) = ‖(1 / 2 : ℝ) • v‖ := by
    rw [dist_eq_norm, hKe, midpoint_eq_smul_add, invOf_eq_inv,
      show (2⁻¹ : ℝ) • (A + B) - (A + (1 / 2 : ℝ) • (u + v)) = -((1 / 2 : ℝ) • v) by rw [hu_def]; module,
      norm_neg]
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  have h12 : ‖(1 / 2 : ℝ) • u‖ = ‖(1 / 2 : ℝ) • v‖ := by rw [norm_smul, norm_smul, hn]
  have hp : ∀ a b : ℝ, inner ℝ (a • u) (b • v) = 0 := by
    intro a b; rw [real_inner_smul_left, real_inner_smul_right, huv]; ring
  have hp' : ∀ a b : ℝ, inner ℝ (a • v) (b • u) = 0 := by
    intro a b; rw [real_inner_smul_left, real_inner_smul_right, hvu]; ring
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact hu (norm_eq_zero.1 hn)
  refine ⟨_, _, hK, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQK]; exact norm_pos_iff.2 (smul_ne_zero (by norm_num) hv0)
  · exact frame_touch (u := (-(1 / 2) : ℝ) • u) (w := (-(1 / 2) : ℝ) • v) (hp _ _)
      (by rw [hKe]; module) (by rw [hKe, hu_def]; module) (by rw [hQK, norm_smul, norm_smul]; norm_num)
  · exact frame_touch (u := (-(1 / 2) : ℝ) • v) (w := (1 / 2 : ℝ) • u) (hp' _ _)
      (by rw [hKe, hu_def]; module) (by rw [hKe, hC, hu_def, hv_def]; module)
      (by rw [hQK, h12])
  · exact frame_touch (u := (1 / 2 : ℝ) • u) (w := (1 / 2 : ℝ) • v) (hp _ _)
      (by rw [hKe, hC, hu_def, hv_def]; module) (by rw [hKe, hv_def]; module) (by rw [hQK])
  · exact frame_touch (u := (1 / 2 : ℝ) • v) (w := (-(1 / 2) : ℝ) • u) (hp' _ _)
      (by rw [hKe, hv_def]; module) (by rw [hKe]; module)
      (by rw [hQK, ← h12, norm_smul, norm_smul]; norm_num)

theorem c15_true : c15 := by
  intro A B C D hsq
  obtain ⟨hC, huv, hn, hu⟩ := sq_struct hsq
  have hS : ∀ X ∈ ({A, B, C, D} : Set Pt), Constructible {A, B, C, D} X := fun X hX => .base hX
  have hvu : inner ℝ (D - A) (B - A) = 0 := by rw [real_inner_comm]; exact huv
  have hn2 : ‖B - A‖ ^ 2 = ‖D - A‖ ^ 2 := by rw [hn]
  have hAC : A ≠ C := by
    intro h
    rw [← h] at hC
    have : (B - A) + (D - A) = 0 := by rw [show (B - A) + (D - A) = B + (D - A) - A by abel, ← hC, sub_self]
    have hv : D - A = -(B - A) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact this
    rw [hv, inner_neg_right, real_inner_self_eq_norm_sq, neg_eq_zero] at huv
    exact hu (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 huv))
  have hK := BookI.Prop09to12Aux.constructible_midpoint (hS A (by simp)) (hS C (by simp)) hAC
  have hA' : A - midpoint ℝ A C = (-(1 / 2) : ℝ) • ((B - A) + (D - A)) := by
    rw [hC, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hB' : B - midpoint ℝ A C = (1 / 2 : ℝ) • ((B - A) - (D - A)) := by
    rw [hC, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hC' : C - midpoint ℝ A C = (1 / 2 : ℝ) • ((B - A) + (D - A)) := by
    rw [hC, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hD' : D - midpoint ℝ A C = (1 / 2 : ℝ) • ((D - A) - (B - A)) := by
    rw [hC, midpoint_eq_smul_add, invOf_eq_inv]; module
  obtain ⟨p1, p2⟩ := pm _ _ huv
  refine ⟨_, hK, ?_, ?_, ?_⟩ <;> rw [dist_eq_norm, dist_eq_norm, hA']
  · rw [hB', norm_smul, norm_smul, p1]; norm_num
  · rw [hC', norm_smul, norm_smul]; norm_num
  · rw [hD', norm_smul, norm_smul, p2]; norm_num

theorem c16_true : c16 := by
  intro A B hAB
  obtain ⟨H, hH, hsb, hprop⟩ := BookII.Prop11_true A B hAB
  have hA : Constructible {A, B} A := .base (by simp)
  have hB : Constructible {A, B} B := .base (by simp)
  set c := dist A B with hc_def
  set h := dist A H with hh_def
  have hc : 0 < c := dist_pos.2 hAB
  have hsum := hsb.wbtw.dist_add_dist
  have hh : 0 < h := dist_pos.2 hsb.left_ne
  have hHB0 : 0 < dist H B := dist_pos.2 hsb.ne_right
  have hHB : dist H B = c - h := by linarith
  have hhc : h < c := by linarith
  have hq : h ^ 2 = c * (c - h) := by rw [← hHB]; linarith
  obtain ⟨D, hDA, hDB⟩ := BookI.Prop20to23Aux.exists_dist_eq_dist_eq A B (a := c) (c := h)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨L, hL, hBL⟩ := BookI.Prop20to23Aux.constructible_transfer hB hA hH
  have hDc : Constructible {A, B} D :=
    .circleCircle hA hB hB hL hAB (by rw [hDA, dist_comm]) (by rw [hDB, dist_comm L B, hBL])
  have hAD : dist A D = c := by rw [dist_comm, hDA]
  have hBD : dist B D = h := by rw [dist_comm, hDB]
  have hβ : ∠ A B D = 2 * ∠ B A D := by
      have l1 := EuclideanGeometry.law_cos B A D
      have l2 := EuclideanGeometry.law_cos A B D
      rw [hBD, dist_comm B A, hDA] at l1
      rw [hAD, dist_comm D B, hBD] at l2
      set x := Real.cos (∠ B A D)
      set y := Real.cos (∠ A B D)
      have hx : x = (c + h) / (2 * c) := by
        field_simp
        nlinarith
      have hy : y = h / (2 * c) := by
        field_simp
        have : h * (2 * c * y - h) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · linarith
        · linarith
      have key : 2 * ((c + h) / (2 * c)) ^ 2 - 1 - h / (2 * c) = (h ^ 2 + c * h - c ^ 2) / (2 * c ^ 2) := by
        field_simp; ring
      have hnum : h ^ 2 + c * h - c ^ 2 = 0 := by linarith
      have hle : ∠ B A D ≤ π / 2 := by
        by_contra hgt
        push Not at hgt
        have := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [EuclideanGeometry.angle_le_pi B A D])
        rw [← show x = Real.cos (∠ B A D) from rfl, hx] at this
        have : 0 < (c + h) / (2 * c) := by positivity
        linarith
      apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
        ⟨by linarith [EuclideanGeometry.angle_nonneg B A D], by linarith⟩
      rw [Real.cos_two_mul, ← show x = Real.cos (∠ B A D) from rfl, ← show y = Real.cos (∠ A B D) from rfl,
        hx, hy]
      rw [hnum, zero_div] at key
      linarith
  refine ⟨A, B, D, hA, hB, hDc, ?_, by rw [hAD], hβ, ?_⟩
  · exact BookI.Prop20to23Aux.affineIndependent_of_dist_lt (by rw [hDA]; linarith)
      (by rw [hBD]; linarith) (by rw [← hc_def]; linarith)
  · rw [← EuclideanGeometry.angle_eq_angle_of_dist_eq (by rw [hAD] : dist A B = dist A D)]
    exact hβ

end OldestOpen.Listed.r2u05
