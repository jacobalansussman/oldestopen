import Mathlib
import OldestOpen.Euclid.BookI

/-!
# r3u19, half a: Apollonius, *Conics* I.50 – II.13

Conventions (not fixed by the rules):
* The plane of the figure is `Pt` of `Euclid/Basic.lean`. Two vectors `e, f` are *independent* (`Ha.Indep`) when their
  cross product `e 0 * f 1 - e 1 * f 0` is not zero.
* **Sections in their plane.** Apollonius names the sections by their symptoma with respect to a diameter (I.11–14),
  shows that every section has one (I.11–14) and that every curve with one is a section of a cone (I.52–60, stated
  here in space, `c04`–`c12`). In the plane propositions a section is therefore given by a *frame*: a point and two
  independent vectors `e, f`, the points being `C + s • e + t • f` with
  - parabola `Par V e f`: `s = t²`; vertex `V`, diameter the line through `V` in direction `e`, ordinates parallel
    to `f`; with abscissa `x = s‖e‖` and ordinate `y = |t|‖f‖` this is `y² = p x`, latus rectum `p = ‖f‖²/‖e‖`;
  - hyperbola `Hyp C e f` (one section): `s² - t² = 1, s > 0`; centre `C`, vertex `C + e`, transverse diameter `2‖e‖`,
    ordinates parallel to `f`; with `x = (s - 1)‖e‖`, `y = |t|‖f‖` this is `y² = p x + (p / 2‖e‖) x²`, latus rectum
    `p = 2‖f‖²/‖e‖`; the *figure* (`Ha.figure`) is the rectangle `2‖e‖ · p = 4‖f‖²`;
  - opposite sections `Opp C e f`: `s² - t² = 1` (both branches, vertices `C ± e`), same diameter and latus rectum;
  - ellipse `Ell C e f` (the circle included): `s² + t² = 1`; centre `C`, vertex `C + e`, diameter `2‖e‖`,
    latus rectum `2‖f‖²/‖e‖`, symptoma `y² = p x - (p / 2‖e‖) x²`.
  A *diameter* of a section is the diameter line of one of its frames (a line bisecting a family of parallel chords,
  Book I def. 4: I.46–51 show these are the same); "the figure on the diameter through `P`" is the figure of a
  frame of the same section whose vertex is `P`.
* *Within* the section (`ParIn`, `HypIn`, `OppIn`, `EllIn`) is the concave side: `t² < s`; `s² - t² > 1, s > 0`;
  `s² - t² > 1`; `s² + t² < 1`. A line through `P` in direction `τ` *touches* (`Ha.Touches`, Apollonius's definition)
  when `P` is on the section, `τ ≠ 0`, and no point of the line falls within the section.
* The *asymptotes* of a hyperbola frame are the lines from the centre through `C + e ± f` (II.1 shows these are the
  lines from the centre to the ends of the segments on the vertex tangent whose square is a quarter of the figure).
* **Cones** (`c04`–`c12`, Book I def. 1): apex `Ap`, base circle with centre `O`, radius `r > 0`, in the plane through
  `O` normal to `m ≠ 0`, with `Ap` off that plane. The *conic surface* is the union of the full lines through `Ap`
  and the points of the circle; *one surface* (a nappe) is the union of the rays from `Ap` through them. The plane
  of the figure sits in space as `z = 0` (`Ha.lift`). A single section (parabola, hyperbola, ellipse) is the trace of
  one surface; opposite sections are the trace of the whole conic surface. In those propositions the found section
  is written with its symptoma in lengths: `X = A + x • u + y • w` with `u` the unit vector along the diameter, `w`
  a unit vector along the ordinates making the given angle with `u`.
-/

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt Constructible)

namespace OldestOpen.Listed.r3u19

namespace Ha

/-- Cross product of two plane vectors. -/
def cross (u v : Pt) : ℝ := u 0 * v 1 - u 1 * v 0

/-- `e` and `f` are not parallel (and neither is zero). -/
def Indep (e f : Pt) : Prop := cross e f ≠ 0

/-- Points `C + s • e + t • f` whose coordinates satisfy `P`. -/
def conicSet (C e f : Pt) (P : ℝ → ℝ → Prop) : Set Pt := {X | ∃ s t : ℝ, X = C + s • e + t • f ∧ P s t}

/-- Parabola, vertex `V`, diameter direction `e`, ordinates parallel to `f`. -/
def Par (V e f : Pt) : Set Pt := conicSet V e f (fun s t => s = t ^ 2)
/-- Within the parabola. -/
def ParIn (V e f : Pt) : Set Pt := conicSet V e f (fun s t => t ^ 2 < s)
/-- Hyperbola (one section), centre `C`, vertex `C + e`, ordinates parallel to `f`. -/
def Hyp (C e f : Pt) : Set Pt := conicSet C e f (fun s t => s ^ 2 - t ^ 2 = 1 ∧ 0 < s)
/-- Within the hyperbola. -/
def HypIn (C e f : Pt) : Set Pt := conicSet C e f (fun s t => 1 < s ^ 2 - t ^ 2 ∧ 0 < s)
/-- The region between the asymptotes and the hyperbola (II.13). -/
def HypOut (C e f : Pt) : Set Pt := conicSet C e f (fun s t => |t| < s ∧ s ^ 2 - t ^ 2 < 1)
/-- Opposite sections, centre `C`, vertices `C ± e`. -/
def Opp (C e f : Pt) : Set Pt := conicSet C e f (fun s t => s ^ 2 - t ^ 2 = 1)
/-- Within the opposite sections. -/
def OppIn (C e f : Pt) : Set Pt := conicSet C e f (fun s t => 1 < s ^ 2 - t ^ 2)
/-- Ellipse (or circle), centre `C`, vertex `C + e`, ordinates parallel to `f`. -/
def Ell (C e f : Pt) : Set Pt := conicSet C e f (fun s t => s ^ 2 + t ^ 2 = 1)
/-- Within the ellipse. -/
def EllIn (C e f : Pt) : Set Pt := conicSet C e f (fun s t => s ^ 2 + t ^ 2 < 1)

/-- The line through `P` in direction `τ` touches the section `K` (within it `I`) at `P`. -/
def Touches (K I : Set Pt) (P τ : Pt) : Prop := P ∈ K ∧ τ ≠ 0 ∧ ∀ l : ℝ, P + l • τ ∉ I

/-- First asymptote of the hyperbola frame `(C, e, f)`. -/
noncomputable def asym1 (C e f : Pt) : AffineSubspace ℝ Pt := line[ℝ, C, C + e + f]
/-- Second asymptote. -/
noncomputable def asym2 (C e f : Pt) : AffineSubspace ℝ Pt := line[ℝ, C, C + e - f]

/-- The figure (transverse diameter times latus rectum) of a central frame. -/
noncomputable def figure (e f : Pt) : ℝ := (2 * ‖e‖) * (2 * ‖f‖ ^ 2 / ‖e‖)

/-! Space, cones. -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane of the figure as the plane `z = 0` of space. -/
noncomputable def lift (X : Pt) : E3 := !₂[X 0, X 1, 0]

/-- Cone data: base circle centre `O`, radius `r > 0`, plane normal `m ≠ 0`, apex `Ap` off the base plane. -/
noncomputable def IsCone (Ap O m : E3) (r : ℝ) : Prop := 0 < r ∧ m ≠ 0 ∧ inner ℝ (Ap - O) m ≠ 0

/-- The base circle. -/
noncomputable def circ3 (O m : E3) (r : ℝ) : Set E3 := {Y | dist Y O = r ∧ inner ℝ (Y - O) m = 0}

/-- The conic surface (both vertical surfaces). -/
noncomputable def surf (Ap O m : E3) (r : ℝ) : Set E3 := {X | ∃ Y ∈ circ3 O m r, ∃ l : ℝ, X = Ap + l • (Y - Ap)}

/-- One of the two vertical surfaces. -/
noncomputable def nappe (Ap O m : E3) (r : ℝ) : Set E3 := {X | ∃ Y ∈ circ3 O m r, ∃ l : ℝ, 0 ≤ l ∧ X = Ap + l • (Y - Ap)}

/-- Unit vector along `v`. -/
noncomputable def unitv (v : Pt) : Pt := ‖v‖⁻¹ • v

/-- Points `A + x • u + y • w` (abscissa `x`, ordinate `y`) satisfying `P`. -/
def sym (A u w : Pt) (P : ℝ → ℝ → Prop) : Set Pt := {X | ∃ x y : ℝ, X = A + x • u + y • w ∧ P x y}

end Ha

open Ha

/-! ### Book I, 50–51 and corollary -/

/-- apollonius-conics-books-i-iv-i-50 (I.50). "If a straight line touching a hyperbola or ellipse or circumference of
a circle meets the diameter, and a straight line is drawn through the point of contact and the centre, and from the
vertex a straight line drawn ordinatewise meets the line through the point of contact and the centre, and it is
made that as the segment of the tangent between the point of contact and the line drawn ordinatewise is to the
segment of the line through the point of contact and the centre between the point of contact and the line drawn
ordinatewise, so some straight line is to double the tangent, then any straight line drawn from the section to the
line through the point of contact and the centre parallel to the tangent will be equal in square to a rectangle
applied to the line taken, having as breadth the line cut off by it toward the point of contact, in the hyperbola
exceeding by a figure similar to that contained by double the line between the centre and the point of contact and
the line taken, in the ellipse and circle falling short." Vertex `C + e`, contact `E`, tangent meeting the diameter
at `Δ`, ordinate from the vertex meeting the tangent at `Z` and the line `CE` at `H`, `ZE : EH = q : 2EΔ`. -/
def c01 : Prop :=
  (∀ C e f : Pt, Indep e f → ∀ E τ : Pt, Touches (Hyp C e f) (HypIn C e f) E τ →
    ∀ Δ Z H : Pt, Δ ∈ line[ℝ, C, C + e] → Δ ∈ line[ℝ, E, E + τ] →
      Z ∈ line[ℝ, E, E + τ] → Z ∈ line[ℝ, C + e, C + e + f] →
      H ∈ line[ℝ, C, E] → H ∈ line[ℝ, C + e, C + e + f] → Z ≠ E → H ≠ E → Δ ≠ E →
      ∀ q : ℝ, 0 < q → dist Z E / dist E H = q / (2 * dist E Δ) →
      ∀ L ∈ Hyp C e f, ∀ M ∈ line[ℝ, C, E], L ∈ line[ℝ, M, M + τ] →
        dist L M ^ 2 = q * dist E M + q / (2 * dist C E) * dist E M ^ 2) ∧
  (∀ C e f : Pt, Indep e f → ∀ E τ : Pt, Touches (Ell C e f) (EllIn C e f) E τ →
    ∀ Δ Z H : Pt, Δ ∈ line[ℝ, C, C + e] → Δ ∈ line[ℝ, E, E + τ] →
      Z ∈ line[ℝ, E, E + τ] → Z ∈ line[ℝ, C + e, C + e + f] →
      H ∈ line[ℝ, C, E] → H ∈ line[ℝ, C + e, C + e + f] → Z ≠ E → H ≠ E → Δ ≠ E →
      ∀ q : ℝ, 0 < q → dist Z E / dist E H = q / (2 * dist E Δ) →
      ∀ L ∈ Ell C e f, ∀ M ∈ line[ℝ, C, E], L ∈ line[ℝ, M, M + τ] →
        dist L M ^ 2 = q * dist E M - q / (2 * dist C E) * dist E M ^ 2)

/-- apollonius-conics-books-i-iv-i-51 (I.51). "If a straight line touching either of the opposite sections meets the
diameter, and through the point of contact and the centre a straight line is produced to the other section, and from
the vertex a straight line is drawn ordinatewise and meets the line through the point of contact and the centre,
and it is made that as the segment of the tangent between the line drawn ordinatewise and the point of contact is
to the segment of the line through the point of contact and the centre between the point of contact and the line
drawn ordinatewise, so some straight line is to double the tangent, then any straight line drawn in either section
to the line through the point of contact and the centre parallel to the tangent will be equal in square to the
rectangle applied to the line taken, having as breadth the line cut off by it toward the point of contact,
exceeding by a figure similar to that contained by the line between the opposite sections and the line taken."
The touched section is the branch `Hyp C e f` (vertex `C + e`); in the other branch `Hyp C (-e) f` the breadth is
measured, as in the proof, from the point `2C - E` where the line through `E` and the centre meets it. -/
def c02 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ E τ : Pt, E ∈ Hyp C e f → Touches (Opp C e f) (OppIn C e f) E τ →
    ∀ Δ Z H : Pt, Δ ∈ line[ℝ, C, C + e] → Δ ∈ line[ℝ, E, E + τ] →
      Z ∈ line[ℝ, E, E + τ] → Z ∈ line[ℝ, C + e, C + e + f] →
      H ∈ line[ℝ, C, E] → H ∈ line[ℝ, C + e, C + e + f] → Z ≠ E → H ≠ E → Δ ≠ E →
      ∀ q : ℝ, 0 < q → dist Z E / dist E H = q / (2 * dist E Δ) →
      (∀ L ∈ Hyp C e f, ∀ M ∈ line[ℝ, C, E], L ∈ line[ℝ, M, M + τ] →
        dist L M ^ 2 = q * dist E M + q / (2 * dist C E) * dist E M ^ 2) ∧
      (∀ L ∈ Hyp C (-e) f, ∀ M ∈ line[ℝ, C, E], L ∈ line[ℝ, M, M + τ] →
        dist L M ^ 2 = q * dist (C - (E - C)) M + q / (2 * dist C E) * dist (C - (E - C)) M ^ 2)

/-- apollonius-conics-books-i-iv-i-51c (I.51, corollary). "With these things shown it is at once clear that in the
parabola all straight lines parallel to the original diameter are diameters, and in the hyperbola and ellipse and
opposite sections all lines through the centre; and that in the parabola the lines drawn to each diameter parallel
to the tangents are equal in square to rectangles applied to the same line, in the hyperbola and opposite sections
to areas applied to the same line and exceeding by the same figure, in the ellipse falling short by the same
figure; and that all that was shown to hold for the sections with the principal diameters will hold also when the
other diameters are taken." Stated: every line parallel to the diameter of a parabola, every line through the centre
meeting a hyperbola or opposite sections, and every line through the centre of an ellipse is the diameter of a frame
of the same section whose ordinates are parallel to the tangent at its vertex. The last clause ("all that was shown")
is too vague to state. -/
def c03 : Prop :=
  (∀ V e f : Pt, Indep e f → ∀ X₀ : Pt, ∃ B f' : Pt, B ∈ line[ℝ, X₀, X₀ + e] ∧ Indep e f' ∧
      Par B e f' = Par V e f ∧ Touches (Par V e f) (ParIn V e f) B f') ∧
  (∀ C e f : Pt, Indep e f → ∀ B ∈ Hyp C e f, ∃ e' f' : Pt, C + e' = B ∧ Indep e' f' ∧
      Hyp C e' f' = Hyp C e f ∧ Touches (Hyp C e f) (HypIn C e f) B f') ∧
  (∀ C e f : Pt, Indep e f → ∀ d : Pt, d ≠ 0 → ∃ e' f' : Pt, (∃ k : ℝ, e' = k • d) ∧ Indep e' f' ∧
      Ell C e' f' = Ell C e f ∧ Touches (Ell C e f) (EllIn C e f) (C + e') f') ∧
  (∀ C e f : Pt, Indep e f → ∀ B ∈ Opp C e f, ∃ e' f' : Pt, C + e' = B ∧ Indep e' f' ∧
      Opp C e' f' = Opp C e f ∧ Touches (Opp C e f) (OppIn C e f) B f')

/-! ### Book I, 52–60: the sections exist on cones -/

/-- apollonius-conics-books-i-iv-i-52 (I.52). "Given a straight line in a plane, bounded at one point, to find in the
plane a section of a cone, the one called parabola, such that its diameter is the given line, its vertex the end of
the line, and any line drawn from the section to the diameter at the given angle is equal in square to the rectangle
contained by the line cut off by it toward the vertex of the section and another given line." The proof takes the
angle right first (I.53 the rest). -/
def c04 : Prop :=
  ∀ A B : Pt, A ≠ B → ∀ p : ℝ, 0 < p →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (B - A)) w = 0 ∧
      lift ⁻¹' nappe Ap O m r = sym A (unitv (B - A)) w (fun x y => y ^ 2 = p * x)

/-- apollonius-conics-books-i-iv-i-53 (I.53). "With the same suppositions let the given angle not be right": the
parabola of I.52 with ordinates at a given oblique angle `θ`. -/
def c05 : Prop :=
  ∀ A B : Pt, A ≠ B → ∀ p : ℝ, 0 < p → ∀ θ : ℝ, 0 < θ → θ < π → θ ≠ π / 2 →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (B - A)) w = Real.cos θ ∧
      lift ⁻¹' nappe Ap O m r = sym A (unitv (B - A)) w (fun x y => y ^ 2 = p * x)

/-- apollonius-conics-books-i-iv-i-54 (I.54). "Given two bounded straight lines perpendicular to each other, one of
them produced on the side of the right angle, to find on the line produced a section of a cone, the one called
hyperbola, in the plane of the lines, such that the produced line is its diameter, the point at the angle its vertex,
and any line drawn from the section to the diameter making an angle equal to the given one is equal in square to the
rectangle applied to the other line, having as breadth the line cut off by the ordinate toward the vertex, exceeding
by a figure similar and similarly situated to that contained by the lines given at the start." Diameter `AB`
produced beyond `A`, latus rectum `AΓ`; the proof takes the angle right (I.55 the rest). -/
def c06 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → A ≠ Γ → inner ℝ (B - A) (Γ - A) = 0 →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (A - B)) w = 0 ∧
      lift ⁻¹' nappe Ap O m r = sym A (unitv (A - B)) w
        (fun x y => 0 ≤ x ∧ y ^ 2 = dist A Γ * x + dist A Γ / dist A B * x ^ 2)

/-- apollonius-conics-books-i-iv-i-55 (I.55). "Then let the given angle not be right, and the given lines be `AB`,
`AΓ`, and the given angle equal to the angle `BAΘ`; one must describe a hyperbola whose diameter is `AB`, latus
rectum `AΓ`, the ordinates drawn at the angle `ΘAB`." -/
def c07 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → A ≠ Γ → inner ℝ (B - A) (Γ - A) = 0 → ∀ θ : ℝ, 0 < θ → θ < π → θ ≠ π / 2 →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (A - B)) w = Real.cos θ ∧
      lift ⁻¹' nappe Ap O m r = sym A (unitv (A - B)) w
        (fun x y => 0 ≤ x ∧ y ^ 2 = dist A Γ * x + dist A Γ / dist A B * x ^ 2)

/-- apollonius-conics-books-i-iv-i-56 (I.56). "Given two bounded straight lines perpendicular to each other, to find
about one of them as diameter a section of a cone, the one called ellipse, in the plane of the lines, such that its
vertex is the point at the right angle, and the lines drawn from the section to the diameter at a given angle are
equal in square to rectangles applied to the other line, having as breadth the line cut off by them toward the
vertex, falling short by a figure similar and similarly situated to the rectangle contained by the given lines." The
proof: `AB` the greater, the given angle first right. -/
def c08 : Prop :=
  ∀ A B Γ : Pt, A ≠ Γ → inner ℝ (B - A) (Γ - A) = 0 → dist A Γ < dist A B →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (B - A)) w = 0 ∧
      lift ⁻¹' nappe Ap O m r = sym A (unitv (B - A)) w
        (fun x y => y ^ 2 = dist A Γ * x - dist A Γ / dist A B * x ^ 2)

/-- apollonius-conics-books-i-iv-i-57 (I.57). "With the same suppositions let `AB` be less than `AΓ`, and let it be
required to describe an ellipse about the diameter `AB` so that `AΓ` is the latus rectum." -/
def c09 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → inner ℝ (B - A) (Γ - A) = 0 → dist A B < dist A Γ →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (B - A)) w = 0 ∧
      lift ⁻¹' nappe Ap O m r = sym A (unitv (B - A)) w
        (fun x y => y ^ 2 = dist A Γ * x - dist A Γ / dist A B * x ^ 2)

/-- apollonius-conics-books-i-iv-i-58 (I.58). "Now let the given angle not be right": the ellipse of I.56–57 with
ordinates at a given oblique angle `θ`. -/
def c10 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → A ≠ Γ → inner ℝ (B - A) (Γ - A) = 0 → ∀ θ : ℝ, 0 < θ → θ < π → θ ≠ π / 2 →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (B - A)) w = Real.cos θ ∧
      lift ⁻¹' nappe Ap O m r = sym A (unitv (B - A)) w
        (fun x y => y ^ 2 = dist A Γ * x - dist A Γ / dist A B * x ^ 2)

/-- apollonius-conics-books-i-iv-i-59 (I.59). "Given two bounded straight lines perpendicular to each other, to find
opposite sections whose diameter is one of the given lines and vertices the ends of the line, and such that the lines
drawn in either section at the given angle are equal in square to areas applied to the other line and exceeding by a
figure similar to that contained by the given lines." Diameter `BE`, latus rectum `BΘ`, angle `θ`. -/
def c11 : Prop :=
  ∀ B E Θ : Pt, B ≠ E → B ≠ Θ → inner ℝ (E - B) (Θ - B) = 0 → ∀ θ : ℝ, 0 < θ → θ < π →
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧ ∃ w : Pt, ‖w‖ = 1 ∧ inner ℝ (unitv (B - E)) w = Real.cos θ ∧
      lift ⁻¹' surf Ap O m r =
        sym B (unitv (B - E)) w (fun x y => 0 ≤ x ∧ y ^ 2 = dist B Θ * x + dist B Θ / dist B E * x ^ 2) ∪
        sym E (unitv (E - B)) w (fun x y => 0 ≤ x ∧ y ^ 2 = dist B Θ * x + dist B Θ / dist B E * x ^ 2)

/-- apollonius-conics-books-i-iv-i-60 (I.60). "Given two straight lines bisecting each other, to describe about each
of them opposite sections, so that the straight lines are conjugate diameters of them, and the diameter of the one
pair of opposite sections is equal in square to the figure of the other pair, and likewise the diameter of the other
pair equal in square to the figure of the first." Lines `AΓ`, `ΔE` with common midpoint `B`: the pair
`Opp B (A - B) (Δ - B)` has diameter `AΓ`, ordinates parallel to `ΔE` and figure `ΔE²` (so `ΔE` is its second
diameter), and `Opp B (Δ - B) (A - B)` the reverse; each pair lies on a cone. -/
def c12 : Prop :=
  ∀ A Γ Δ E B : Pt, A ≠ Γ → Δ ∉ line[ℝ, A, Γ] → B = midpoint ℝ A Γ → B = midpoint ℝ Δ E →
    ∃ (Ap₁ O₁ m₁ : E3) (r₁ : ℝ) (Ap₂ O₂ m₂ : E3) (r₂ : ℝ), IsCone Ap₁ O₁ m₁ r₁ ∧ IsCone Ap₂ O₂ m₂ r₂ ∧
      lift ⁻¹' surf Ap₁ O₁ m₁ r₁ = Opp B (A - B) (Δ - B) ∧ lift ⁻¹' surf Ap₂ O₂ m₂ r₂ = Opp B (Δ - B) (A - B)

/-! ### Book II, 1–13 -/

/-- apollonius-conics-books-i-iv-ii-1 (II.1). "If a straight line touches a hyperbola at the vertex, and from it on
both sides of the diameter a line is cut off equal to the line equal in square to a quarter of the figure, the lines
drawn from the centre of the section to the ends so taken of the tangent will not meet the section." -/
def c13 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ τ : Pt, Touches (Hyp C e f) (HypIn C e f) (C + e) τ →
    ∀ μ : ℝ, ‖μ • τ‖ ^ 2 = figure e f / 4 →
      (∀ X ∈ line[ℝ, C, C + e + μ • τ], X ∉ Hyp C e f) ∧ (∀ X ∈ line[ℝ, C, C + e - μ • τ], X ∉ Hyp C e f)

/-- apollonius-conics-books-i-iv-ii-2 (II.2). "With the same suppositions it is to be shown that there is no other
asymptote cutting the angle contained by the lines `ZΓ`, `ΓE`": every other line through the centre passing
inside that angle meets the section. -/
def c14 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ τ : Pt, Touches (Hyp C e f) (HypIn C e f) (C + e) τ →
    ∀ μ : ℝ, ‖μ • τ‖ ^ 2 = figure e f / 4 →
      ∀ a b : ℝ, 0 < a → 0 < b →
        ∃ X ∈ Hyp C e f, X ∈ line[ℝ, C, C + a • (e + μ • τ) + b • (e - μ • τ)]

/-- apollonius-conics-books-i-iv-ii-3 (II.3). "If a straight line touches a hyperbola, it will meet both asymptotes
and will be bisected at the point of contact, and the square on each part of it will be equal to a quarter of the
figure made on the diameter drawn through the point of contact." -/
def c15 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ P τ : Pt, Touches (Hyp C e f) (HypIn C e f) P τ →
    ∃ Q R : Pt, Q ∈ line[ℝ, P, P + τ] ∧ R ∈ line[ℝ, P, P + τ] ∧ Q ∈ asym1 C e f ∧ R ∈ asym2 C e f ∧
      P = midpoint ℝ Q R ∧
      ∀ C' e' f' : Pt, Indep e' f' → Hyp C' e' f' = Hyp C e f → C' + e' = P →
        dist P Q ^ 2 = figure e' f' / 4 ∧ dist P R ^ 2 = figure e' f' / 4

/-- apollonius-conics-books-i-iv-ii-4 (II.4). "Given two straight lines containing an angle and a point within the
angle, to describe through the point the section of a cone called hyperbola so that the given lines are its
asymptotes." The hyperbola is given by constructible centre, vertex and end of the ordinate segment at the vertex. -/
def c16 : Prop :=
  ∀ A B Γ D : Pt, A ≠ B → Γ ∉ line[ℝ, A, B] → ∀ β γ : ℝ, 0 < β → 0 < γ →
    D = A + β • (B - A) + γ • (Γ - A) →
    ∃ C e f : Pt, Constructible {A, B, Γ, D} C ∧ Constructible {A, B, Γ, D} (C + e) ∧
      Constructible {A, B, Γ, D} (C + e + f) ∧ Indep e f ∧ D ∈ Hyp C e f ∧
      asym1 C e f = line[ℝ, A, B] ∧ asym2 C e f = line[ℝ, A, Γ]

/-- apollonius-conics-books-i-iv-ii-5 (II.5). "If the diameter of a parabola or hyperbola bisects some straight line,
the straight line touching the section at the end of the diameter will be parallel to the bisected line." -/
def c17 : Prop :=
  (∀ V e f : Pt, Indep e f → ∀ A B : Pt, A ∈ Par V e f → B ∈ Par V e f → A ≠ B →
      midpoint ℝ A B ∈ line[ℝ, V, V + e] → ∀ τ : Pt, Touches (Par V e f) (ParIn V e f) V τ →
      ∃ k : ℝ, B - A = k • τ) ∧
  (∀ C e f : Pt, Indep e f → ∀ A B : Pt, A ∈ Hyp C e f → B ∈ Hyp C e f → A ≠ B →
      midpoint ℝ A B ∈ line[ℝ, C, C + e] → ∀ τ : Pt, Touches (Hyp C e f) (HypIn C e f) (C + e) τ →
      ∃ k : ℝ, B - A = k • τ)

/-- apollonius-conics-books-i-iv-ii-6 (II.6). "If the diameter of an ellipse or circumference of a circle bisects some
straight line not drawn through the centre, the straight line touching the section at the end of the diameter will
be parallel to the bisected line." -/
def c18 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ A B : Pt, A ∈ Ell C e f → B ∈ Ell C e f → A ≠ B → C ∉ line[ℝ, A, B] →
    midpoint ℝ A B ∈ line[ℝ, C, C + e] → ∀ τ : Pt, Touches (Ell C e f) (EllIn C e f) (C + e) τ →
    ∃ k : ℝ, B - A = k • τ

/-- apollonius-conics-books-i-iv-ii-7 (II.7). "If a straight line touches a section of a cone or circumference of a
circle, and a straight line parallel to it is drawn in the section and bisected, the straight line joined from the
point of contact to the point of bisection will be a diameter of the section." -/
def c19 : Prop :=
  (∀ V e f : Pt, Indep e f → ∀ B τ : Pt, Touches (Par V e f) (ParIn V e f) B τ →
      ∀ A Γ : Pt, A ∈ Par V e f → Γ ∈ Par V e f → A ≠ Γ → (∃ k : ℝ, Γ - A = k • τ) →
      ∃ e' f' : Pt, Indep e' f' ∧ Par B e' f' = Par V e f ∧ midpoint ℝ A Γ ∈ line[ℝ, B, B + e']) ∧
  (∀ C e f : Pt, Indep e f → ∀ B τ : Pt, Touches (Hyp C e f) (HypIn C e f) B τ →
      ∀ A Γ : Pt, A ∈ Hyp C e f → Γ ∈ Hyp C e f → A ≠ Γ → (∃ k : ℝ, Γ - A = k • τ) →
      ∃ C' e' f' : Pt, Indep e' f' ∧ Hyp C' e' f' = Hyp C e f ∧ C' + e' = B ∧
        midpoint ℝ A Γ ∈ line[ℝ, B, B + e']) ∧
  (∀ C e f : Pt, Indep e f → ∀ B τ : Pt, Touches (Ell C e f) (EllIn C e f) B τ →
      ∀ A Γ : Pt, A ∈ Ell C e f → Γ ∈ Ell C e f → A ≠ Γ → (∃ k : ℝ, Γ - A = k • τ) →
      ∃ C' e' f' : Pt, Indep e' f' ∧ Ell C' e' f' = Ell C e f ∧ C' + e' = B ∧
        midpoint ℝ A Γ ∈ line[ℝ, B, B + e'])

/-- apollonius-conics-books-i-iv-ii-8 (II.8). "If a straight line meets a hyperbola in two points, produced both ways
it will meet the asymptotes, and the lines cut off on it between the section and the asymptotes will be equal." -/
def c20 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ A B : Pt, A ∈ Hyp C e f → B ∈ Hyp C e f → A ≠ B →
    ∃ P Q : Pt, ((P ∈ asym1 C e f ∧ Q ∈ asym2 C e f) ∨ (P ∈ asym2 C e f ∧ Q ∈ asym1 C e f)) ∧
      P ∈ line[ℝ, A, B] ∧ Q ∈ line[ℝ, A, B] ∧ Wbtw ℝ P A B ∧ Wbtw ℝ A B Q ∧ dist P A = dist B Q

/-- apollonius-conics-books-i-iv-ii-9 (II.9). "If a straight line meeting the asymptotes is bisected by the
hyperbola, it touches the section in one point only." -/
def c21 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ P Q E : Pt, P ∈ asym1 C e f → Q ∈ asym2 C e f → E ∈ Hyp C e f →
    E = midpoint ℝ P Q →
    Touches (Hyp C e f) (HypIn C e f) E (Q - P) ∧ ∀ X ∈ line[ℝ, P, Q], X ∈ Hyp C e f → X = E

/-- apollonius-conics-books-i-iv-ii-10 (II.10). "If some straight line cutting the section meets both asymptotes,
the rectangle contained by the lines cut off between the asymptotes and the section is equal to a quarter of the
figure made on the diameter bisecting the lines drawn parallel to the drawn line." -/
def c22 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ P Q A : Pt, P ∈ asym1 C e f → Q ∈ asym2 C e f → P ≠ Q →
    A ∈ line[ℝ, P, Q] → A ∈ Hyp C e f →
    ∀ C' e' f' : Pt, Indep e' f' → Hyp C' e' f' = Hyp C e f → (∃ k : ℝ, Q - P = k • f') →
      dist P A * dist A Q = figure e' f' / 4

/-- apollonius-conics-books-i-iv-ii-11 (II.11). "If some straight line cuts both the lines containing the angle
next to the angle containing the hyperbola, it will meet the section in one point only, and the rectangle contained
by the lines cut off between the containing lines and the section will be equal to a quarter of the square on the
diameter drawn parallel to the cutting line." -/
def c23 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ P Q : Pt, (∃ p : ℝ, 0 < p ∧ P = C + p • (e + f)) →
    (∃ q : ℝ, q < 0 ∧ Q = C + q • (e - f)) →
    (∃! A, A ∈ line[ℝ, P, Q] ∧ A ∈ Hyp C e f) ∧
    ∀ A, A ∈ line[ℝ, P, Q] → A ∈ Hyp C e f →
      ∀ C' e' f' : Pt, Indep e' f' → Hyp C' e' f' = Hyp C e f → (∃ k : ℝ, Q - P = k • e') →
        dist P A * dist A Q = (2 * ‖e'‖) ^ 2 / 4

/-- apollonius-conics-books-i-iv-ii-12 (II.12). "If from some point of the section two straight lines are drawn to
the asymptotes making any angles, and parallels to them are drawn from some point of the section, the rectangle
contained by the parallels will be equal to the rectangle contained by the lines to which they were drawn
parallel." -/
def c24 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ D H E Z Θ K : Pt, D ∈ Hyp C e f → H ∈ Hyp C e f →
    E ∈ asym1 C e f → Z ∈ asym2 C e f → Θ ∈ asym1 C e f → K ∈ asym2 C e f →
    (∃ k : ℝ, H - Θ = k • (D - E)) → (∃ k : ℝ, H - K = k • (D - Z)) →
    dist D E * dist D Z = dist H Θ * dist H K

/-- apollonius-conics-books-i-iv-ii-13 (II.13). "If in the place contained by the asymptotes and the section some
straight line is drawn parallel to one of the asymptotes, it will meet the section in one point only." -/
def c25 : Prop :=
  ∀ C e f : Pt, Indep e f → ∀ X ∈ HypOut C e f,
    (∃! Y, Y ∈ Hyp C e f ∧ ∃ l : ℝ, Y = X + l • (e + f)) ∧
    (∃! Y, Y ∈ Hyp C e f ∧ ∃ l : ℝ, Y = X + l • (e - f))

/-! ### Proofs -/

namespace Ha

lemma cross_comb (a b c d : ℝ) (e f : Pt) :
    cross (a • e + b • f) (c • e + d • f) = (a * d - b * c) * cross e f := by
  simp [cross]; ring

lemma ne_left {e f : Pt} (h : Indep e f) : e ≠ 0 := by
  intro he; apply h; rw [he]; simp [cross]

lemma ne_right {e f : Pt} (h : Indep e f) : f ≠ 0 := by
  intro hf; apply h; rw [hf]; simp [cross]

lemma coord_unique {e f : Pt} (h : Indep e f) {a b c d : ℝ} (hx : a • e + b • f = c • e + d • f) :
    a = c ∧ b = d := by
  have h' : e 0 * f 1 - e 1 * f 0 ≠ 0 := h
  have h0 := congrArg (fun v : Pt => v 0) hx
  have h1 := congrArg (fun v : Pt => v 1) hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have ha : (a - c) * (e 0 * f 1 - e 1 * f 0) = 0 := by linear_combination f 1 * h0 - f 0 * h1
  have hb : (b - d) * (e 0 * f 1 - e 1 * f 0) = 0 := by linear_combination e 0 * h1 - e 1 * h0
  exact ⟨by linarith [(mul_eq_zero.mp ha).resolve_right h'], by linarith [(mul_eq_zero.mp hb).resolve_right h']⟩

lemma coord_unique' {e f : Pt} (h : Indep e f) {C : Pt} {a b c d : ℝ}
    (hx : C + a • e + b • f = C + c • e + d • f) : a = c ∧ b = d := by
  rw [add_assoc, add_assoc] at hx
  exact coord_unique h (add_left_cancel hx)

lemma exists_coord {e f : Pt} (h : Indep e f) (C X : Pt) : ∃ s t : ℝ, X = C + s • e + t • f := by
  have h' : e 0 * f 1 - e 1 * f 0 ≠ 0 := h
  have h'' : f 1 * e 0 - f 0 * e 1 ≠ 0 := by intro h0; apply h'; linarith
  refine ⟨cross (X - C) f / cross e f, cross e (X - C) / cross e f, ?_⟩
  ext i; fin_cases i <;> simp only [cross] <;> simp <;> field_simp <;> ring

lemma exists_coord0 {e f : Pt} (h : Indep e f) (X : Pt) : ∃ s t : ℝ, X = s • e + t • f := by
  obtain ⟨s, t, hX⟩ := exists_coord h 0 X
  exact ⟨s, t, by rw [hX, zero_add]⟩

lemma mem_conic {e f : Pt} (h : Indep e f) (C : Pt) (P : ℝ → ℝ → Prop) (s t : ℝ) :
    C + s • e + t • f ∈ conicSet C e f P ↔ P s t := by
  constructor
  · rintro ⟨s', t', hx, hp⟩
    obtain ⟨rfl, rfl⟩ := coord_unique' h hx
    exact hp
  · intro hp; exact ⟨s, t, rfl, hp⟩

lemma mem_hyp {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ Hyp C e f ↔ s ^ 2 - t ^ 2 = 1 ∧ 0 < s := mem_conic h C _ s t
lemma mem_hypIn {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ HypIn C e f ↔ 1 < s ^ 2 - t ^ 2 ∧ 0 < s := mem_conic h C _ s t
lemma mem_opp {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ Opp C e f ↔ s ^ 2 - t ^ 2 = 1 := mem_conic h C _ s t
lemma mem_oppIn {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ OppIn C e f ↔ 1 < s ^ 2 - t ^ 2 := mem_conic h C _ s t
lemma mem_ell {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ Ell C e f ↔ s ^ 2 + t ^ 2 = 1 := mem_conic h C _ s t
lemma mem_ellIn {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ EllIn C e f ↔ s ^ 2 + t ^ 2 < 1 := mem_conic h C _ s t
lemma mem_par {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ Par C e f ↔ s = t ^ 2 := mem_conic h C _ s t
lemma mem_parIn {e f : Pt} (h : Indep e f) (C : Pt) (s t : ℝ) :
    C + s • e + t • f ∈ ParIn C e f ↔ t ^ 2 < s := mem_conic h C _ s t

lemma mem_line2 {P Q X : Pt} : X ∈ line[ℝ, P, Q] ↔ ∃ r : ℝ, X = P + r • (Q - P) :=
  OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff

lemma mem_line' {P d X : Pt} : X ∈ line[ℝ, P, P + d] ↔ ∃ r : ℝ, X = P + r • d := by
  rw [mem_line2, add_sub_cancel_left]

lemma mem_asym1 {C e f X : Pt} : X ∈ asym1 C e f ↔ ∃ r : ℝ, X = C + r • (e + f) := by
  unfold asym1; rw [mem_line2, show C + e + f - C = e + f by abel]

lemma mem_asym2 {C e f X : Pt} : X ∈ asym2 C e f ↔ ∃ r : ℝ, X = C + r • (e - f) := by
  unfold asym2; rw [mem_line2, show C + e - f - C = e - f by abel]

lemma on_asym1 {C e f : Pt} {s t : ℝ} (hst : s = t) : C + s • e + t • f ∈ asym1 C e f :=
  mem_asym1.2 ⟨s, by rw [hst]; module⟩

lemma on_asym2 {C e f : Pt} {s t : ℝ} (hst : s = -t) : C + s • e + t • f ∈ asym2 C e f :=
  mem_asym2.2 ⟨s, by rw [hst]; module⟩

lemma fig_quarter {e : Pt} (he : e ≠ 0) (f : Pt) : figure e f / 4 = ‖f‖ ^ 2 := by
  have : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr he
  unfold figure; field_simp; ring

lemma small (a b : ℝ) : ∃ δ : ℝ, 0 < δ ∧ |δ * a| < 1 ∧ |δ * b| < 1 := by
  have hp : 0 < 1 + |a| + |b| := by positivity
  refine ⟨1 / (1 + |a| + |b|), by positivity, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_lt_one hp]
    linarith [abs_nonneg b]
  · rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_lt_one hp]
    linarith [abs_nonneg a]

lemma pos_mul {a b c d : ℝ} (h1 : a ^ 2 - b ^ 2 = 1) (ha : 0 < a) (h2 : c ^ 2 - d ^ 2 = 1) (hc : 0 < c) :
    0 < a * c + b * d := by
  have h3 : (a * c) ^ 2 = (1 + b ^ 2) * (1 + d ^ 2) := by linear_combination c ^ 2 * h1 + (1 + b ^ 2) * h2
  have h4 : (b * d) ^ 2 < (a * c) ^ 2 := by rw [h3]; nlinarith [sq_nonneg b, sq_nonneg d]
  have h5 := abs_lt_of_sq_lt_sq h4 (by positivity)
  linarith [neg_abs_le (b * d)]

/-- The tangent to a hyperbola at `(s0, t0)` is parallel to `t0 e + s0 f`. -/
lemma tan_hyp {C e f τ : Pt} (h : Indep e f) {s0 t0 : ℝ} (hs : s0 ^ 2 - t0 ^ 2 = 1) (hs0 : 0 < s0)
    (hT : ∀ l : ℝ, C + s0 • e + t0 • f + l • τ ∉ HypIn C e f) : ∃ k : ℝ, τ = k • (t0 • e + s0 • f) := by
  obtain ⟨α, β, hτ⟩ := exists_coord0 h τ
  by_cases hD : s0 * α - t0 * β = 0
  · refine ⟨β * s0 - α * t0, ?_⟩
    have h1 : (β * s0 - α * t0) * t0 = α := by linear_combination (-s0) * hD + α * hs
    have h2 : (β * s0 - α * t0) * s0 = β := by linear_combination (-t0) * hD + β * hs
    rw [hτ, smul_add, smul_smul, smul_smul, h1, h2]
  · exfalso
    obtain ⟨δ, hδ, h1, h2⟩ := small (α ^ 2 - β ^ 2) ((s0 * α - t0 * β) * α)
    apply hT ((s0 * α - t0 * β) * δ)
    have hpt : C + s0 • e + t0 • f + ((s0 * α - t0 * β) * δ) • τ =
        C + (s0 + (s0 * α - t0 * β) * δ * α) • e + (t0 + (s0 * α - t0 * β) * δ * β) • f := by
      rw [hτ]; module
    rw [hpt, mem_hypIn h]
    rw [abs_lt] at h1 h2
    have hD2 : 0 < (s0 * α - t0 * β) ^ 2 := by positivity
    have key : (s0 + (s0 * α - t0 * β) * δ * α) ^ 2 - (t0 + (s0 * α - t0 * β) * δ * β) ^ 2 =
        1 + (s0 * α - t0 * β) ^ 2 * δ * (2 + δ * (α ^ 2 - β ^ 2)) := by linear_combination hs
    have hpos : 0 < (s0 * α - t0 * β) ^ 2 * δ * (2 + δ * (α ^ 2 - β ^ 2)) :=
      mul_pos (mul_pos hD2 hδ) (by linarith [h1.1])
    have hs1 : 1 ≤ s0 := by nlinarith [sq_nonneg t0]
    have e1 : (s0 * α - t0 * β) * δ * α = δ * ((s0 * α - t0 * β) * α) := by ring
    constructor
    · linarith
    · linarith [h2.1]

/-- The tangent to opposite sections at `(s0, t0)` is parallel to `t0 e + s0 f`. -/
lemma tan_opp {C e f τ : Pt} (h : Indep e f) {s0 t0 : ℝ} (hs : s0 ^ 2 - t0 ^ 2 = 1)
    (hT : ∀ l : ℝ, C + s0 • e + t0 • f + l • τ ∉ OppIn C e f) : ∃ k : ℝ, τ = k • (t0 • e + s0 • f) := by
  obtain ⟨α, β, hτ⟩ := exists_coord0 h τ
  by_cases hD : s0 * α - t0 * β = 0
  · refine ⟨β * s0 - α * t0, ?_⟩
    have h1 : (β * s0 - α * t0) * t0 = α := by linear_combination (-s0) * hD + α * hs
    have h2 : (β * s0 - α * t0) * s0 = β := by linear_combination (-t0) * hD + β * hs
    rw [hτ, smul_add, smul_smul, smul_smul, h1, h2]
  · exfalso
    obtain ⟨δ, hδ, h1, -⟩ := small (α ^ 2 - β ^ 2) 0
    apply hT ((s0 * α - t0 * β) * δ)
    have hpt : C + s0 • e + t0 • f + ((s0 * α - t0 * β) * δ) • τ =
        C + (s0 + (s0 * α - t0 * β) * δ * α) • e + (t0 + (s0 * α - t0 * β) * δ * β) • f := by
      rw [hτ]; module
    rw [hpt, mem_oppIn h]
    rw [abs_lt] at h1
    have hD2 : 0 < (s0 * α - t0 * β) ^ 2 := by positivity
    have key : (s0 + (s0 * α - t0 * β) * δ * α) ^ 2 - (t0 + (s0 * α - t0 * β) * δ * β) ^ 2 =
        1 + (s0 * α - t0 * β) ^ 2 * δ * (2 + δ * (α ^ 2 - β ^ 2)) := by linear_combination hs
    have hpos : 0 < (s0 * α - t0 * β) ^ 2 * δ * (2 + δ * (α ^ 2 - β ^ 2)) :=
      mul_pos (mul_pos hD2 hδ) (by linarith [h1.1])
    linarith

/-- The tangent to an ellipse at `(s0, t0)` is parallel to `-t0 e + s0 f`. -/
lemma tan_ell {C e f τ : Pt} (h : Indep e f) {s0 t0 : ℝ} (hs : s0 ^ 2 + t0 ^ 2 = 1)
    (hT : ∀ l : ℝ, C + s0 • e + t0 • f + l • τ ∉ EllIn C e f) : ∃ k : ℝ, τ = k • ((-t0) • e + s0 • f) := by
  obtain ⟨α, β, hτ⟩ := exists_coord0 h τ
  by_cases hD : s0 * α + t0 * β = 0
  · refine ⟨β * s0 - α * t0, ?_⟩
    have h1 : (β * s0 - α * t0) * -t0 = α := by linear_combination (-s0) * hD + α * hs
    have h2 : (β * s0 - α * t0) * s0 = β := by linear_combination (-t0) * hD + β * hs
    rw [hτ, smul_add, smul_smul, smul_smul, h1, h2]
  · exfalso
    obtain ⟨δ, hδ, h1, -⟩ := small (α ^ 2 + β ^ 2) 0
    apply hT (-(s0 * α + t0 * β) * δ)
    have hpt : C + s0 • e + t0 • f + (-(s0 * α + t0 * β) * δ) • τ =
        C + (s0 - (s0 * α + t0 * β) * δ * α) • e + (t0 - (s0 * α + t0 * β) * δ * β) • f := by
      rw [hτ]; module
    rw [hpt, mem_ellIn h]
    rw [abs_lt] at h1
    have hD2 : 0 < (s0 * α + t0 * β) ^ 2 := by positivity
    have key : (s0 - (s0 * α + t0 * β) * δ * α) ^ 2 + (t0 - (s0 * α + t0 * β) * δ * β) ^ 2 =
        1 - (s0 * α + t0 * β) ^ 2 * δ * (2 - δ * (α ^ 2 + β ^ 2)) := by linear_combination hs
    have hpos : 0 < (s0 * α + t0 * β) ^ 2 * δ * (2 - δ * (α ^ 2 + β ^ 2)) :=
      mul_pos (mul_pos hD2 hδ) (by linarith [h1.2])
    linarith

/-- The tangent to a parabola at `(t0², t0)` is parallel to `2 t0 e + f`. -/
lemma tan_par {V e f τ : Pt} (h : Indep e f) {s0 t0 : ℝ} (hs : s0 = t0 ^ 2)
    (hT : ∀ l : ℝ, V + s0 • e + t0 • f + l • τ ∉ ParIn V e f) : ∃ k : ℝ, τ = k • ((2 * t0) • e + f) := by
  obtain ⟨α, β, hτ⟩ := exists_coord0 h τ
  by_cases hD : α - 2 * t0 * β = 0
  · refine ⟨β, ?_⟩
    have h1 : β * (2 * t0) = α := by linear_combination -hD
    rw [hτ, smul_add, smul_smul, h1]
  · exfalso
    obtain ⟨δ, hδ, h1, -⟩ := small (β ^ 2) 0
    apply hT ((α - 2 * t0 * β) * δ)
    have hpt : V + s0 • e + t0 • f + ((α - 2 * t0 * β) * δ) • τ =
        V + (s0 + (α - 2 * t0 * β) * δ * α) • e + (t0 + (α - 2 * t0 * β) * δ * β) • f := by
      rw [hτ]; module
    rw [hpt, mem_parIn h]
    rw [abs_lt] at h1
    have hD2 : 0 < (α - 2 * t0 * β) ^ 2 := by positivity
    have key : (t0 + (α - 2 * t0 * β) * δ * β) ^ 2 - (s0 + (α - 2 * t0 * β) * δ * α) =
        -((α - 2 * t0 * β) ^ 2 * δ * (1 - δ * β ^ 2)) := by linear_combination -hs
    have hpos : 0 < (α - 2 * t0 * β) ^ 2 * δ * (1 - δ * β ^ 2) :=
      mul_pos (mul_pos hD2 hδ) (by linarith [h1.2])
    linarith

lemma hyp_rot (C e f : Pt) {s0 t0 : ℝ} (hs : s0 ^ 2 - t0 ^ 2 = 1) (hs0 : 0 < s0) :
    Hyp C (s0 • e + t0 • f) (t0 • e + s0 • f) = Hyp C e f := by
  ext X; constructor
  · rintro ⟨σ, τ, rfl, h1, h2⟩
    exact ⟨σ * s0 + τ * t0, σ * t0 + τ * s0, by module,
      by linear_combination (s0 ^ 2 - t0 ^ 2) * h1 + hs, pos_mul h1 h2 hs hs0⟩
  · rintro ⟨s, t, rfl, h1, h2⟩
    refine ⟨s * s0 - t * t0, t * s0 - s * t0, ?_, by linear_combination (s0 ^ 2 - t0 ^ 2) * h1 + hs, ?_⟩
    · have : C + (s * s0 - t * t0) • (s0 • e + t0 • f) + (t * s0 - s * t0) • (t0 • e + s0 • f) =
          C + (s * (s0 ^ 2 - t0 ^ 2)) • e + (t * (s0 ^ 2 - t0 ^ 2)) • f := by module
      rw [this, hs, mul_one, mul_one]
    · have := pos_mul h1 h2 (show s0 ^ 2 - (-t0) ^ 2 = 1 by linear_combination hs) hs0
      linarith [show t * -t0 = -(t * t0) by ring]

lemma opp_rot (C e f : Pt) {s0 t0 : ℝ} (hs : s0 ^ 2 - t0 ^ 2 = 1) :
    Opp C (s0 • e + t0 • f) (t0 • e + s0 • f) = Opp C e f := by
  ext X; constructor
  · rintro ⟨σ, τ, rfl, h1⟩
    exact ⟨σ * s0 + τ * t0, σ * t0 + τ * s0, by module, by linear_combination (s0 ^ 2 - t0 ^ 2) * h1 + hs⟩
  · rintro ⟨s, t, rfl, h1⟩
    refine ⟨s * s0 - t * t0, t * s0 - s * t0, ?_, by linear_combination (s0 ^ 2 - t0 ^ 2) * h1 + hs⟩
    have : C + (s * s0 - t * t0) • (s0 • e + t0 • f) + (t * s0 - s * t0) • (t0 • e + s0 • f) =
        C + (s * (s0 ^ 2 - t0 ^ 2)) • e + (t * (s0 ^ 2 - t0 ^ 2)) • f := by module
    rw [this, hs, mul_one, mul_one]

lemma ell_rot (C e f : Pt) {s0 t0 : ℝ} (hs : s0 ^ 2 + t0 ^ 2 = 1) :
    Ell C (s0 • e + t0 • f) ((-t0) • e + s0 • f) = Ell C e f := by
  ext X; constructor
  · rintro ⟨σ, τ, rfl, h1⟩
    exact ⟨σ * s0 - τ * t0, σ * t0 + τ * s0, by module, by linear_combination (s0 ^ 2 + t0 ^ 2) * h1 + hs⟩
  · rintro ⟨s, t, rfl, h1⟩
    refine ⟨s * s0 + t * t0, -(s * t0) + t * s0, ?_, by linear_combination (s0 ^ 2 + t0 ^ 2) * h1 + hs⟩
    have : C + (s * s0 + t * t0) • (s0 • e + t0 • f) + (-(s * t0) + t * s0) • ((-t0) • e + s0 • f) =
        C + (s * (s0 ^ 2 + t0 ^ 2)) • e + (t * (s0 ^ 2 + t0 ^ 2)) • f := by module
    rw [this, hs, mul_one, mul_one]

lemma par_shift (V e f : Pt) (t0 : ℝ) :
    Par (V + t0 ^ 2 • e + t0 • f) e (f + (2 * t0) • e) = Par V e f := by
  ext X; constructor
  · rintro ⟨s, t, rfl, hs⟩
    exact ⟨(t0 + t) ^ 2, t0 + t, by rw [hs]; module, rfl⟩
  · rintro ⟨s, t, rfl, hs⟩
    exact ⟨(t - t0) ^ 2, t - t0, by rw [hs]; module, rfl⟩

lemma indep_rot {e f : Pt} (h : Indep e f) {s0 t0 c : ℝ} (hc : s0 * s0 - t0 * (c * t0) ≠ 0) :
    Indep (s0 • e + t0 • f) ((c * t0) • e + s0 • f) := by
  unfold Indep; rw [cross_comb]; exact mul_ne_zero hc h

lemma indep_shift {e f : Pt} (h : Indep e f) (c : ℝ) : Indep e (f + c • e) := by
  have : cross e (f + c • e) = cross e f := by simp [cross]; ring
  unfold Indep; rw [this]; exact h

lemma poly5 {k4 k3 k2 k1 k0 : ℝ} (h : ∀ m : ℝ, 0 < m → k4 * m ^ 4 + k3 * m ^ 3 + k2 * m ^ 2 + k1 * m + k0 = 0) :
    k4 = 0 ∧ k3 = 0 ∧ k2 = 0 ∧ k1 = 0 ∧ k0 = 0 := by
  have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  norm_num at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Two frames of the same hyperbola have the same centre, and the second ordinate vector is (up to sign) the
conjugate of the second vertex. -/
lemma rigid {C e f C' e' f' : Pt} (h : Indep e f) (h' : Indep e' f') (hK : Hyp C' e' f' = Hyp C e f) :
    C' = C ∧ ∃ s0 t0 ε : ℝ, e' = s0 • e + t0 • f ∧ ε ^ 2 = 1 ∧ f' = ε • (t0 • e + s0 • f) := by
  obtain ⟨c1, c2, hC⟩ := exists_coord h C C'
  obtain ⟨a1, a2, ha⟩ := exists_coord0 h e'
  obtain ⟨b1, b2, hb⟩ := exists_coord0 h f'
  obtain ⟨A, B, rfl, rfl⟩ : ∃ A B : ℝ, a1 = A + B ∧ b1 = A - B := ⟨(a1 + b1) / 2, (a1 - b1) / 2, by ring, by ring⟩
  obtain ⟨A2, B2, rfl, rfl⟩ : ∃ A B : ℝ, a2 = A + B ∧ b2 = A - B := ⟨(a2 + b2) / 2, (a2 - b2) / 2, by ring, by ring⟩
  have key : ∀ m : ℝ, 0 < m →
      (c1 * m + A * m ^ 2 + B) ^ 2 - (c2 * m + A2 * m ^ 2 + B2) ^ 2 - m ^ 2 = 0 := by
    intro m hm
    have hm0 : m ≠ 0 := hm.ne'
    have hst : ((m + m⁻¹) / 2) ^ 2 - ((m - m⁻¹) / 2) ^ 2 = 1 := by field_simp; ring
    have hσ : 0 < (m + m⁻¹) / 2 := by have := inv_pos.mpr hm; linarith
    have hX := (mem_hyp h' C' ((m + m⁻¹) / 2) ((m - m⁻¹) / 2)).2 ⟨hst, hσ⟩
    rw [hK] at hX
    have hX' : C' + ((m + m⁻¹) / 2) • e' + ((m - m⁻¹) / 2) • f' =
        C + (c1 + (m + m⁻¹) / 2 * (A + B) + (m - m⁻¹) / 2 * (A - B)) • e +
          (c2 + (m + m⁻¹) / 2 * (A2 + B2) + (m - m⁻¹) / 2 * (A2 - B2)) • f := by
      rw [hC, ha, hb]; module
    rw [hX', mem_hyp h] at hX
    obtain ⟨E, -⟩ := hX
    have h1 : m * (c1 + (m + m⁻¹) / 2 * (A + B) + (m - m⁻¹) / 2 * (A - B)) = c1 * m + A * m ^ 2 + B := by
      field_simp; ring
    have h2 : m * (c2 + (m + m⁻¹) / 2 * (A2 + B2) + (m - m⁻¹) / 2 * (A2 - B2)) =
        c2 * m + A2 * m ^ 2 + B2 := by
      field_simp; ring
    rw [← h1, ← h2]
    linear_combination m ^ 2 * E
  obtain ⟨p4, p3, -, p1, p0⟩ := poly5 (k4 := A ^ 2 - A2 ^ 2) (k3 := 2 * (c1 * A - c2 * A2))
    (k2 := c1 ^ 2 - c2 ^ 2 + 2 * (A * B - A2 * B2) - 1) (k1 := 2 * (c1 * B - c2 * B2)) (k0 := B ^ 2 - B2 ^ 2)
    (fun m hm => by linear_combination key m hm)
  have hI : A2 * B - A * B2 ≠ 0 := by
    intro h0
    have h'' : cross e' f' ≠ 0 := h'
    apply h''
    rw [ha, hb, cross_comb]
    rw [show (A + B) * (A2 - B2) - (A2 + B2) * (A - B) = 2 * (A2 * B - A * B2) by ring, h0]; ring
  have eA : (A - A2) * (A + A2) = 0 := by linear_combination p4
  have eB : (B - B2) * (B + B2) = 0 := by linear_combination p0
  rcases mul_eq_zero.mp eA with hA | hA <;> rcases mul_eq_zero.mp eB with hB | hB
  · exfalso; apply hI
    have : A2 = A := by linarith
    have : B2 = B := by linarith
    subst_vars; ring
  · have hA2 : A2 = A := by linarith
    have hB2 : B2 = -B := by linarith
    subst A2 B2
    have hAB : A * B ≠ 0 := by intro h0; apply hI; linear_combination 2 * h0
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB
    have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB
    have hc1 : (c1 - c2) * A = 0 := by linear_combination p3 / 2
    have hc2 : (c1 + c2) * B = 0 := by linear_combination p1 / 2
    have e1 := (mul_eq_zero.mp hc1).resolve_right hA0
    have e2 := (mul_eq_zero.mp hc2).resolve_right hB0
    have hc1' : c1 = 0 := by linarith
    have hc2' : c2 = 0 := by linarith
    refine ⟨by rw [hC, hc1', hc2']; simp, A + B, A - B, 1, by rw [ha]; module, by norm_num, by rw [hb]; module⟩
  · have hA2 : A2 = -A := by linarith
    have hB2 : B2 = B := by linarith
    subst A2 B2
    have hAB : A * B ≠ 0 := by intro h0; apply hI; linear_combination -2 * h0
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB
    have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB
    have hc1 : (c1 + c2) * A = 0 := by linear_combination p3 / 2
    have hc2 : (c1 - c2) * B = 0 := by linear_combination p1 / 2
    have e1 := (mul_eq_zero.mp hc1).resolve_right hA0
    have e2 := (mul_eq_zero.mp hc2).resolve_right hB0
    have hc1' : c1 = 0 := by linarith
    have hc2' : c2 = 0 := by linarith
    refine ⟨by rw [hC, hc1', hc2']; simp, A + B, -A + B, -1, by rw [ha]; try module, by norm_num,
      by rw [hb]; try module⟩
  · exfalso; apply hI
    have : A2 = -A := by linarith
    have : B2 = -B := by linarith
    subst_vars; ring

/-- Chord parallel to the vertex tangent of a hyperbola frame: its midpoint is on the diameter. -/
lemma hyp_chord {C e f : Pt} (h : Indep e f) {sA tA sB tB : ℝ} (hA : sA ^ 2 - tA ^ 2 = 1) (hA0 : 0 < sA)
    (hB : sB ^ 2 - tB ^ 2 = 1) (hB0 : 0 < sB) (hne : C + sA • e + tA • f ≠ C + sB • e + tB • f)
    (hpar : sB = sA) : midpoint ℝ (C + sA • e + tA • f) (C + sB • e + tB • f) = C + sA • e := by
  subst hpar
  have h2 : (tB - tA) * (tB + tA) = 0 := by linear_combination hA - hB
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by rw [show tB = tA by linarith]) hne
  · rw [midpoint_eq_smul_add, invOf_eq_inv, show tB = -tA by linarith]; module

lemma q_of {C e f τ Δ Z H : Pt} (h : Indep e f) {s0 t0 σ k q : ℝ} (hσ : σ ^ 2 = 1)
    (hk : τ = k • ((σ * t0) • e + s0 • f)) (hτ0 : τ ≠ 0)
    (hΔ1 : Δ ∈ line[ℝ, C, C + e]) (hΔ2 : Δ ∈ line[ℝ, C + s0 • e + t0 • f, C + s0 • e + t0 • f + τ])
    (hZ1 : Z ∈ line[ℝ, C + s0 • e + t0 • f, C + s0 • e + t0 • f + τ]) (hZ2 : Z ∈ line[ℝ, C + e, C + e + f])
    (hH1 : H ∈ line[ℝ, C, C + s0 • e + t0 • f]) (hH2 : H ∈ line[ℝ, C + e, C + e + f])
    (hZE : Z ≠ C + s0 • e + t0 • f) (hHE : H ≠ C + s0 • e + t0 • f) (hΔE : Δ ≠ C + s0 • e + t0 • f)
    (hratio : dist Z (C + s0 • e + t0 • f) / dist (C + s0 • e + t0 • f) H = q / (2 * dist (C + s0 • e + t0 • f) Δ)) :
    s0 ≠ 0 ∧ q * ‖s0 • e + t0 • f‖ = 2 * ‖(σ * t0) • e + s0 • f‖ ^ 2 := by
  have hk0 : k ≠ 0 := by rintro rfl; exact hτ0 (by rw [hk, zero_smul])
  obtain ⟨a, rfl⟩ := mem_line'.1 hΔ1
  obtain ⟨b, hb⟩ := mem_line'.1 hΔ2
  obtain ⟨b', rfl⟩ := mem_line'.1 hZ1
  obtain ⟨c, hc⟩ := mem_line'.1 hZ2
  obtain ⟨κ, rfl⟩ := mem_line2.1 hH1
  obtain ⟨c', hc'⟩ := mem_line'.1 hH2
  have r1 := coord_unique' h (show C + a • e + (0 : ℝ) • f =
      C + (s0 + b * k * (σ * t0)) • e + (t0 + b * k * s0) • f by rw [zero_smul, add_zero, hb, hk]; module)
  have r2 := coord_unique' h (show C + (s0 + b' * k * (σ * t0)) • e + (t0 + b' * k * s0) • f =
      C + (1 : ℝ) • e + c • f by rw [one_smul, ← hc, hk]; module)
  have r3 := coord_unique' h (show C + (κ * s0) • e + (κ * t0) • f = C + (1 : ℝ) • e + c' • f by
      rw [one_smul, ← hc']; module)
  have hbk : b * k * s0 = -t0 := by linarith [r1.2]
  have hb'k : b' * k * (σ * t0) = 1 - s0 := by linarith [r2.1]
  have hκ : κ * s0 = 1 := r3.1
  have hs0 : s0 ≠ 0 := by rintro rfl; simp at hκ
  have hrel : b * k * (b' * k) = σ * (1 - κ) := by
    apply mul_right_cancel₀ hs0
    linear_combination (b' * k) * hbk - σ * hb'k + σ * hκ + (b' * k * t0) * hσ
  have hσa : |σ| = 1 := by
    have h1 : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have habs : |b| * |k| * (|b'| * |k|) = |1 - κ| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul, hrel, abs_mul, hσa, one_mul]
  have hb0 : b ≠ 0 := by rintro rfl; apply hΔE; rw [hb, zero_smul, add_zero]
  have hb'0 : b' ≠ 0 := by rintro rfl; apply hZE; rw [zero_smul, add_zero]
  have hκ1 : 1 - κ ≠ 0 := by
    intro h0; apply hHE; rw [show κ = 1 by linarith, one_smul]; abel
  have hG : 0 < ‖(σ * t0) • e + s0 • f‖ := by
    apply norm_pos_iff.mpr; intro h0
    exact hs0 (coord_unique h (show (σ * t0) • e + s0 • f = (0 : ℝ) • e + (0 : ℝ) • f by rw [h0]; simp)).2
  have hN : 0 < ‖s0 • e + t0 • f‖ := by
    apply norm_pos_iff.mpr; intro h0
    exact hs0 (coord_unique h (show s0 • e + t0 • f = (0 : ℝ) • e + (0 : ℝ) • f by rw [h0]; simp)).1
  have dZE : dist (C + s0 • e + t0 • f + b' • τ) (C + s0 • e + t0 • f) = |b'| * |k| * ‖(σ * t0) • e + s0 • f‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, hk, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul]
  have dEH : dist (C + s0 • e + t0 • f) (C + κ • (C + s0 • e + t0 • f - C)) = |1 - κ| * ‖s0 • e + t0 • f‖ := by
    rw [dist_eq_norm, show C + s0 • e + t0 • f - (C + κ • (C + s0 • e + t0 • f - C)) =
      (1 - κ) • (s0 • e + t0 • f) by module, norm_smul, Real.norm_eq_abs]
  have dEΔ : dist (C + s0 • e + t0 • f) (C + a • e) = |b| * |k| * ‖(σ * t0) • e + s0 • f‖ := by
    rw [dist_eq_norm, hb, show C + s0 • e + t0 • f - (C + s0 • e + t0 • f + b • τ) = -(b • τ) by abel, norm_neg,
      hk, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul]
  rw [dZE, dEH, dEΔ, div_eq_div_iff (mul_ne_zero (abs_ne_zero.mpr hκ1) hN.ne')
    (mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr hb0) (abs_ne_zero.mpr hk0)) hG.ne'))]
    at hratio
  have h1 : |1 - κ| * (q * ‖s0 • e + t0 • f‖ - 2 * ‖(σ * t0) • e + s0 • f‖ ^ 2) = 0 := by
    linear_combination -hratio + 2 * ‖(σ * t0) • e + s0 • f‖ ^ 2 * habs
  exact ⟨hs0, sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (abs_ne_zero.mpr hκ1))⟩

lemma alg_hyp {q N G a d : ℝ} (hN : N ≠ 0) (hq : q * N = 2 * G ^ 2) (ha : a ^ 2 = d * (2 + d)) :
    (a * G) ^ 2 = q * (d * N) + q / (2 * N) * (d * N) ^ 2 := by
  rw [show q / (2 * N) * (d * N) ^ 2 = q * N * d ^ 2 / 2 by field_simp; try ring, show q * (d * N) = q * N * d by ring, hq]
  linear_combination G ^ 2 * ha

lemma alg_ell {q N G a d : ℝ} (hN : N ≠ 0) (hq : q * N = 2 * G ^ 2) (ha : a ^ 2 = d * (2 - d)) :
    (a * G) ^ 2 = q * (d * N) - q / (2 * N) * (d * N) ^ 2 := by
  rw [show q / (2 * N) * (d * N) ^ 2 = q * N * d ^ 2 / 2 by field_simp; try ring, show q * (d * N) = q * N * d by ring, hq]
  linear_combination G ^ 2 * ha

lemma norm_e'_ne {e f : Pt} (h : Indep e f) {s0 t0 : ℝ} (hs0 : s0 ≠ 0) : ‖s0 • e + t0 • f‖ ≠ 0 := by
  intro h0; rw [norm_eq_zero] at h0
  exact hs0 (coord_unique h (show s0 • e + t0 • f = (0 : ℝ) • e + (0 : ℝ) • f by rw [h0]; simp)).1

end Ha

/-! ### Book I proofs -/

theorem c01_true : c01 := by
  constructor
  · intro C e f h E τ hT Δ Z H hΔ1 hΔ2 hZ1 hZ2 hH1 hH2 hZE hHE hΔE q hq hratio L hL M hM hLM
    obtain ⟨hE, hτ0, hTi⟩ := hT
    obtain ⟨s0, t0, rfl, hs, hs0⟩ := hE
    obtain ⟨k, hk⟩ := tan_hyp h hs hs0 hTi
    have hk' : τ = k • ((1 * t0) • e + s0 • f) := by rw [one_mul]; exact hk
    obtain ⟨-, hqN⟩ := q_of h (by norm_num) hk' hτ0 hΔ1 hΔ2 hZ1 hZ2 hH1 hH2 hZE hHE hΔE hratio
    obtain ⟨μ, rfl⟩ := mem_line2.1 hM
    obtain ⟨ν, hν⟩ := mem_line'.1 hLM
    obtain ⟨sL, tL, rfl, hL1, hL2⟩ := hL
    obtain ⟨hsL, htL⟩ := coord_unique' h (show C + sL • e + tL • f =
      C + (μ * s0 + ν * k * (1 * t0)) • e + (μ * t0 + ν * k * s0) • f by rw [hν, hk']; module)
    have hμ : (ν * k) ^ 2 = μ ^ 2 - 1 := by rw [hsL, htL] at hL1; linear_combination -hL1 + (μ ^ 2 - (ν * k) ^ 2) * hs
    have hpos := pos_mul hL1 hL2 (show s0 ^ 2 - (-t0) ^ 2 = 1 by linear_combination hs) hs0
    have e5 : sL * s0 + tL * -t0 = μ := by rw [hsL, htL]; linear_combination μ * hs
    have hμ1 : 1 ≤ μ := by nlinarith [sq_nonneg (ν * k)]
    rw [dist_eq_norm, hν, add_sub_cancel_left, hk', smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      dist_eq_norm, show C + s0 • e + t0 • f - (C + μ • (C + s0 • e + t0 • f - C)) = (μ - 1) • -(s0 • e + t0 • f) by
        module, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ μ - 1),
      dist_eq_norm, show C - (C + s0 • e + t0 • f) = -(s0 • e + t0 • f) by abel, norm_neg]
    exact alg_hyp (norm_e'_ne h hs0.ne') hqN (by rw [mul_pow, sq_abs, sq_abs]; linear_combination hμ)
  · intro C e f h E τ hT Δ Z H hΔ1 hΔ2 hZ1 hZ2 hH1 hH2 hZE hHE hΔE q hq hratio L hL M hM hLM
    obtain ⟨hE, hτ0, hTi⟩ := hT
    obtain ⟨s0, t0, rfl, hs⟩ := hE
    obtain ⟨k, hk⟩ := tan_ell h hs hTi
    have hk' : τ = k • ((-1 * t0) • e + s0 • f) := by rw [neg_one_mul]; exact hk
    obtain ⟨hs0, hqN⟩ := q_of h (by norm_num) hk' hτ0 hΔ1 hΔ2 hZ1 hZ2 hH1 hH2 hZE hHE hΔE hratio
    obtain ⟨μ, rfl⟩ := mem_line2.1 hM
    obtain ⟨ν, hν⟩ := mem_line'.1 hLM
    obtain ⟨sL, tL, rfl, hL1⟩ := hL
    obtain ⟨hsL, htL⟩ := coord_unique' h (show C + sL • e + tL • f =
      C + (μ * s0 + ν * k * (-1 * t0)) • e + (μ * t0 + ν * k * s0) • f by rw [hν, hk']; module)
    have hμ : (ν * k) ^ 2 = 1 - μ ^ 2 := by
      rw [hsL, htL] at hL1; linear_combination hL1 - (μ ^ 2 + (ν * k) ^ 2) * hs
    have hμ1 : μ ≤ 1 := by nlinarith [sq_nonneg (ν * k)]
    rw [dist_eq_norm, hν, add_sub_cancel_left, hk', smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      dist_eq_norm, show C + s0 • e + t0 • f - (C + μ • (C + s0 • e + t0 • f - C)) = (1 - μ) • (s0 • e + t0 • f) by
        module, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - μ),
      dist_eq_norm, show C - (C + s0 • e + t0 • f) = -(s0 • e + t0 • f) by abel, norm_neg]
    exact alg_ell (norm_e'_ne h hs0) hqN (by rw [mul_pow, sq_abs, sq_abs]; linear_combination hμ)

theorem c02_true : c02 := by
  intro C e f h E τ hE hT Δ Z H hΔ1 hΔ2 hZ1 hZ2 hH1 hH2 hZE hHE hΔE q hq hratio
  obtain ⟨-, hτ0, hTi⟩ := hT
  obtain ⟨s0, t0, rfl, hs, hs0⟩ := hE
  obtain ⟨k, hk⟩ := tan_opp h hs hTi
  have hk' : τ = k • ((1 * t0) • e + s0 • f) := by rw [one_mul]; exact hk
  obtain ⟨-, hqN⟩ := q_of h (by norm_num) hk' hτ0 hΔ1 hΔ2 hZ1 hZ2 hH1 hH2 hZE hHE hΔE hratio
  constructor
  · intro L hL M hM hLM
    obtain ⟨μ, rfl⟩ := mem_line2.1 hM
    obtain ⟨ν, hν⟩ := mem_line'.1 hLM
    obtain ⟨sL, tL, rfl, hL1, hL2⟩ := hL
    obtain ⟨hsL, htL⟩ := coord_unique' h (show C + sL • e + tL • f =
      C + (μ * s0 + ν * k * (1 * t0)) • e + (μ * t0 + ν * k * s0) • f by rw [hν, hk']; module)
    have hμ : (ν * k) ^ 2 = μ ^ 2 - 1 := by rw [hsL, htL] at hL1; linear_combination -hL1 + (μ ^ 2 - (ν * k) ^ 2) * hs
    have hpos := pos_mul hL1 hL2 (show s0 ^ 2 - (-t0) ^ 2 = 1 by linear_combination hs) hs0
    have e5 : sL * s0 + tL * -t0 = μ := by rw [hsL, htL]; linear_combination μ * hs
    have hμ1 : 1 ≤ μ := by nlinarith [sq_nonneg (ν * k)]
    rw [dist_eq_norm, hν, add_sub_cancel_left, hk', smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      dist_eq_norm, show C + s0 • e + t0 • f - (C + μ • (C + s0 • e + t0 • f - C)) = (μ - 1) • -(s0 • e + t0 • f) by
        module, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ μ - 1),
      dist_eq_norm, show C - (C + s0 • e + t0 • f) = -(s0 • e + t0 • f) by abel, norm_neg]
    exact alg_hyp (norm_e'_ne h hs0.ne') hqN (by rw [mul_pow, sq_abs, sq_abs]; linear_combination hμ)
  · intro L hL M hM hLM
    obtain ⟨μ, rfl⟩ := mem_line2.1 hM
    obtain ⟨ν, hν⟩ := mem_line'.1 hLM
    obtain ⟨σL, tL, rfl, hL1, hL2⟩ := hL
    obtain ⟨hsL, htL⟩ := coord_unique' h (show C + (-σL) • e + tL • f =
      C + (μ * s0 + ν * k * (1 * t0)) • e + (μ * t0 + ν * k * s0) • f by
        rw [show C + (-σL) • e + tL • f = C + σL • -e + tL • f by module, hν, hk']; module)
    have hσL : σL = -(μ * s0 + ν * k * (1 * t0)) := by linarith
    subst hσL htL
    have hμ : (ν * k) ^ 2 = μ ^ 2 - 1 := by linear_combination -hL1 + (μ ^ 2 - (ν * k) ^ 2) * hs
    have hpos := pos_mul hL1 hL2 hs hs0
    have e5 : -(μ * s0 + ν * k * (1 * t0)) * s0 + (μ * t0 + ν * k * s0) * t0 = -μ := by
      linear_combination (-μ) * hs
    have hμ1 : μ ≤ -1 := by nlinarith [sq_nonneg (ν * k)]
    rw [dist_eq_norm, hν, add_sub_cancel_left, hk', smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      dist_eq_norm, show C - (C + s0 • e + t0 • f - C) - (C + μ • (C + s0 • e + t0 • f - C)) =
        (-1 - μ) • (s0 • e + t0 • f) by module, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ -1 - μ),
      dist_eq_norm, show C - (C + s0 • e + t0 • f) = -(s0 • e + t0 • f) by abel, norm_neg]
    exact alg_hyp (norm_e'_ne h hs0.ne') hqN (by rw [mul_pow, sq_abs, sq_abs]; linear_combination hμ)

/-! ### Book II proofs -/

theorem c13_true : c13 := by
  intro C e f h τ hT μ hμ
  obtain ⟨-, hτ0, hTi⟩ := hT
  obtain ⟨k, hk⟩ := tan_hyp h (s0 := 1) (t0 := 0) (by norm_num) one_pos (fun l => by simpa using hTi l)
  have hk' : τ = k • f := by rw [hk]; simp
  have hf : ‖f‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr (ne_right h); positivity
  rw [fig_quarter (ne_left h), hk', smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hμ
  have hc : (μ * k) ^ 2 = 1 := mul_right_cancel₀ hf (by rw [one_mul]; exact hμ)
  constructor
  · intro X hX
    obtain ⟨r, rfl⟩ := mem_line2.1 hX
    have : C + r • (C + e + μ • τ - C) = C + r • e + (r * (μ * k)) • f := by rw [hk']; module
    rw [this, mem_hyp h]
    rintro ⟨h1, -⟩
    have : (r * (μ * k)) ^ 2 = r ^ 2 := by rw [mul_pow, hc, mul_one]
    linarith
  · intro X hX
    obtain ⟨r, rfl⟩ := mem_line2.1 hX
    have : C + r • (C + e - μ • τ - C) = C + r • e + (-(r * (μ * k))) • f := by rw [hk']; module
    rw [this, mem_hyp h]
    rintro ⟨h1, -⟩
    have : (-(r * (μ * k))) ^ 2 = r ^ 2 := by rw [neg_sq, mul_pow, hc, mul_one]
    linarith

theorem c14_true : c14 := by
  intro C e f h τ hT μ hμ a b ha hb
  obtain ⟨-, hτ0, hTi⟩ := hT
  obtain ⟨k, hk⟩ := tan_hyp h (s0 := 1) (t0 := 0) (by norm_num) one_pos (fun l => by simpa using hTi l)
  have hk' : τ = k • f := by rw [hk]; simp
  have hf : ‖f‖ ^ 2 ≠ 0 := by have := norm_pos_iff.mpr (ne_right h); positivity
  rw [fig_quarter (ne_left h), hk', smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hμ
  have hc : (μ * k) ^ 2 = 1 := mul_right_cancel₀ hf (by rw [one_mul]; exact hμ)
  have hab : 0 < a * b := mul_pos ha hb
  have hs : √(a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have hs0 : 0 < √(a * b) := Real.sqrt_pos.mpr hab
  refine ⟨C + (1 / (2 * √(a * b))) • (a • (e + μ • τ) + b • (e - μ • τ)), ?_, ?_⟩
  · have : C + (1 / (2 * √(a * b))) • (a • (e + μ • τ) + b • (e - μ • τ)) =
        C + ((a + b) / (2 * √(a * b))) • e + ((a - b) * (μ * k) / (2 * √(a * b))) • f := by
      rw [hk']; module
    rw [this, mem_hyp h]
    refine ⟨?_, by positivity⟩
    have e1 : ((a + b) / (2 * √(a * b))) ^ 2 - ((a - b) * (μ * k) / (2 * √(a * b))) ^ 2 =
        ((a + b) ^ 2 - (a - b) ^ 2 * (μ * k) ^ 2) / (4 * √(a * b) ^ 2) := by
      field_simp; ring
    rw [e1, hc, hs]; field_simp; ring
  · rw [mem_line2]
    exact ⟨1 / (2 * √(a * b)), by
      rw [show C + a • (e + μ • τ) + b • (e - μ • τ) - C = a • (e + μ • τ) + b • (e - μ • τ) by abel]⟩

theorem c15_true : c15 := by
  intro C e f h P τ hT
  obtain ⟨hP, hτ0, hTi⟩ := hT
  obtain ⟨s0, t0, rfl, hs, hs0⟩ := hP
  obtain ⟨k, hk⟩ := tan_hyp h hs hs0 hTi
  have hk0 : k ≠ 0 := by rintro rfl; exact hτ0 (by rw [hk, zero_smul])
  refine ⟨C + s0 • e + t0 • f + (t0 • e + s0 • f), C + s0 • e + t0 • f - (t0 • e + s0 • f),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_line']; exact ⟨k⁻¹, by rw [hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]⟩
  · rw [mem_line']
    exact ⟨-k⁻¹, by rw [hk, smul_smul, neg_mul, inv_mul_cancel₀ hk0, neg_one_smul, sub_eq_add_neg]⟩
  · rw [mem_asym1]; exact ⟨s0 + t0, by module⟩
  · rw [mem_asym2]; exact ⟨s0 - t0, by module⟩
  · rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  · intro C' e' f' h' hK hCe
    obtain ⟨hCC, s1, t1, ε, he', hε, hf'⟩ := rigid h h' hK
    rw [hCC, he', ← add_assoc] at hCe
    obtain ⟨rfl, rfl⟩ := coord_unique' h hCe
    rw [fig_quarter (ne_left h'), hf', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hε, one_mul]
    constructor
    · rw [dist_eq_norm, show C + s1 • e + t1 • f - (C + s1 • e + t1 • f + (t1 • e + s1 • f)) =
        -(t1 • e + s1 • f) by abel, norm_neg]
    · rw [dist_eq_norm, show C + s1 • e + t1 • f - (C + s1 • e + t1 • f - (t1 • e + s1 • f)) =
        t1 • e + s1 • f by abel]

theorem c16_true : c16 := by
  intro A B Γ D hAB hΓ β γ hβ hγ hD
  have hc : cross (Γ - A) (B - A) ≠ 0 := fun h0 =>
    hΓ ((OldestOpen.Euclid.BookI.Prop39to42Aux.mem_line_iff hAB).2 h0)
  have hΓA : Γ ≠ A := by
    rintro rfl; apply hΓ; exact left_mem_affineSpan_pair ℝ Γ B
  have hc' : cross (B - A) (Γ - A) ≠ 0 := by
    intro h0; apply hc; unfold cross at h0 ⊢; linarith
  have hDA : D - A = β • (B - A) + γ • (Γ - A) := by rw [hD]; abel
  refine ⟨A, D - A, β • (B - A) - γ • (Γ - A), .base (by simp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_sub_cancel]; exact .base (by simp)
  · have cA : Constructible {A, B, Γ, D} A := .base (by simp)
    have cB : Constructible {A, B, Γ, D} B := .base (by simp)
    have cΓ : Constructible {A, B, Γ, D} Γ := .base (by simp)
    have cD : Constructible {A, B, Γ, D} D := .base (by simp)
    have cD' := OldestOpen.Euclid.BookI.Prop39to42Aux.constructible_translate cD cΓ cA
    have hDD' : D ≠ D + Γ - A := by
      intro h0; apply hΓA
      have : Γ - A = 0 := by rw [show Γ - A = D + Γ - A - D by abel, ← h0, sub_self]
      exact sub_eq_zero.mp this
    have cP := OldestOpen.Euclid.BookI.Prop39to42Aux.constructible_inter (p := A + β • (B - A)) cA cB cD cD'
      hAB hDD' (by rw [show D + Γ - A - D = Γ - A by abel]; exact hc')
      (mem_line2.2 ⟨β, rfl⟩) (mem_line2.2 ⟨-γ, by rw [hD]; module⟩)
    have cT := OldestOpen.Euclid.BookI.Prop39to42Aux.constructible_translate cP cP cA
    convert cT using 1
    rw [hD]; module
  · unfold Indep
    rw [hDA, show β • (B - A) - γ • (Γ - A) = β • (B - A) + (-γ) • (Γ - A) by module, cross_comb]
    refine mul_ne_zero ?_ hc'
    nlinarith [mul_pos hβ hγ]
  · exact ⟨1, 0, by simp, by norm_num, one_pos⟩
  · ext X
    unfold asym1
    rw [mem_line2, mem_line2, show A + (D - A) + (β • (B - A) - γ • (Γ - A)) - A = (2 * β) • (B - A) by
      rw [hD]; module]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r * (2 * β), by module⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r / (2 * β), by rw [smul_smul, div_mul_cancel₀ _ (by positivity)]⟩
  · ext X
    unfold asym2
    rw [mem_line2, mem_line2, show A + (D - A) - (β • (B - A) - γ • (Γ - A)) - A = (2 * γ) • (Γ - A) by
      rw [hD]; module]
    constructor
    · rintro ⟨r, rfl⟩; exact ⟨r * (2 * γ), by module⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r / (2 * γ), by rw [smul_smul, div_mul_cancel₀ _ (by positivity)]⟩

theorem c17_true : c17 := by
  constructor
  · intro V e f h A B hA hB hAB hmid τ hT
    obtain ⟨sA, tA, rfl, hsA⟩ := hA
    obtain ⟨sB, tB, rfl, hsB⟩ := hB
    obtain ⟨-, hτ0, hTi⟩ := hT
    obtain ⟨k, hk⟩ := tan_par h (s0 := 0) (t0 := 0) (by norm_num) (fun l => by simpa using hTi l)
    have hk' : τ = k • f := by rw [hk]; simp
    obtain ⟨r, hr⟩ := mem_line'.1 hmid
    rw [midpoint_eq_smul_add, invOf_eq_inv,
      show (2 : ℝ)⁻¹ • (V + sA • e + tA • f + (V + sB • e + tB • f)) =
        V + ((sA + sB) / 2) • e + ((tA + tB) / 2) • f by module,
      show V + r • e = V + r • e + (0 : ℝ) • f by simp] at hr
    have h1 := (coord_unique' h hr).2
    have htB : tB = -tA := by linarith
    have hk0 : k ≠ 0 := by rintro rfl; apply hτ0; rw [hk', zero_smul]
    refine ⟨(tB - tA) / k, ?_⟩
    rw [hk', smul_smul, div_mul_cancel₀ _ hk0, show sB = sA by rw [hsA, hsB, htB]; ring]
    module
  · intro C e f h A B hA hB hAB hmid τ hT
    obtain ⟨sA, tA, rfl, hA1, hA2⟩ := hA
    obtain ⟨sB, tB, rfl, hB1, hB2⟩ := hB
    obtain ⟨-, hτ0, hTi⟩ := hT
    obtain ⟨k, hk⟩ := tan_hyp h (s0 := 1) (t0 := 0) (by norm_num) one_pos (fun l => by simpa using hTi l)
    have hk' : τ = k • f := by rw [hk]; simp
    obtain ⟨r, hr⟩ := mem_line'.1 hmid
    rw [midpoint_eq_smul_add, invOf_eq_inv,
      show (2 : ℝ)⁻¹ • (C + sA • e + tA • f + (C + sB • e + tB • f)) =
        C + ((sA + sB) / 2) • e + ((tA + tB) / 2) • f by module,
      show C + r • e = C + r • e + (0 : ℝ) • f by simp] at hr
    have h1 := (coord_unique' h hr).2
    have htB : tB = -tA := by linarith
    subst htB
    have h2 : (sA - sB) * (sA + sB) = 0 := by linear_combination hA1 - hB1
    have hsB : sB = sA := by linarith [(mul_eq_zero.mp h2).resolve_right (by linarith)]
    have hk0 : k ≠ 0 := by rintro rfl; apply hτ0; rw [hk', zero_smul]
    refine ⟨(-tA - tA) / k, ?_⟩
    rw [hk', smul_smul, div_mul_cancel₀ _ hk0, hsB]
    module

theorem c18_true : c18 := by
  intro C e f h A B hA hB hAB hC hmid τ hT
  obtain ⟨sA, tA, rfl, hA1⟩ := hA
  obtain ⟨sB, tB, rfl, hB1⟩ := hB
  obtain ⟨-, hτ0, hTi⟩ := hT
  obtain ⟨k, hk⟩ := tan_ell h (s0 := 1) (t0 := 0) (by norm_num) (fun l => by simpa using hTi l)
  have hk' : τ = k • f := by rw [hk]; simp
  obtain ⟨r, hr⟩ := mem_line'.1 hmid
  rw [midpoint_eq_smul_add, invOf_eq_inv,
    show (2 : ℝ)⁻¹ • (C + sA • e + tA • f + (C + sB • e + tB • f)) =
      C + ((sA + sB) / 2) • e + ((tA + tB) / 2) • f by module,
    show C + r • e = C + r • e + (0 : ℝ) • f by simp] at hr
  have h1 := (coord_unique' h hr).2
  have htB : tB = -tA := by linarith
  subst htB
  have h2 : (sA - sB) * (sA + sB) = 0 := by linear_combination hA1 - hB1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have hsB : sB = sA := by linarith
    have hk0 : k ≠ 0 := by rintro rfl; apply hτ0; rw [hk', zero_smul]
    refine ⟨(-tA - tA) / k, ?_⟩
    rw [hk', smul_smul, div_mul_cancel₀ _ hk0, hsB]
    module
  · exfalso; apply hC
    have hsB : sB = -sA := by linarith
    subst hsB
    exact mem_line2.2 ⟨1 / 2, by module⟩

theorem c19_true : c19 := by
  refine ⟨?_, ?_, ?_⟩
  · intro V e f h B τ hT A Γ hA hΓ hAΓ hpar
    obtain ⟨hB, hτ0, hTi⟩ := hT
    obtain ⟨s0, t0, rfl, hs0⟩ := hB
    obtain ⟨k, hk⟩ := tan_par h hs0 hTi
    obtain ⟨sA, tA, rfl, hsA⟩ := hA
    obtain ⟨sΓ, tΓ, rfl, hsΓ⟩ := hΓ
    obtain ⟨m, hm⟩ := hpar
    have hm2 : (sΓ - sA) • e + (tΓ - tA) • f = (m * k * (2 * t0)) • e + (m * k) • f := by
      rw [show (sΓ - sA) • e + (tΓ - tA) • f = V + sΓ • e + tΓ • f - (V + sA • e + tA • f) by module, hm, hk]
      module
    obtain ⟨c1, c2⟩ := coord_unique h hm2
    have hne : tΓ - tA ≠ 0 := by
      intro h0; apply hAΓ
      have : tΓ = tA := by linarith
      rw [hsA, hsΓ, this]
    have hsum : tΓ + tA = 2 * t0 := by
      have : (tΓ - tA) * (tΓ + tA - 2 * t0) = 0 := by
        linear_combination -hsΓ + hsA + c1 - (2 * t0) * c2
      have := (mul_eq_zero.mp this).resolve_left hne
      linarith
    subst hs0
    refine ⟨e, f + (2 * t0) • e, indep_shift h _, par_shift V e f t0, ?_⟩
    rw [mem_line']
    refine ⟨(sA + sΓ) / 2 - t0 ^ 2, ?_⟩
    rw [midpoint_eq_smul_add, invOf_eq_inv, show tΓ = 2 * t0 - tA by linarith]
    module
  · intro C e f h B τ hT A Γ hA hΓ hAΓ hpar
    obtain ⟨hB, hτ0, hTi⟩ := hT
    obtain ⟨s0, t0, rfl, hs, hs0⟩ := hB
    obtain ⟨k, hk⟩ := tan_hyp h hs hs0 hTi
    have hI : Indep (s0 • e + t0 • f) ((1 * t0) • e + s0 • f) :=
      indep_rot h (by
        have : s0 * s0 - t0 * (1 * t0) = 1 := by linear_combination hs
        rw [this]; norm_num)
    rw [one_mul] at hI
    rw [← hyp_rot C e f hs hs0] at hA hΓ
    obtain ⟨σA, τA, rfl, hA1, hA2⟩ := hA
    obtain ⟨σΓ, τΓ, rfl, hΓ1, hΓ2⟩ := hΓ
    obtain ⟨m, hm⟩ := hpar
    have hm2 : (σΓ - σA) • (s0 • e + t0 • f) + (τΓ - τA) • (t0 • e + s0 • f) =
        (0 : ℝ) • (s0 • e + t0 • f) + (m * k) • (t0 • e + s0 • f) := by
      rw [show (σΓ - σA) • (s0 • e + t0 • f) + (τΓ - τA) • (t0 • e + s0 • f) =
        C + σΓ • (s0 • e + t0 • f) + τΓ • (t0 • e + s0 • f) -
          (C + σA • (s0 • e + t0 • f) + τA • (t0 • e + s0 • f)) by module, hm, hk]
      module
    have hσ : σΓ = σA := by linarith [(coord_unique hI hm2).1]
    refine ⟨C, s0 • e + t0 • f, t0 • e + s0 • f, hI, hyp_rot C e f hs hs0, by rw [add_assoc], ?_⟩
    rw [hyp_chord hI hA1 hA2 hΓ1 hΓ2 hAΓ hσ, mem_line']
    exact ⟨σA - 1, by module⟩
  · intro C e f h B τ hT A Γ hA hΓ hAΓ hpar
    obtain ⟨hB, hτ0, hTi⟩ := hT
    obtain ⟨s0, t0, rfl, hs⟩ := hB
    obtain ⟨k, hk⟩ := tan_ell h hs hTi
    have hI : Indep (s0 • e + t0 • f) (((-1) * t0) • e + s0 • f) :=
      indep_rot h (by
        have : s0 * s0 - t0 * (-1 * t0) = 1 := by linear_combination hs
        rw [this]; norm_num)
    rw [neg_one_mul] at hI
    rw [← ell_rot C e f hs] at hA hΓ
    obtain ⟨σA, τA, rfl, hA1⟩ := hA
    obtain ⟨σΓ, τΓ, rfl, hΓ1⟩ := hΓ
    obtain ⟨m, hm⟩ := hpar
    have hm2 : (σΓ - σA) • (s0 • e + t0 • f) + (τΓ - τA) • ((-t0) • e + s0 • f) =
        (0 : ℝ) • (s0 • e + t0 • f) + (m * k) • ((-t0) • e + s0 • f) := by
      rw [show (σΓ - σA) • (s0 • e + t0 • f) + (τΓ - τA) • ((-t0) • e + s0 • f) =
        C + σΓ • (s0 • e + t0 • f) + τΓ • ((-t0) • e + s0 • f) -
          (C + σA • (s0 • e + t0 • f) + τA • ((-t0) • e + s0 • f)) by module, hm, hk]
      module
    have hσ : σΓ = σA := by linarith [(coord_unique hI hm2).1]
    subst hσ
    refine ⟨C, s0 • e + t0 • f, (-t0) • e + s0 • f, hI, ell_rot C e f hs, by rw [add_assoc], ?_⟩
    have h2 : (τΓ - τA) * (τΓ + τA) = 0 := by linear_combination hΓ1 - hA1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by rw [show τΓ = τA by linarith]) hAΓ
    · rw [mem_line']
      refine ⟨σΓ - 1, ?_⟩
      rw [midpoint_eq_smul_add, invOf_eq_inv, show τΓ = -τA by linarith]
      module


namespace Ha

lemma seg_aux {A B : Pt} {l : ℝ} (hl : l < 0) :
    A + l • (B - A) ∈ line[ℝ, A, B] ∧ A + (1 - l) • (B - A) ∈ line[ℝ, A, B] ∧
      Wbtw ℝ (A + l • (B - A)) A B ∧ Wbtw ℝ A B (A + (1 - l) • (B - A)) ∧
      dist (A + l • (B - A)) A = dist B (A + (1 - l) • (B - A)) := by
  have h1 : (1 - l) ≠ 0 := by linarith
  refine ⟨mem_line2.2 ⟨l, rfl⟩, mem_line2.2 ⟨1 - l, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨-l / (1 - l), ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have : (-l / (1 - l)) • (B - (A + l • (B - A))) + (A + l • (B - A)) =
        A + ((-l / (1 - l)) * (1 - l) + l) • (B - A) := by module
    rw [this, div_mul_cancel₀ _ h1]; simp
  · refine ⟨1 / (1 - l), ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have : (1 / (1 - l)) • (A + (1 - l) • (B - A) - A) + A = A + ((1 / (1 - l)) * (1 - l)) • (B - A) := by
      module
    rw [this, one_div_mul_cancel h1, one_smul]; abel
  · rw [dist_eq_norm, dist_eq_norm, show A + l • (B - A) - A = l • (B - A) by abel,
      show B - (A + (1 - l) • (B - A)) = l • (B - A) by module]

lemma prod_aux (x y a b : ℝ) (h : |a| * |b| = 1) : x * y = |a| * x * (|b| * y) := by
  linear_combination (-(x * y)) * h

end Ha

theorem c20_true : c20 := by
  intro C e f h A B hA hB hAB
  obtain ⟨sA, tA, rfl, hA1, hA2⟩ := hA
  obtain ⟨sB, tB, rfl, hB1, hB2⟩ := hB
  have e1 : (sA + tA) * (sA - tA) = 1 := by linear_combination hA1
  have e2 : (sB + tB) * (sB - tB) = 1 := by linear_combination hB1
  have pA : 0 < sA + tA ∧ 0 < sA - tA := by constructor <;> nlinarith
  have pB : 0 < sB + tB ∧ 0 < sB - tB := by constructor <;> nlinarith
  have hu : sA + tA ≠ sB + tB := by
    intro hu; apply hAB
    have hv : sA - tA = sB - tB := by
      rw [hu] at e1
      exact mul_left_cancel₀ pB.1.ne' (e1.trans e2.symm)
    rw [show sB = sA by linarith, show tB = tA by linarith]
  have hpt : ∀ l : ℝ, C + sA • e + tA • f + l • (C + sB • e + tB • f - (C + sA • e + tA • f)) =
      C + (sA + l * (sB - sA)) • e + (tA + l * (tB - tA)) • f := fun l => by module
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · -- `u` increases from `A` to `B`: the point on the second asymptote comes first
    have hv : sB - tB < sA - tA := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos (sub_pos.2 hlt) pA.2, mul_nonneg pB.1.le (sub_nonneg.2 hc)]
    have hne : (sA + tA) - (sB + tB) ≠ 0 := by linarith
    have hl2 : (sA + tA) / ((sA + tA) - (sB + tB)) * ((sA + tA) - (sB + tB)) = sA + tA :=
      div_mul_cancel₀ _ hne
    have hlneg : (sA + tA) / ((sA + tA) - (sB + tB)) < 0 := div_neg_of_pos_of_neg pA.1 (by linarith)
    set l := (sA + tA) / ((sA + tA) - (sB + tB)) with hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := seg_aux (A := C + sA • e + tA • f) (B := C + sB • e + tB • f) hlneg
    refine ⟨_, _, Or.inr ⟨?_, ?_⟩, h1, h2, h3, h4, h5⟩
    · rw [hpt]; apply on_asym2; linear_combination -hl2
    · rw [hpt]; apply on_asym1
      linear_combination (l * (sB - tB) - (sB - tB)) * e1 - (l * (sA - tA)) * e2 - ((sA - tA) * (sB - tB)) * hl2
  · have hv : sA - tA < sB - tB := by
      by_contra hc; push Not at hc
      nlinarith [mul_pos (sub_pos.2 hgt) pB.2, mul_nonneg pA.1.le (sub_nonneg.2 hc)]
    have hne : (sA - tA) - (sB - tB) ≠ 0 := by linarith
    have hl2 : (sA - tA) / ((sA - tA) - (sB - tB)) * ((sA - tA) - (sB - tB)) = sA - tA :=
      div_mul_cancel₀ _ hne
    have hlneg : (sA - tA) / ((sA - tA) - (sB - tB)) < 0 := div_neg_of_pos_of_neg pA.2 (by linarith)
    set l := (sA - tA) / ((sA - tA) - (sB - tB)) with hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := seg_aux (A := C + sA • e + tA • f) (B := C + sB • e + tB • f) hlneg
    refine ⟨_, _, Or.inl ⟨?_, ?_⟩, h1, h2, h3, h4, h5⟩
    · rw [hpt]; apply on_asym1; linear_combination -hl2
    · rw [hpt]; apply on_asym2
      linear_combination (l * (sB + tB) - (sB + tB)) * e1 - (l * (sA + tA)) * e2 - ((sA + tA) * (sB + tB)) * hl2

theorem c21_true : c21 := by
  intro C e f h P Q E hP hQ hE hmid
  obtain ⟨p, rfl⟩ := mem_asym1.1 hP
  obtain ⟨q, rfl⟩ := mem_asym2.1 hQ
  have hE' : E = C + ((p + q) / 2) • e + ((p - q) / 2) • f := by
    rw [hmid, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hE2 := hE
  rw [hE', mem_hyp h] at hE2
  obtain ⟨h1, h2⟩ := hE2
  have hpq : p * q = 1 := by linear_combination h1
  have hline : ∀ r : ℝ, C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f))) =
      C + (p + r * (q - p)) • e + (p - r * (q + p)) • f := fun r => by module
  have hval : ∀ r : ℝ, (p + r * (q - p)) ^ 2 - (p - r * (q + p)) ^ 2 = 4 * r * (1 - r) := by
    intro r; linear_combination (4 * r * (1 - r)) * hpq
  refine ⟨⟨hE, ?_, ?_⟩, ?_⟩
  · intro h0
    have := coord_unique h (show (q - p) • e + (-q - p) • f = (0 : ℝ) • e + (0 : ℝ) • f by
      rw [show (q - p) • e + (-q - p) • f = C + q • (e - f) - (C + p • (e + f)) by module, h0]; simp)
    nlinarith [this.1, this.2]
  · intro l hl
    have : E + l • (C + q • (e - f) - (C + p • (e + f))) =
        C + p • (e + f) + (1 / 2 + l) • (C + q • (e - f) - (C + p • (e + f))) := by rw [hE']; module
    rw [this, hline, mem_hypIn h, hval] at hl
    nlinarith [sq_nonneg l, hl.1]
  · intro X hX hXK
    obtain ⟨r, rfl⟩ := mem_line2.1 hX
    rw [hline, mem_hyp h, hval] at hXK
    have hr : r = 1 / 2 := by nlinarith [sq_nonneg (2 * r - 1), hXK.1]
    rw [hr, hE']; module

theorem c22_true : c22 := by
  intro C e f h P Q A hP hQ hPQ hA hAK C' e' f' h' hK hpar
  obtain ⟨hCC, s0, t0, ε, he', hε, hf'⟩ := rigid h h' hK
  have hv : s0 ^ 2 - t0 ^ 2 = 1 := by
    have := (mem_hyp h' C' 1 0).2 ⟨by norm_num, one_pos⟩
    rw [hK, hCC, one_smul, zero_smul, add_zero, he', ← add_assoc, mem_hyp h] at this
    exact this.1
  obtain ⟨p, rfl⟩ := mem_asym1.1 hP
  obtain ⟨q, rfl⟩ := mem_asym2.1 hQ
  obtain ⟨r, rfl⟩ := mem_line2.1 hA
  obtain ⟨k, hk⟩ := hpar
  have c := coord_unique h (show (q - p) • e + (-q - p) • f = (k * ε * t0) • e + (k * ε * s0) • f by
    rw [show (q - p) • e + (-q - p) • f = C + q • (e - f) - (C + p • (e + f)) by module, hk, hf']; module)
  have h4 : 4 * p * q = (k * ε) ^ 2 := by
    have e1 : q - p = k * ε * t0 := c.1
    have e2 : q + p = -(k * ε * s0) := by linarith [c.2]
    rw [show 4 * p * q = (q + p) ^ 2 - (q - p) ^ 2 by ring, e1, e2]
    linear_combination (k * ε) ^ 2 * hv
  have hA' : C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f))) =
      C + (p + r * (q - p)) • e + (p - r * (q + p)) • f := by module
  rw [hA', mem_hyp h] at hAK
  have hr : 4 * p * q * (r * (1 - r)) = 1 := by linear_combination hAK.1
  rw [h4] at hr
  have hkr : k ^ 2 * (r * (1 - r)) = 1 := by linear_combination hr - (k ^ 2 * (r * (1 - r))) * hε
  have hpos : 0 < r * (1 - r) := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sq_nonneg k) (neg_nonneg.2 hc)]
  have habs : |-r| * |r - 1| = r * (1 - r) := by
    rw [← abs_mul, show -r * (r - 1) = r * (1 - r) by ring, abs_of_pos hpos]
  rw [fig_quarter (ne_left h'), dist_eq_norm, dist_eq_norm,
    show C + p • (e + f) - (C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f)))) =
      (-r) • (C + q • (e - f) - (C + p • (e + f))) by module,
    show C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f))) - (C + q • (e - f)) =
      (r - 1) • (C + q • (e - f) - (C + p • (e + f))) by module,
    hk]
  simp only [norm_smul, Real.norm_eq_abs]
  rw [show |-r| * (|k| * ‖f'‖) * (|r - 1| * (|k| * ‖f'‖)) = (|-r| * |r - 1|) * |k| ^ 2 * ‖f'‖ ^ 2 by ring,
    habs, sq_abs]
  linear_combination ‖f'‖ ^ 2 * hkr

theorem c23_true : c23 := by
  intro C e f h P Q ⟨p, hp, hP⟩ ⟨q, hq, hQ⟩
  subst hP hQ
  have hpq : p * q < 0 := mul_neg_of_pos_of_neg hp hq
  have hline : ∀ r : ℝ, C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f))) =
      C + (p + r * (q - p)) • e + (p - r * (q + p)) • f := fun r => by module
  have memiff : ∀ r : ℝ, C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f))) ∈ Hyp C e f ↔
      4 * p * q * (r * (1 - r)) = 1 ∧ 0 < p * (1 - r) + r * q := by
    intro r
    rw [hline, mem_hyp h]
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linear_combination a, by linarith⟩
    · rintro ⟨a, b⟩; exact ⟨by linear_combination a, by linarith⟩
  -- every solution has `r < 0`
  have neg_of : ∀ r : ℝ, 4 * p * q * (r * (1 - r)) = 1 → 0 < p * (1 - r) + r * q → r < 0 := by
    intro r h1 h2
    by_contra hr; push Not at hr
    have hrq : r * q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hq.le
    have h3 : 0 < 1 - r := by nlinarith
    have h4 : 0 ≤ r * (1 - r) := mul_nonneg hr h3.le
    nlinarith
  have hd : 1 < 1 - 1 / (p * q) := by
    have : 1 / (p * q) < 0 := by rw [one_div]; exact inv_lt_zero.mpr hpq
    linarith
  have hq0 : q ≠ 0 := hq.ne
  have hp0 : p ≠ 0 := hp.ne'
  have hsq : √(1 - 1 / (p * q)) ^ 2 = 1 - 1 / (p * q) := Real.sq_sqrt (by linarith)
  have hsq1 : 1 < √(1 - 1 / (p * q)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]; exact hd
  have hr0 : (1 - √(1 - 1 / (p * q))) / 2 < 0 := by linarith
  have hr0eq : 4 * p * q * ((1 - √(1 - 1 / (p * q))) / 2 * (1 - (1 - √(1 - 1 / (p * q))) / 2)) = 1 := by
    rw [show (1 - √(1 - 1 / (p * q))) / 2 * (1 - (1 - √(1 - 1 / (p * q))) / 2) =
      (1 - √(1 - 1 / (p * q)) ^ 2) / 4 by ring, hsq]
    field_simp; ring
  have hpq0 : 4 * p * q ≠ 0 := by nlinarith
  constructor
  · refine ⟨_, ⟨mem_line2.2 ⟨(1 - √(1 - 1 / (p * q))) / 2, rfl⟩, (memiff _).2 ⟨hr0eq, ?_⟩⟩, ?_⟩
    · nlinarith [mul_pos_of_neg_of_neg hr0 hq]
    · rintro A ⟨hA1, hA2⟩
      obtain ⟨r, rfl⟩ := mem_line2.1 hA1
      obtain ⟨h1, h2⟩ := (memiff r).1 hA2
      have hrn := neg_of r h1 h2
      have heq : r * (1 - r) = (1 - √(1 - 1 / (p * q))) / 2 * (1 - (1 - √(1 - 1 / (p * q))) / 2) :=
        mul_left_cancel₀ hpq0 (h1.trans hr0eq.symm)
      have : (r - (1 - √(1 - 1 / (p * q))) / 2) * (1 - r - (1 - √(1 - 1 / (p * q))) / 2) = 0 := by
        linear_combination heq
      have := (mul_eq_zero.mp this).resolve_right (by linarith)
      rw [show r = (1 - √(1 - 1 / (p * q))) / 2 by linarith]
  · intro A hA1 hA2 C' e' f' h' hK hpar
    obtain ⟨hCC, s0, t0, ε, he', hε, hf'⟩ := rigid h h' hK
    have hv : s0 ^ 2 - t0 ^ 2 = 1 := by
      have := (mem_hyp h' C' 1 0).2 ⟨by norm_num, one_pos⟩
      rw [hK, hCC, one_smul, zero_smul, add_zero, he', ← add_assoc, mem_hyp h] at this
      exact this.1
    obtain ⟨r, rfl⟩ := mem_line2.1 hA1
    obtain ⟨h1, -⟩ := (memiff r).1 hA2
    obtain ⟨k, hk⟩ := hpar
    have c := coord_unique h (show (q - p) • e + (-q - p) • f = (k * s0) • e + (k * t0) • f by
      rw [show (q - p) • e + (-q - p) • f = C + q • (e - f) - (C + p • (e + f)) by module, hk, he']; module)
    have hk2 : k ^ 2 = -(4 * p * q) := by
      have e1 : q - p = k * s0 := c.1
      have e2 : q + p = -(k * t0) := by linarith [c.2]
      rw [show -(4 * p * q) = (q - p) ^ 2 - (q + p) ^ 2 by ring, e1, e2]
      linear_combination -(k ^ 2) * hv
    have hneg : r * (1 - r) < 0 := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 4 * p * q ≤ 0 by nlinarith) hc]
    have habs : |-r| * |r - 1| = -(r * (1 - r)) := by
      rw [← abs_mul, show -r * (r - 1) = r * (1 - r) by ring, abs_of_neg hneg]
    rw [dist_eq_norm, dist_eq_norm,
      show C + p • (e + f) - (C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f)))) =
        (-r) • (C + q • (e - f) - (C + p • (e + f))) by module,
      show C + p • (e + f) + r • (C + q • (e - f) - (C + p • (e + f))) - (C + q • (e - f)) =
        (r - 1) • (C + q • (e - f) - (C + p • (e + f))) by module,
      hk]
    simp only [norm_smul, Real.norm_eq_abs]
    rw [show |-r| * (|k| * ‖e'‖) * (|r - 1| * (|k| * ‖e'‖)) = (|-r| * |r - 1|) * |k| ^ 2 * ‖e'‖ ^ 2 by ring,
      habs, sq_abs, hk2]
    linear_combination ‖e'‖ ^ 2 * h1

theorem c24_true : c24 := by
  intro C e f h D H E Z Θ K hD hH hE hZ hΘ hK hk1 hk2
  obtain ⟨sD, tD, rfl, hD1, -⟩ := hD
  obtain ⟨sH, tH, rfl, hH1, -⟩ := hH
  obtain ⟨a, rfl⟩ := mem_asym1.1 hE
  obtain ⟨b, rfl⟩ := mem_asym1.1 hΘ
  obtain ⟨c, rfl⟩ := mem_asym2.1 hZ
  obtain ⟨d, rfl⟩ := mem_asym2.1 hK
  obtain ⟨k, hk⟩ := hk1
  obtain ⟨k', hk'⟩ := hk2
  have c1 := coord_unique h (show (sH - b) • e + (tH - b) • f = (k * (sD - a)) • e + (k * (tD - a)) • f by
    rw [show (sH - b) • e + (tH - b) • f = C + sH • e + tH • f - (C + b • (e + f)) by module, hk]; module)
  have c2 := coord_unique h (show (sH - d) • e + (tH + d) • f = (k' * (sD - c)) • e + (k' * (tD + c)) • f by
    rw [show (sH - d) • e + (tH + d) • f = C + sH • e + tH • f - (C + d • (e - f)) by module, hk']; module)
  have e3 : sH - tH = k * (sD - tD) := by linear_combination c1.1 - c1.2
  have e4 : sH + tH = k' * (sD + tD) := by linear_combination c2.1 + c2.2
  have hkk : k * k' = 1 := by
    have : (sH - tH) * (sH + tH) = k * k' * (sD ^ 2 - tD ^ 2) := by rw [e3, e4]; ring
    rw [hD1] at this
    linear_combination hH1 - this
  have habs : |k| * |k'| = 1 := by rw [← abs_mul, hkk, abs_one]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, hk, hk', norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact prod_aux _ _ _ _ habs

theorem c25_true : c25 := by
  intro C e f h X hX
  obtain ⟨s, t, rfl, ht, h1⟩ := hX
  obtain ⟨ht1, ht2⟩ := abs_lt.mp ht
  have hu : 0 < s + t := by linarith
  have hv : 0 < s - t := by linarith
  constructor
  · refine ⟨C + s • e + t • f + ((1 / (s - t) - (s + t)) / 2) • (e + f), ⟨?_, _, rfl⟩, ?_⟩
    · rw [show C + s • e + t • f + ((1 / (s - t) - (s + t)) / 2) • (e + f) =
        C + (s + (1 / (s - t) - (s + t)) / 2) • e + (t + (1 / (s - t) - (s + t)) / 2) • f by module,
        mem_hyp h]
      constructor
      · field_simp; ring
      · have : 0 < 1 / (s - t) := by positivity
        linarith
    · rintro Y ⟨hY, l, rfl⟩
      rw [show C + s • e + t • f + l • (e + f) = C + (s + l) • e + (t + l) • f by module, mem_hyp h] at hY
      have e1 : (s + t + 2 * l) * (s - t) = 1 := by linear_combination hY.1
      have e2 : s + t + 2 * l = 1 / (s - t) := by rw [eq_div_iff hv.ne']; exact e1
      rw [show l = (1 / (s - t) - (s + t)) / 2 by linarith]
  · refine ⟨C + s • e + t • f + ((1 / (s + t) - (s - t)) / 2) • (e - f), ⟨?_, _, rfl⟩, ?_⟩
    · rw [show C + s • e + t • f + ((1 / (s + t) - (s - t)) / 2) • (e - f) =
        C + (s + (1 / (s + t) - (s - t)) / 2) • e + (t - (1 / (s + t) - (s - t)) / 2) • f by module,
        mem_hyp h]
      constructor
      · field_simp; ring
      · have : 0 < 1 / (s + t) := by positivity
        linarith
    · rintro Y ⟨hY, l, rfl⟩
      rw [show C + s • e + t • f + l • (e - f) = C + (s + l) • e + (t - l) • f by module, mem_hyp h] at hY
      have e1 : (s - t + 2 * l) * (s + t) = 1 := by linear_combination hY.1
      have e2 : s - t + 2 * l = 1 / (s + t) := by rw [eq_div_iff hu.ne']; exact e1
      rw [show l = (1 / (s + t) - (s - t)) / 2 by linarith]


namespace Ha

lemma inner3 (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three, dotProduct]; ring

lemma dist3_sq (x y : E3) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

lemma norm2_sq (x : Pt) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]; simp

lemma inner2 (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]; ring

end Ha

namespace Ha

/-- A right cone whose section by the plane is the parabola with vertex `A`, axis `u`, parameter `p`. -/
lemma par_cone (A u : Pt) (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (p : ℝ) (hp : 0 < p) :
    ∃ (Ap O m : E3) (r : ℝ), IsCone Ap O m r ∧
      lift ⁻¹' nappe Ap O m r = sym A u !₂[-u 1, u 0] (fun x y => y ^ 2 = p * x) := by
  refine ⟨!₂[A 0, A 1, p / 2], !₂[A 0 + u 0, A 1 + u 1, p / 2 - 1], !₂[u 0, u 1, -1], √2,
    ⟨by positivity, ?_, ?_⟩, ?_⟩
  · intro h0; have := congrArg (fun v : E3 => v 2) h0; simp at this
  · rw [inner3]; simp; nlinarith
  ext P
  simp only [Set.mem_preimage, nappe, circ3, sym, Set.mem_setOf_eq, lift]
  constructor
  · rintro ⟨Y, ⟨hY1, hY2⟩, l, hl, hP⟩
    have hP0 := congrArg (fun v : E3 => v 0) hP
    have hP1 := congrArg (fun v : E3 => v 1) hP
    have hP2 := congrArg (fun v : E3 => v 2) hP
    simp at hP0 hP1 hP2
    rw [inner3] at hY2; simp at hY2
    have hY1' := dist3_sq Y !₂[A 0 + u 0, A 1 + u 1, p / 2 - 1]
    rw [hY1, Real.sq_sqrt (by norm_num)] at hY1'
    simp at hY1'
    refine ⟨(P 0 - A 0) * u 0 + (P 1 - A 1) * u 1, -((P 0 - A 0) * u 1) + (P 1 - A 1) * u 0, ?_, ?_⟩
    · ext i; fin_cases i
      · simp; linear_combination (-(P 0 - A 0)) * hu
      · simp; linear_combination (-(P 1 - A 1)) * hu
    · have hDa : (P 0 - A 0) * u 0 + (P 1 - A 1) * u 1 + p / 2 = 2 * l := by
        rw [hP0, hP1]; linear_combination l * hY2 - hP2 + l * hu
      have hDD : (P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2 + p ^ 2 / 4 = 4 * l ^ 2 := by
        rw [hP0, hP1]
        linear_combination (-l ^ 2) * hY1' + 2 * l ^ 2 * hY2 + l ^ 2 * hu - (p / 2 - l * (Y 2 - p / 2)) * hP2
      have hxy : ((P 0 - A 0) * u 0 + (P 1 - A 1) * u 1) ^ 2 + (-((P 0 - A 0) * u 1) + (P 1 - A 1) * u 0) ^ 2 =
          (P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2 := by
        linear_combination ((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2) * hu
      linear_combination hxy + hDD - ((P 0 - A 0) * u 0 + (P 1 - A 1) * u 1 + p / 2 + 2 * l) * hDa
  · rintro ⟨x, y, rfl, hxy⟩
    have hx : 0 ≤ x := by
      have : 0 ≤ p * x := by rw [← hxy]; positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hp
    have hl : 0 < (x + p / 2) / 2 := by positivity
    refine ⟨!₂[A 0, A 1, p / 2] + ((x + p / 2) / 2)⁻¹ •
      (!₂[(A + x • u + y • !₂[-u 1, u 0]) 0, (A + x • u + y • !₂[-u 1, u 0]) 1, 0] - !₂[A 0, A 1, p / 2]),
      ⟨?_, ?_⟩, (x + p / 2) / 2, hl.le, ?_⟩
    · rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), dist3_sq, Real.sq_sqrt (by norm_num)]
      simp
      field_simp
      linear_combination (16 * y ^ 2 - 4 * x * p + p ^ 2 + 4 * x ^ 2) * hu + 16 * hxy
    · rw [inner3]; simp; field_simp; linear_combination (2 * x - p) * hu
    · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, add_sub_cancel]

lemma unit_sq {A B : Pt} (hAB : A ≠ B) : (unitv (B - A)) 0 ^ 2 + (unitv (B - A)) 1 ^ 2 = 1 := by
  rw [← norm2_sq, unitv, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)), one_pow]

end Ha

theorem c04_true : c04 := by
  intro A B hAB p hp
  have hu := unit_sq hAB
  obtain ⟨Ap, O, m, r, hc, hset⟩ := par_cone A (unitv (B - A)) hu p hp
  refine ⟨Ap, O, m, r, hc, !₂[-(unitv (B - A)) 1, (unitv (B - A)) 0], ?_, ?_, hset⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm2_sq]; simp; linarith
  · rw [inner2]; simp; ring

theorem c05_true : c05 := by
  intro A B hAB p hp θ hθ0 hθπ hθ2
  have hu := unit_sq hAB
  set u := unitv (B - A) with hudef
  set J : Pt := !₂[-u 1, u 0] with hJ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  set c := Real.cos θ
  set sn := Real.sin θ
  obtain ⟨Ap, O, m, r, hcone, hset⟩ := par_cone (A - (p * c ^ 2 / 4) • u - (p * sn * c / 2) • J) u hu
    (p * sn ^ 2) (by positivity)
  have huJ : inner ℝ u J = 0 := by rw [inner2]; simp [hJ]; ring
  have huu : inner ℝ u u = 1 := by rw [inner2]; linear_combination hu
  refine ⟨Ap, O, m, r, hcone, c • u + sn • J, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm2_sq]; simp [hJ]; linear_combination (c ^ 2 + sn ^ 2) * hu + hsc
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, huJ, huu]; ring
  rw [hset]
  ext X
  constructor
  · rintro ⟨x', y', rfl, h'⟩
    refine ⟨x' - p * c ^ 2 / 4 - c * ((y' - p * sn * c / 2) / sn), (y' - p * sn * c / 2) / sn, ?_, ?_⟩
    · have hy : sn * ((y' - p * sn * c / 2) / sn) = y' - p * sn * c / 2 := by field_simp
      have : A + (x' - p * c ^ 2 / 4 - c * ((y' - p * sn * c / 2) / sn)) • u +
          ((y' - p * sn * c / 2) / sn) • (c • u + sn • J) =
          A + (x' - p * c ^ 2 / 4) • u + (sn * ((y' - p * sn * c / 2) / sn)) • J := by module
      rw [this, hy]; module
    · have hsn : sn ≠ 0 := hs.ne'
      field_simp
      linear_combination (16 : ℝ) * h'
  · rintro ⟨x, y, rfl, h⟩
    refine ⟨x + c * y + p * c ^ 2 / 4, sn * y + p * sn * c / 2, by module, ?_⟩
    linear_combination sn ^ 2 * h

end OldestOpen.Listed.r3u19
