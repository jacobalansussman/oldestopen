import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u13, independent statements (Archimedes, *On Conoids and Spheroids* 11–32; *On Spirals*, preface – 7)

Conventions (beyond rules R1–R18).
* Plane `Pt` of `OldestOpen.Euclid.Basic`; space `E3 := EuclideanSpace ℝ (Fin 3)`, volume `vol` = Lebesgue
  measure; area of a curved surface `ar2 S := π/4 · μH[2] S` (Mathlib's Hausdorff measure is unnormalised);
  length of a plane curve is `μH[1]`.
* The figures (Conoids pref.), in any position, with axial coordinate `ax O u x = ⟪x - O, u⟫` and squared
  distance from the axis `rad2 O u x` (`u` a unit vector along the axis):
  - right-angled conoid (paraboloid), vertex `O`: solid `rad2 ≤ p · ax`, surface `rad2 = p · ax`;
  - obtuse-angled conoid (one sheet of a hyperboloid of revolution), `O` the vertex of the enveloping cone,
    `a = ` distance from `O` to the vertex of the conoid: solid `a ≤ ax ∧ rad2 ≤ k (ax² - a²)`, surface with `=`;
    the sides of the enveloping cone are the rays from `O` with `ax > 0`, `rad2 = k ax²`;
  - spheroid, centre `O`, semi-axis `a` along the axis and `b` across, `a ≠ b`: solid `ax²/a² + rad2/b² ≤ 1`;
    prolate (`παράμακες`) when `a > b`, oblate (`ἐπιπλατύ`) when `a < b`.
* A segment cut off by the plane `⟪x, n⟫ = c` is `cutLE K n c` (side `⟪x,n⟫ ≤ c`), its vertex `W` the point where
  the parallel tangent plane touches (`IsLow K n W`), its base `sec K n c`; its axis (pref.) is `W M` with
  `⟪M, n⟫ = c` and `M` on the parallel to the axis through `W` (paraboloid), on the line `O W` (hyperboloid;
  the "line adjacent to the axis" is `O W`), on the line joining the two vertices `W W'` (spheroid).
  "The cone (or cone segment) with the same base and axis / equal height" is `coneOver W (sec K n c)`.
  A conoid segment is proper when it is bounded and `⟪W, n⟫ < c`. "Perpendicular to the axis": `n` is a multiple
  of `u`; "oblique": it is not.
* An ellipse with greater (resp. lesser) diameter `A B`: the curve with centre the midpoint of `AB`, one axis
  `AB` and the other semi-axis `β < |AB|/2` (resp. `β > |AB|/2`); an ellipse (`ὀξυγωνίου κώνου τομά`) is not a
  circle. "Section" of a figure by a plane = its intersection with the surface, except in Conoids 11/c01, where
  "within the section of the figure" means in the solid and not on its surface.
* "The plane through the axis perpendicular to the cutting plane" (normal `n`, not along `u`) is
  `O + span{u, n}`. In c09/c10 "the plane through the contact and the axis" is any plane containing both
  (unique unless the contact lies on the axis).
* Touching: a plane touches a solid when it meets it and leaves it on one side (`TanPlane`); a line in an axial
  plane touches the section when it meets the solid only at the contact. "Falls inside" for a line from a
  surface point: its points near the start are strictly inside; "outside": no point (other than the start)
  is in the solid. Similar figures: images under a similarity of space.
* c16/c17: the inscribed and circumscribed figures are finite unions of right circular cylinders with axes along
  the figure's axis (c16), or of frusta of circular cylinders between planes parallel to the base (c17), all of
  one height. A spheroid segment "not more than half" lies on the side of its plane away from the centre (or the
  plane is through the centre).
* Spirals preface (problems of *Sphere and Cylinder*): `Constructible` exists only in the plane, and the solid
  problems need two mean proportionals or a solid-locus construction, so they are stated as existence of the
  required plane / sphere / segment (R6, mechanical). c30 (four times the great circle) is constructible: the plane
  area is the circle on radius `2r`, built from two points at distance `r`. A sphere segment is
  `cutLE (closedBall O r) n c` with `‖n‖ = 1`, `|c - ⟪O,n⟫| < r`; its surface is the cap of the sphere on that
  side. c34 (`ὁμοιῶσαι`, as in *Sphere and Cylinder* II.5): a segment similar to the second and equal to the first.
* Spirals 5–7 use a verging (neusis) in Archimedes' proofs: stated as existence of the line (R6). In 5 "the given
  arc" is an arbitrary positive length `ℓ`; the arc between the contact `A` and the drawn line `KX` is
  `r · ∠AKX`. In 6/7 `B` is the end of the chord to which the joining line is drawn (either end, as `A, B` are
  arbitrary). Uniform motion along a line (Spirals 1–2): the position `f t` on the line, `f t - f s = v (t - s)`,
  `v > 0`.
-/

namespace OldestOpen.Listed.r3u13.Blind

noncomputable section

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory RealInnerProductSpace

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume. -/
def vol (S : Set E3) : ℝ := (volume S).toReal

/-- Area of a (plane or curved) surface in space. -/
def ar2 (S : Set E3) : ℝ := π / 4 * (Measure.hausdorffMeasure 2 S).toReal

section general
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Axial coordinate. -/
def ax (O u x : V) : ℝ := ⟪x - O, u⟫

/-- Squared distance from the axis through `O` in direction `u` (unit). -/
def rad2 (O u x : V) : ℝ := ‖x - O‖ ^ 2 - ⟪x - O, u⟫ ^ 2

end general

/-- Circle (curve) in space: centre `C`, radius `r`, plane normal `n`. -/
def circle3 (C n : E3) (r : ℝ) : Set E3 := {x | ⟪x - C, n⟫ = 0 ∧ dist x C = r}

/-- Disk in space. -/
def disk (C n : E3) (r : ℝ) : Set E3 := {x | ⟪x - C, n⟫ = 0 ∧ dist x C ≤ r}

/-- The cone (or cone segment) with apex `V` and base `B`. -/
def coneOver (V : E3) (B : Set E3) : Set E3 :=
  {x | ∃ b ∈ B, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = V + t • (b - V)}

/-- Right circular cone. -/
def rcone (V C : E3) (r : ℝ) : Set E3 := coneOver V (disk C (C - V) r)

/-- Right circular cylinder: base centre `C`, axis vector `v`, radius `r`. -/
def rcyl (C v : E3) (r : ℝ) : Set E3 := {x | ∃ y ∈ disk C v r, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = y + t • v}

/-- Infinite circular cylinder through the disk `(C, ν, r)` with generators along `v`. -/
def cylSolid (C ν : E3) (r : ℝ) (v : E3) : Set E3 := {x | ∃ y ∈ disk C ν r, ∃ t : ℝ, x = y + t • v}

/-- Frustum (`τόμος`) of a cylinder between the planes `⟪x,m⟫ = c` and `⟪x,m⟫ = c + h`. -/
def tomos (C ν : E3) (r : ℝ) (v m : E3) (c h : ℝ) : Set E3 :=
  {x | x ∈ cylSolid C ν r v ∧ c ≤ ⟪x, m⟫ ∧ ⟪x, m⟫ ≤ c + h}

/-- Elliptic curve in space. -/
def ellCurve (O u w : E3) (a b : ℝ) : Set E3 :=
  {x | ∃ s y : ℝ, x = O + s • u + y • w ∧ s ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1}

/-- A circle or an ellipse. -/
def IsEllCurve (S : Set E3) : Prop :=
  ∃ O u w : E3, ∃ a b : ℝ, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧ 0 < a ∧ 0 < b ∧ S = ellCurve O u w a b

/-- An ellipse (not a circle). -/
def IsEllipse (S : Set E3) : Prop :=
  ∃ O u w : E3, ∃ a b : ℝ, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧ 0 < b ∧ b < a ∧ S = ellCurve O u w a b

/-- `S` is an ellipse with one diameter `AB` and the other semi-diameter `β`. -/
def EllAxis (S : Set E3) (A B : E3) (β : ℝ) : Prop :=
  A ≠ B ∧ 0 < β ∧ ∃ w : E3, ‖w‖ = 1 ∧ ⟪B - A, w⟫ = 0 ∧
    S = ellCurve (midpoint ℝ A B) (‖B - A‖⁻¹ • (B - A)) w (dist A B / 2) β

/-- Spheroid. -/
def spheroid (O u : E3) (a b : ℝ) : Set E3 := {x | ax O u x ^ 2 / a ^ 2 + rad2 O u x / b ^ 2 ≤ 1}
/-- Surface of a spheroid. -/
def spSurf (O u : E3) (a b : ℝ) : Set E3 := {x | ax O u x ^ 2 / a ^ 2 + rad2 O u x / b ^ 2 = 1}
/-- Strict inside of a spheroid. -/
def spIn (O u : E3) (a b : ℝ) : Set E3 := {x | ax O u x ^ 2 / a ^ 2 + rad2 O u x / b ^ 2 < 1}

/-- Right-angled conoid. -/
def paraboloid (V u : E3) (p : ℝ) : Set E3 := {x | rad2 V u x ≤ p * ax V u x}
/-- Its surface. -/
def parSurf (V u : E3) (p : ℝ) : Set E3 := {x | rad2 V u x = p * ax V u x}

/-- Obtuse-angled conoid. -/
def hyperboloid (O u : E3) (a k : ℝ) : Set E3 :=
  {x | a ≤ ax O u x ∧ rad2 O u x ≤ k * (ax O u x ^ 2 - a ^ 2)}
/-- Its surface. -/
def hypSurf (O u : E3) (a k : ℝ) : Set E3 :=
  {x | a ≤ ax O u x ∧ rad2 O u x = k * (ax O u x ^ 2 - a ^ 2)}

/-- Spheroid data. -/
def SpheroidData (u : E3) (a b : ℝ) : Prop := ‖u‖ = 1 ∧ 0 < a ∧ 0 < b ∧ a ≠ b

/-- A conoid `K` with surface `Sf` and axis through `O` along `u`. -/
def Conoid (K Sf : Set E3) (O u : E3) : Prop :=
  ‖u‖ = 1 ∧ ((∃ p : ℝ, 0 < p ∧ K = paraboloid O u p ∧ Sf = parSurf O u p) ∨
    (∃ a k : ℝ, 0 < a ∧ 0 < k ∧ K = hyperboloid O u a k ∧ Sf = hypSurf O u a k))

/-- A spheroid `K` with surface `Sf`. -/
def Spheroid (K Sf : Set E3) (O u : E3) : Prop :=
  ∃ a b : ℝ, SpheroidData u a b ∧ K = spheroid O u a b ∧ Sf = spSurf O u a b

/-- Any of the figures. -/
def Fig (K Sf : Set E3) (O u : E3) : Prop := Conoid K Sf O u ∨ Spheroid K Sf O u

/-- Part of `K` on the side `⟪x, n⟫ ≤ c`. -/
def cutLE (K : Set E3) (n : E3) (c : ℝ) : Set E3 := {x | x ∈ K ∧ ⟪x, n⟫ ≤ c}
/-- Plane section of `K`. -/
def sec (K : Set E3) (n : E3) (c : ℝ) : Set E3 := {x | x ∈ K ∧ ⟪x, n⟫ = c}
/-- Lowest point in direction `n` (vertex of the segment). -/
def IsLow (K : Set E3) (n W : E3) : Prop := W ∈ K ∧ ∀ x ∈ K, ⟪W, n⟫ ≤ ⟪x, n⟫
/-- Plane through `P` normal to `n`. -/
def plane (P n : E3) : Set E3 := {x | ⟪x - P, n⟫ = 0}
/-- Plane through `O` spanned by `u` and `n`. -/
def axPlane (O u n : E3) : Set E3 := {x | ∃ s t : ℝ, x = O + s • u + t • n}
/-- Foot of the perpendicular from `X` on the plane through `P` normal to `n`. -/
def foot (P n X : E3) : E3 := X - (⟪X - P, n⟫ / ‖n‖ ^ 2) • n
/-- `n` is along `u`. -/
def Along (n u : E3) : Prop := ∃ t : ℝ, n = t • u
/-- Tangent plane through `P` normal to `n`. -/
def TanPlane (K : Set E3) (P n : E3) : Prop :=
  n ≠ 0 ∧ (∃ x ∈ K, ⟪x - P, n⟫ = 0) ∧ ((∀ x ∈ K, 0 ≤ ⟪x - P, n⟫) ∨ (∀ x ∈ K, ⟪x - P, n⟫ ≤ 0))
/-- Similar sets. -/
def Similar (S T : Set E3) : Prop :=
  ∃ (f : E3 → E3) (l : ℝ), 0 < l ∧ (∀ x y, dist (f x) (f y) = l * dist x y) ∧ f '' S = T
/-- At least two points. -/
def TwoPts (S : Set E3) : Prop := ∃ x ∈ S, ∃ y ∈ S, x ≠ y

/-! ## On Conoids and Spheroids -/

/-- `archimedes-on-conoids-and-spheroids-11d`, the independent statement. -/
def c01 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Fig K Sf O u → ∀ m : E3, m ≠ 0 → ⟪m, u⟫ = 0 →
    ∀ X ∈ Sf, ⟪X - O, m⟫ ≠ 0 → foot O m X ∈ K ∧ foot O m X ∉ Sf

/-- `archimedes-on-conoids-and-spheroids-12`, the independent statement. -/
def c02 : Prop :=
  ∀ (V u : E3) (p : ℝ), ‖u‖ = 1 → 0 < p → ∀ P n : E3, ⟪n, u⟫ ≠ 0 → ¬ Along n u →
    TwoPts (plane P n ∩ parSurf V u p) →
    ∃ A B : E3, A ∈ plane P n ∩ parSurf V u p ∩ axPlane V u n ∧ B ∈ plane P n ∩ parSurf V u p ∩ axPlane V u n ∧
      EllAxis (plane P n ∩ parSurf V u p) A B (Real.sqrt (rad2 A u B) / 2) ∧
      Real.sqrt (rad2 A u B) / 2 < dist A B / 2

/-- `archimedes-on-conoids-and-spheroids-13`, the independent statement. -/
def c03 : Prop :=
  ∀ (O u : E3) (a k : ℝ), ‖u‖ = 1 → 0 < a → 0 < k → ∀ P n : E3, n ≠ 0 → ¬ Along n u →
    (∀ d : E3, 0 < ax O u (O + d) → rad2 O u (O + d) = k * ax O u (O + d) ^ 2 →
      ∃ t : ℝ, 0 < t ∧ O + t • d ∈ plane P n) →
    TwoPts (plane P n ∩ hypSurf O u a k) →
    ∃ (A B : E3) (β : ℝ), A ∈ plane P n ∩ hypSurf O u a k ∩ axPlane O u n ∧
      B ∈ plane P n ∩ hypSurf O u a k ∩ axPlane O u n ∧
      EllAxis (plane P n ∩ hypSurf O u a k) A B β ∧ β < dist A B / 2

/-- `archimedes-on-conoids-and-spheroids-14a`, the independent statement. -/
def c04 : Prop :=
  ∀ (O u : E3) (a b : ℝ), SpheroidData u a b → b < a → ∀ P n : E3, n ≠ 0 → ¬ Along n u →
    TwoPts (plane P n ∩ spSurf O u a b) →
    ∃ (A B : E3) (β : ℝ), A ∈ plane P n ∩ spSurf O u a b ∩ axPlane O u n ∧
      B ∈ plane P n ∩ spSurf O u a b ∩ axPlane O u n ∧
      EllAxis (plane P n ∩ spSurf O u a b) A B β ∧ β < dist A B / 2

/-- `archimedes-on-conoids-and-spheroids-14b`, the independent statement. -/
def c05 : Prop :=
  ∀ (O u : E3) (a b : ℝ), SpheroidData u a b → a < b → ∀ P n : E3, n ≠ 0 → ¬ Along n u →
    TwoPts (plane P n ∩ spSurf O u a b) →
    ∃ (A B : E3) (β : ℝ), A ∈ plane P n ∩ spSurf O u a b ∩ axPlane O u n ∧
      B ∈ plane P n ∩ spSurf O u a b ∩ axPlane O u n ∧
      EllAxis (plane P n ∩ spSurf O u a b) A B β ∧ dist A B / 2 < β

/-- `archimedes-on-conoids-and-spheroids-14c`, the independent statement. -/
def c06 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Fig K Sf O u → ∀ P₁ P₂ n : E3, n ≠ 0 → ⟪P₂ - P₁, n⟫ ≠ 0 →
    IsEllCurve (plane P₁ n ∩ Sf) → IsEllCurve (plane P₂ n ∩ Sf) →
    Similar (plane P₁ n ∩ Sf) (plane P₂ n ∩ Sf)

/-- `archimedes-on-conoids-and-spheroids-15a`, the independent statement. -/
def c07 : Prop :=
  ∀ (V u : E3) (p : ℝ), ‖u‖ = 1 → 0 < p → ∀ X ∈ parSurf V u p, ∀ t : ℝ, 0 < t →
    X - t • u ∉ paraboloid V u p ∧ rad2 V u (X + t • u) < p * ax V u (X + t • u)

/-- `archimedes-on-conoids-and-spheroids-15b`, the independent statement. -/
def c08 : Prop :=
  ∀ (O u : E3) (a k : ℝ), ‖u‖ = 1 → 0 < a → 0 < k → ∀ d : E3, 0 < ax O u (O + d) →
    rad2 O u (O + d) < k * ax O u (O + d) ^ 2 → ∀ X ∈ hypSurf O u a k, ∀ t : ℝ, 0 < t →
      X - t • d ∉ hyperboloid O u a k ∧
      (a ≤ ax O u (X + t • d) ∧ rad2 O u (X + t • d) < k * (ax O u (X + t • d) ^ 2 - a ^ 2))

/-- `archimedes-on-conoids-and-spheroids-15c`, the independent statement. -/
def c09 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Conoid K Sf O u → ∀ P n : E3, TanPlane K P n →
    (∃! T, T ∈ K ∧ ⟪T - P, n⟫ = 0) ∧
    ∀ T ∈ K, ⟪T - P, n⟫ = 0 → ∀ m : E3, m ≠ 0 → ⟪m, u⟫ = 0 → ⟪T - O, m⟫ = 0 → ⟪m, n⟫ = 0

/-- `archimedes-on-conoids-and-spheroids-16a`, the independent statement. -/
def c10 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Spheroid K Sf O u → ∀ P n : E3, TanPlane K P n →
    (∃! T, T ∈ K ∧ ⟪T - P, n⟫ = 0) ∧
    ∀ T ∈ K, ⟪T - P, n⟫ = 0 → ∀ m : E3, m ≠ 0 → ⟪m, u⟫ = 0 → ⟪T - O, m⟫ = 0 → ⟪m, n⟫ = 0

/-- `archimedes-on-conoids-and-spheroids-16b`, the independent statement. -/
def c11 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Fig K Sf O u → ∀ m : E3, m ≠ 0 → ⟪m, u⟫ = 0 →
    ∀ T ∈ Sf, ⟪T - O, m⟫ = 0 → ∀ v : E3, v ≠ 0 → ⟪v, m⟫ = 0 → (∀ s : ℝ, s ≠ 0 → T + s • v ∉ K) →
      ∀ n : E3, n ≠ 0 → ⟪n, v⟫ = 0 → ⟪n, m⟫ = 0 →
        TanPlane K T n ∧ ∀ x ∈ K, ⟪x - T, n⟫ = 0 → x = T

/-- `archimedes-on-conoids-and-spheroids-16c`, the independent statement. -/
def c12 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Spheroid K Sf O u → ∀ P P' n T T' : E3, TanPlane K P n → TanPlane K P' n →
    ⟪P' - P, n⟫ ≠ 0 → T ∈ K → ⟪T - P, n⟫ = 0 → T' ∈ K → ⟪T' - P', n⟫ = 0 → O ∈ line[ℝ, T, T']

/-- `archimedes-on-conoids-and-spheroids-17a`, the independent statement. -/
def c13 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Spheroid K Sf O u → ∀ P P' n T T' : E3, TanPlane K P n → TanPlane K P' n →
    ⟪P' - P, n⟫ ≠ 0 → T ∈ K → ⟪T - P, n⟫ = 0 → T' ∈ K → ⟪T' - P', n⟫ = 0 →
    ∀ X ∈ Sf, ⟪X - O, n⟫ = 0 → ∀ t : ℝ, t ≠ 0 → X + t • (T' - T) ∉ K

/-- `archimedes-on-conoids-and-spheroids-17b`, the independent statement. -/
def c14 : Prop :=
  ∀ (O u : E3) (a b : ℝ), SpheroidData u a b → ∀ P P' n T T' : E3,
    TanPlane (spheroid O u a b) P n → TanPlane (spheroid O u a b) P' n → ⟪P' - P, n⟫ ≠ 0 →
    T ∈ spheroid O u a b → ⟪T - P, n⟫ = 0 → T' ∈ spheroid O u a b → ⟪T' - P', n⟫ = 0 →
    ∀ c : ℝ, c ≠ 0 → (∃ y ∈ spIn O u a b, ⟪y - O, n⟫ = c) →
    ∀ e : E3, (e = T' - T ∨ e = T - T') → 0 < c * ⟪e, n⟫ →
    ∀ X ∈ spSurf O u a b, ⟪X - O, n⟫ = c →
      (∀ t : ℝ, 0 < t → X + t • e ∉ spheroid O u a b) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → X - t • e ∈ spIn O u a b

/-- `archimedes-on-conoids-and-spheroids-18`, the independent statement. -/
def c15 : Prop :=
  ∀ (K Sf : Set E3) (O u : E3), Spheroid K Sf O u → ∀ n : E3, n ≠ 0 →
    vol (cutLE K n ⟪O, n⟫) = vol (cutLE K (-n) (-⟪O, n⟫)) ∧
    ar2 (cutLE Sf n ⟪O, n⟫) = ar2 (cutLE Sf (-n) (-⟪O, n⟫))

/-- Segments cut perpendicular to the axis (of a conoid, or a spheroid segment not more than half). -/
def PerpSeg (S : Set E3) (u : E3) : Prop :=
  ‖u‖ = 1 ∧
  ((∃ (V : E3) (p c : ℝ), 0 < p ∧ ⟪V, u⟫ < c ∧ S = cutLE (paraboloid V u p) u c) ∨
   (∃ (O : E3) (a k c : ℝ), 0 < a ∧ 0 < k ∧ ⟪O, u⟫ + a < c ∧ S = cutLE (hyperboloid O u a k) u c) ∨
   (∃ (O : E3) (a b σ c : ℝ), SpheroidData u a b ∧ (σ = 1 ∨ σ = -1) ∧ ⟪O, σ • u⟫ - a < c ∧
      c ≤ ⟪O, σ • u⟫ ∧ S = cutLE (spheroid O u a b) (σ • u) c))

/-- `archimedes-on-conoids-and-spheroids-19`, the independent statement. -/
def c16 : Prop :=
  ∀ (S : Set E3) (u : E3), PerpSeg S u → ∀ ε : ℝ, 0 < ε →
    ∃ (h : ℝ) (m k : ℕ) (C : Fin m → E3) (r : Fin m → ℝ) (C' : Fin k → E3) (r' : Fin k → ℝ), 0 < h ∧
      (∀ i, 0 < r i) ∧ (∀ j, 0 < r' j) ∧
      (⋃ i, rcyl (C i) (h • u) (r i)) ⊆ S ∧ S ⊆ (⋃ j, rcyl (C' j) (h • u) (r' j)) ∧
      vol (⋃ j, rcyl (C' j) (h • u) (r' j)) - vol (⋃ i, rcyl (C i) (h • u) (r i)) < ε

/-- Oblique segments (of a conoid, or a spheroid segment not more than half), unit normal `n`. -/
def ObliqueSeg (S : Set E3) (n : E3) : Prop :=
  ‖n‖ = 1 ∧ ∃ (K Sf : Set E3) (O u W : E3) (c : ℝ), Fig K Sf O u ∧ ¬ Along n u ∧ IsLow K n W ∧
    ⟪W, n⟫ < c ∧ Bornology.IsBounded (cutLE K n c) ∧ S = cutLE K n c ∧ (Spheroid K Sf O u → c ≤ ⟪O, n⟫)

/-- `archimedes-on-conoids-and-spheroids-20`, the independent statement. -/
def c17 : Prop :=
  ∀ (S : Set E3) (n : E3), ObliqueSeg S n → ∀ ε : ℝ, 0 < ε →
    ∃ (h : ℝ) (m k : ℕ) (C ν v : Fin m → E3) (r c : Fin m → ℝ) (C' ν' v' : Fin k → E3) (r' c' : Fin k → ℝ),
      0 < h ∧ (∀ i, ν i ≠ 0 ∧ 0 < r i ∧ ⟪v i, ν i⟫ ≠ 0 ∧ ⟪v i, n⟫ ≠ 0) ∧
      (∀ j, ν' j ≠ 0 ∧ 0 < r' j ∧ ⟪v' j, ν' j⟫ ≠ 0 ∧ ⟪v' j, n⟫ ≠ 0) ∧
      (⋃ i, tomos (C i) (ν i) (r i) (v i) n (c i) h) ⊆ S ∧
      S ⊆ (⋃ j, tomos (C' j) (ν' j) (r' j) (v' j) n (c' j) h) ∧
      vol (⋃ j, tomos (C' j) (ν' j) (r' j) (v' j) n (c' j) h) -
        vol (⋃ i, tomos (C i) (ν i) (r i) (v i) n (c i) h) < ε

/-- `archimedes-on-conoids-and-spheroids-21`, the independent statement. -/
def c18 : Prop :=
  ∀ (V u : E3) (p h : ℝ), ‖u‖ = 1 → 0 < p → 0 < h →
    vol (cutLE (paraboloid V u p) u (⟪V, u⟫ + h)) =
      3 / 2 * vol (coneOver V (sec (paraboloid V u p) u (⟪V, u⟫ + h)))

/-- Proper oblique paraboloid segment. -/
def ParObl (V u : E3) (p : ℝ) (n : E3) (c : ℝ) (W : E3) : Prop :=
  ‖u‖ = 1 ∧ 0 < p ∧ n ≠ 0 ∧ ¬ Along n u ∧ IsLow (paraboloid V u p) n W ∧ ⟪W, n⟫ < c ∧
    Bornology.IsBounded (cutLE (paraboloid V u p) n c)

/-- `archimedes-on-conoids-and-spheroids-22`, the independent statement. -/
def c19 : Prop :=
  ∀ (V u : E3) (p : ℝ) (n : E3) (c : ℝ) (W : E3), ParObl V u p n c W →
    vol (cutLE (paraboloid V u p) n c) = 3 / 2 * vol (coneOver W (sec (paraboloid V u p) n c))

/-- `archimedes-on-conoids-and-spheroids-22b`, the independent statement. -/
def c20 : Prop :=
  ∀ (V u : E3) (p : ℝ) (n : E3) (c : ℝ) (W : E3) (s h : ℝ), ParObl V u p n c W → 0 < h →
    ⟪W + s • u, n⟫ = c → dist W (W + s • u) = h →
    vol (cutLE (paraboloid V u p) n c) = vol (cutLE (paraboloid V u p) u (⟪V, u⟫ + h))

/-- `archimedes-on-conoids-and-spheroids-23`, the independent statement. -/
def c21 : Prop :=
  ∀ (V u : E3) (p : ℝ), ‖u‖ = 1 → 0 < p →
    ∀ (n₁ n₂ : E3) (c₁ c₂ s₁ s₂ : ℝ) (W₁ W₂ : E3), n₁ ≠ 0 → n₂ ≠ 0 →
      IsLow (paraboloid V u p) n₁ W₁ → IsLow (paraboloid V u p) n₂ W₂ →
      ⟪W₁, n₁⟫ < c₁ → ⟪W₂, n₂⟫ < c₂ →
      Bornology.IsBounded (cutLE (paraboloid V u p) n₁ c₁) →
      Bornology.IsBounded (cutLE (paraboloid V u p) n₂ c₂) →
      ⟪W₁ + s₁ • u, n₁⟫ = c₁ → ⟪W₂ + s₂ • u, n₂⟫ = c₂ →
      vol (cutLE (paraboloid V u p) n₁ c₁) / vol (cutLE (paraboloid V u p) n₂ c₂) =
        dist W₁ (W₁ + s₁ • u) ^ 2 / dist W₂ (W₂ + s₂ • u) ^ 2

/-- `archimedes-on-conoids-and-spheroids-24`, the independent statement. -/
def c22 : Prop :=
  ∀ (O u : E3) (a k h : ℝ), ‖u‖ = 1 → 0 < a → 0 < k → 0 < h →
    vol (cutLE (hyperboloid O u a k) u (⟪O, u⟫ + a + h)) /
        vol (coneOver (O + a • u) (sec (hyperboloid O u a k) u (⟪O, u⟫ + a + h))) =
      (h + 3 * a) / (h + 2 * a)

/-- `archimedes-on-conoids-and-spheroids-25`, the independent statement. -/
def c23 : Prop :=
  ∀ (O u : E3) (a k : ℝ) (n : E3) (c : ℝ) (W M : E3), ‖u‖ = 1 → 0 < a → 0 < k → n ≠ 0 → ¬ Along n u →
    IsLow (hyperboloid O u a k) n W → ⟪W, n⟫ < c → Bornology.IsBounded (cutLE (hyperboloid O u a k) n c) →
    M ∈ line[ℝ, O, W] → ⟪M, n⟫ = c →
    vol (cutLE (hyperboloid O u a k) n c) / vol (coneOver W (sec (hyperboloid O u a k) n c)) =
      (dist W M + 3 * dist O W) / (dist W M + 2 * dist O W)

/-- `archimedes-on-conoids-and-spheroids-26`, the independent statement. -/
def c24 : Prop :=
  ∀ (O u : E3) (a b : ℝ), SpheroidData u a b → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    vol (cutLE (spheroid O u a b) (σ • u) ⟪O, σ • u⟫) =
      2 * vol (coneOver (O - (σ * a) • u) (sec (spheroid O u a b) (σ • u) ⟪O, σ • u⟫))

/-- `archimedes-on-conoids-and-spheroids-27`, the independent statement. -/
def c25 : Prop :=
  ∀ (O u : E3) (a b : ℝ), SpheroidData u a b → ∀ (n W : E3), n ≠ 0 → ¬ Along n u →
    IsLow (spheroid O u a b) n W →
    vol (cutLE (spheroid O u a b) n ⟪O, n⟫) = 2 * vol (coneOver W (sec (spheroid O u a b) n ⟪O, n⟫))

/-- Spheroid segment data: plane `⟪x,n⟫ = c` not through the centre, the side `≤ c` the smaller; vertices `W`
(smaller) and `W'` (greater); `M` where the plane meets `W W'`. -/
def SpSeg (O u : E3) (a b : ℝ) (n : E3) (c : ℝ) (W W' M : E3) : Prop :=
  SpheroidData u a b ∧ n ≠ 0 ∧ IsLow (spheroid O u a b) n W ∧ IsLow (spheroid O u a b) (-n) W' ∧
    ⟪W, n⟫ < c ∧ c < ⟪O, n⟫ ∧ M ∈ line[ℝ, W, W'] ∧ ⟪M, n⟫ = c

/-- `archimedes-on-conoids-and-spheroids-28`, the independent statement. -/
def c26 : Prop :=
  ∀ (O u : E3) (a b σ c : ℝ) (W W' M : E3), (σ = 1 ∨ σ = -1) → SpSeg O u a b (σ • u) c W W' M →
    vol (cutLE (spheroid O u a b) (σ • u) c) / vol (coneOver W (sec (spheroid O u a b) (σ • u) c)) =
      (a + dist M W') / dist M W'

/-- `archimedes-on-conoids-and-spheroids-30`, the independent statement. -/
def c27 : Prop :=
  ∀ (O u : E3) (a b : ℝ) (n : E3) (c : ℝ) (W W' M : E3), ¬ Along n u → SpSeg O u a b n c W W' M →
    vol (cutLE (spheroid O u a b) n c) / vol (coneOver W (sec (spheroid O u a b) n c)) =
      (dist W W' / 2 + dist M W') / dist M W'

/-- `archimedes-on-conoids-and-spheroids-31`, the independent statement. -/
def c28 : Prop :=
  ∀ (O u : E3) (a b σ c : ℝ) (W W' M : E3), (σ = 1 ∨ σ = -1) → SpSeg O u a b (σ • u) c W W' M →
    vol (cutLE (spheroid O u a b) (-(σ • u)) (-c)) / vol (coneOver W' (sec (spheroid O u a b) (σ • u) c)) =
      (a + dist W M) / dist W M

/-- `archimedes-on-conoids-and-spheroids-32`, the independent statement. -/
def c29 : Prop :=
  ∀ (O u : E3) (a b : ℝ) (n : E3) (c : ℝ) (W W' M : E3), ¬ Along n u → SpSeg O u a b n c W W' M →
    vol (cutLE (spheroid O u a b) (-n) (-c)) / vol (coneOver W' (sec (spheroid O u a b) n c)) =
      (dist W W' / 2 + dist W M) / dist W M

/-! ## On Spirals, preface -/

/-- Sphere segment (side `⟪x,n⟫ ≤ c`). -/
def seg (O : E3) (r : ℝ) (n : E3) (c : ℝ) : Set E3 := cutLE (Metric.closedBall O r) n c
/-- Its spherical surface. -/
def capS (O : E3) (r : ℝ) (n : E3) (c : ℝ) : Set E3 := {x | x ∈ Metric.sphere O r ∧ ⟪x, n⟫ ≤ c}
/-- Proper segment data. -/
def SegData (O : E3) (r : ℝ) (n : E3) (c : ℝ) : Prop := 0 < r ∧ ‖n‖ = 1 ∧ |c - ⟪O, n⟫| < r

/-- `archimedes-on-spirals-pr1`, the independent statement. -/
def c30 : Prop :=
  ∀ (O : E3) (r : ℝ), 0 < r →
    (∀ n : E3, n ≠ 0 → ar2 (Metric.sphere O r) = 4 * ar2 (disk O n r)) ∧
    ∀ A B : Pt, dist A B = r → ∃ C D : Pt, Constructible {A, B} C ∧ Constructible {A, B} D ∧
      area (Metric.closedBall C (dist C D)) = ar2 (Metric.sphere O r)

/-- `archimedes-on-spirals-pr2`, the independent statement. -/
def c31 : Prop :=
  ∀ G : Set E3,
    ((∃ V C : E3, ∃ r : ℝ, V ≠ C ∧ 0 < r ∧ G = rcone V C r) ∨
     (∃ C v : E3, ∃ r : ℝ, v ≠ 0 ∧ 0 < r ∧ G = rcyl C v r)) →
    ∃ (O : E3) (r : ℝ), 0 < r ∧ vol (Metric.closedBall O r) = vol G

/-- `archimedes-on-spirals-pr3`, the independent statement. -/
def c32 : Prop :=
  ∀ (O : E3) (r l : ℝ), 0 < r → 0 < l →
    ∃ (n : E3) (c : ℝ), SegData O r n c ∧ vol (seg O r n c) / vol (seg O r (-n) (-c)) = l

/-- `archimedes-on-spirals-pr4`, the independent statement. -/
def c33 : Prop :=
  ∀ (O : E3) (r l : ℝ), 0 < r → 0 < l →
    ∃ (n : E3) (c : ℝ), SegData O r n c ∧ ar2 (capS O r n c) / ar2 (capS O r (-n) (-c)) = l

/-- `archimedes-on-spirals-pr5`, the independent statement. -/
def c34 : Prop :=
  ∀ (O₁ n₁ O₂ n₂ : E3) (r₁ c₁ r₂ c₂ : ℝ), SegData O₁ r₁ n₁ c₁ → SegData O₂ r₂ n₂ c₂ →
    ∃ (O n : E3) (r c : ℝ), SegData O r n c ∧ vol (seg O r n c) = vol (seg O₁ r₁ n₁ c₁) ∧
      Similar (seg O r n c) (seg O₂ r₂ n₂ c₂)

/-- `archimedes-on-spirals-pr6`, the independent statement. -/
def c35 : Prop :=
  ∀ (O₁ n₁ O₂ n₂ : E3) (r₁ c₁ r₂ c₂ : ℝ), SegData O₁ r₁ n₁ c₁ → SegData O₂ r₂ n₂ c₂ →
    ∃ (O n : E3) (r c : ℝ), SegData O r n c ∧ Similar (seg O₁ r₁ n₁ c₁) (seg O r n c) ∧
      ar2 (capS O r n c) = ar2 (capS O₂ r₂ n₂ c₂)

/-- `archimedes-on-spirals-pr7`, the independent statement. -/
def c36 : Prop :=
  ∀ (O : E3) (r l : ℝ), 0 < r → 3 / 2 < l →
    ∃ (n W : E3) (c : ℝ), SegData O r n c ∧ IsLow (Metric.closedBall O r) n W ∧
      vol (seg O r n c) / vol (coneOver W (sec (Metric.closedBall O r) n c)) = l

/-- `archimedes-on-spirals-pr8`, the independent statement. -/
def c37 : Prop :=
  ∀ (O n : E3) (r c : ℝ), SegData O r n c → c < ⟪O, n⟫ →
    vol (seg O r (-n) (-c)) / vol (seg O r n c) = (ar2 (capS O r (-n) (-c)) / ar2 (capS O r n c)) ^ 2

/-- `archimedes-on-spirals-pr9`, the independent statement. -/
def c38 : Prop :=
  ∀ (O n : E3) (r c : ℝ), SegData O r n c → c < ⟪O, n⟫ →
    let M := O + (c - ⟪O, n⟫) • n
    let q := ar2 (capS O r (-n) (-c)) / ar2 (capS O r n c)
    q = dist M (O + r • n) / dist (O - r • n) M ∧
    vol (seg O r (-n) (-c)) / vol (seg O r n c) < q ^ 2 ∧
    q ^ ((3 : ℝ) / 2) < vol (seg O r (-n) (-c)) / vol (seg O r n c)

/-- `archimedes-on-spirals-pr10`, the independent statement. -/
def c39 : Prop :=
  ∀ (O n : E3) (r c : ℝ), SegData O r n c → c < ⟪O, n⟫ →
    (⟪O, n⟫ + r - c) ^ 2 = 3 * (c - (⟪O, n⟫ - r)) ^ 2 →
    ∀ (O' n' : E3) (r' c' : ℝ), SegData O' r' n' c' →
      ar2 (capS O' r' n' c') = ar2 (capS O r (-n) (-c)) → vol (seg O' r' n' c') ≤ vol (seg O r (-n) (-c))

/-- `archimedes-on-spirals-pr11`, the independent statement. -/
def c40 : Prop :=
  ∀ (O n : E3) (r : ℝ), 0 < r → ‖n‖ = 1 →
    ∀ (O' n' : E3) (r' c' : ℝ), SegData O' r' n' c' →
      ar2 (capS O' r' n' c') = ar2 (capS O r n ⟪O, n⟫) → vol (seg O' r' n' c') ≤ vol (seg O r n ⟪O, n⟫)

/-- `archimedes-on-spirals-pr12`, the independent statement. -/
def c41 : Prop :=
  ∀ (V u : E3) (p h : ℝ), ‖u‖ = 1 → 0 < p → 0 < h →
    (∃ C : E3, ∃ ρ : ℝ, 0 < ρ ∧ plane (V + h • u) u ∩ parSurf V u p = circle3 C u ρ) ∧
    vol (cutLE (paraboloid V u p) u (⟪V, u⟫ + h)) =
      3 / 2 * vol (coneOver V (sec (paraboloid V u p) u (⟪V, u⟫ + h)))

/-- `archimedes-on-spirals-pr13`, the independent statement. -/
def c42 : Prop :=
  ∀ (V u : E3) (p : ℝ), ‖u‖ = 1 → 0 < p →
    (∀ (n : E3) (c : ℝ) (W : E3), n ≠ 0 → IsLow (paraboloid V u p) n W → ⟪W, n⟫ < c →
      Bornology.IsBounded (cutLE (paraboloid V u p) n c) → ¬ Along n u →
      IsEllipse {x | x ∈ parSurf V u p ∧ ⟪x, n⟫ = c}) ∧
    ∀ (n₁ n₂ : E3) (c₁ c₂ s₁ s₂ : ℝ) (W₁ W₂ : E3), n₁ ≠ 0 → n₂ ≠ 0 →
      IsLow (paraboloid V u p) n₁ W₁ → IsLow (paraboloid V u p) n₂ W₂ →
      ⟪W₁, n₁⟫ < c₁ → ⟪W₂, n₂⟫ < c₂ →
      Bornology.IsBounded (cutLE (paraboloid V u p) n₁ c₁) →
      Bornology.IsBounded (cutLE (paraboloid V u p) n₂ c₂) →
      ⟪W₁ + s₁ • u, n₁⟫ = c₁ → ⟪W₂ + s₂ • u, n₂⟫ = c₂ →
      vol (cutLE (paraboloid V u p) n₁ c₁) / vol (cutLE (paraboloid V u p) n₂ c₂) =
        dist W₁ (W₁ + s₁ • u) ^ 2 / dist W₂ (W₂ + s₂ • u) ^ 2

/-! ## On Spirals -/

/-- `archimedes-on-spirals-pr14`, the independent statement. -/
def c43 : Prop :=
  ∀ a b x : ℝ, 0 < b → b < a → 0 < x → ∃ m : ℕ, x < m * (a - b)

/-- Uniform motion along a line. -/
def Uniform (f : ℝ → ℝ) : Prop := ∃ v : ℝ, 0 < v ∧ ∀ s t : ℝ, f t - f s = v * (t - s)

/-- `archimedes-on-spirals-p1`, the independent statement. -/
def c44 : Prop :=
  ∀ f : ℝ → ℝ, Uniform f → ∀ t₁ t₂ t₃ t₄ : ℝ, t₁ < t₂ → t₃ < t₄ →
    (f t₂ - f t₁) / (f t₄ - f t₃) = (t₂ - t₁) / (t₄ - t₃)

/-- `archimedes-on-spirals-p2`, the independent statement. -/
def c45 : Prop :=
  ∀ f g : ℝ → ℝ, Uniform f → Uniform g → ∀ t₁ t₂ t₃ t₄ s₁ s₂ s₃ s₄ : ℝ, t₁ < t₂ → t₃ < t₄ → s₁ < s₂ →
    s₃ < s₄ → t₂ - t₁ = s₂ - s₁ → t₄ - t₃ = s₄ - s₃ →
    (f t₂ - f t₁) / (f t₄ - f t₃) = (g s₂ - g s₁) / (g s₄ - g s₃)

/-- `archimedes-on-spirals-p3`, the independent statement. -/
def c46 : Prop :=
  ∀ (m : ℕ) (C P : Fin m → Pt), (∀ i, C i ≠ P i) →
    ∃ A B : Pt, Constructible (Set.range C ∪ Set.range P) A ∧ Constructible (Set.range C ∪ Set.range P) B ∧
      ∑ i, (Measure.hausdorffMeasure 1 (Metric.sphere (C i) (dist (C i) (P i)))).toReal < dist A B

/-- `archimedes-on-spirals-p4`, the independent statement. -/
def c47 : Prop :=
  ∀ A B C P : Pt, A ≠ B → C ≠ P →
    let L := (Measure.hausdorffMeasure 1 (Metric.sphere C (dist C P))).toReal
    dist A B ≠ L →
    ∃ X Y : Pt, Constructible {A, B, C, P} X ∧ Constructible {A, B, C, P} Y ∧
      min (dist A B) L < dist X Y ∧ dist X Y < max (dist A B) L

/-- `archimedes-on-spirals-p5`, the independent statement. -/
def c48 : Prop :=
  ∀ (K A : Pt) (ℓ : ℝ), K ≠ A → 0 < ℓ →
    ∃ X : Pt, X ≠ A ∧ inner ℝ (X - A) (K - A) = 0 ∧
      let Y := K + (dist K A / dist K X) • (X - K)
      dist Y X / dist K A < dist K A * ∠ A K X / ℓ

/-- `archimedes-on-spirals-p6`, the independent statement. -/
def c49 : Prop :=
  ∀ (K A B : Pt) (l : ℝ), A ≠ B → dist K A = dist K B → dist A B < 2 * dist K A → 0 < l →
    l < (dist A B / 2) / dist K (midpoint ℝ A B) →
    ∃ F P : Pt, dist K P = dist K A ∧ Sbtw ℝ A F B ∧ Sbtw ℝ K F P ∧ dist F P / dist P B = l

/-- `archimedes-on-spirals-p7`, the independent statement. -/
def c50 : Prop :=
  ∀ (K A B : Pt) (l : ℝ), A ≠ B → dist K A = dist K B → dist A B < 2 * dist K A →
    (dist A B / 2) / dist K (midpoint ℝ A B) < l →
    ∃ R P : Pt, dist K P = dist K A ∧ Sbtw ℝ A B R ∧ Sbtw ℝ K P R ∧ dist R P / dist P B = l

end

end OldestOpen.Listed.r3u13.Blind
