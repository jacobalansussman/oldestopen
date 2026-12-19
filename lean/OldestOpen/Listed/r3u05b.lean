import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u05, half b: Euclid, *Optics* 49-58; Euclid, *Phaenomena*

Conventions.
* Plane geometry is in `OldestOpen.Euclid.Pt`. Space is `E3 := EuclideanSpace ℝ (Fin 3)`.
* Optics (Euclid's definitions 2-4): a thing is seen under the angle its two extreme rays make at the eye; things seen
  under a greater angle appear greater, under equal angles equal, and the apparent sizes are in the ratio of the visual
  angles (as Prop. 49 uses it: the central angle double the inscribed one makes the thing appear double).
* A square `ABCD` in space is given by its diagonals: they bisect one another at `O`, are equal and perpendicular
  (`A ≠ O`); a straight line at right angles to the plane of the square at `O` is perpendicular to `OA` and `OB`,
  which span that plane.
* Sphere and its motion (as in unit r2u01): a sphere has centre `c` and radius `r > 0`; its axis is the line through
  `c` along `B 2` for an arbitrary orthonormal frame `B` (so every sphere and axis is covered), and the cosmos turns
  uniformly with angular speed `ω ≠ 0`: the point at `x` at time `0` is at `pos B c ω t x` at time `t`. The horizon is
  the fixed great circle with unit normal `m` (its pole, the zenith, is `c + r • m`); the visible side is
  `⟪m, y - c⟫ > 0`, and the visible pole is `c + r • B 2` (`0 < ⟪m, B 2⟫`). The zodiac is a great circle with unit normal
  `g` carried round with the sphere (at time `t` its normal is `rotv B (ω * t) g`); the tropics are the parallels it
  touches, the greatest always-visible (arctic) circle is the parallel the horizon touches on the visible side.
  A parallel at height `h` is `par B c r h`; "touches" is "meets in exactly one point". Oblique: as in r2u01.
* "Rises" / "sets" at `t`: the altitude passes upward / downward through zero at `t`.
* Circles on a sphere: the sphere cut by the plane `⟪m, y - c⟫ = d` (`‖m‖ = 1`, `|d| < r`); its centre is `c + d • m`.
  A great circle has `d = 0`. One circle bisects another when their two common points are the ends of a diameter of
  the other.
* Cone (right, as Euclid's, *Elements* XI def. 18): apex `V`, base circle with centre `O`, radius `r`, in the plane
  through `O` perpendicular to `VO`. Its surface is the union of the rays from `V` through the base circle, extended
  indefinitely (as Apollonius extends it; one nappe). Cylinder (right): base circle centre `O`, radius `r`, axis `OO'`;
  its surface is the union of the lines through the base circle parallel to the axis. A section of the acute-angled
  cone (ellipse) in a plane is a set of points of that plane with a constant sum `2a` of distances to two foci in the
  plane, `2a` exceeding the distance of the foci.
-/

namespace OldestOpen.Listed.r3u05

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory Set

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace Hb

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An orthonormal frame of space. -/
abbrev Frame := OrthonormalBasis (Fin 3) ℝ E3

/-- Rotation of vectors through the angle `θ` about the direction `B 2`. -/
noncomputable def rotv (B : Frame) (θ : ℝ) (v : E3) : E3 :=
  (⟪B 0, v⟫ * cos θ - ⟪B 1, v⟫ * sin θ) • B 0 + (⟪B 0, v⟫ * sin θ + ⟪B 1, v⟫ * cos θ) • B 1 +
    ⟪B 2, v⟫ • B 2

/-- Position at time `t` of the point of the uniformly rotating sphere that is at `x` at time `0`. -/
noncomputable def pos (B : Frame) (c : E3) (ω t : ℝ) (x : E3) : E3 := c + rotv B (ω * t) (x - c)

/-- Altitude above the horizon (normal `m`) at time `t` of the point at `x` at time `0`. -/
noncomputable def alt (B : Frame) (c : E3) (ω : ℝ) (m x : E3) (t : ℝ) : ℝ := ⟪m, pos B c ω t x - c⟫

/-- The parallel circle at height `h`. -/
def par (B : Frame) (c : E3) (r h : ℝ) : Set E3 := {y | dist y c = r ∧ ⟪B 2, y - c⟫ = h}

/-- The great circle with unit normal `g`. -/
def grc (c : E3) (r : ℝ) (g : E3) : Set E3 := {y | dist y c = r ∧ ⟪g, y - c⟫ = 0}

/-- A plane with normal `m` is oblique to the axis. -/
def Oblique (B : Frame) (m : E3) : Prop := (¬ ∃ s : ℝ, m = s • B 2) ∧ ⟪m, B 2⟫ ≠ 0

/-- `x` is not on the axis. -/
def OffAxis (B : Frame) (c x : E3) : Prop := ¬ ∃ s : ℝ, x - c = s • B 2

/-- Centre of the parallel circle through `x`. -/
noncomputable def ctr (B : Frame) (c x : E3) : E3 := c + ⟪B 2, x - c⟫ • B 2

/-- The arc traversed by the point at `x` during `[t₁, t₁ + τ]`. -/
noncomputable def arc (B : Frame) (c : E3) (ω : ℝ) (x : E3) (t₁ τ : ℝ) : Set E3 :=
  (fun t => pos B c ω t x) '' Icc t₁ (t₁ + τ)

/-- Similar arcs: a similarity of space takes the centre `o` to `o'` and the arc `A` onto `A'`. -/
def SimArc (o o' : E3) (A A' : Set E3) : Prop :=
  ∃ (φ : E3 → E3) (k : ℝ), 0 < k ∧ (∀ p q, dist (φ p) (φ q) = k * dist p q) ∧ φ o = o' ∧ φ '' A = A'

/-- `f` passes upward through zero at `t`. -/
def Rises (f : ℝ → ℝ) (t : ℝ) : Prop :=
  f t = 0 ∧ ∃ ε > 0, (∀ s ∈ Ioo (t - ε) t, f s < 0) ∧ ∀ s ∈ Ioo t (t + ε), 0 < f s

/-- `f` passes downward through zero at `t`. -/
def Sets (f : ℝ → ℝ) (t : ℝ) : Prop :=
  f t = 0 ∧ ∃ ε > 0, (∀ s ∈ Ioo (t - ε) t, 0 < f s) ∧ ∀ s ∈ Ioo t (t + ε), f s < 0

/-- The point where the star at `x` rises is `z` (at some rising). -/
def RisePt (B : Frame) (c : E3) (ω : ℝ) (m x z : E3) : Prop :=
  ∃ t, Rises (alt B c ω m x) t ∧ pos B c ω t x = z

/-- The point where the star at `x` sets is `z` (at some setting). -/
def SetPt (B : Frame) (c : E3) (ω : ℝ) (m x z : E3) : Prop :=
  ∃ t, Sets (alt B c ω m x) t ∧ pos B c ω t x = z

/-- Surface of the right cone with apex `V` and base circle of centre `O`, radius `r` (one nappe, indefinite). -/
def coneSurf (V O : E3) (r : ℝ) : Set E3 :=
  {p | ∃ s : ℝ, 0 ≤ s ∧ ∃ q : E3, dist q O = r ∧ ⟪q - O, O - V⟫ = 0 ∧ p = V + s • (q - V)}

/-- Surface of the right cylinder with base circle of centre `O`, radius `r`, and axis `OO'` (indefinite). -/
def cylSurf (O O' : E3) (r : ℝ) : Set E3 :=
  {p | ∃ s : ℝ, ∃ q : E3, dist q O = r ∧ ⟪q - O, O' - O⟫ = 0 ∧ p = q + s • (O' - O)}

/-- The plane `⟪p, n⟫ = k`. -/
def plane (n : E3) (k : ℝ) : Set E3 := {p | ⟪p, n⟫ = k}

/-- `S` is an ellipse (section of an acute-angled cone) lying in the plane `P`. -/
def IsEllipseIn (S P : Set E3) : Prop :=
  ∃ F₁ F₂ : E3, ∃ a : ℝ, F₁ ∈ P ∧ F₂ ∈ P ∧ dist F₁ F₂ < 2 * a ∧ S = {p | p ∈ P ∧ dist p F₁ + dist p F₂ = 2 * a}

/-- The circle of the sphere `(c, r)` cut by the plane `⟪m, y - c⟫ = d`. -/
def sc (c : E3) (r : ℝ) (m : E3) (d : ℝ) : Set E3 := {y | dist y c = r ∧ ⟪m, y - c⟫ = d}

end Hb

open Hb

/-! ### Statements -/

/-- euclid-optics-49 (Prop. 49). "Let AB be some magnitude seen. I say that AB has places at which, the eye being
placed there, the same thing appears now half, now whole, now a quarter, and in general in the given ratio." Apparent
sizes are as the visual angles; the closing "in general in the given ratio" states the general case: for every
positive ratio `k` there are two places `P`, `Q` of the eye (not on the line `AB`) from which `AB` is seen under
angles in the ratio `k`. -/
def c26 : Prop :=
  ∀ A B : Pt, A ≠ B → ∀ k : ℝ, 0 < k → ∃ P Q : Pt,
    0 < ∠ A P B ∧ ∠ A P B < π ∧ 0 < ∠ A Q B ∧ ∠ A Q B < π ∧ ∠ A Q B = k * ∠ A P B

/-- euclid-optics-53 (Prop. 53). "When the eye approaches nearer to the thing seen, the thing seen will seem to have
grown." The proof: `BC` is seen from `Z` under the rays `ZB`, `ZC`; the eye is moved nearer to `BC`, to `D`, between
those rays, and the angle at `D` is greater. Read: `D` within the triangle `ZBC`. -/
def c27 : Prop :=
  ∀ Z B C D : Pt, AffineIndependent ℝ ![Z, B, C] → D ∈ interior (convexHull ℝ {Z, B, C}) → ∠ B Z C < ∠ B D C

/-- euclid-optics-58 (Prop. 58). "If from the meeting point of the diagonals of a square a straight line is drawn at
right angles, and the eye is placed on it, the sides of the square will appear equal, and the diagonals also will
appear equal." -/
def c29 : Prop :=
  ∀ A B C D O E : E3, O = midpoint ℝ A C → O = midpoint ℝ B D → A ≠ O → dist A O = dist B O →
    ⟪A - O, B - O⟫ = 0 → E ≠ O → ⟪E - O, A - O⟫ = 0 → ⟪E - O, B - O⟫ = 0 →
    (∠ A E B = ∠ B E C ∧ ∠ B E C = ∠ C E D ∧ ∠ C E D = ∠ D E A) ∧ ∠ A E C = ∠ B E D

/-- euclid-optics-58b (Prop. 58, addendum). "But when the line from the eye to the meeting point of the diagonals is
neither at right angles to the plane, nor equal to each of the lines drawn from the meeting point to the angles of the
square, nor makes equal angles with them, the diagonals will appear unequal." "Equal angles with them": with two
adjacent half-diagonals. -/
def c30 : Prop :=
  ∀ A B C D O E : E3, O = midpoint ℝ A C → O = midpoint ℝ B D → A ≠ O → dist A O = dist B O →
    ⟪A - O, B - O⟫ = 0 → E ≠ O → ¬ (⟪E - O, A - O⟫ = 0 ∧ ⟪E - O, B - O⟫ = 0) → dist E O ≠ dist A O →
    ∠ E O A ≠ ∠ E O B → ∠ E O B ≠ ∠ E O C → ∠ E O C ≠ ∠ E O D → ∠ E O D ≠ ∠ E O A →
    ∠ A E C ≠ ∠ B E D

/-- euclid-phaenomena-pr-conic (preface). "For if a cone or a cylinder is cut by a plane not parallel to the base,
the section becomes a section of an acute-angled cone, which is like a shield." The plane is not parallel to the base
and (non-degeneracy) misses the apex of the cone and is not parallel to the axis of the cylinder. -/
def c35 : Prop :=
  (∀ (V O : E3) (r : ℝ) (n : E3) (k : ℝ), V ≠ O → 0 < r → n ≠ 0 → (¬ ∃ a : ℝ, n = a • (O - V)) →
      ⟪V, n⟫ ≠ k → (coneSurf V O r ∩ plane n k).Nonempty →
      IsEllipseIn (coneSurf V O r ∩ plane n k) (plane n k)) ∧
  (∀ (O O' : E3) (r : ℝ) (n : E3) (k : ℝ), O ≠ O' → 0 < r → n ≠ 0 → (¬ ∃ a : ℝ, n = a • (O' - O)) →
      ⟪n, O' - O⟫ ≠ 0 → IsEllipseIn (cylSurf O O' r ∩ plane n k) (plane n k))

/-- euclid-phaenomena-pr-horizon-circle (preface). "Let the horizon be called the plane through our sight ... and it
is a circle; for if a sphere is cut by a plane, the section is a circle." The plane cuts the sphere: its distance
from the centre is less than the radius. -/
def c36 : Prop :=
  ∀ (c : E3) (r : ℝ) (m : E3) (d : ℝ), 0 < r → ‖m‖ = 1 → |d| < r →
    ∃ (o : E3) (ρ : ℝ), 0 < ρ ∧ ⟪m, o - c⟫ = d ∧ sc c r m d = {y | ⟪m, y - c⟫ = d ∧ dist y o = ρ}

/-- euclid-phaenomena-pr-uniform (preface). "If a sphere turns uniformly about its own axis, all the points on the
surface of the sphere traverse in equal time the similar arcs of the parallel circles on which they are carried."
Points off the axis; arcs traversed in equal times are similar. -/
def c38 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ), 0 < r → ω ≠ 0 → ∀ x y, dist x c = r → dist y c = r →
    OffAxis B c x → OffAxis B c y → ∀ t₁ s₁ τ, 0 ≤ τ →
    SimArc (ctr B c x) (ctr B c y) (arc B c ω x t₁ τ) (arc B c ω y s₁ τ)

/-- euclid-phaenomena-pr-bisect-great (preface). "If in a sphere two circles bisect one another, each of the cutting
circles will be a great circle." -/
def c39 : Prop :=
  ∀ (c : E3) (r : ℝ) (m₁ m₂ : E3) (d₁ d₂ : ℝ), 0 < r → ‖m₁‖ = 1 → ‖m₂‖ = 1 → |d₁| < r → |d₂| < r →
    sc c r m₁ d₁ ≠ sc c r m₂ d₂ →
    (∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ∈ sc c r m₁ d₁ ∧ y₂ ∈ sc c r m₁ d₁ ∧ y₁ ∈ sc c r m₂ d₂ ∧ y₂ ∈ sc c r m₂ d₂ ∧
      midpoint ℝ y₁ y₂ = c + d₁ • m₁ ∧ midpoint ℝ y₁ y₂ = c + d₂ • m₂) →
    d₁ = 0 ∧ d₂ = 0

/-- euclid-phaenomena-pr-fixed-bisect (preface). "If a circle remaining fixed in a sphere bisects some great circle
always carried round, the cutting circle also is a great circle." -/
def c41 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3) (d : ℝ), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 → |d| < r →
    (∀ t, ∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ∈ sc c r m d ∧ y₂ ∈ sc c r m d ∧
      y₁ ∈ grc c r (rotv B (ω * t) g) ∧ y₂ ∈ grc c r (rotv B (ω * t) g) ∧ midpoint ℝ y₁ y₂ = c) →
    d = 0

/-- euclid-phaenomena-2 (Prop. 2). "In one revolution of the cosmos the circle through the poles of the sphere will be
twice at right angles to the horizon; the circle of the signs will be twice at right angles to the meridian, and to
the horizon never, when the pole of the horizon is between the summer tropic and the visible pole. If the pole of the
horizon is on one of the tropics, the circle of the signs will be once at right angles to the horizon; when the pole
of the horizon is between the tropic circles, it will be twice at right angles to the horizon." Circles are at right
angles when their planes are (normals perpendicular); counted over any one revolution. The summer tropic is at height
`h > 0`; the zenith is at height `r * ⟪m, B 2⟫`. The meridian has unit normal `μ` perpendicular to the axis and to
`m`. -/
def c43 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 → Oblique B m →
    0 < ⟪m, B 2⟫ → Oblique B g → ∀ t₀,
    (∀ p : E3, ‖p‖ = 1 → ⟪p, B 2⟫ = 0 →
      {t | t ∈ Ico t₀ (t₀ + 2 * π / |ω|) ∧ ⟪rotv B (ω * t) p, m⟫ = 0}.ncard = 2) ∧
    (∀ μ : E3, ‖μ‖ = 1 → ⟪μ, B 2⟫ = 0 → ⟪μ, m⟫ = 0 →
      {t | t ∈ Ico t₀ (t₀ + 2 * π / |ω|) ∧ ⟪rotv B (ω * t) g, μ⟫ = 0}.ncard = 2) ∧
    ∀ h, 0 < h → (∃! y, y ∈ par B c r h ∩ grc c r g) →
      (h < r * ⟪m, B 2⟫ → {t | t ∈ Ico t₀ (t₀ + 2 * π / |ω|) ∧ ⟪rotv B (ω * t) g, m⟫ = 0}.ncard = 0) ∧
      (h = r * ⟪m, B 2⟫ → {t | t ∈ Ico t₀ (t₀ + 2 * π / |ω|) ∧ ⟪rotv B (ω * t) g, m⟫ = 0}.ncard = 1) ∧
      (r * ⟪m, B 2⟫ < h → {t | t ∈ Ico t₀ (t₀ + 2 * π / |ω|) ∧ ⟪rotv B (ω * t) g, m⟫ = 0}.ncard = 2)

/-- euclid-phaenomena-3 (Prop. 3). "Of the fixed stars that make risings and settings, each rises and sets at the same
points of the horizon." -/
def c44 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → Oblique B m →
    ∀ x, dist x c = r → ∀ t t',
      (Rises (alt B c ω m x) t → Rises (alt B c ω m x) t' → pos B c ω t x = pos B c ω t' x) ∧
      (Sets (alt B c ω m x) t → Sets (alt B c ω m x) t' → pos B c ω t x = pos B c ω t' x)

/-- euclid-phaenomena-4 (Prop. 4). "Of the stars that are on the circumference of a great circle which neither cuts
nor touches the greatest of the always visible circles, those rising earlier also set earlier, and those setting
earlier rise earlier." Any great circle (the equator included) with that property. `x` rose earlier than `y`: it is above when `y` rises; it set earlier: it is below when `y`
next sets (and conversely for setting first). -/
def c45 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3) (ha : ℝ), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 →
    Oblique B m → 0 < ⟪m, B 2⟫ → 0 < ha → (∃! y, y ∈ par B c r ha ∩ grc c r m) →
    grc c r g ∩ par B c r ha = ∅ → ∀ x y, x ∈ grc c r g → y ∈ grc c r g → ∀ t₁ s, t₁ < s →
      (Rises (alt B c ω m y) t₁ → Sets (alt B c ω m y) s → (∀ u ∈ Ioo t₁ s, 0 < alt B c ω m y u) →
        0 < alt B c ω m x t₁ → alt B c ω m x s < 0) ∧
      (Sets (alt B c ω m y) t₁ → Rises (alt B c ω m y) s → (∀ u ∈ Ioo t₁ s, alt B c ω m y u < 0) →
        alt B c ω m x t₁ < 0 → 0 < alt B c ω m x s)

/-- euclid-phaenomena-5 (Prop. 5). "Of the stars on the circumference of a great circle which cuts the greatest of the
always visible, those towards the north rise earlier and set later." Any such great circle (circles through
the poles included). `x` north of `y` (greater height towards the
visible pole), both on that circle and above the horizon together during a passage of `y`: `x` is already above
when `y` rises and still above when `y` sets. -/
def c46 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3) (ha : ℝ), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 →
    Oblique B m → 0 < ⟪m, B 2⟫ → 0 < ha → (∃! y, y ∈ par B c r ha ∩ grc c r m) →
    (∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ∈ grc c r g ∩ par B c r ha ∧ y₂ ∈ grc c r g ∩ par B c r ha) →
    ∀ x y, x ∈ grc c r g → y ∈ grc c r g → ⟪B 2, y - c⟫ < ⟪B 2, x - c⟫ → ∀ t₁ s, t₁ < s →
      Rises (alt B c ω m y) t₁ → Sets (alt B c ω m y) s → (∀ u ∈ Ioo t₁ s, 0 < alt B c ω m y u) →
      (∃ u ∈ Ioo t₁ s, 0 < alt B c ω m x u) → 0 < alt B c ω m x t₁ ∧ 0 < alt B c ω m x s

/-- euclid-phaenomena-6 (Prop. 6). "The stars on the zodiac circle that are diametrically opposite rise and set in
conjunction; likewise also those on the equator." When the one rises the other sets. -/
def c47 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 → Oblique B m →
    Oblique B g → ∀ x, (x ∈ grc c r g ∨ x ∈ grc c r (B 2)) → ∀ t,
      (Rises (alt B c ω m x) t ↔ Sets (alt B c ω m (c - (x - c))) t) ∧
      (Sets (alt B c ω m x) t ↔ Rises (alt B c ω m (c - (x - c))) t)

/-- euclid-phaenomena-7 (Prop. 7). "The circle of the signs rises and sets over the whole place of the horizon between
the tropic circles, when the greatest of the always visible is not greater than the tropic circle, and it makes
turnings, shifting oppositely: when it shifts southward in its risings, it appears shifting northward in its
settings, and when northward in its risings, southward in its settings." Tropic at height `ht`, arctic at height `ha`
(radius not greater: `ht ^ 2 ≤ ha ^ 2`). The places where points of the zodiac rise are exactly the rising places
of the horizon between the tropics, and likewise for setting; and comparing two times, when the rising point of the
zodiac is farther south (lower towards the visible pole) at the later one, its setting point is farther north, and
conversely. -/
def c48 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3) (ht ha : ℝ), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 →
    Oblique B m → Oblique B g → (∃! y, y ∈ par B c r ht ∩ grc c r g) → (∃! y, y ∈ par B c r ha ∩ grc c r m) →
    ht ^ 2 ≤ ha ^ 2 →
    {z | ∃ y ∈ grc c r g, RisePt B c ω m y z} =
      {z | (∃ x, dist x c = r ∧ RisePt B c ω m x z) ∧ ⟪B 2, z - c⟫ ^ 2 ≤ ht ^ 2} ∧
    {z | ∃ y ∈ grc c r g, SetPt B c ω m y z} =
      {z | (∃ x, dist x c = r ∧ SetPt B c ω m x z) ∧ ⟪B 2, z - c⟫ ^ 2 ≤ ht ^ 2} ∧
    ∀ (t₁ t₂ : ℝ) (x₁ x₂ w₁ w₂ : E3), x₁ ∈ grc c r g → x₂ ∈ grc c r g → w₁ ∈ grc c r g → w₂ ∈ grc c r g →
      Rises (alt B c ω m x₁) t₁ → Rises (alt B c ω m x₂) t₂ → Sets (alt B c ω m w₁) t₁ →
      Sets (alt B c ω m w₂) t₂ →
      (⟪B 2, pos B c ω t₂ x₂ - c⟫ < ⟪B 2, pos B c ω t₁ x₁ - c⟫ →
        ⟪B 2, pos B c ω t₁ w₁ - c⟫ < ⟪B 2, pos B c ω t₂ w₂ - c⟫) ∧
      (⟪B 2, pos B c ω t₁ x₁ - c⟫ < ⟪B 2, pos B c ω t₂ x₂ - c⟫ →
        ⟪B 2, pos B c ω t₂ w₂ - c⟫ < ⟪B 2, pos B c ω t₁ w₁ - c⟫)

/-- euclid-phaenomena-7b (Prop. 7). "And it is evident that it stands differently over us at different times. For when
the contact of the zodiac circle and the summer tropic is at the bisection of the summer tropic's segment above
earth, it will be most upright to us; when at the bisection of the segment below earth, lowest; and always, becoming
farther from the bisection of the segment above earth of the summer tropic, it will be more inclined; and it will be
similarly inclined when equally distant from either of the bisections." Under Prop. 7's hypothesis. The
inclination of the zodiac to the horizon at time `t` is measured by `|⟪rotv B (ω * t) g, m⟫|` (the cosine of the angle
of the planes: smaller is more upright). `T₀` is the contact with the summer tropic (centre `o`) at time `0`;
`Nup`, `Nlow` are the bisections of its segments above and below the earth (its highest and lowest points);
distances along the tropic are the angles at `o`. -/
def c49 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3) (ht ha : ℝ), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 →
    Oblique B m → 0 < ⟪m, B 2⟫ → Oblique B g → 0 < ht → 0 < ha → (∃! y, y ∈ par B c r ht ∩ grc c r g) →
    (∃! y, y ∈ par B c r ha ∩ grc c r m) → ht ^ 2 ≤ ha ^ 2 →
    ∀ T₀ Nup Nlow : E3, T₀ ∈ par B c r ht ∩ grc c r g → Nup ∈ par B c r ht → Nlow ∈ par B c r ht →
      (∀ y ∈ par B c r ht, ⟪m, y - c⟫ ≤ ⟪m, Nup - c⟫) → (∀ y ∈ par B c r ht, ⟪m, Nlow - c⟫ ≤ ⟪m, y - c⟫) →
      ∀ t t' : ℝ,
        (∠ (pos B c ω t T₀) (c + ht • B 2) Nup = 0 →
          |⟪rotv B (ω * t) g, m⟫| ≤ |⟪rotv B (ω * t') g, m⟫|) ∧
        (∠ (pos B c ω t T₀) (c + ht • B 2) Nlow = 0 →
          |⟪rotv B (ω * t') g, m⟫| ≤ |⟪rotv B (ω * t) g, m⟫|) ∧
        (∠ (pos B c ω t T₀) (c + ht • B 2) Nup < ∠ (pos B c ω t' T₀) (c + ht • B 2) Nup →
          |⟪rotv B (ω * t) g, m⟫| < |⟪rotv B (ω * t') g, m⟫|) ∧
        (∠ (pos B c ω t T₀) (c + ht • B 2) Nup = ∠ (pos B c ω t' T₀) (c + ht • B 2) Nup →
          |⟪rotv B (ω * t) g, m⟫| = |⟪rotv B (ω * t') g, m⟫|) ∧
        (∠ (pos B c ω t T₀) (c + ht • B 2) Nlow = ∠ (pos B c ω t' T₀) (c + ht • B 2) Nlow →
          |⟪rotv B (ω * t) g, m⟫| = |⟪rotv B (ω * t') g, m⟫|)

/-- euclid-phaenomena-8 (Prop. 8). "The signs rise and set in unequal segments of the horizon: in greatest those by
the equator, in lesser those next to them, in least those by the tropics, and in equal those equally distant from the
equator." The zodiac is `P θ = c + r • (cos θ • e + sin θ • f)`, `e` an equinoctial point, `θ = π / 2` the summer
solstice; the signs are its twelfths from `e`. The segment of the horizon in which the arc from `P θ₁` to `P θ₂`
rises (sets) is the arc between the points where its ends rise (set), measured by its angle at `c`. As in the
proof's figure, the tropics cut the horizon (`ht < ha`). Sign `k` is the arc from `k π / 6` to `(k + 1) π / 6`;
`cls k` is 0 for the four signs by the equator, 1 for the next four, 2 for the four by the tropics. Every sign
rises and sets; signs of one class rise (set) in equal arcs, and a lower class in a greater arc. -/
def c50 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g e f : E3) (ht ha : ℝ), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 →
    Oblique B m → 0 < ⟪m, B 2⟫ → Oblique B g → 0 < ht → 0 < ha → (∃! y, y ∈ par B c r ht ∩ grc c r g) →
    (∃! y, y ∈ par B c r ha ∩ grc c r m) → ht < ha → ‖e‖ = 1 → ⟪e, B 2⟫ = 0 → ⟪e, g⟫ = 0 → ‖f‖ = 1 →
    ⟪f, e⟫ = 0 → ⟪f, g⟫ = 0 → 0 < ⟪f, B 2⟫ →
    let P : ℝ → E3 := fun θ => c + r • (cos θ • e + sin θ • f)
    let cls : ℕ → ℕ := fun k =>
      if k = 0 ∨ k = 5 ∨ k = 6 ∨ k = 11 then 0 else if k = 1 ∨ k = 4 ∨ k = 7 ∨ k = 10 then 1 else 2
    let RA : ℕ → ℝ → Prop := fun k w => ∃ z₁ z₂, RisePt B c ω m (P (k * (π / 6))) z₁ ∧
      RisePt B c ω m (P ((k + 1) * (π / 6))) z₂ ∧ w = ∠ z₁ c z₂
    let SA : ℕ → ℝ → Prop := fun k w => ∃ z₁ z₂, SetPt B c ω m (P (k * (π / 6))) z₁ ∧
      SetPt B c ω m (P ((k + 1) * (π / 6))) z₂ ∧ w = ∠ z₁ c z₂
    (∀ k < 12, (∃ w, RA k w) ∧ ∃ w, SA k w) ∧
    ∀ i < 12, ∀ j < 12, ∀ wi wj : ℝ, ((RA i wi ∧ RA j wj) ∨ (SA i wi ∧ SA j wj)) →
      (cls i = cls j → wi = wj) ∧ (cls i < cls j → wj < wi)

namespace Hb

/-! ### Frame algebra (as in r2u01) -/

/-! ### Frame algebra -/

private lemma bij (B : Frame) (i j : Fin 3) : ⟪B i, B j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp B.orthonormal i j

@[simp] private lemma r0 (B : Frame) (θ : ℝ) (v : E3) :
    ⟪B 0, rotv B θ v⟫ = ⟪B 0, v⟫ * cos θ - ⟪B 1, v⟫ * sin θ := by
  simp [rotv, inner_add_right, inner_smul_right, bij]

@[simp] private lemma r1 (B : Frame) (θ : ℝ) (v : E3) :
    ⟪B 1, rotv B θ v⟫ = ⟪B 0, v⟫ * sin θ + ⟪B 1, v⟫ * cos θ := by
  simp [rotv, inner_add_right, inner_smul_right, bij]

@[simp] private lemma r2 (B : Frame) (θ : ℝ) (v : E3) : ⟪B 2, rotv B θ v⟫ = ⟪B 2, v⟫ := by
  simp [rotv, inner_add_right, inner_smul_right, bij]

private lemma inner_eq (B : Frame) (v w : E3) :
    ⟪v, w⟫ = ⟪B 0, v⟫ * ⟪B 0, w⟫ + ⟪B 1, v⟫ * ⟪B 1, w⟫ + ⟪B 2, v⟫ * ⟪B 2, w⟫ := by
  have := B.sum_inner_mul_inner v w
  rw [Fin.sum_univ_three] at this
  rw [← this, real_inner_comm (B 0) v, real_inner_comm (B 1) v, real_inner_comm (B 2) v]

private lemma ext3 (B : Frame) {v w : E3} (h0 : ⟪B 0, v⟫ = ⟪B 0, w⟫) (h1 : ⟪B 1, v⟫ = ⟪B 1, w⟫)
    (h2 : ⟪B 2, v⟫ = ⟪B 2, w⟫) : v = w := by
  rw [← B.sum_repr' v, ← B.sum_repr' w, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]

private lemma nsq (B : Frame) (v : E3) : ‖v‖ ^ 2 = ⟪B 0, v⟫ ^ 2 + ⟪B 1, v⟫ ^ 2 + ⟪B 2, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq B]; ring

private lemma dsq (B : Frame) (y c : E3) :
    dist y c ^ 2 = ⟪B 0, y - c⟫ ^ 2 + ⟪B 1, y - c⟫ ^ 2 + ⟪B 2, y - c⟫ ^ 2 := by
  rw [dist_eq_norm, nsq B]

private lemma rotv_rotv (B : Frame) (α β : ℝ) (v : E3) : rotv B α (rotv B β v) = rotv B (α + β) v := by
  apply ext3 B <;> simp [cos_add, sin_add] <;> ring

private lemma rotv_zero (B : Frame) (v : E3) : rotv B 0 v = v := by
  apply ext3 B <;> simp

private lemma inner_rotv (B : Frame) (θ : ℝ) (v w : E3) : ⟪rotv B θ v, rotv B θ w⟫ = ⟪v, w⟫ := by
  rw [inner_eq B, inner_eq B v w]
  simp only [r0, r1, r2]
  linear_combination (⟪B 0, v⟫ * ⟪B 0, w⟫ + ⟪B 1, v⟫ * ⟪B 1, w⟫) * sin_sq_add_cos_sq θ

private lemma norm_rotv (B : Frame) (θ : ℝ) (v : E3) : ‖rotv B θ v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_rotv]

private lemma rotv_sub (B : Frame) (θ : ℝ) (v w : E3) : rotv B θ (v - w) = rotv B θ v - rotv B θ w := by
  apply ext3 B <;> simp [inner_sub_right] <;> ring

private lemma rotv_smul (B : Frame) (θ a : ℝ) (v : E3) : rotv B θ (a • v) = a • rotv B θ v := by
  apply ext3 B <;> simp [inner_smul_right] <;> ring

private lemma rotv_B2 (B : Frame) (θ : ℝ) : rotv B θ (B 2) = B 2 := by
  apply ext3 B <;> simp [bij]

private lemma rotv0 (B : Frame) (θ : ℝ) : rotv B θ 0 = 0 := by simp [rotv]

private lemma pos_sub (B : Frame) (c : E3) (ω t : ℝ) (x : E3) :
    pos B c ω t x - c = rotv B (ω * t) (x - c) := by simp [pos]

private lemma pos_pos (B : Frame) (c : E3) (ω s t : ℝ) (x : E3) :
    pos B c ω t (pos B c ω s x) = pos B c ω (s + t) x := by
  simp only [pos, add_sub_cancel_left, rotv_rotv]; congr 2; ring

private lemma pos_zero (B : Frame) (c : E3) (ω : ℝ) (x : E3) : pos B c ω 0 x = x := by
  simp [pos, rotv_zero]

private lemma dist_pos' (B : Frame) (c : E3) (ω t : ℝ) (x : E3) : dist (pos B c ω t x) c = dist x c := by
  rw [dist_eq_norm, dist_eq_norm, pos_sub, norm_rotv]

private lemma ht_pos (B : Frame) (c : E3) (ω t : ℝ) (x : E3) : ⟪B 2, pos B c ω t x - c⟫ = ⟪B 2, x - c⟫ := by
  rw [pos_sub, r2]

/-- Turning `(a, b)` onto any `(a', b')` of the same length. -/
private lemma rotate_onto (a b a' b' : ℝ) (h : a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2) :
    ∃ θ, a * cos θ - b * sin θ = a' ∧ a * sin θ + b * cos θ = b' := by
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have ha : a' = 0 := by nlinarith
    have hb : b' = 0 := by nlinarith
    exact ⟨0, by simp [ha], by simp [hb]⟩
  · have hz : (⟨a, b⟩ : ℂ) ≠ 0 := by
      intro hz; apply h0; exact ⟨congrArg Complex.re hz, congrArg Complex.im hz⟩
    set w : ℂ := (⟨a', b'⟩ : ℂ) / ⟨a, b⟩ with hw
    have hn : ‖(⟨a', b'⟩ : ℂ)‖ = ‖(⟨a, b⟩ : ℂ)‖ := by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk]
      congr 1; nlinarith
    have hw1 : ‖w‖ = 1 := by
      rw [hw, norm_div, hn, div_self (norm_ne_zero_iff.mpr hz)]
    have he := Complex.norm_mul_exp_arg_mul_I w
    rw [hw1, Complex.ofReal_one, one_mul] at he
    have key : (⟨a, b⟩ : ℂ) * Complex.exp (w.arg * Complex.I) = ⟨a', b'⟩ := by
      rw [he, hw]; field_simp
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at key
    refine ⟨w.arg, ?_, ?_⟩
    · have := congrArg Complex.re key
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at this; linarith
    · have := congrArg Complex.im key
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at this; linarith

/-- A point can be turned onto any point of the sphere at the same height. -/
private lemma orbit_onto (B : Frame) (c : E3) (ω : ℝ) (hω : ω ≠ 0) {x y : E3} (hd : dist x c = dist y c)
    (hh : ⟪B 2, x - c⟫ = ⟪B 2, y - c⟫) : ∃ t, pos B c ω t x = y := by
  have h1 := dsq B x c
  have h2 := dsq B y c
  obtain ⟨θ, e0, e1⟩ := rotate_onto ⟪B 0, x - c⟫ ⟪B 1, x - c⟫ ⟪B 0, y - c⟫ ⟪B 1, y - c⟫
    (by rw [hd, hh] at h1; linarith)
  refine ⟨θ / ω, ?_⟩
  have : pos B c ω (θ / ω) x - c = y - c := by
    rw [pos_sub, mul_div_cancel₀ θ hω]
    apply ext3 B <;> simp [e0, e1, hh]
  simpa using this

private lemma ctr_sub (B : Frame) (c x : E3) : x - ctr B c x = (x - c) - ⟪B 2, x - c⟫ • B 2 := by
  simp only [ctr]; abel

private lemma ctr_co (B : Frame) (c x : E3) :
    ⟪B 0, x - ctr B c x⟫ = ⟪B 0, x - c⟫ ∧ ⟪B 1, x - ctr B c x⟫ = ⟪B 1, x - c⟫ ∧ ⟪B 2, x - ctr B c x⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [ctr_sub, inner_sub_right (y := x - c), inner_smul_right, bij]; simp)

private lemma offaxis_pos (B : Frame) {c x : E3} (h : OffAxis B c x) :
    0 < ⟪B 0, x - c⟫ ^ 2 + ⟪B 1, x - c⟫ ^ 2 := by
  by_contra hc
  apply h
  have ha : ⟪B 0, x - c⟫ = 0 := by nlinarith [sq_nonneg ⟪B 0, x - c⟫, sq_nonneg ⟪B 1, x - c⟫]
  have hb : ⟪B 1, x - c⟫ = 0 := by nlinarith [sq_nonneg ⟪B 0, x - c⟫, sq_nonneg ⟪B 1, x - c⟫]
  exact ⟨⟪B 2, x - c⟫, ext3 B (by simp [inner_smul_right, bij, ha]) (by simp [inner_smul_right, bij, hb])
    (by simp [inner_smul_right, bij])⟩

private lemma not_mul_pos (B : Frame) {m : E3} (h : ¬ ∃ s : ℝ, m = s • B 2) :
    0 < ⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2 := by
  have := offaxis_pos B (c := 0) (x := m) (by simpa [OffAxis] using h)
  simpa using this


/-- Tangency of a parallel and a great circle with normal `g` (not along the axis). -/
private lemma touch_iff (B : Frame) (c : E3) (r : ℝ) (hr : 0 < r) (g : E3) (hg : ‖g‖ = 1)
    (hgp : 0 < ⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2) (h : ℝ) :
    (∃! y, y ∈ par B c r h ∩ grc c r g) ↔ h ^ 2 = (⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2) * r ^ 2 := by
  set g0 := ⟪B 0, g⟫
  set g1 := ⟪B 1, g⟫
  set gn := ⟪B 2, g⟫
  set gp := g0 ^ 2 + g1 ^ 2
  have hg1 : gp + gn ^ 2 = 1 := by have := nsq B g; rw [hg] at this; simp only [gp, g0, g1, gn]; linarith
  -- membership in coordinates
  have mem : ∀ y, y ∈ par B c r h ∩ grc c r g ↔
      ⟪B 0, y - c⟫ ^ 2 + ⟪B 1, y - c⟫ ^ 2 + h ^ 2 = r ^ 2 ∧ ⟪B 2, y - c⟫ = h ∧
        g0 * ⟪B 0, y - c⟫ + g1 * ⟪B 1, y - c⟫ + gn * h = 0 := by
    intro y
    simp only [par, grc, mem_inter_iff, mem_setOf_eq]
    rw [inner_eq B g (y - c)]
    constructor
    · rintro ⟨⟨hd, hh⟩, -, hi⟩
      have := dsq B y c
      rw [hd, hh] at this
      rw [hh] at hi
      exact ⟨this.symm, hh, hi⟩
    · rintro ⟨hd, hh, hi⟩
      have hd' : dist y c = r := by
        have : dist y c ^ 2 = r ^ 2 := by rw [dsq B y c, hh]; exact hd
        exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 this
      exact ⟨⟨hd', hh⟩, hd', by rw [hh]; exact hi⟩
  constructor
  · rintro ⟨y, hy, huniq⟩
    obtain ⟨hd, hh, hi⟩ := (mem y).1 hy
    set a := ⟪B 0, y - c⟫
    set b := ⟪B 1, y - c⟫
    set D := g0 * b - g1 * a
    have lag : (g0 * a + g1 * b) ^ 2 + D ^ 2 = gp * (a ^ 2 + b ^ 2) := by simp only [D, gp]; ring
    by_contra hne
    have hD : D ≠ 0 := by
      intro hD0
      apply hne
      have : (gn * h) ^ 2 = gp * (r ^ 2 - h ^ 2) := by
        rw [hD0] at lag
        have : g0 * a + g1 * b = - (gn * h) := by linarith
        rw [this] at lag; nlinarith
      nlinarith
    -- the second meeting point
    set s := -2 * D / gp
    set y' := y + s • (-g1 • B 0 + g0 • B 1)
    have hs : s ≠ 0 := by simp only [s]; exact div_ne_zero (by simpa using hD) hgp.ne'
    have c0 : ⟪B 0, y' - c⟫ = a - s * g1 := by
      simp [y', a, add_sub_right_comm, inner_add_left, inner_add_right, inner_smul_right, inner_sub_right, bij]
      ring
    have c1 : ⟪B 1, y' - c⟫ = b + s * g0 := by
      simp [y', b, add_sub_right_comm, inner_add_right, inner_smul_right, inner_sub_right, bij]
    have c2 : ⟪B 2, y' - c⟫ = h := by
      rw [← hh]; simp [y', add_sub_right_comm, inner_add_right, inner_smul_right, inner_sub_right, bij]
    have hy' : y' ∈ par B c r h ∩ grc c r g := by
      rw [mem, c0, c1, c2]
      refine ⟨?_, rfl, by linarith⟩
      have hsD : s * gp = -2 * D := by simp only [s]; field_simp
      have e : (a - s * g1) ^ 2 + (b + s * g0) ^ 2 = a ^ 2 + b ^ 2 + s * (2 * D + s * gp) := by
        simp only [D, gp]; ring
      have e2 : s * (2 * D + s * gp) = 0 := by rw [hsD]; ring
      linarith
    have := huniq y' hy'
    have h1 : ⟪B 0, y' - c⟫ = a := by rw [this]
    have h2 : ⟪B 1, y' - c⟫ = b := by rw [this]
    rw [c0] at h1; rw [c1] at h2
    have e1 : s * g1 = 0 := by linarith
    have e2 : s * g0 = 0 := by linarith
    rcases mul_eq_zero.1 e1 with h | h1'
    · exact hs h
    · rcases mul_eq_zero.1 e2 with h | h0'
      · exact hs h
      · simp only [gp, h1', h0'] at hgp; norm_num at hgp
  · intro hh2
    set a := -(gn * h / gp) * g0
    set b := -(gn * h / gp) * g1
    let y := c + (a • B 0 + b • B 1 + h • B 2)
    have yc : y - c = a • B 0 + b • B 1 + h • B 2 := by simp [y]
    have c0 : ⟪B 0, y - c⟫ = a := by rw [yc]; simp [inner_add_right, inner_smul_right, bij]
    have c1 : ⟪B 1, y - c⟫ = b := by rw [yc]; simp [inner_add_right, inner_smul_right, bij]
    have c2 : ⟪B 2, y - c⟫ = h := by rw [yc]; simp [inner_add_right, inner_smul_right, bij]
    refine ⟨y, (mem y).2 ⟨?_, c2, ?_⟩, fun z hz => ?_⟩
    · rw [c0, c1]
      have e : a ^ 2 + b ^ 2 = (gn * h / gp) ^ 2 * gp := by simp only [a, b, gp]; ring
      have e2 : (gn * h / gp) ^ 2 * gp = gn ^ 2 * r ^ 2 := by
        rw [div_pow, mul_pow, hh2]; field_simp
      rw [e, e2]; linear_combination r ^ 2 * hg1 + hh2
    · rw [c0, c1]
      have e : g0 * a + g1 * b = -(gn * h / gp) * gp := by simp only [a, b, gp]; ring
      rw [e]; field_simp; ring
    · obtain ⟨hd, hzh, hi⟩ := (mem z).1 hz
      set a' := ⟪B 0, z - c⟫
      set b' := ⟪B 1, z - c⟫
      have lag : (g0 * a' + g1 * b') ^ 2 + (g0 * b' - g1 * a') ^ 2 = gp * (a' ^ 2 + b' ^ 2) := by
        simp only [gp]; ring
      have hD : g0 * b' - g1 * a' = 0 := by
        have : g0 * a' + g1 * b' = -(gn * h) := by linarith
        rw [this] at lag
        have : (g0 * b' - g1 * a') ^ 2 = 0 := by nlinarith
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have ea' : a' * gp = -(gn * h) * g0 := by simp only [gp]; linear_combination g0 * hi - g1 * hD
      have eb' : b' * gp = -(gn * h) * g1 := by simp only [gp]; linear_combination g1 * hi + g0 * hD
      have ea : a' = a := by
        rw [show a' = -(gn * h) * g0 / gp by rw [eq_div_iff hgp.ne']; exact ea']; simp only [a]; ring
      have eb : b' = b := by
        rw [show b' = -(gn * h) * g1 / gp by rw [eq_div_iff hgp.ne']; exact eb']; simp only [b]; ring
      have : z - c = y - c := ext3 B (by rw [c0]; exact ea) (by rw [c1]; exact eb) (by rw [c2]; exact hzh)
      simpa using this

private lemma image_par (B : Frame) (c : E3) (r ω t h : ℝ) :
    (fun y => pos B c ω t y) '' par B c r h = par B c r h := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hyh⟩, rfl⟩; exact ⟨by rw [dist_pos', hy], by rw [ht_pos, hyh]⟩
  · rintro ⟨hz, hzh⟩
    refine ⟨pos B c ω (-t) z, ⟨by rw [dist_pos', hz], by rw [ht_pos, hzh]⟩, ?_⟩
    simp only [pos_pos, neg_add_cancel, pos_zero]

private lemma alt_shift (B : Frame) (c : E3) (ω : ℝ) (m y : E3) (t s : ℝ) :
    alt B c ω m y (t + s) = alt B c ω m (pos B c ω t y) s := by
  simp only [alt, pos_pos]

private lemma rises_shift {f : ℝ → ℝ} {t : ℝ} (h : Rises f t) : Rises (fun s => f (t + s)) 0 := by
  obtain ⟨h0, ε, hε, h1, h2⟩ := h
  exact ⟨by simpa using h0, ε, hε, fun s hs => h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun s hs => h2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

private lemma sets_shift {f : ℝ → ℝ} {t : ℝ} (h : Sets f t) : Sets (fun s => f (t + s)) 0 := by
  obtain ⟨h0, ε, hε, h1, h2⟩ := h
  exact ⟨by simpa using h0, ε, hε, fun s hs => h1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun s hs => h2 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

private lemma no_both_rise {f g : ℝ → ℝ} (hfg : ∀ s, g s = f (-s)) (hf : Rises f 0) (hg : Rises g 0) : False := by
  obtain ⟨-, ε, hε, -, hf2⟩ := hf
  obtain ⟨-, ε', hε', hg1, -⟩ := hg
  have m1 := min_le_left ε ε'
  have m2 := min_le_right ε ε'
  have m3 : 0 < min ε ε' := lt_min hε hε'
  have a := hf2 (min ε ε' / 2) ⟨by linarith, by linarith⟩
  have b := hg1 (-(min ε ε' / 2)) ⟨by linarith, by linarith⟩
  rw [hfg, neg_neg] at b
  linarith

private lemma no_both_set {f g : ℝ → ℝ} (hfg : ∀ s, g s = f (-s)) (hf : Sets f 0) (hg : Sets g 0) : False := by
  obtain ⟨-, ε, hε, -, hf2⟩ := hf
  obtain ⟨-, ε', hε', hg1, -⟩ := hg
  have m1 := min_le_left ε ε'
  have m2 := min_le_right ε ε'
  have m3 : 0 < min ε ε' := lt_min hε hε'
  have a := hf2 (min ε ε' / 2) ⟨by linarith, by linarith⟩
  have b := hg1 (-(min ε ε' / 2)) ⟨by linarith, by linarith⟩
  rw [hfg, neg_neg] at b
  linarith

/-- Two points of one parallel on the horizon are equal or mirror images in time. -/
private lemma twin (B : Frame) (c : E3) (ω : ℝ) (m z z' : E3) (hmp : 0 < ⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2)
    (hd : dist z c = dist z' c) (hh : ⟪B 2, z - c⟫ = ⟪B 2, z' - c⟫) (hz : ⟪m, z - c⟫ = 0)
    (hz' : ⟪m, z' - c⟫ = 0) : z = z' ∨ ∀ s, alt B c ω m z' s = alt B c ω m z (-s) := by
  have e1 := dsq B z c
  have e2 := dsq B z' c
  rw [hd, hh] at e1
  have hr : ⟪B 0, z - c⟫ ^ 2 + ⟪B 1, z - c⟫ ^ 2 = ⟪B 0, z' - c⟫ ^ 2 + ⟪B 1, z' - c⟫ ^ 2 := by linarith
  rw [inner_eq B m] at hz hz'
  rw [hh] at hz
  have hP : ⟪B 0, m⟫ * ⟪B 0, z - c⟫ + ⟪B 1, m⟫ * ⟪B 1, z - c⟫ =
      ⟪B 0, m⟫ * ⟪B 0, z' - c⟫ + ⟪B 1, m⟫ * ⟪B 1, z' - c⟫ := by linarith
  have hQ : (⟪B 1, m⟫ * ⟪B 0, z - c⟫ - ⟪B 0, m⟫ * ⟪B 1, z - c⟫) ^ 2 =
      (⟪B 1, m⟫ * ⟪B 0, z' - c⟫ - ⟪B 0, m⟫ * ⟪B 1, z' - c⟫) ^ 2 := by
    linear_combination (⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2) * hr -
      (⟪B 0, m⟫ * ⟪B 0, z - c⟫ + ⟪B 1, m⟫ * ⟪B 1, z - c⟫ + ⟪B 0, m⟫ * ⟪B 0, z' - c⟫ +
        ⟪B 1, m⟫ * ⟪B 1, z' - c⟫) * hP
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hQ with hq | hq
  · left
    have a0 : (⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2) * (⟪B 0, z - c⟫ - ⟪B 0, z' - c⟫) = 0 := by
      linear_combination ⟪B 0, m⟫ * hP + ⟪B 1, m⟫ * hq
    have a1 : (⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2) * (⟪B 1, z - c⟫ - ⟪B 1, z' - c⟫) = 0 := by
      linear_combination ⟪B 1, m⟫ * hP - ⟪B 0, m⟫ * hq
    have b0 := (mul_eq_zero.1 a0).resolve_left hmp.ne'
    have b1 := (mul_eq_zero.1 a1).resolve_left hmp.ne'
    have : z - c = z' - c := ext3 B (by linarith) (by linarith) hh
    simpa using this
  · right
    intro s
    simp only [alt, pos_sub]
    rw [inner_eq B m, inner_eq B m]
    simp only [r0, r1, r2, mul_neg, cos_neg, sin_neg]
    linear_combination (-cos (ω * s)) * hP + sin (ω * s) * hq - ⟪B 2, m⟫ * hh


/-! ### Further helpers -/

private lemma mid_neg {A C O : E3} (h : O = midpoint ℝ A C) : C - O = -(A - O) := by
  subst h
  have h1 := left_vsub_midpoint (R := ℝ) A C
  have h2 := right_vsub_midpoint (R := ℝ) A C
  simp only [vsub_eq_sub] at h1 h2
  rw [h1, h2, ← smul_neg, neg_sub]

private lemma ang_formula (O x y z : E3) : ∠ (O + x) (O + y) (O + z) = InnerProductGeometry.angle (x - y) (z - y) := by
  simp [EuclideanGeometry.angle, vsub_eq_sub, add_sub_add_left_eq_sub]

private lemma ang_formula0 (O x z : E3) : ∠ (O + x) O (O + z) = InnerProductGeometry.angle x z := by
  simp [EuclideanGeometry.angle, vsub_eq_sub]

private lemma iang_eq {x y x' y' : E3} (h1 : ‖x‖ = ‖x'‖) (h2 : ‖y‖ = ‖y'‖) (h3 : ‖x - y‖ = ‖x' - y'‖) :
    InnerProductGeometry.angle x y = InnerProductGeometry.angle x' y' := by
  have key : ∀ a b : E3, ⟪a, b⟫ = (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) / 2 := by
    intro a b; rw [norm_sub_sq_real]; ring
  unfold InnerProductGeometry.angle
  rw [key x, key x', h1, h2, h3]

private lemma nrm' (a b : E3) (h : ⟪a, a⟫ = ⟪b, b⟫) : ‖a‖ = ‖b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]

private lemma exists_angle (A B : Pt) (hAB : A ≠ B) (φ : ℝ) (h0 : 0 < φ) (h1 : φ < π) :
    ∃ P : Pt, ∠ A P B = φ := by
  have hc1 : cos φ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h1.le h0
    rwa [Real.cos_zero] at this
  have hc2 : -1 < cos φ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    rwa [Real.cos_pi] at this
  have hne : 1 - cos φ ≠ 0 := by linarith
  set t := √((1 + cos φ) / (1 - cos φ)) with htdef
  have ht2 : t ^ 2 = (1 + cos φ) / (1 - cos φ) := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hD : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    have h := dist_pos.2 hAB
    rw [EuclideanSpace.dist_eq] at h
    have := Real.sqrt_pos.1 h
    simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at this
    nlinarith
  set D := (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 with hDdef
  let P : Pt := !₂[(A 0 + B 0) / 2 - t * (B 1 - A 1) / 2, (A 1 + B 1) / 2 + t * (B 0 - A 0) / 2]
  refine ⟨P, ?_⟩
  have hxy : ⟪A -ᵥ P, B -ᵥ P⟫ = D * (t ^ 2 - 1) / 4 := by
    simp [P, PiLp.inner_apply, Fin.sum_univ_two, hDdef]; ring
  have hxx : ⟪A -ᵥ P, A -ᵥ P⟫ = D * (1 + t ^ 2) / 4 := by
    rw [PiLp.inner_apply]; simp [P, Fin.sum_univ_two, hDdef]; ring
  have hyy : ⟪B -ᵥ P, B -ᵥ P⟫ = D * (1 + t ^ 2) / 4 := by
    rw [PiLp.inner_apply]; simp [P, Fin.sum_univ_two, hDdef]; ring
  have hn : ‖A -ᵥ P‖ * ‖B -ᵥ P‖ = D * (1 + t ^ 2) / 4 := by
    rw [norm_eq_sqrt_real_inner (A -ᵥ P), norm_eq_sqrt_real_inner (B -ᵥ P), hxx, hyy,
      Real.mul_self_sqrt (by positivity)]
  have e1 : t ^ 2 - 1 = 2 * cos φ / (1 - cos φ) := by rw [ht2]; field_simp; ring
  have e2 : 1 + t ^ 2 = 2 / (1 - cos φ) := by rw [ht2]; field_simp; ring
  rw [EuclideanGeometry.angle, InnerProductGeometry.angle, hxy, hn, e1, e2]
  have : D * (2 * cos φ / (1 - cos φ)) / 4 / (D * (2 / (1 - cos φ)) / 4) = cos φ := by
    field_simp
  rw [this, Real.arccos_cos h0.le h1.le]

private lemma rises_neg {f g : ℝ → ℝ} (h : ∀ s, g s = -f s) (t : ℝ) :
    (Rises f t ↔ Sets g t) ∧ (Sets f t ↔ Rises g t) := by
  simp only [Rises, Sets, h, neg_eq_zero, neg_pos, neg_lt_zero, iff_self, and_self]

private lemma antip_real (m0 m1 m2 n0 n1 n2 u0 u1 u2 v0 v1 v2 : ℝ) (hm1 : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 = 1)
    (hmn : ¬ ∃ s : ℝ, n0 = s * m0 ∧ n1 = s * m1 ∧ n2 = s * m2)
    (hu : m0 * u0 + m1 * u1 + m2 * u2 = 0) (hu' : n0 * u0 + n1 * u1 + n2 * u2 = 0)
    (hv : m0 * v0 + m1 * v1 + m2 * v2 = 0) (hv' : n0 * v0 + n1 * v1 + n2 * v2 = 0)
    (hn : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = v0 ^ 2 + v1 ^ 2 + v2 ^ 2) (huv : ¬ (u0 = v0 ∧ u1 = v1 ∧ u2 = v2)) :
    v2 = -u2 := by
  have hK : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) ≠ 0 := by
    intro h0
    apply hmn
    have z0 : (m1*n2 - m2*n1) = 0 := by nlinarith [sq_nonneg (m1*n2 - m2*n1), sq_nonneg (m2*n0 - m0*n2), sq_nonneg (m0*n1 - m1*n0)]
    have z1 : (m2*n0 - m0*n2) = 0 := by nlinarith [sq_nonneg (m1*n2 - m2*n1), sq_nonneg (m2*n0 - m0*n2), sq_nonneg (m0*n1 - m1*n0)]
    have z2 : (m0*n1 - m1*n0) = 0 := by nlinarith [sq_nonneg (m1*n2 - m2*n1), sq_nonneg (m2*n0 - m0*n2), sq_nonneg (m0*n1 - m1*n0)]
    refine ⟨m0 * n0 + m1 * n1 + m2 * n2, ?_, ?_, ?_⟩
    · linear_combination (-m1) * z2 + m2 * z1 - n0 * hm1
    · linear_combination (-m2) * z0 + m0 * z2 - n1 * hm1
    · linear_combination (-m0) * z1 + m1 * z0 - n2 * hm1
  have eu0 : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * u0 = ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) * (m1*n2 - m2*n1) := by
    linear_combination (-((m2*n0 - m0*n2)*n2 - (m0*n1 - m1*n0)*n1)) * hu + ((m2*n0 - m0*n2)*m2 - (m0*n1 - m1*n0)*m1) * hu'
  have eu1 : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * u1 = ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) * (m2*n0 - m0*n2) := by
    linear_combination (-((m0*n1 - m1*n0)*n0 - (m1*n2 - m2*n1)*n2)) * hu + ((m0*n1 - m1*n0)*m0 - (m1*n2 - m2*n1)*m2) * hu'
  have eu2 : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * u2 = ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) * (m0*n1 - m1*n0) := by
    linear_combination (-((m1*n2 - m2*n1)*n1 - (m2*n0 - m0*n2)*n0)) * hu + ((m1*n2 - m2*n1)*m1 - (m2*n0 - m0*n2)*m0) * hu'
  have ev0 : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * v0 = ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) * (m1*n2 - m2*n1) := by
    linear_combination (-((m2*n0 - m0*n2)*n2 - (m0*n1 - m1*n0)*n1)) * hv + ((m2*n0 - m0*n2)*m2 - (m0*n1 - m1*n0)*m1) * hv'
  have ev1 : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * v1 = ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) * (m2*n0 - m0*n2) := by
    linear_combination (-((m0*n1 - m1*n0)*n0 - (m1*n2 - m2*n1)*n2)) * hv + ((m0*n1 - m1*n0)*m0 - (m1*n2 - m2*n1)*m2) * hv'
  have ev2 : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * v2 = ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) * (m0*n1 - m1*n0) := by
    linear_combination (-((m1*n2 - m2*n1)*n1 - (m2*n0 - m0*n2)*n0)) * hv + ((m1*n2 - m2*n1)*m1 - (m2*n0 - m0*n2)*m0) * hv'
  have su : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) - ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) ^ 2) = 0 := by
    linear_combination (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * u0 + ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) * (m1*n2 - m2*n1)) * eu0 + (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * u1 + ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) * (m2*n0 - m0*n2)) * eu1 +
      (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * u2 + ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) * (m0*n1 - m1*n0)) * eu2
  have sv : ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) - ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) ^ 2) = 0 := by
    linear_combination (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * v0 + ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) * (m1*n2 - m2*n1)) * ev0 + (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * v1 + ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) * (m2*n0 - m0*n2)) * ev1 +
      (((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * v2 + ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) * (m0*n1 - m1*n0)) * ev2
  have su' := (mul_eq_zero.1 su).resolve_left hK
  have sv' := (mul_eq_zero.1 sv).resolve_left hK
  have hsq : ((m1*n2 - m2*n1)*u0 + (m2*n0 - m0*n2)*u1 + (m0*n1 - m1*n0)*u2) ^ 2 = ((m1*n2 - m2*n1)*v0 + (m2*n0 - m0*n2)*v1 + (m0*n1 - m1*n0)*v2) ^ 2 := by linear_combination -su' + sv' + ((m1*n2 - m2*n1)^2 + (m2*n0 - m0*n2)^2 + (m0*n1 - m1*n0)^2) * hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exfalso
    apply huv
    refine ⟨mul_left_cancel₀ hK ?_, mul_left_cancel₀ hK ?_, mul_left_cancel₀ hK ?_⟩
    · rw [eu0, ev0, h]
    · rw [eu1, ev1, h]
    · rw [eu2, ev2, h]
  · apply mul_left_cancel₀ hK
    rw [ev2, mul_neg, eu2, h]; ring

end Hb

/-! ### Proofs -/

theorem c26_true : c26 := by
  intro A B hAB k hk
  set θ := π / (2 * (k + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < π := by
    rw [hθ, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have hkθ0 : 0 < k * θ := by positivity
  have hkθ1 : k * θ < π := by
    rw [hθ, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  obtain ⟨P, hP⟩ := Hb.exists_angle A B hAB θ hθ0 hθ1
  obtain ⟨Q, hQ⟩ := Hb.exists_angle A B hAB (k * θ) hkθ0 hkθ1
  exact ⟨P, Q, by rw [hP]; exact hθ0, by rw [hP]; exact hθ1, by rw [hQ]; exact hkθ0, by rw [hQ]; exact hkθ1,
    by rw [hP, hQ]⟩

theorem c27_true : c27 := fun Z B C D h1 h2 => (OldestOpen.Euclid.BookI.Prop21_true Z B C D h1 h2).2

theorem c29_true : c29 := by
  intro A B C D O E hAC hBD hAO hd hperp hEO hwu hwv
  obtain ⟨u, rfl⟩ : ∃ u, A = O + u := ⟨A - O, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, B = O + v := ⟨B - O, by abel⟩
  obtain ⟨w, rfl⟩ : ∃ w, E = O + w := ⟨E - O, by abel⟩
  have hC := Hb.mid_neg hAC
  have hD := Hb.mid_neg hBD
  simp only [add_sub_cancel_left] at hC hD hperp hwu hwv
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left] at hd
  obtain rfl : C = O + -u := sub_eq_iff_eq_add'.mp hC
  obtain rfl : D = O + -v := sub_eq_iff_eq_add'.mp hD
  have huu : ⟪u, u⟫ = ⟪v, v⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd]
  have hwu' : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hwu
  have hwv' : ⟪v, w⟫ = 0 := by rw [real_inner_comm]; exact hwv
  have hperp' : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact hperp
  simp only [Hb.ang_formula]
  refine ⟨⟨Hb.iang_eq (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_),
    Hb.iang_eq (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_),
    Hb.iang_eq (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_)⟩,
    Hb.iang_eq (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_) (Hb.nrm' _ _ ?_)⟩ <;>
  · simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
      hwu, hwu', hwv, hwv', hperp, hperp']
    linarith

theorem c30_true : c30 := by
  intro A B C D O E hAC hBD hAO hd hperp hEO _ hdist h1 _ _ h4
  obtain ⟨u, rfl⟩ : ∃ u, A = O + u := ⟨A - O, by abel⟩
  obtain ⟨v, rfl⟩ : ∃ v, B = O + v := ⟨B - O, by abel⟩
  obtain ⟨w, rfl⟩ : ∃ w, E = O + w := ⟨E - O, by abel⟩
  have hC := Hb.mid_neg hAC
  have hD := Hb.mid_neg hBD
  simp only [add_sub_cancel_left] at hC hD hperp
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left] at hd
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left] at hdist
  obtain rfl : C = O + -u := sub_eq_iff_eq_add'.mp hC
  obtain rfl : D = O + -v := sub_eq_iff_eq_add'.mp hD
  have huu : ⟪u, u⟫ = ⟪v, v⟫ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd]
  have hN : ⟪w, w⟫ - ⟪u, u⟫ ≠ 0 := by
    intro h; apply hdist; exact Hb.nrm' _ _ (by linarith)
  have cu : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm _ _
  have cv : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm _ _
  rw [Hb.ang_formula0, Hb.ang_formula0] at h1
  rw [Hb.ang_formula0, Hb.ang_formula0] at h4
  simp only [Hb.ang_formula]
  intro heq
  have hc := congrArg Real.cos heq
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle] at hc
  have i1 : ⟪u - w, -u - w⟫ = ⟪w, w⟫ - ⟪u, u⟫ := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, cu]; ring
  have i2 : ⟪v - w, -v - w⟫ = ⟪w, w⟫ - ⟪u, u⟫ := by
    simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, cv]; rw [huu]; ring
  rw [i1, i2, div_eq_mul_inv, div_eq_mul_inv] at hc
  have hp := inv_inj.mp (mul_left_cancel₀ hN hc)
  have hp2 := congrArg (fun z => z ^ 2) hp
  simp only [mul_pow, ← real_inner_self_eq_norm_sq] at hp2
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right, cu, cv] at hp2
  have hab : ⟪u, w⟫ ^ 2 = ⟪v, w⟫ ^ 2 := by
    linear_combination (-1 / 4) * hp2 + (1 / 4) * (⟪u, u⟫ + ⟪v, v⟫ + 2 * ⟪w, w⟫) * huu
  have nuv : ‖u‖ = ‖v‖ := hd
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hab with h | h
  · apply h1
    unfold InnerProductGeometry.angle
    rw [cu, cv, h, nuv]
  · apply h4
    unfold InnerProductGeometry.angle
    rw [inner_neg_right, norm_neg, cu, cv, h, nuv]

theorem c35_false : ¬ c35 := by
  intro h
  let e2 : E3 := !₂[0, 0, 1]
  let e1 : E3 := !₂[0, 1, 0]
  let n : E3 := !₂[1, 0, -1]
  let p : ℝ → E3 := fun k => !₂[(k ^ 2 - 1) / 2, k, (k ^ 2 + 1) / 2]
  have mem : ∀ k : ℝ, p k ∈ coneSurf 0 e2 1 ∩ plane n (-1) := by
    intro k
    have hk : 0 < k ^ 2 + 1 := by positivity
    refine ⟨⟨(k ^ 2 + 1) / 2, by positivity, !₂[(k ^ 2 - 1) / (k ^ 2 + 1), 2 * k / (k ^ 2 + 1), 1], ?_, ?_, ?_⟩, ?_⟩
    · rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one]
      simp [Fin.sum_univ_three, e2]
      field_simp; simp only [sq_abs]; ring
    · simp [PiLp.inner_apply, Fin.sum_univ_three, e2]
    · ext i; fin_cases i <;> simp [p] <;> field_simp <;> ring
    · simp [plane, PiLp.inner_apply, Fin.sum_univ_three, p, n]; ring
  have := h.1 0 e2 1 n (-1) (by
      intro h0; have := congrArg (fun v : E3 => v 2) h0; simp [e2] at this) one_pos
    (by intro h0; have := congrArg (fun v : E3 => v 0) h0; simp [n] at this)
    (by rintro ⟨a, ha⟩; have := congrArg (fun v : E3 => v 0) ha; simp [n, e2] at this)
    (by simp) ⟨p 0, mem 0⟩
  obtain ⟨F₁, F₂, a, -, -, hF, hS⟩ := this
  set k := ‖F₁‖ + 2 * a + 1
  have hp := mem k
  rw [hS] at hp
  obtain ⟨-, hsum⟩ := hp
  have hd1 : dist (p k) F₁ ≤ 2 * a := by linarith [dist_nonneg (x := p k) (y := F₂)]
  have hin : ⟪p k, e1⟫ = k := by simp [PiLp.inner_apply, Fin.sum_univ_three, p, e1]
  have hn1 : ‖e1‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, e1]
  have hle := abs_real_inner_le_norm (p k) e1
  rw [hin, hn1, mul_one] at hle
  have h3 := norm_sub_norm_le (p k) F₁
  rw [← dist_eq_norm] at h3
  have := le_abs_self k
  linarith

theorem c36_true : c36 := by
  intro c r m d hr hm hd
  have hd2 : 0 < r ^ 2 - d ^ 2 := by
    have := abs_lt.1 hd; nlinarith
  have key : ∀ y, ⟪m, y - c⟫ = d → dist y c ^ 2 = dist y (c + d • m) ^ 2 + d ^ 2 := by
    intro y hy
    rw [dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h0 : ⟪m, y - (c + d • m)⟫ = 0 := by
      rw [show y - (c + d • m) = (y - c) - d • m by abel, inner_sub_right, real_inner_smul_right, hy,
        real_inner_self_eq_norm_sq, hm]; ring
    have h0' : ⟪y - (c + d • m), m⟫ = 0 := by rw [real_inner_comm]; exact h0
    rw [show y - c = (y - (c + d • m)) + d • m by abel]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h0, h0']
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hm]; ring
  refine ⟨c + d • m, √(r ^ 2 - d ^ 2), Real.sqrt_pos.2 hd2, ?_, ?_⟩
  · rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hm]; ring
  ext y
  simp only [sc, mem_setOf_eq]
  constructor
  · rintro ⟨hy1, hy2⟩
    refine ⟨hy2, ?_⟩
    rw [← Real.sqrt_sq dist_nonneg]
    congr 1
    have := key y hy2
    rw [hy1] at this; linarith
  · rintro ⟨hy1, hy2⟩
    refine ⟨?_, hy1⟩
    have := key y hy1
    rw [hy2, Real.sq_sqrt hd2.le] at this
    exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 (by linarith)

theorem c38_true : c38 := by
  intro c r B ω hr hω x y hx hy hax hay t₁ s₁ τ hτ
  -- move both starting points to time 0
  set x' := pos B c ω t₁ x
  set y' := pos B c ω s₁ y
  have harcx : arc B c ω x t₁ τ = (fun u => pos B c ω u x') '' Icc 0 τ := by
    ext z; simp only [arc, mem_image, mem_Icc, x', pos_pos]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨t - t₁, ⟨by linarith, by linarith⟩, by congr 1; ring⟩
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨t₁ + u, ⟨by linarith, by linarith⟩, rfl⟩
  have harcy : arc B c ω y s₁ τ = (fun u => pos B c ω u y') '' Icc 0 τ := by
    ext z; simp only [arc, mem_image, mem_Icc, y', pos_pos]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨t - s₁, ⟨by linarith, by linarith⟩, by congr 1; ring⟩
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨s₁ + u, ⟨by linarith, by linarith⟩, rfl⟩
  have hcx : ctr B c x = ctr B c x' := by simp [ctr, x', ht_pos]
  have hcy : ctr B c y = ctr B c y' := by simp [ctr, y', ht_pos]
  rw [harcx, harcy, hcx, hcy]
  -- the horizontal parts of `x' - c`, `y' - c`
  set vx := x' - ctr B c x' with hvx
  set vy := y' - ctr B c y' with hvy
  have hx2 : ⟪B 2, vx⟫ = 0 := (ctr_co B c x').2.2
  have hy2 : ⟪B 2, vy⟫ = 0 := (ctr_co B c y').2.2
  have hx' : OffAxis B c x' := by
    intro ⟨s, hs⟩; apply hax
    refine ⟨s, ?_⟩
    have := congrArg (rotv B (-(ω * t₁))) hs
    rw [rotv_smul, rotv_B2, show x' - c = rotv B (ω * t₁) (x - c) from pos_sub B c ω t₁ x, rotv_rotv,
      neg_add_cancel, rotv_zero] at this
    exact this
  have hy' : OffAxis B c y' := by
    intro ⟨s, hs⟩; apply hay
    refine ⟨s, ?_⟩
    have := congrArg (rotv B (-(ω * s₁))) hs
    rw [rotv_smul, rotv_B2, show y' - c = rotv B (ω * s₁) (y - c) from pos_sub B c ω s₁ y, rotv_rotv,
      neg_add_cancel, rotv_zero] at this
    exact this
  have px := offaxis_pos B hx'
  have py := offaxis_pos B hy'
  have cx0 : ⟪B 0, vx⟫ = ⟪B 0, x' - c⟫ := (ctr_co B c x').1
  have cx1 : ⟪B 1, vx⟫ = ⟪B 1, x' - c⟫ := (ctr_co B c x').2.1
  have cy0 : ⟪B 0, vy⟫ = ⟪B 0, y' - c⟫ := (ctr_co B c y').1
  have cy1 : ⟪B 1, vy⟫ = ⟪B 1, y' - c⟫ := (ctr_co B c y').2.1
  set ρx := Real.sqrt (⟪B 0, vx⟫ ^ 2 + ⟪B 1, vx⟫ ^ 2)
  set ρy := Real.sqrt (⟪B 0, vy⟫ ^ 2 + ⟪B 1, vy⟫ ^ 2)
  have hρx : 0 < ρx := Real.sqrt_pos.2 (by rw [cx0, cx1]; exact px)
  have hρy : 0 < ρy := Real.sqrt_pos.2 (by rw [cy0, cy1]; exact py)
  set k := ρy / ρx
  have hk : 0 < k := div_pos hρy hρx
  obtain ⟨α, e0, e1⟩ := rotate_onto (k * ⟪B 0, vx⟫) (k * ⟪B 1, vx⟫) ⟪B 0, vy⟫ ⟪B 1, vy⟫ (by
    have h1 : ρx ^ 2 = ⟪B 0, vx⟫ ^ 2 + ⟪B 1, vx⟫ ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : ρy ^ 2 = ⟪B 0, vy⟫ ^ 2 + ⟪B 1, vy⟫ ^ 2 := Real.sq_sqrt (by positivity)
    have : k ^ 2 * ρx ^ 2 = ρy ^ 2 := by simp only [k]; field_simp
    nlinarith)
  have hmap : rotv B α (k • vx) = vy := by
    apply ext3 B
    · simp [inner_smul_right]; linarith [e0]
    · simp [inner_smul_right]; linarith [e1]
    · simp [inner_smul_right, hx2, hy2]
  let φ : E3 → E3 := fun z => ctr B c y' + rotv B α (k • (z - ctr B c x'))
  refine ⟨φ, k, hk, fun p q => ?_, by simp [φ, sub_self, smul_zero, rotv0], ?_⟩
  · simp only [φ, dist_eq_norm]
    rw [show ctr B c y' + rotv B α (k • (p - ctr B c x')) - (ctr B c y' + rotv B α (k • (q - ctr B c x')))
        = rotv B α (k • (p - q)) by rw [add_sub_add_left_eq_sub, ← rotv_sub, ← smul_sub]; congr 2; abel,
      norm_rotv, norm_smul,
      Real.norm_of_nonneg hk.le]
  · rw [← Set.image_comp]
    apply Set.image_congr
    intro u _
    simp only [Function.comp, φ]
    -- `pos u x' - ctr x' = rotv (ω u) vx`
    have hpx : pos B c ω u x' - ctr B c x' = rotv B (ω * u) vx := by
      rw [hvx, ctr_sub, rotv_sub, rotv_smul, rotv_B2]
      simp only [pos, ctr]
      abel
    have hpy : pos B c ω u y' = ctr B c y' + rotv B (ω * u) vy := by
      rw [hvy, ctr_sub, rotv_sub, rotv_smul, rotv_B2]
      simp only [pos, ctr]
      abel
    rw [hpx, hpy, ← hmap, ← rotv_smul, rotv_rotv, rotv_rotv, add_comm α]

theorem c39_true : c39 := by
  intro c r m₁ m₂ d₁ d₂ hr hm₁ hm₂ hd₁ hd₂ hne ⟨y₁, y₂, _, _, _, _, _, h1, h2⟩
  have e : d₁ • m₁ = d₂ • m₂ := add_left_cancel (h1.symm.trans h2)
  have en : |d₁| = |d₂| := by
    have := congrArg norm e
    rwa [norm_smul, norm_smul, hm₁, hm₂, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at this
  by_cases h0 : d₁ = 0
  · subst h0
    exact ⟨rfl, abs_eq_zero.mp (by rw [← en]; simp)⟩
  · exfalso
    apply hne
    rcases abs_eq_abs.mp en with h | h
    · subst h
      have : m₁ = m₂ := smul_right_injective E3 h0 e
      rw [this]
    · have : m₁ = -m₂ := by
        apply smul_right_injective E3 h0
        show d₁ • m₁ = d₁ • -m₂
        rw [e, smul_neg, h, neg_smul, neg_neg]
      ext y
      simp [sc, this, h, inner_neg_left]

theorem c41_true : c41 := by
  intro c r B ω m g d hr hω hm hg hd h
  obtain ⟨y₁, y₂, -, ⟨-, h1⟩, ⟨-, h2⟩, -, -, hmid⟩ := h 0
  have := Hb.mid_neg hmid.symm
  rw [this, inner_neg_right, h1] at h2
  linarith

theorem c44_true : c44 := by
  intro c r B ω m hr hω hm hob x hx t t'
  have hmp := Hb.not_mul_pos B hob.1
  have sh : ∀ s, (Rises (alt B c ω m x) s → Rises (alt B c ω m (pos B c ω s x)) 0) ∧
      (Sets (alt B c ω m x) s → Sets (alt B c ω m (pos B c ω s x)) 0) := by
    intro s
    refine ⟨fun hR => ?_, fun hS => ?_⟩
    · have := Hb.rises_shift hR
      simp only [Hb.alt_shift] at this
      exact this
    · have := Hb.sets_shift hS
      simp only [Hb.alt_shift] at this
      exact this
  have tw := Hb.twin B c ω m (pos B c ω t x) (pos B c ω t' x) hmp (by rw [Hb.dist_pos', Hb.dist_pos'])
    (by rw [Hb.ht_pos, Hb.ht_pos])
  refine ⟨fun hR hR' => ?_, fun hS hS' => ?_⟩
  · rcases tw hR.1 hR'.1 with e | e
    · exact e
    · exact (Hb.no_both_rise e ((sh t).1 hR) ((sh t').1 hR')).elim
  · rcases tw hS.1 hS'.1 with e | e
    · exact e
    · exact (Hb.no_both_set e ((sh t).2 hS) ((sh t').2 hS')).elim

theorem c47_true : c47 := by
  intro c r B ω m g hr hω hm hg _ _ x _ t
  have key : ∀ s, alt B c ω m (c - (x - c)) s = -alt B c ω m x s := by
    intro s
    simp only [alt, Hb.pos_sub]
    rw [show c - (x - c) - c = (-1 : ℝ) • (x - c) by rw [neg_one_smul]; abel, Hb.rotv_smul, inner_smul_right]
    ring
  exact Hb.rises_neg key t

end OldestOpen.Listed.r3u05
