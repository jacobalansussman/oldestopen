import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r2u01, half a: Autolycus, *On the Moving Sphere*; Eudemus fragments

Conventions.
* Space is `E3 := EuclideanSpace ℝ (Fin 3)`. A sphere has centre `c` and radius `r > 0`; its axis is the line
  through `c` along the unit vector `B 2` of an arbitrary orthonormal frame `B` (so every sphere and every axis is
  covered). Its poles are `c ± r • B 2`.
* Uniform rotation about the axis with angular speed `ω ≠ 0`: the point that is at `x` at time `0` is at
  `pos B c ω t x = c + rotv B (ω * t) (x - c)` at time `t`, where `rotv B θ` turns the `B 0`, `B 1` components through
  `θ` and fixes the `B 2` component.
* A fixed great circle (the horizon) is the sphere cut by the plane through `c` with unit normal `m`; the visible
  side is `⟪m, y - c⟫ > 0`. A parallel circle at height `h` is `par B c r h`. A great circle is *oblique* to the axis
  when its plane neither is perpendicular to the axis (`m` not a multiple of `B 2`) nor contains it
  (`⟪m, B 2⟫ ≠ 0`). Two circles on the sphere *touch* when they meet in exactly one point.
* "Rises" (resp. "sets") at time `t`: on the horizon at `t`, below (above) just before and above (below) just after.
* Similar arcs (Autolycus 2, 3): there is a similarity of space (ratio `k > 0`) taking the centre of one circle to
  the centre of the other and the one arc onto the other.
* Plane geometry is in `OldestOpen.Euclid.Pt`; area is Lebesgue measure (`OldestOpen.Euclid.area`). The segment
  `seg c r u d` of the circle (centre `c`, radius `r`) is the part of the disc with `⟪x - c, u⟫ ≥ d` (`‖u‖ = 1`,
  `|d| < r`); its base is the chord `PQ`. Similar segments (Eudemus, as defined in the same passage: "the same part
  of the circle") have equal ratio of segment area to disc area.
-/

namespace OldestOpen.Listed.r2u01

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory Set

local notation "⟪" x ", " y "⟫" => inner ℝ x y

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

/-! ### Statements -/

/-- autolycus-on-the-moving-sphere-def2 (Definitions 2). "If a point carried uniformly along some line traverses
two lines, the time in which it traverses the one has the same ratio to the time in which it traverses the other as
the line to the line." Uniform (Def. 1): in equal times equal lengths. The point's arc-length position `s t` is
strictly increasing (it is carried along the line). -/
def c01 : Prop :=
  ∀ s : ℝ → ℝ, StrictMono s → (∀ t₁ t₂ t₃ t₄, t₂ - t₁ = t₄ - t₃ → s t₂ - s t₁ = s t₄ - s t₃) →
    ∀ t₁ t₂ t₃ t₄, t₁ < t₂ → t₃ < t₄ → (t₂ - t₁) / (t₄ - t₃) = (s t₂ - s t₁) / (s t₄ - s t₃)

/-- autolycus-on-the-moving-sphere-1 (Prop. 1). "If a sphere turns uniformly about its own axis, all the points on
the surface of the sphere that are not on the axis will describe parallel circles having the same poles as the
sphere and moreover perpendicular to the axis." The path of `x` is the whole circle of the sphere in the plane
through `x` perpendicular to the axis, and keeps its distances to both poles. -/
def c02 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ), 0 < r → ω ≠ 0 → ∀ x, dist x c = r → OffAxis B c x →
    Set.range (fun t => pos B c ω t x) = par B c r ⟪B 2, x - c⟫ ∧
    ∀ t, dist (pos B c ω t x) (c + r • B 2) = dist x (c + r • B 2) ∧
      dist (pos B c ω t x) (c - r • B 2) = dist x (c - r • B 2)

/-- autolycus-on-the-moving-sphere-2 (Prop. 2). "If a sphere turns uniformly about its own axis, all the points on
its surface traverse the similar arcs of the parallel circles on which they are carried in equal time." Similar
arcs (each at most a full turn) take equal times. -/
def c03 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ), 0 < r → ω ≠ 0 → ∀ x y, dist x c = r → dist y c = r →
    OffAxis B c x → OffAxis B c y → ∀ t₁ τ s₁ τ', 0 < τ → τ ≤ 2 * π / |ω| → 0 < τ' → τ' ≤ 2 * π / |ω| →
    SimArc (ctr B c x) (ctr B c y) (arc B c ω x t₁ τ) (arc B c ω y s₁ τ') → τ = τ'

/-- autolycus-on-the-moving-sphere-3 (Prop. 3). "If a sphere turns uniformly about its own axis, the arcs of the
parallel circles on which they are carried that points traverse in equal time are similar." -/
def c04 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ), 0 < r → ω ≠ 0 → ∀ x y, dist x c = r → dist y c = r →
    OffAxis B c x → OffAxis B c y → ∀ t₁ s₁ τ, 0 ≤ τ →
    SimArc (ctr B c x) (ctr B c y) (arc B c ω x t₁ τ) (arc B c ω y s₁ τ)

/-- autolycus-on-the-moving-sphere-4 (Prop. 4). "If a great circle fixed in a sphere, being perpendicular to the
axis, bounds the invisible and the visible hemisphere, as the sphere turns about its own axis none of the points on
its surface will either set or rise, but those in the visible hemisphere are always visible, those in the invisible
always invisible." -/
def c05 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → (∃ s : ℝ, m = s • B 2) →
    ∀ x, dist x c = r →
      (¬ ∃ t₁ t₂, alt B c ω m x t₁ < 0 ∧ 0 < alt B c ω m x t₂) ∧
      (0 < ⟪m, x - c⟫ → ∀ t, 0 < alt B c ω m x t) ∧ (⟪m, x - c⟫ < 0 → ∀ t, alt B c ω m x t < 0)

/-- autolycus-on-the-moving-sphere-5 (Prop. 5). "If a circle through the poles of the sphere, fixed, bounds the
visible and the invisible, all the points on the surface of the sphere, as it turns, will both set and rise and will
be carried the equal time above the horizon and below the horizon." Points other than the poles (which lie on the
horizon); the times are measured over any one revolution. -/
def c06 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ⟪m, B 2⟫ = 0 →
    ∀ x, dist x c = r → OffAxis B c x →
      (∃ t₁ t₂, t₁ < t₂ ∧ alt B c ω m x t₁ < 0 ∧ 0 < alt B c ω m x t₂) ∧
      (∃ t₁ t₂, t₁ < t₂ ∧ 0 < alt B c ω m x t₁ ∧ alt B c ω m x t₂ < 0) ∧
      ∀ t₀, volume {t | t ∈ Ioc t₀ (t₀ + 2 * π / |ω|) ∧ 0 < alt B c ω m x t} =
        volume {t | t ∈ Ioc t₀ (t₀ + 2 * π / |ω|) ∧ alt B c ω m x t < 0}

/-- autolycus-on-the-moving-sphere-6 (Prop. 6). "If a great circle in a sphere, fixed, bounds the visible and the
invisible of the sphere, being oblique to the axis, it will touch two circles equal and parallel to one another, and
of these the one by the visible pole will be always visible, the one by the invisible pole always invisible." The two
circles are the parallels at heights `±h`; "always visible" is never below the horizon (it touches it at one
point). -/
def c07 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → Oblique B m →
    ∃ h, 0 < h ∧ h < r ∧ (∃! y, y ∈ par B c r h ∩ grc c r m) ∧ (∃! y, y ∈ par B c r (-h) ∩ grc c r m) ∧
      (∀ y ∈ par B c r (if 0 < ⟪m, B 2⟫ then h else -h), ∀ t, 0 ≤ alt B c ω m y t) ∧
      (∀ y ∈ par B c r (if 0 < ⟪m, B 2⟫ then -h else h), ∀ t, alt B c ω m y t ≤ 0)

/-- autolycus-on-the-moving-sphere-7 (Prop. 7). "If the horizon in the sphere, the circle bounding the visible and
the invisible, is oblique to the axis, the circles perpendicular to the axis and cutting the horizon always make
their risings and settings at the same points of the horizon, and moreover will be similarly inclined to the
horizon." Every point of such a circle that rises does so at one and the same point `a` of the horizon, every
point that sets at one and the same point `b`; and as the sphere turns the circle is carried onto itself: its
meeting points with the horizon and its plane (hence its inclination) never change. -/
def c08 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → Oblique B m →
    ∀ h, (∃ y₁ y₂, y₁ ≠ y₂ ∧ y₁ ∈ par B c r h ∩ grc c r m ∧ y₂ ∈ par B c r h ∩ grc c r m) →
      (∃ a b : E3, (∀ y ∈ par B c r h, ∀ t, Rises (alt B c ω m y) t → pos B c ω t y = a) ∧
        ∀ y ∈ par B c r h, ∀ t, Sets (alt B c ω m y) t → pos B c ω t y = b) ∧
      ∀ t, (fun y => pos B c ω t y) '' par B c r h = par B c r h ∧
        ((fun y => pos B c ω t y) '' par B c r h) ∩ grc c r m = par B c r h ∩ grc c r m

/-- autolycus-on-the-moving-sphere-8 (Prop. 8). "The great circles touching the same circles which the horizon also
touches will, as the sphere turns, coincide with the horizon." `G` (normal `g`) is carried with the sphere. -/
def c09 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 → Oblique B m →
    (∀ h, (∃! y, y ∈ par B c r h ∩ grc c r m) → ∃! y, y ∈ par B c r h ∩ grc c r g) →
    ∃ t, (fun y => pos B c ω t y) '' grc c r g = grc c r m

/-- autolycus-on-the-moving-sphere-9 (Prop. 9). "If a great circle in a sphere, oblique to the axis, bounds the
visible and the invisible, of the points rising together those towards the visible pole set later, and of those
setting together those towards the visible pole rise earlier." `x` nearer the visible pole than `y`: if they rise
together at `t₀`, `x` is still above when `y` next sets; if they set together, `x` is already above when `y` next
rises. -/
def c10 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → Oblique B m →
    ∀ x y, dist x c = r → dist y c = r →
      dist x (if 0 < ⟪m, B 2⟫ then c + r • B 2 else c - r • B 2) <
        dist y (if 0 < ⟪m, B 2⟫ then c + r • B 2 else c - r • B 2) → ∀ t₀,
      (Rises (alt B c ω m x) t₀ → Rises (alt B c ω m y) t₀ → ∀ s, t₀ < s → Sets (alt B c ω m y) s →
        (∀ u ∈ Ioo t₀ s, 0 < alt B c ω m y u) → ∀ u ∈ Ioc t₀ s, 0 < alt B c ω m x u) ∧
      (Sets (alt B c ω m x) t₀ → Sets (alt B c ω m y) t₀ → ∀ s, t₀ < s → Rises (alt B c ω m y) s →
        (∀ u ∈ Ioo t₀ s, alt B c ω m y u < 0) → 0 < alt B c ω m x s)

/-- autolycus-on-the-moving-sphere-10 (Prop. 10). "If a great circle in a sphere, oblique to the axis, bounds the
visible and the invisible, the circle through the poles of the sphere will be twice perpendicular to the horizon in
one revolution of the sphere." The circle through the poles has unit normal `g ⊥ B 2` and turns with the sphere;
perpendicular planes have perpendicular normals. Exactly two times in any revolution. -/
def c11 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 → Oblique B m →
    ⟪g, B 2⟫ = 0 → ∀ t₀,
      {t | t ∈ Ico t₀ (t₀ + 2 * π / |ω|) ∧ ⟪rotv B (ω * t) g, m⟫ = 0}.ncard = 2

/-- autolycus-on-the-moving-sphere-11 (Prop. 11). "If a great circle in a sphere, oblique to the axis, bounds the
visible and the invisible, and another oblique great circle touches greater circles than those the horizon touches,
it makes its risings and settings over the whole arc of the horizon between the parallel circles it touches." `G`
touches the parallel at height `h₁` (radius greater than that of the parallel at `h₂` touched by the horizon); the
points of the horizon that the turning `G` passes are exactly those between the parallels at `±h₁`. -/
def c12 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 → Oblique B m →
    Oblique B g → ∀ h₁ h₂, (∃! y, y ∈ par B c r h₁ ∩ grc c r g) → (∃! y, y ∈ par B c r h₂ ∩ grc c r m) →
    h₁ ^ 2 < h₂ ^ 2 →
    ∀ z ∈ grc c r m, (⟪B 2, z - c⟫ ^ 2 ≤ h₁ ^ 2 ↔ ∃ t, ∃ y ∈ grc c r g, pos B c ω t y = z)

/-- autolycus-on-the-moving-sphere-12 (Prop. 12). "If a fixed circle in a sphere always bisects some moving circle of
those in the sphere, neither of them being either perpendicular to the axis or through the poles of the sphere, each
of them will be a great circle." Fixed circle: plane `⟪m, y - c⟫ = d`; moving circle at time `t`: plane
`⟪rotv (ω t) g, y - c⟫ = e`, centre `c + e • rotv (ω t) g`. Bisecting: the two meeting points have that centre as
midpoint. "Through the poles" is through both poles. Great: `d = 0`, `e = 0`. -/
def c13 : Prop :=
  ∀ (c : E3) (r : ℝ) (B : Frame) (ω : ℝ) (m g : E3) (d e : ℝ), 0 < r → ω ≠ 0 → ‖m‖ = 1 → ‖g‖ = 1 →
    |d| < r → |e| < r → (¬ ∃ s : ℝ, m = s • B 2) → (¬ ∃ s : ℝ, g = s • B 2) →
    ¬ (⟪m, r • B 2⟫ = d ∧ ⟪m, -(r • B 2)⟫ = d) → ¬ (⟪g, r • B 2⟫ = e ∧ ⟪g, -(r • B 2)⟫ = e) →
    (∀ t, ∃ y₁ y₂, y₁ ≠ y₂ ∧ dist y₁ c = r ∧ dist y₂ c = r ∧ ⟪m, y₁ - c⟫ = d ∧ ⟪m, y₂ - c⟫ = d ∧
      ⟪rotv B (ω * t) g, y₁ - c⟫ = e ∧ ⟪rotv B (ω * t) g, y₂ - c⟫ = e ∧
      midpoint ℝ y₁ y₂ = c + e • rotv B (ω * t) g) →
    d = 0 ∧ e = 0

/-- eudemus-history-of-arithmetic-f1 (Porphyry, in Ptol. Harm. p. 112). "the ratios of the three consonances, the
fourth, the fifth and the octave, happen to lie in the first nine numbers: for 2, 3, 4 make nine." The ratios
`4 : 3`, `3 : 2`, `2 : 1` have their terms among `1, …, 9`, and `2 + 3 + 4 = 9`. -/
def c14 : Prop :=
  (∀ p ∈ ({(4, 3), (3, 2), (2, 1)} : Finset (ℕ × ℕ)), 1 ≤ p.2 ∧ p.1 ≤ 9) ∧ 2 + 3 + 4 = 9

/-- eudemus-history-of-geometry-g3 (Proclus, in Eucl. 299.1-5). "This theorem shows that when two straight lines
cut one another the vertical angles are equal; found first, as Eudemus says, by Thales." -/
def c19 : Prop :=
  ∀ a b c d e : Pt, Sbtw ℝ a e b → Sbtw ℝ c e d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
    ∠ a e c = ∠ d e b ∧ ∠ c e b = ∠ a e d

/-- eudemus-history-of-geometry-g4 (Proclus, in Eucl. 333.1-9). "On the given straight line and at the point on it
to construct a rectilineal angle equal to the given rectilineal angle. This problem too is rather a discovery of
Oenopides, as Eudemus says." -/
def c20 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → AffineIndependent ℝ ![D, C, E] →
    ∃ F : Pt, Constructible {A, B, C, D, E} F ∧ F ≠ A ∧ ∠ B A F = ∠ D C E

/-- eudemus-history-of-geometry-g5 (Proclus, in Eucl. 352.13-18). "Eudemus in his History of Geometry refers this
theorem to Thales" — the theorem of Elements I.26: two triangles with two angles equal to two angles and one side
equal to one side (adjoining or subtending the equal angles) have the remaining sides and angle equal. -/
def c21 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    ∠ A B C = ∠ D E F → ∠ B C A = ∠ E F D →
    (dist B C = dist E F ∨ dist A B = dist D E ∨ dist A C = dist D F) →
    dist A B = dist D E ∧ dist A C = dist D F ∧ dist B C = dist E F ∧ ∠ B A C = ∠ E D F

/-- eudemus-history-of-geometry-g6 (Proclus, in Eucl. 379.1-16). "Eudemus refers the discovery of this theorem to
the Pythagoreans, that every triangle has its interior angles equal to two right angles." -/
def c22 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A B C + ∠ B C A + ∠ C A B = π

open scoped Affine in
/-- eudemus-history-of-geometry-g7 (Proclus, in Eucl. 419.11-18). "To apply to the given straight line, in a given
rectilineal angle, a parallelogram equal to the given triangle." -/
def c23 : Prop :=
  ∀ A B P Q R X Y Z : Pt,
    A ≠ B → AffineIndependent ℝ ![P, Q, R] → AffineIndependent ℝ ![X, Y, Z] →
    ∃ M L : Pt,
      Constructible {A, B, P, Q, R, X, Y, Z} M ∧ Constructible {A, B, P, Q, R, X, Y, Z} L ∧
      AffineIndependent ℝ ![A, B, M] ∧
      line[ℝ, A, B] ∥ line[ℝ, L, M] ∧ line[ℝ, A, L] ∥ line[ℝ, B, M] ∧
      ∠ A B M = ∠ X Y Z ∧
      area (convexHull ℝ {A, B, M, L}) = area (convexHull ℝ {P, Q, R})

/-- The segment of the circle (centre `c`, radius `r`) on the side `u` of the chord at signed distance `d`. -/
def seg (c : Pt) (r : ℝ) (u : Pt) (d : ℝ) : Set Pt := {x | dist x c ≤ r ∧ d ≤ ⟪x - c, u⟫}

/-- `PQ` is the base (chord) of the segment `seg c r u d`. -/
def Chord (c : Pt) (r : ℝ) (u : Pt) (d : ℝ) (P Q : Pt) : Prop :=
  0 < r ∧ ‖u‖ = 1 ∧ |d| < r ∧ dist P c = r ∧ dist Q c = r ∧ P ≠ Q ∧ ⟪P - c, u⟫ = d ∧ ⟪Q - c, u⟫ = d

/-- eudemus-history-of-geometry-s1 (Simplicius, in Phys. 61.5-9). "He made his starting point, and set down first of
the things useful for them, that similar segments of circles have the same ratio to one another as their bases in
square; and this he showed from showing that the diameters have the same ratio in square as the circles." -/
def c24 : Prop :=
  (∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    area (Metric.closedBall c₁ r₁) / area (Metric.closedBall c₂ r₂) = (2 * r₁) ^ 2 / (2 * r₂) ^ 2) ∧
  (∀ (c₁ u₁ P₁ Q₁ c₂ u₂ P₂ Q₂ : Pt) (r₁ d₁ r₂ d₂ : ℝ), Chord c₁ r₁ u₁ d₁ P₁ Q₁ → Chord c₂ r₂ u₂ d₂ P₂ Q₂ →
    area (seg c₁ r₁ u₁ d₁) / area (Metric.closedBall c₁ r₁) =
      area (seg c₂ r₂ u₂ d₂) / area (Metric.closedBall c₂ r₂) →
    area (seg c₁ r₁ u₁ d₁) / area (seg c₂ r₂ u₂ d₂) = dist P₁ Q₁ ^ 2 / dist P₂ Q₂ ^ 2)

/-- eudemus-history-of-geometry-s2 (Simplicius, in Phys. 61.13-18). "Similar segments are those that are the same
part of the circle, as semicircle to semicircle and third to third; therefore similar segments also admit equal
angles. The angles of all semicircles are right, those of greater segments less than right, by as much as the
segments are greater than semicircles, and those of lesser greater, by as much as the segments are less." The angle
of a segment is `∠PXQ`, `X` on its arc. "By as much as" is the proportional law: the angle falls short of (exceeds) a
right angle by a fixed multiple of the amount by which the segment's arc exceeds (falls short of) the semicircle's;
the arc of `seg c r u d` measures `2 * arccos (d / r)` (central angle). -/
def c25 : Prop :=
  (∀ (c₁ u₁ P₁ Q₁ X₁ c₂ u₂ P₂ Q₂ X₂ : Pt) (r₁ d₁ r₂ d₂ : ℝ),
    Chord c₁ r₁ u₁ d₁ P₁ Q₁ → Chord c₂ r₂ u₂ d₂ P₂ Q₂ →
    dist X₁ c₁ = r₁ → d₁ < ⟪X₁ - c₁, u₁⟫ → dist X₂ c₂ = r₂ → d₂ < ⟪X₂ - c₂, u₂⟫ →
    (area (seg c₁ r₁ u₁ d₁) / area (Metric.closedBall c₁ r₁) =
        area (seg c₂ r₂ u₂ d₂) / area (Metric.closedBall c₂ r₂) → ∠ P₁ X₁ Q₁ = ∠ P₂ X₂ Q₂) ∧
    (area (seg c₁ r₁ u₁ d₁) / area (Metric.closedBall c₁ r₁) <
        area (seg c₂ r₂ u₂ d₂) / area (Metric.closedBall c₂ r₂) → ∠ P₂ X₂ Q₂ < ∠ P₁ X₁ Q₁)) ∧
  (∀ (c u P Q X : Pt) (r d : ℝ), Chord c r u d P Q → dist X c = r → d < ⟪X - c, u⟫ →
    (d = 0 → ∠ P X Q = π / 2) ∧
    (area (seg c r u 0) < area (seg c r u d) → ∠ P X Q < π / 2) ∧
    (area (seg c r u d) < area (seg c r u 0) → π / 2 < ∠ P X Q)) ∧
  ∃ k : ℝ, 0 < k ∧ ∀ (c u P Q X : Pt) (r d : ℝ), Chord c r u d P Q → dist X c = r → d < ⟪X - c, u⟫ →
    π / 2 - ∠ P X Q = k * (2 * Real.arccos (d / r) - π)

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

/-! ### Proofs: Autolycus -/

theorem c01_true : c01 := by
  intro s hs hu t₁ t₂ t₃ t₄ h12 h34
  have hadd : ∀ x y, s (x + y) - s 0 = (s x - s 0) + (s y - s 0) := by
    intro x y; have := hu x (x + y) 0 y (by ring); linarith
  let g : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => s x - s 0) hadd
  have hmono : Monotone g := fun a b hab => by
    show s a - s 0 ≤ s b - s 0
    linarith [hs.monotone hab]
  have hcont : Continuous g := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable g hmono.measurable
  have hlin : ∀ x, g x = x * g 1 := by
    intro x
    have := map_smul (g.toRealLinearMap hcont) x (1 : ℝ)
    simpa using this
  have key : ∀ x, s x = s 0 + x * (s 1 - s 0) := by
    intro x; have := hlin x; simp only [g, AddMonoidHom.mk'_apply] at this; linarith
  have hpos : 0 < s 1 - s 0 := sub_pos.2 (hs one_pos)
  rw [key t₁, key t₂, key t₃, key t₄,
    show s 0 + t₂ * (s 1 - s 0) - (s 0 + t₁ * (s 1 - s 0)) = (t₂ - t₁) * (s 1 - s 0) by ring,
    show s 0 + t₄ * (s 1 - s 0) - (s 0 + t₃ * (s 1 - s 0)) = (t₄ - t₃) * (s 1 - s 0) by ring,
    mul_div_mul_right _ _ hpos.ne']

theorem c02_true : c02 := by
  intro c r B ω hr hω x hx hax
  refine ⟨?_, fun t => ?_⟩
  · ext y
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨by rw [dist_pos', hx], ht_pos B c ω t x⟩
    · rintro ⟨hy, hh⟩
      exact orbit_onto B c ω hω (hx.trans hy.symm) hh.symm
  · have e : ∀ s : ℝ, pos B c ω t x - (c + s • B 2) = rotv B (ω * t) (x - (c + s • B 2)) := by
      intro s
      rw [show x - (c + s • B 2) = (x - c) - s • B 2 by abel, rotv_sub, rotv_smul, rotv_B2, ← pos_sub]
      abel
    have e' : ∀ s : ℝ, c - s • B 2 = c + (-s) • B 2 := fun s => by rw [neg_smul, sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, e, norm_rotv]
    · rw [e', dist_eq_norm, dist_eq_norm, e, norm_rotv]

theorem c04_true : c04 := by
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

theorem c05_true : c05 := by
  intro c r B ω m hr hω hm ⟨s, hs⟩ x hx
  have hc : ∀ t, alt B c ω m x t = ⟪m, x - c⟫ := by
    intro t; simp only [alt, hs, real_inner_smul_left, ht_pos]
  refine ⟨?_, fun h t => by rw [hc]; exact h, fun h t => by rw [hc]; exact h⟩
  rintro ⟨t₁, t₂, h1, h2⟩
  rw [hc] at h1 h2; linarith

/-- The altitude of a turning point as `R cos (ω t - φ) + K`. -/
private lemma alt_form (B : Frame) (c : E3) (ω : ℝ) (m x : E3) :
    ∃ R φ, 0 ≤ R ∧ R ^ 2 = (⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2) * (⟪B 0, x - c⟫ ^ 2 + ⟪B 1, x - c⟫ ^ 2) ∧
      ∀ t, alt B c ω m x t = R * cos (ω * t - φ) + ⟪B 2, m⟫ * ⟪B 2, x - c⟫ := by
  set A := ⟪B 0, m⟫ * ⟪B 0, x - c⟫ + ⟪B 1, m⟫ * ⟪B 1, x - c⟫
  set A' := ⟪B 1, m⟫ * ⟪B 0, x - c⟫ - ⟪B 0, m⟫ * ⟪B 1, x - c⟫
  set R := Real.sqrt (A ^ 2 + A' ^ 2)
  have hR : R ^ 2 = A ^ 2 + A' ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨φ, h0, h1⟩ := rotate_onto R 0 A A' (by rw [hR]; ring)
  refine ⟨R, φ, Real.sqrt_nonneg _, by rw [hR]; ring, fun t => ?_⟩
  simp only [alt, pos_sub]
  rw [inner_eq B m]
  simp only [r0, r1, r2, cos_sub]
  simp only [mul_zero, sub_zero, zero_mul, add_zero] at h0 h1
  rw [show R * (cos (ω * t) * cos φ + sin (ω * t) * sin φ) = (R * cos φ) * cos (ω * t) + (R * sin φ) * sin (ω * t)
    by ring, h0, h1]
  ring

private lemma half_turn (ω : ℝ) (hω : ω ≠ 0) (t φ : ℝ) :
    cos (ω * (t + π / |ω|) - φ) = - cos (ω * t - φ) := by
  rcases lt_or_gt_of_ne hω with h | h
  · rw [abs_of_neg h, show ω * (t + π / -ω) - φ = (ω * t - φ) - π by field_simp; ring, cos_sub_pi]
  · rw [abs_of_pos h, show ω * (t + π / ω) - φ = (ω * t - φ) + π by field_simp; ring, cos_add_pi]

private lemma meas_eq (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) (hT : 0 < T)
    (hanti : ∀ t, f (t + T / 2) = - f t) (t₀ : ℝ) :
    volume {t | t ∈ Ioc t₀ (t₀ + T) ∧ 0 < f t} = volume {t | t ∈ Ioc t₀ (t₀ + T) ∧ f t < 0} := by
  set P := {t | 0 < f t}
  set N := {t | f t < 0}
  have hPm : MeasurableSet P := (isOpen_lt continuous_const hf).measurableSet
  have hNm : MeasurableSet N := (isOpen_lt hf continuous_const).measurableSet
  have hperf : ∀ t, f (t + T) = f t := by
    intro t
    have h1 := hanti t
    have h2 := hanti (t + T / 2)
    rw [show t + T / 2 + T / 2 = t + T by ring, h1, neg_neg] at h2
    exact h2
  have hper : Function.Periodic (P.indicator (1 : ℝ → ℝ)) T := by
    intro t; simp only [Set.indicator, P, mem_setOf_eq, hperf, Pi.one_apply]
  have hshift : ∀ t, N.indicator (1 : ℝ → ℝ) t = P.indicator 1 (t + T / 2) := by
    intro t; simp only [Set.indicator, P, N, mem_setOf_eq, hanti, neg_pos, Pi.one_apply]
  have hint : ∀ S : Set ℝ, MeasurableSet S →
      volume.real {t | t ∈ Ioc t₀ (t₀ + T) ∧ t ∈ S} = ∫ t in t₀..t₀ + T, S.indicator (1 : ℝ → ℝ) t := by
    intro S hS
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator_one hS, Measure.real_def,
      Measure.real_def, Measure.restrict_apply hS]
    congr 2; ext t; simp [and_comm]
  have hfin : ∀ S : Set ℝ, volume {t | t ∈ Ioc t₀ (t₀ + T) ∧ t ∈ S} ≠ ⊤ := fun S =>
    ((measure_mono (fun t (ht : t ∈ {t | t ∈ Ioc t₀ (t₀ + T) ∧ t ∈ S}) => ht.1)).trans_lt
      measure_Ioc_lt_top).ne
  have e1 := hint P hPm
  have e2 := hint N hNm
  have e3 : ∫ t in t₀..t₀ + T, N.indicator (1 : ℝ → ℝ) t = ∫ t in t₀..t₀ + T, P.indicator (1 : ℝ → ℝ) t := by
    simp_rw [hshift]
    rw [intervalIntegral.integral_comp_add_right, show t₀ + T + T / 2 = (t₀ + T / 2) + T by ring,
      hper.intervalIntegral_add_eq (t₀ + T / 2) t₀]
  have : volume.real {t | t ∈ Ioc t₀ (t₀ + T) ∧ t ∈ P} = volume.real {t | t ∈ Ioc t₀ (t₀ + T) ∧ t ∈ N} := by
    rw [e1, e2, e3]
  rw [Measure.real_def, Measure.real_def] at this
  exact (ENNReal.toReal_eq_toReal_iff' (hfin P) (hfin N)).1 this

theorem c06_true : c06 := by
  intro c r B ω m hr hω hm hmn x hx hax
  obtain ⟨R, φ, hR0, hR, hf⟩ := alt_form B c ω m x
  have hm2 : ⟪B 2, m⟫ = 0 := by rw [real_inner_comm]; exact hmn
  have hmm : ⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2 = 1 := by have := nsq B m; rw [hm, hm2] at this; linarith
  have hRp : 0 < R := by
    have := offaxis_pos B hax
    rw [hmm, one_mul] at hR
    exact lt_of_le_of_ne hR0 (fun h => by rw [← h] at hR; linarith)
  have hf' : ∀ t, alt B c ω m x t = R * cos (ω * t - φ) := fun t => by rw [hf, hm2, zero_mul, add_zero]
  have hanti : ∀ t, alt B c ω m x (t + π / |ω|) = - alt B c ω m x t := by
    intro t; rw [hf', hf', half_turn ω hω]; ring
  have hp : 0 < π / |ω| := div_pos pi_pos (abs_pos.2 hω)
  set t₀ := φ / ω
  have h0 : alt B c ω m x t₀ = R := by rw [hf', show ω * t₀ - φ = 0 by simp [t₀]; field_simp; ring]; simp
  have h1 : alt B c ω m x (t₀ + π / |ω|) = -R := by rw [hanti, h0]
  have h2 : alt B c ω m x (t₀ + π / |ω| + π / |ω|) = R := by rw [hanti, h1, neg_neg]
  refine ⟨⟨t₀ + π / |ω|, t₀ + π / |ω| + π / |ω|, by linarith, by rw [h1]; linarith, by rw [h2]; exact hRp⟩,
    ⟨t₀, t₀ + π / |ω|, by linarith, by rw [h0]; exact hRp, by rw [h1]; linarith⟩, fun s => ?_⟩
  have hc : Continuous (alt B c ω m x) := by
    have : alt B c ω m x = fun t => R * cos (ω * t - φ) := funext hf'
    rw [this]; fun_prop
  exact meas_eq _ hc (2 * π / |ω|) (by positivity) (fun t => by
    rw [show 2 * π / |ω| / 2 = π / |ω| by ring]; exact hanti t) s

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

theorem c07_true : c07 := by
  intro c r B ω m hr hω hm ⟨hno, hk⟩
  have hmp := not_mul_pos B hno
  set k := ⟪m, B 2⟫
  have hk2 : ⟪B 2, m⟫ = k := real_inner_comm _ _
  have hmm : ⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2 + k ^ 2 = 1 := by have := nsq B m; rw [hm, hk2] at this; linarith
  set mp := ⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2
  have hkp : 0 < k ^ 2 := by positivity
  have hmp1 : mp < 1 := by linarith
  set h := r * Real.sqrt mp
  have hsq : Real.sqrt mp ^ 2 = mp := Real.sq_sqrt hmp.le
  have hs1 : Real.sqrt mp < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hmp1
  have hh2 : h ^ 2 = mp * r ^ 2 := by simp only [h]; rw [mul_pow, hsq]; ring
  have hpos : 0 < h := mul_pos hr (Real.sqrt_pos.2 hmp)
  -- every point of the parallel at height `hv` with `k * hv = |k| * h` is never below the horizon
  have above : ∀ hv : ℝ, hv ^ 2 = h ^ 2 → 0 ≤ k * hv - |k| * h → ∀ y ∈ par B c r hv, ∀ t,
      0 ≤ alt B c ω m y t := by
    intro hv hv2 hkv y ⟨hy, hyh⟩ t
    set z := pos B c ω t y
    have hz : dist z c = r := by rw [dist_pos', hy]
    have hzh : ⟪B 2, z - c⟫ = hv := by rw [ht_pos, hyh]
    have hd := dsq B z c
    rw [hz, hzh] at hd
    show 0 ≤ ⟪m, z - c⟫
    rw [inner_eq B m, hzh, hk2]
    set a := ⟪B 0, z - c⟫
    set b := ⟪B 1, z - c⟫
    have cs : (⟪B 0, m⟫ * a + ⟪B 1, m⟫ * b) ^ 2 ≤ (|k| * h) ^ 2 := by
      have lag : (⟪B 0, m⟫ * a + ⟪B 1, m⟫ * b) ^ 2 + (⟪B 0, m⟫ * b - ⟪B 1, m⟫ * a) ^ 2 = mp * (a ^ 2 + b ^ 2) := by
        simp only [mp]; ring
      have : a ^ 2 + b ^ 2 = r ^ 2 - hv ^ 2 := by linarith
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (⟪B 0, m⟫ * b - ⟪B 1, m⟫ * a)]
    have := (abs_le_of_sq_le_sq' cs (by positivity)).1
    linarith
  have below : ∀ hv : ℝ, hv ^ 2 = h ^ 2 → k * hv + |k| * h ≤ 0 → ∀ y ∈ par B c r hv, ∀ t,
      alt B c ω m y t ≤ 0 := by
    intro hv hv2 hkv y ⟨hy, hyh⟩ t
    set z := pos B c ω t y
    have hz : dist z c = r := by rw [dist_pos', hy]
    have hzh : ⟪B 2, z - c⟫ = hv := by rw [ht_pos, hyh]
    have hd := dsq B z c
    rw [hz, hzh] at hd
    show ⟪m, z - c⟫ ≤ 0
    rw [inner_eq B m, hzh, hk2]
    set a := ⟪B 0, z - c⟫
    set b := ⟪B 1, z - c⟫
    have cs : (⟪B 0, m⟫ * a + ⟪B 1, m⟫ * b) ^ 2 ≤ (|k| * h) ^ 2 := by
      have lag : (⟪B 0, m⟫ * a + ⟪B 1, m⟫ * b) ^ 2 + (⟪B 0, m⟫ * b - ⟪B 1, m⟫ * a) ^ 2 = mp * (a ^ 2 + b ^ 2) := by
        simp only [mp]; ring
      have : a ^ 2 + b ^ 2 = r ^ 2 - hv ^ 2 := by linarith
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (⟪B 0, m⟫ * b - ⟪B 1, m⟫ * a)]
    have := (abs_le_of_sq_le_sq' cs (by positivity)).2
    linarith
  refine ⟨h, hpos, ?_, (touch_iff B c r hr m hm hmp h).2 hh2, (touch_iff B c r hr m hm hmp (-h)).2
    (by rw [neg_sq]; exact hh2), ?_, ?_⟩
  · calc h = r * Real.sqrt mp := rfl
      _ < r * 1 := by gcongr
      _ = r := mul_one r
  · split_ifs with hk0
    · exact above h rfl (by rw [abs_of_pos hk0]; simp)
    · exact above (-h) (neg_sq h) (by rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hk0) hk)]; ring_nf; simp)
  · split_ifs with hk0
    · exact below (-h) (neg_sq h) (by rw [abs_of_pos hk0]; ring_nf; simp)
    · exact below h rfl (by rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hk0) hk)]; ring_nf; simp)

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

theorem c08_true : c08 := by
  intro c r B ω m hr hω hm hob h _
  refine ⟨?_, fun t => by rw [image_par]; exact ⟨rfl, rfl⟩⟩
  have hmp := not_mul_pos B hob.1
  have exU : ∀ P : E3 → Prop, (∀ z z', P z → P z' → z = z') → ∃ a, ∀ z, P z → z = a := by
    intro P hP
    by_cases hx : ∃ z, P z
    · obtain ⟨z, hz⟩ := hx
      exact ⟨z, fun z' hz' => hP z' z hz' hz⟩
    · push_neg at hx
      exact ⟨0, fun z hz => absurd hz (hx z)⟩
  have mem : ∀ y ∈ par B c r h, ∀ t, pos B c ω t y ∈ par B c r h :=
    fun y hy t => ⟨by rw [dist_pos', hy.1], by rw [ht_pos, hy.2]⟩
  obtain ⟨a, ha⟩ := exU (fun z => z ∈ par B c r h ∧ ⟪m, z - c⟫ = 0 ∧ Rises (alt B c ω m z) 0) (by
    rintro z z' ⟨hz, hz0, hzR⟩ ⟨hz', hz0', hzR'⟩
    rcases twin B c ω m z z' hmp (by rw [hz.1, hz'.1]) (by rw [hz.2, hz'.2]) hz0 hz0' with e | e
    · exact e
    · exact (no_both_rise e hzR hzR').elim)
  obtain ⟨b, hb⟩ := exU (fun z => z ∈ par B c r h ∧ ⟪m, z - c⟫ = 0 ∧ Sets (alt B c ω m z) 0) (by
    rintro z z' ⟨hz, hz0, hzR⟩ ⟨hz', hz0', hzR'⟩
    rcases twin B c ω m z z' hmp (by rw [hz.1, hz'.1]) (by rw [hz.2, hz'.2]) hz0 hz0' with e | e
    · exact e
    · exact (no_both_set e hzR hzR').elim)
  refine ⟨a, b, fun y hy t hR => ha _ ⟨mem y hy t, hR.1, ?_⟩, fun y hy t hS => hb _ ⟨mem y hy t, hS.1, ?_⟩⟩
  · have := rises_shift hR
    simp only [alt_shift] at this
    exact this
  · have := sets_shift hS
    simp only [alt_shift] at this
    exact this

private lemma image_grc (B : Frame) (c : E3) (r ω t : ℝ) (g m : E3) (hgm : rotv B (ω * t) g = m) :
    (fun y => pos B c ω t y) '' grc c r g = grc c r m := by
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hyg⟩, rfl⟩
    refine ⟨by rw [dist_pos', hy], ?_⟩
    rw [pos_sub, ← hgm, inner_rotv, hyg]
  · rintro ⟨hz, hzm⟩
    refine ⟨pos B c ω (-t) z, ⟨by rw [dist_pos', hz], ?_⟩, by simp only [pos_pos, neg_add_cancel, pos_zero]⟩
    rw [← inner_rotv B (ω * t), hgm, pos_sub, rotv_rotv, show ω * t + ω * -t = 0 by ring, rotv_zero, hzm]

private lemma grc_neg (c : E3) (r : ℝ) (g : E3) : grc c r (-g) = grc c r g := by
  ext y; simp [grc, inner_neg_left]

theorem c09_true : c09 := by
  intro c r B ω m g hr hω hm hg ⟨hno, hk⟩ hyp
  have hmp := not_mul_pos B hno
  set k := ⟪m, B 2⟫
  have hk2 : ⟪B 2, m⟫ = k := real_inner_comm _ _
  have hmm : ⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2 + k ^ 2 = 1 := by have := nsq B m; rw [hm, hk2] at this; linarith
  have hgg : ⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2 + ⟪B 2, g⟫ ^ 2 = 1 := by have := nsq B g; rw [hg] at this; linarith
  set h0 := r * Real.sqrt (⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2)
  have hh0 : h0 ^ 2 = (⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2) * r ^ 2 := by
    simp only [h0]; rw [mul_pow, Real.sq_sqrt hmp.le]; ring
  have h0pos : 0 < h0 := mul_pos hr (Real.sqrt_pos.2 hmp)
  have tg := hyp h0 ((touch_iff B c r hr m hm hmp h0).2 hh0)
  -- `G` is not the equator
  have hgp : 0 < ⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2 := by
    by_contra hle
    have h0' : ⟪B 0, g⟫ = 0 := by nlinarith [sq_nonneg ⟪B 0, g⟫, sq_nonneg ⟪B 1, g⟫]
    have h1' : ⟪B 1, g⟫ = 0 := by nlinarith [sq_nonneg ⟪B 0, g⟫, sq_nonneg ⟪B 1, g⟫]
    obtain ⟨y, ⟨⟨-, hyh⟩, -, hyg⟩, -⟩ := tg
    rw [inner_eq B g, h0', h1', hyh] at hyg
    have : ⟪B 2, g⟫ ≠ 0 := by intro h; rw [h0', h1', h] at hgg; norm_num at hgg
    have := mul_ne_zero this h0pos.ne'
    exact this (by linarith)
  have e := (touch_iff B c r hr g hg hgp h0).1 tg
  rw [hh0] at e
  have egp : ⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2 = ⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2 :=
    (mul_right_cancel₀ (by positivity) e).symm
  have egn : ⟪B 2, g⟫ ^ 2 = k ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 egn with hs | hs
  · obtain ⟨θ, e0, e1⟩ := rotate_onto ⟪B 0, g⟫ ⟪B 1, g⟫ ⟪B 0, m⟫ ⟪B 1, m⟫ egp
    refine ⟨θ / ω, image_grc B c r ω _ g m ?_⟩
    rw [mul_div_cancel₀ θ hω]
    apply ext3 B <;> simp [e0, e1, hs, hk2]
  · obtain ⟨θ, e0, e1⟩ := rotate_onto ⟪B 0, g⟫ ⟪B 1, g⟫ (-⟪B 0, m⟫) (-⟪B 1, m⟫) (by rw [egp]; ring)
    refine ⟨θ / ω, ?_⟩
    rw [← grc_neg c r m]
    apply image_grc B c r ω _ g (-m)
    rw [mul_div_cancel₀ θ hω]
    apply ext3 B <;> simp [inner_neg_right, e0, e1, hs, hk2]

/-- `⟪rotv θ g, m⟫` as `R cos (θ - φ) + K`. -/
private lemma rot_form (B : Frame) (g m : E3) :
    ∃ R φ, 0 ≤ R ∧ R ^ 2 = (⟪B 0, m⟫ ^ 2 + ⟪B 1, m⟫ ^ 2) * (⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2) ∧
      ∀ θ, ⟪rotv B θ g, m⟫ = R * cos (θ - φ) + ⟪B 2, m⟫ * ⟪B 2, g⟫ := by
  obtain ⟨R, φ, h0, h1, h2⟩ := alt_form B 0 1 m g
  refine ⟨R, φ, h0, by simpa using h1, fun θ => ?_⟩
  have := h2 θ
  simp only [alt, pos, sub_zero, zero_add, one_mul] at this
  rw [real_inner_comm, this]

theorem c11_true : c11 := by
  intro c r B ω m g hr hω hm hg ⟨hno, hk⟩ hgn t₀
  have hmp := not_mul_pos B hno
  have hg2 : ⟪B 2, g⟫ = 0 := by rw [real_inner_comm]; exact hgn
  have hgg : ⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2 = 1 := by have := nsq B g; rw [hg, hg2] at this; linarith
  obtain ⟨R, φ, hR0, hR, hf⟩ := rot_form B g m
  rw [hgg, mul_one] at hR
  have hRp : 0 < R := lt_of_le_of_ne hR0 (fun h => by rw [← h] at hR; linarith)
  set H := π / |ω|
  have hH : 0 < H := div_pos pi_pos (abs_pos.2 hω)
  set ts := (φ + π / 2) / ω
  -- zeros
  have zero_iff : ∀ t, ⟪rotv B (ω * t) g, m⟫ = 0 ↔ ∃ j : ℤ, t = ts + j * H := by
    intro t
    rw [hf, hg2, mul_zero, add_zero, mul_eq_zero, or_iff_right hRp.ne', Real.cos_eq_zero_iff]
    constructor
    · rintro ⟨j, hj⟩
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · refine ⟨-j, ?_⟩
        simp only [ts, H, abs_of_neg hneg]; push_cast
        field_simp; linarith
      · refine ⟨j, ?_⟩
        simp only [ts, H, abs_of_pos hpos]
        field_simp; linarith
    · rintro ⟨j, rfl⟩
      rcases lt_or_gt_of_ne hω with hneg | hpos
      · refine ⟨-j, ?_⟩
        simp only [ts, H, abs_of_neg hneg]; push_cast
        field_simp; ring
      · refine ⟨j, ?_⟩
        simp only [ts, H, abs_of_pos hpos]
        field_simp; ring
  set x := (t₀ - ts) / H
  set j₀ := ⌈x⌉
  have hT : 2 * π / |ω| = 2 * H := by simp only [H]; ring
  have hset : {t | t ∈ Ico t₀ (t₀ + 2 * π / |ω|) ∧ ⟪rotv B (ω * t) g, m⟫ = 0} =
      {ts + j₀ * H, ts + (j₀ + 1 : ℤ) * H} := by
    ext t
    simp only [mem_setOf_eq, mem_Ico, zero_iff, hT, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, j, rfl⟩
      have l1 : x ≤ j := by simp only [x]; rw [div_le_iff₀ hH]; linarith
      have l2 : (j : ℝ) < x + 2 := by
        simp only [x]; rw [← sub_lt_iff_lt_add, lt_div_iff₀ hH]; linarith
      have a1 : j₀ ≤ j := Int.ceil_le.2 l1
      have a2 : (j : ℝ) < j₀ + 2 := lt_of_lt_of_le l2 (by linarith [Int.le_ceil x])
      have a2' : j < j₀ + 2 := by exact_mod_cast a2
      rcases (show j = j₀ ∨ j = j₀ + 1 by omega) with h | h
      · left; rw [h]
      · right; rw [h]
    · have c1 : x ≤ j₀ := Int.le_ceil x
      have c2 : (j₀ : ℝ) < x + 1 := Int.ceil_lt_add_one x
      have d1 : t₀ ≤ ts + j₀ * H := by
        have := mul_le_mul_of_nonneg_right c1 hH.le
        simp only [x, div_mul_cancel₀ _ hH.ne'] at this; linarith
      have d2 : ts + j₀ * H < t₀ + H := by
        have := mul_lt_mul_of_pos_right c2 hH
        simp only [x, add_mul, div_mul_cancel₀ _ hH.ne', one_mul] at this; linarith
      rintro (rfl | rfl)
      · exact ⟨⟨d1, by linarith⟩, j₀, rfl⟩
      · refine ⟨⟨?_, ?_⟩, j₀ + 1, rfl⟩ <;> push_cast <;> linarith
  rw [hset, Set.ncard_pair]
  intro h
  have : (j₀ : ℝ) * H = (j₀ + 1 : ℤ) * H := by linarith
  push_cast at this
  linarith

theorem c12_true : c12 := by
  intro c r B ω m g hr hω hm hg _ ⟨hgno, hgk⟩ h₁ h₂ ht₁ _ _ z ⟨hz, hzm⟩
  have hgp := not_mul_pos B hgno
  have e1 := (touch_iff B c r hr g hg hgp h₁).1 ht₁
  refine ⟨fun hzh => ?_, ?_⟩
  swap
  · rintro ⟨t, y, ⟨hy, hyg⟩, rfl⟩
    rw [ht_pos, e1]
    have hyd := dsq B y c
    rw [hy] at hyd
    rw [inner_eq B g] at hyg
    have hg1 := nsq B g
    rw [hg] at hg1
    have key : (⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2) * r ^ 2 - ⟪B 2, y - c⟫ ^ 2 =
        (⟪B 0, g⟫ * ⟪B 1, y - c⟫ - ⟪B 1, g⟫ * ⟪B 0, y - c⟫) ^ 2 := by
      linear_combination (⟪B 0, g⟫ ^ 2 + ⟪B 1, g⟫ ^ 2) * hyd - ⟪B 2, y - c⟫ ^ 2 * hg1 +
        (⟪B 0, g⟫ * ⟪B 0, y - c⟫ + ⟪B 1, g⟫ * ⟪B 1, y - c⟫ - ⟪B 2, g⟫ * ⟪B 2, y - c⟫) * hyg
    nlinarith [sq_nonneg (⟪B 0, g⟫ * ⟪B 1, y - c⟫ - ⟪B 1, g⟫ * ⟪B 0, y - c⟫)]
  set g0 := ⟪B 0, g⟫
  set g1 := ⟪B 1, g⟫
  set gn := ⟪B 2, g⟫
  set gp := g0 ^ 2 + g1 ^ 2
  have hg1 : gp + gn ^ 2 = 1 := by have := nsq B g; rw [hg] at this; simp only [gp, g0, g1, gn]; linarith
  set hz' := ⟪B 2, z - c⟫
  have hdisc : 0 ≤ gp * r ^ 2 - hz' ^ 2 := by linarith
  set μ := Real.sqrt (gp * r ^ 2 - hz' ^ 2) / gp
  set lam := -(gn * hz' / gp)
  have hμ : μ ^ 2 * gp ^ 2 = gp * r ^ 2 - hz' ^ 2 := by
    simp only [μ]; rw [div_pow, Real.sq_sqrt hdisc]; field_simp
  set a := lam * g0 - μ * g1
  set b := lam * g1 + μ * g0
  let y := c + (a • B 0 + b • B 1 + hz' • B 2)
  have yc : y - c = a • B 0 + b • B 1 + hz' • B 2 := by simp [y]
  have c0 : ⟪B 0, y - c⟫ = a := by rw [yc]; simp [inner_add_right, inner_smul_right, bij]
  have c1 : ⟪B 1, y - c⟫ = b := by rw [yc]; simp [inner_add_right, inner_smul_right, bij]
  have c2 : ⟪B 2, y - c⟫ = hz' := by rw [yc]; simp [inner_add_right, inner_smul_right, bij]
  have hab : a ^ 2 + b ^ 2 = (lam ^ 2 + μ ^ 2) * gp := by simp only [a, b, gp]; ring
  have hlam : lam ^ 2 * gp = gn ^ 2 * hz' ^ 2 / gp := by simp only [lam]; field_simp
  have hzd := dsq B z c
  rw [hz] at hzd
  have hyd : dist y c = r := by
    have h1 := dsq B y c
    rw [c0, c1, c2] at h1
    have : dist y c ^ 2 = r ^ 2 := by
      rw [h1, hab]
      have : μ ^ 2 * gp = (gp * r ^ 2 - hz' ^ 2) / gp := by
        field_simp; linarith [hμ]
      rw [add_mul, hlam, this]
      field_simp
      nlinarith [hg1]
    exact (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 this
  have hyg : ⟪g, y - c⟫ = 0 := by
    rw [inner_eq B g, c0, c1, c2]
    simp only [a, b, lam]; field_simp; ring
  obtain ⟨t, ht⟩ := orbit_onto B c ω hω (x := y) (y := z) (by rw [hyd, hz]) (by rw [c2])
  exact ⟨t, y, ⟨hyd, hyg⟩, ht⟩

theorem c13_true : c13 := by
  intro c r B ω m g d e hr hω hm hg hd he hmno hgno _ _ hbis
  have hmp := not_mul_pos B hmno
  have hgp := not_mul_pos B hgno
  obtain ⟨R, φ, hR0, hR, hf⟩ := rot_form B g m
  have hRp : 0 < R := lt_of_le_of_ne hR0 (fun h => by
    rw [← h] at hR; have := mul_pos hmp hgp; linarith)
  set K := ⟪B 2, m⟫ * ⟪B 2, g⟫
  have key : ∀ θ, e * (R * cos (θ - φ) + K) = d := by
    intro θ
    obtain ⟨y₁, y₂, -, -, -, h1, h2, -, -, hmid⟩ := hbis (θ / ω)
    rw [mul_div_cancel₀ θ hω] at hmid
    have : ⟪m, midpoint ℝ y₁ y₂ - c⟫ = d := by
      rw [midpoint_eq_smul_add, show (⅟2 : ℝ) • (y₁ + y₂) - c = (1 / 2 : ℝ) • ((y₁ - c) + (y₂ - c)) by
        rw [invOf_eq_inv]; module, inner_smul_right, inner_add_right, h1, h2]; ring
    rw [hmid, add_sub_cancel_left, inner_smul_right, real_inner_comm, hf] at this
    exact this
  have k1 := key φ
  have k2 := key (φ + π)
  simp only [sub_self, cos_zero, add_sub_cancel_left, cos_pi] at k1 k2
  have he0 : e = 0 := by
    have : e * R = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hRp.ne'
  refine ⟨?_, he0⟩
  rw [he0, zero_mul] at k1; exact k1.symm

/-! ### Proofs: Eudemus -/

theorem c14_true : c14 := by
  refine ⟨?_, rfl⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

theorem c19_true : c19 := BookI.Prop15_true

theorem c20_true : c20 := BookI.Prop23_true

theorem c21_true : c21 := BookI.Prop26_true

theorem c22_true : c22 := by
  intro A B C hT
  have hAB : A ≠ B := hT.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  exact angle_add_angle_add_angle_eq_pi C hAB.symm

theorem c23_true : c23 := BookI.Prop44_true

/-! Plane segments -/

private lemma inner_pt (x y : Pt) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring

private lemma nsq_pt (x : Pt) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pt]; ring

private lemma seg_closed (c : Pt) (r : ℝ) (u : Pt) (d : ℝ) : IsClosed (seg c r u d) := by
  have h1 : IsClosed {x : Pt | dist x c ≤ r} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {x : Pt | d ≤ ⟪x - c, u⟫} := isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

private lemma seg_fin (u : Pt) (t : ℝ) : volume (seg 0 1 u t) ≠ ⊤ :=
  ((measure_mono (fun x (hx : x ∈ seg 0 1 u t) => Metric.mem_closedBall.2 hx.1)).trans_lt
    measure_closedBall_lt_top).ne

private lemma seg_scale (c : Pt) (r : ℝ) (hr : 0 < r) (u : Pt) (d : ℝ) :
    area (seg c r u d) = r ^ 2 * area (seg 0 1 u (d / r)) := by
  have hset : seg c r u d = (fun x => x + (-c)) ⁻¹' ((fun y => r⁻¹ • y) ⁻¹' seg 0 1 u (d / r)) := by
    ext x
    simp only [seg, mem_preimage, mem_setOf_eq, dist_zero_right, sub_zero, ← sub_eq_add_neg, norm_smul,
      inner_smul_left, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm]
    simp only [conj_trivial]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [inv_mul_le_iff₀ hr]; linarith
      · rw [div_le_iff₀ hr]; field_simp; linarith
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [inv_mul_le_iff₀ hr] at h1; linarith
      · rw [div_le_iff₀ hr] at h2; field_simp at h2; linarith
  unfold area
  rw [hset, measure_preimage_add_right, Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne'),
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  congr 1
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]

private lemma seg_indep (u u' : Pt) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (t : ℝ) :
    area (seg 0 1 u' t) = area (seg 0 1 u t) := by
  set L := Submodule.reflection (ℝ ∙ (u' - u))ᗮ
  have hL : L u' = u := Submodule.reflection_sub (by rw [hu, hu'])
  have hset : seg 0 1 u' t = L ⁻¹' seg 0 1 u t := by
    ext x
    simp only [seg, mem_preimage, mem_setOf_eq, dist_zero_right, sub_zero, LinearIsometryEquiv.norm_map]
    rw [← hL, LinearIsometryEquiv.inner_map_map]
  unfold area
  rw [hset, (LinearIsometryEquiv.measurePreserving L).measure_preimage
    (seg_closed 0 1 u t).measurableSet.nullMeasurableSet]

private lemma seg_anti (u : Pt) (hu : ‖u‖ = 1) {t t' : ℝ} (h1 : -1 < t) (h2 : t < t') (h3 : t' < 1) :
    area (seg 0 1 u t') < area (seg 0 1 u t) := by
  set mm := (t + t') / 2
  have hm : |mm| < 1 := abs_lt.2 ⟨by simp only [mm]; linarith, by simp only [mm]; linarith⟩
  set ε := min ((t' - t) / 2) (1 - |mm|)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hball : ∀ x ∈ Metric.ball (mm • u) ε, x ∈ seg 0 1 u t ∧ x ∉ seg 0 1 u t' := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hi : ⟪x, u⟫ = mm + ⟪x - mm • u, u⟫ := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
    have hb : |⟪x - mm • u, u⟫| < ε := by
      calc |⟪x - mm • u, u⟫| ≤ ‖x - mm • u‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ < ε := by rw [hu, mul_one]; exact hx
    have hε1 : ε ≤ (t' - t) / 2 := min_le_left _ _
    have hε2 : ε ≤ 1 - |mm| := min_le_right _ _
    have hn : ‖x‖ ≤ 1 := by
      calc ‖x‖ = ‖mm • u + (x - mm • u)‖ := by congr 1; abel
        _ ≤ ‖mm • u‖ + ‖x - mm • u‖ := norm_add_le _ _
        _ ≤ |mm| + ε := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]; linarith
        _ ≤ 1 := by linarith
    have hb' := abs_lt.1 hb
    simp only [seg, mem_setOf_eq, dist_zero_right, sub_zero, hi, not_and, not_le]
    refine ⟨⟨hn, by simp only [mm] at *; linarith⟩, fun _ => by simp only [mm] at *; linarith⟩
  have hsub : seg 0 1 u t' ∪ Metric.ball (mm • u) ε ⊆ seg 0 1 u t := by
    rintro x (hx | hx)
    · exact ⟨hx.1, le_trans h2.le hx.2⟩
    · exact (hball x hx).1
  have hdisj : Disjoint (seg 0 1 u t') (Metric.ball (mm • u) ε) :=
    Set.disjoint_left.2 fun x hx hb => (hball x hb).2 hx
  have hlt : volume (seg 0 1 u t') < volume (seg 0 1 u t) := by
    calc volume (seg 0 1 u t') < volume (seg 0 1 u t') + volume (Metric.ball (mm • u) ε) :=
          ENNReal.lt_add_right (seg_fin u t') (Metric.measure_ball_pos volume _ hε).ne'
      _ = volume (seg 0 1 u t' ∪ Metric.ball (mm • u) ε) := (measure_union hdisj measurableSet_ball).symm
      _ ≤ volume (seg 0 1 u t) := measure_mono hsub
  exact (ENNReal.toReal_lt_toReal (seg_fin u t') (seg_fin u t)).2 hlt

private lemma disc_area (c : Pt) {r : ℝ} (hr : 0 < r) :
    area (Metric.closedBall c r) = r ^ 2 * area (Metric.ball (0 : Pt) 1) := by
  unfold area
  rw [Measure.addHaar_closedBall volume c hr.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

private lemma unit_pos : 0 < area (Metric.ball (0 : Pt) 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- The chord facts in coordinates. -/
private lemma chord_alg (p0 p1 q0 q1 u0 u1 r d : ℝ) (hu : u0 ^ 2 + u1 ^ 2 = 1) (hp : p0 ^ 2 + p1 ^ 2 = r ^ 2)
    (hq : q0 ^ 2 + q1 ^ 2 = r ^ 2) (hpd : p0 * u0 + p1 * u1 = d) (hqd : q0 * u0 + q1 * u1 = d)
    (hne : ¬ (p0 = q0 ∧ p1 = q1)) :
    ∃ sp, sp ^ 2 = r ^ 2 - d ^ 2 ∧ p0 = d * u0 - sp * u1 ∧ p1 = d * u1 + sp * u0 ∧
      q0 = d * u0 + sp * u1 ∧ q1 = d * u1 - sp * u0 := by
  set sp := -p0 * u1 + p1 * u0
  set sq := -q0 * u1 + q1 * u0
  have ep0 : p0 = d * u0 - sp * u1 := by simp only [sp]; linear_combination u0 * hpd - p0 * hu
  have ep1 : p1 = d * u1 + sp * u0 := by simp only [sp]; linear_combination u1 * hpd - p1 * hu
  have eq0 : q0 = d * u0 - sq * u1 := by simp only [sq]; linear_combination u0 * hqd - q0 * hu
  have eq1 : q1 = d * u1 + sq * u0 := by simp only [sq]; linear_combination u1 * hqd - q1 * hu
  have hsp : sp ^ 2 = r ^ 2 - d ^ 2 := by
    simp only [sp]; linear_combination (p0 ^ 2 + p1 ^ 2) * hu + hp - (d + p0 * u0 + p1 * u1) * hpd
  have hsq : sq ^ 2 = r ^ 2 - d ^ 2 := by
    simp only [sq]; linear_combination (q0 ^ 2 + q1 ^ 2) * hu + hq - (d + q0 * u0 + q1 * u1) * hqd
  have hne' : sq ≠ sp := by
    intro h; apply hne; rw [ep0, ep1, eq0, eq1, h]; exact ⟨rfl, rfl⟩
  have hsq' : sq = -sp := by
    have : (sq - sp) * (sq + sp) = 0 := by linear_combination hsq - hsp
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne'
    · linarith
  exact ⟨sp, hsp, ep0, ep1, by rw [eq0, hsq']; ring, by rw [eq1, hsq']; ring⟩

private lemma chord_facts {c u P Q : Pt} {r d : ℝ} (h : Chord c r u d P Q) :
    dist P Q ^ 2 = 4 * (r ^ 2 - d ^ 2) ∧
    ∀ X : Pt, dist X c = r → d < ⟪X - c, u⟫ → ∠ P X Q = Real.arccos (-(d / r)) := by
  obtain ⟨hr, hu, -, hP, hQ, hPQ, hPd, hQd⟩ := h
  have hu' : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← nsq_pt, hu]; norm_num
  have dpt : ∀ X : Pt, dist X c = r → (X 0 - c 0) ^ 2 + (X 1 - c 1) ^ 2 = r ^ 2 := by
    intro X hX; rw [← hX, dist_eq_norm, nsq_pt]; simp
  have ipt : ∀ X : Pt, ⟪X - c, u⟫ = (X 0 - c 0) * u 0 + (X 1 - c 1) * u 1 := by
    intro X; rw [inner_pt]; simp
  obtain ⟨sp, hsp, e0, e1, f0, f1⟩ := chord_alg (P 0 - c 0) (P 1 - c 1) (Q 0 - c 0) (Q 1 - c 1) (u 0) (u 1) r d
    hu' (dpt P hP) (dpt Q hQ) (by rw [← ipt, hPd]) (by rw [← ipt, hQd]) (by
      rintro ⟨h0, h1⟩; apply hPQ
      ext i; fin_cases i
      · simpa using h0
      · simpa using h1)
  refine ⟨?_, fun X hX hXd => ?_⟩
  · rw [dist_eq_norm, nsq_pt]
    simp only [PiLp.sub_apply]
    rw [show P 0 - Q 0 = (P 0 - c 0) - (Q 0 - c 0) by ring, show P 1 - Q 1 = (P 1 - c 1) - (Q 1 - c 1) by ring,
      e0, e1, f0, f1]
    linear_combination (4 * sp ^ 2) * hu' + 4 * hsp
  · set a := (X 0 - c 0) * u 0 + (X 1 - c 1) * u 1
    set b := -(X 0 - c 0) * u 1 + (X 1 - c 1) * u 0
    have ha : d < a := by have := hXd; rw [ipt] at this; exact this
    have x0 : X 0 - c 0 = a * u 0 - b * u 1 := by simp only [a, b]; linear_combination (X 0 - c 0) * (-hu')
    have x1 : X 1 - c 1 = a * u 1 + b * u 0 := by simp only [a, b]; linear_combination (X 1 - c 1) * (-hu')
    have hb2 : b ^ 2 = r ^ 2 - a ^ 2 := by
      simp only [a, b]; linear_combination (dpt X hX) + ((X 0 - c 0) ^ 2 + (X 1 - c 1) ^ 2) * hu'
    have dp : ∀ i : Fin 2, (P - X) i = (P i - c i) - (X i - c i) := fun i => by simp
    have dq : ∀ i : Fin 2, (Q - X) i = (Q i - c i) - (X i - c i) := fun i => by simp
    have hin : ⟪P - X, Q - X⟫ = 2 * d * (d - a) := by
      rw [inner_pt, dp, dp, dq, dq, e0, e1, f0, f1, x0, x1]
      have : ((d - a) ^ 2 - sp ^ 2 + b ^ 2) * (u 0 ^ 2 + u 1 ^ 2) = 2 * d * (d - a) := by
        rw [hu', hsp, hb2]; ring
      linear_combination this
    have hn1 : ‖P - X‖ ^ 2 = (d - a) ^ 2 + (sp - b) ^ 2 := by
      rw [nsq_pt, dp, dp, e0, e1, x0, x1]; linear_combination ((d - a) ^ 2 + (sp - b) ^ 2) * hu'
    have hn2 : ‖Q - X‖ ^ 2 = (d - a) ^ 2 + (sp + b) ^ 2 := by
      rw [nsq_pt, dq, dq, f0, f1, x0, x1]; linear_combination ((d - a) ^ 2 + (sp + b) ^ 2) * hu'
    have hprod : ‖P - X‖ * ‖Q - X‖ = 2 * r * (a - d) := by
      have : (‖P - X‖ * ‖Q - X‖) ^ 2 = (2 * r * (a - d)) ^ 2 := by
        rw [mul_pow, hn1, hn2]
        have e : ((d - a) ^ 2 + (sp - b) ^ 2) * ((d - a) ^ 2 + (sp + b) ^ 2) =
            ((d - a) ^ 2 + sp ^ 2 + b ^ 2) ^ 2 - 4 * sp ^ 2 * b ^ 2 := by ring
        rw [e, hsp, hb2]; ring
      exact (pow_left_inj₀ (by positivity) (by nlinarith) two_ne_zero).1 this
    show InnerProductGeometry.angle (P -ᵥ X) (Q -ᵥ X) = _
    unfold InnerProductGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, hin, hprod]
    congr 1
    have : a - d ≠ 0 := by linarith
    field_simp
    ring

/-- Segment area as `r²` times a function of `d / r` alone. -/
private lemma seg_area (c u : Pt) (r d : ℝ) (hr : 0 < r) (hu : ‖u‖ = 1) (u₀ : Pt) (hu₀ : ‖u₀‖ = 1) :
    area (seg c r u d) = r ^ 2 * area (seg 0 1 u₀ (d / r)) := by
  rw [seg_scale c r hr, seg_indep u₀ u hu₀ hu]

private lemma frac_eq (c u : Pt) (r d : ℝ) (hr : 0 < r) (hu : ‖u‖ = 1) (u₀ : Pt) (hu₀ : ‖u₀‖ = 1) :
    area (seg c r u d) / area (Metric.closedBall c r) =
      area (seg 0 1 u₀ (d / r)) / area (Metric.ball (0 : Pt) 1) := by
  rw [seg_area c u r d hr hu u₀ hu₀, disc_area c hr]
  have := unit_pos
  field_simp

private lemma ratio_mem {r d : ℝ} (hr : 0 < r) (hd : |d| < r) : -1 < d / r ∧ d / r < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  exact ⟨by rw [lt_div_iff₀ hr]; linarith, by rw [div_lt_iff₀ hr]; linarith⟩

private lemma inj_of {u₀ : Pt} (hu₀ : ‖u₀‖ = 1) {t t' : ℝ} (h1 : -1 < t) (h2 : t < 1) (h3 : -1 < t')
    (h4 : t' < 1) (h : area (seg 0 1 u₀ t) = area (seg 0 1 u₀ t')) : t = t' := by
  rcases lt_trichotomy t t' with hl | he | hg
  · exact absurd h (seg_anti u₀ hu₀ h1 hl h4).ne'
  · exact he
  · exact absurd h (seg_anti u₀ hu₀ h3 hg h2).ne

theorem c24_true : c24 := by
  refine ⟨fun c₁ c₂ r₁ r₂ h1 h2 => ?_, ?_⟩
  · rw [disc_area c₁ h1, disc_area c₂ h2]
    have := unit_pos
    field_simp
    try ring
  · intro c₁ u₁ P₁ Q₁ c₂ u₂ P₂ Q₂ r₁ d₁ r₂ d₂ hc₁ hc₂ hfr
    have hc₁' := hc₁
    have hc₂' := hc₂
    obtain ⟨hr₁, hu₁, hd₁, -⟩ := hc₁'
    obtain ⟨hr₂, hu₂, hd₂, -⟩ := hc₂'
    rw [frac_eq c₁ u₁ r₁ d₁ hr₁ hu₁ u₁ hu₁, frac_eq c₂ u₂ r₂ d₂ hr₂ hu₂ u₁ hu₁] at hfr
    have := unit_pos
    have hfr' : area (seg 0 1 u₁ (d₁ / r₁)) = area (seg 0 1 u₁ (d₂ / r₂)) := by
      field_simp at hfr; linarith
    obtain ⟨a1, a2⟩ := ratio_mem hr₁ hd₁
    obtain ⟨b1, b2⟩ := ratio_mem hr₂ hd₂
    have ht := inj_of hu₁ a1 a2 b1 b2 hfr'
    rw [(chord_facts hc₁).1, (chord_facts hc₂).1, seg_area c₁ u₁ r₁ d₁ hr₁ hu₁ u₁ hu₁,
      seg_area c₂ u₂ r₂ d₂ hr₂ hu₂ u₁ hu₁, ← ht]
    have hF : 0 < area (seg 0 1 u₁ (d₁ / r₁)) := by
      have := seg_anti u₁ hu₁ a1 (show d₁ / r₁ < (d₁ / r₁ + 1) / 2 by linarith) (by linarith)
      have h0 : 0 ≤ area (seg 0 1 u₁ ((d₁ / r₁ + 1) / 2)) := ENNReal.toReal_nonneg
      linarith
    set t := d₁ / r₁ with htdef
    have hd1 : d₁ = t * r₁ := by rw [htdef]; field_simp
    have hd2 : d₂ = t * r₂ := by rw [ht]; field_simp
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    rw [hd1, hd2]
    field_simp
    try ring

theorem c25_true : c25 := by
  refine ⟨fun c₁ u₁ P₁ Q₁ X₁ c₂ u₂ P₂ Q₂ X₂ r₁ d₁ r₂ d₂ hc₁ hc₂ hX₁ hX₁d hX₂ hX₂d => ?_,
    fun c u P Q X r d hc hX hXd => ?_, 1 / 2, by norm_num, fun c u P Q X r d hc hX hXd => ?_⟩
  · obtain ⟨hr₁, hu₁, hd₁, -⟩ := id hc₁
    obtain ⟨hr₂, hu₂, hd₂, -⟩ := id hc₂
    rw [(chord_facts hc₁).2 X₁ hX₁ hX₁d, (chord_facts hc₂).2 X₂ hX₂ hX₂d,
      frac_eq c₁ u₁ r₁ d₁ hr₁ hu₁ u₁ hu₁, frac_eq c₂ u₂ r₂ d₂ hr₂ hu₂ u₁ hu₁]
    have := unit_pos
    obtain ⟨a1, a2⟩ := ratio_mem hr₁ hd₁
    obtain ⟨b1, b2⟩ := ratio_mem hr₂ hd₂
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : area (seg 0 1 u₁ (d₁ / r₁)) = area (seg 0 1 u₁ (d₂ / r₂)) := by
        field_simp at h; linarith
      rw [inj_of hu₁ a1 a2 b1 b2 h']
    · have h' : area (seg 0 1 u₁ (d₁ / r₁)) < area (seg 0 1 u₁ (d₂ / r₂)) :=
        (div_lt_div_iff_of_pos_right this).1 h
      have hlt : d₂ / r₂ < d₁ / r₁ := by
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with hl | he
        · exact absurd h' (not_lt.2 (seg_anti u₁ hu₁ a1 hl b2).le)
        · rw [he] at h'; exact lt_irrefl _ h'
      exact Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  · obtain ⟨hr, hu, hd, -⟩ := id hc
    rw [(chord_facts hc).2 X hX hXd, seg_area c u r d hr hu u hu, seg_area c u r 0 hr hu u hu, zero_div]
    obtain ⟨a1, a2⟩ := ratio_mem hr hd
    have hr2 : 0 < r ^ 2 := by positivity
    refine ⟨fun h0 => by rw [h0, zero_div, neg_zero, Real.arccos_zero], fun h => ?_, fun h => ?_⟩
    · have h' := lt_of_mul_lt_mul_left h hr2.le
      have : d / r < 0 := by
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with hl | he
        · exact absurd h' (not_lt.2 (seg_anti u hu (by norm_num) hl a2).le)
        · rw [← he] at h'; exact lt_irrefl _ h'
      exact Real.arccos_lt_pi_div_two.2 (by linarith)
    · have h' := lt_of_mul_lt_mul_left h hr2.le
      have : 0 < d / r := by
        by_contra hle
        rcases (not_lt.1 hle).lt_or_eq with hl | he
        · exact absurd h' (not_lt.2 (seg_anti u hu a1 hl (by norm_num)).le)
        · rw [he] at h'; exact lt_irrefl _ h'
      exact Real.pi_div_two_lt_arccos.2 (by linarith)

  · rw [(chord_facts hc).2 X hX hXd, Real.arccos_neg]; ring

end OldestOpen.Listed.r2u01
