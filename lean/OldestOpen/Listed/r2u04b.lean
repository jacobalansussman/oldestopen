import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r2u04, half b: Euclid, *Elements* III.10–III.32

Conventions (beyond the shared ones in `OldestOpen.Euclid.Basic`):

- A circle is given by its centre `c : Pt` and radius `r > 0`; a point `x` is on it when `dist x c = r`.
- A straight line through `u ≠ v` is `line[ℝ, u, v]`.
- "Touch" is read by Euclid's own definitions (III Def. 2, 3): a straight line touches a circle when it meets the
  circle and has no point inside it (`HB.TouchLine`); a circle touches a circle when they meet without cutting:
  internally (`HB.TouchIn`, the second lies in the closed disc of the first, the circles distinct) or externally
  (`HB.TouchOut`, the open discs are disjoint).
- A chord `ab` (`a ≠ b` on the circle) cuts the circle into two arcs and the disc into two segments (III Def. 6). The
  arc on the side of a point `q` off the chord's line is `HB.arcS c r a b q` (the circle's points weakly on `q`'s
  side, so the ends `a`, `b` are included), the arc on the other side `HB.arcO c r a b q`, and the segment on `q`'s
  side `HB.segS c r a b q` (the closed disc's points weakly on `q`'s side). The arc on which an angle at the centre
  `c` (or at a point `p` of the circumference) stands is the arc on the other side of the chord, `HB.arcO … c`
  (`HB.arcO … p`).
- Arcs ("circumferences") are compared by length, the one-dimensional Hausdorff measure `μH[1]`; segments by area.
- The angle in a segment (III Def. 8) is `∠ a x b` for `x` on its arc other than the ends; similar segments
  (III Def. 11) are those in which these angles are equal.
- The greater segment of a chord which is not a diameter is the one containing the centre (the centre is strictly
  on its side), the less the other one; a semicircle is a segment on a diameter.
- Mixed angles (between an arc and a straight line, III.16 and III.31) are compared with rectilinear angles in the
  only way Euclid does: the mixed angle is greater than a rectilinear angle with the same vertex and a common arm
  when the other arm of the rectilinear angle starts inside the figure, less when it starts outside.
- In the constructions (III.17, 25, 30) a circle is given by its centre and a point on it, a segment or an arc by the
  ends `a`, `b` of its chord and one further point `p` of the arc.
-/

namespace OldestOpen.Listed.r2u04

open EuclideanGeometry OldestOpen.Euclid MeasureTheory
open scoped Real EuclideanSpace Module.Oriented.Arbitrary

namespace HB

/-- Circle `(c₂, r₂)` touches circle `(c₁, r₁)` internally: the circles are distinct, meet, and the second lies in
the closed disc of the first (so they meet without cutting). -/
def TouchIn (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ) : Prop :=
  (c₁ ≠ c₂ ∨ r₁ ≠ r₂) ∧ (∃ p : Pt, dist p c₁ = r₁ ∧ dist p c₂ = r₂) ∧
    ∀ q : Pt, dist q c₂ = r₂ → dist q c₁ ≤ r₁

/-- Circles `(c₁, r₁)` and `(c₂, r₂)` touch externally: they meet and their open discs are disjoint. -/
def TouchOut (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ) : Prop :=
  (∃ p : Pt, dist p c₁ = r₁ ∧ dist p c₂ = r₂) ∧ Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂)

/-- The straight line `l` touches the circle `(c, r)` (III Def. 2): it meets the circle and, produced, does not cut
it (no point of `l` is inside the circle). -/
def TouchLine (c : Pt) (r : ℝ) (l : AffineSubspace ℝ Pt) : Prop :=
  (∃ p ∈ l, dist p c = r) ∧ ∀ x ∈ l, r ≤ dist x c

/-- The arc of the circle `(c, r)` cut off by the chord `ab` on the side of `q` (ends included). -/
def arcS (c : Pt) (r : ℝ) (a b q : Pt) : Set Pt := {x | dist x c = r ∧ line[ℝ, a, b].WSameSide x q}

/-- The arc of the circle `(c, r)` cut off by the chord `ab` on the side away from `q` (ends included). -/
def arcO (c : Pt) (r : ℝ) (a b q : Pt) : Set Pt := {x | dist x c = r ∧ line[ℝ, a, b].WOppSide x q}

/-- The segment of the circle `(c, r)` on the chord `ab`, on the side of `q`. -/
def segS (c : Pt) (r : ℝ) (a b q : Pt) : Set Pt := {x | dist x c ≤ r ∧ line[ℝ, a, b].WSameSide x q}

end HB

/-! ### Statements -/

/-- **euclid-elements-iii-10** (III.10): "A circle does not cut a circle at more than two points"
(κύκλος κύκλον οὐ τέμνει κατὰ πλείονα σημεῖα ἢ δύο). Two circles that cut one another (they meet, and the first
has points both inside and outside the second, as in III.5) have no three distinct common points. -/
def c26 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → (∃ p : Pt, dist p c₁ = r₁ ∧ dist p c₂ = r₂) →
    (∃ x : Pt, dist x c₁ = r₁ ∧ dist x c₂ < r₂) → (∃ y : Pt, dist y c₁ = r₁ ∧ r₂ < dist y c₂) →
    ¬ ∃ x y z : Pt, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ dist x c₁ = r₁ ∧ dist y c₁ = r₁ ∧ dist z c₁ = r₁ ∧
      dist x c₂ = r₂ ∧ dist y c₂ = r₂ ∧ dist z c₂ = r₂

/-- **euclid-elements-iii-11** (III.11): "If two circles touch one another internally, and their centres be taken,
the straight line joined to their centres, if it be also produced, will fall on the point of contact." The contact
`p` lies on the line from the centre `c₁` of the outer circle through the centre `c₂` of the inner, produced beyond
`c₂`. -/
def c27 : Prop :=
  ∀ (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ), 0 < r₁ → 0 < r₂ → HB.TouchIn c₁ r₁ c₂ r₂ →
    ∀ p : Pt, dist p c₁ = r₁ → dist p c₂ = r₂ → Wbtw ℝ c₁ c₂ p

/-- **euclid-elements-iii-12** (III.12): "If two circles touch one another externally, the straight line joined to
their centres will pass through the point of contact": the contact lies on the segment joining the centres. -/
def c28 : Prop :=
  ∀ (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ), 0 < r₁ → 0 < r₂ → HB.TouchOut c₁ r₁ c₂ r₂ →
    ∀ p : Pt, dist p c₁ = r₁ → dist p c₂ = r₂ → Wbtw ℝ c₁ p c₂

/-- **euclid-elements-iii-13** (III.13): "A circle does not touch a circle at more than one point, whether it touch
it internally or externally." -/
def c29 : Prop :=
  ∀ (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    (HB.TouchIn c₁ r₁ c₂ r₂ ∨ HB.TouchOut c₁ r₁ c₂ r₂) →
    ∀ p q : Pt, dist p c₁ = r₁ → dist p c₂ = r₂ → dist q c₁ = r₁ → dist q c₂ = r₂ → p = q

/-- **euclid-elements-iii-14** (III.14): "In a circle equal straight lines are equally distant from the centre, and
those which are equally distant from the centre are equal to one another." The distance of a chord `ab` from the
centre is the perpendicular `cf` drawn to it (III Def. 4). -/
def c30 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a b a' b' f f' : Pt,
    dist a c = r → dist b c = r → dist a' c = r → dist b' c = r → a ≠ b → a' ≠ b' →
    f ∈ line[ℝ, a, b] → inner ℝ (c - f) (b - a) = 0 → f' ∈ line[ℝ, a', b'] → inner ℝ (c - f') (b' - a') = 0 →
    (dist a b = dist a' b' ↔ dist c f = dist c f')

/-- **euclid-elements-iii-15** (III.15): "Of straight lines in a circle the diameter is greatest, and of the rest the
nearer to the centre is always greater than the more remote." -/
def c31 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r →
    (∀ a b a' b' : Pt, dist a c = r → dist b c = r → dist a' c = r → dist b' c = r → Wbtw ℝ a c b →
      a' ≠ b' → ¬ Wbtw ℝ a' c b' → dist a' b' < dist a b) ∧
    (∀ a₁ b₁ a₂ b₂ f₁ f₂ : Pt, dist a₁ c = r → dist b₁ c = r → dist a₂ c = r → dist b₂ c = r →
      a₁ ≠ b₁ → a₂ ≠ b₂ → ¬ Wbtw ℝ a₁ c b₁ → ¬ Wbtw ℝ a₂ c b₂ →
      f₁ ∈ line[ℝ, a₁, b₁] → inner ℝ (c - f₁) (b₁ - a₁) = 0 →
      f₂ ∈ line[ℝ, a₂, b₂] → inner ℝ (c - f₂) (b₂ - a₂) = 0 →
      dist c f₁ < dist c f₂ → dist a₂ b₂ < dist a₁ b₁)

/-- **euclid-elements-iii-16** (III.16): "The straight line drawn at right angles to the diameter of a circle from its
extremity will fall outside the circle, and into the space between the straight line and the circumference another
straight line cannot be interposed; further the angle of the semicircle is greater, and the remaining angle less,
than any acute rectilineal angle." At the end `a` of the diameter: (1) every other point of the perpendicular is
outside; (2) every other straight line through `a` has points inside the circle; (3) an acute angle with one arm
along the diameter has its other arm starting inside the circle (the angle of the semicircle is greater); (4) an
acute angle with one arm along the perpendicular, opening towards the circle, has its other arm starting inside the
circle (the remaining, horn, angle is less). -/
def c32 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a : Pt, dist a c = r →
    (∀ q : Pt, q ≠ a → inner ℝ (q - a) (c - a) = 0 → r < dist q c) ∧
    (∀ e : Pt, e ≠ a → inner ℝ (e - a) (c - a) ≠ 0 → ∃ x ∈ line[ℝ, a, e], dist x c < r) ∧
    (∀ e : Pt, e ≠ a → ∠ e a c < π / 2 →
      ∃ t > 0, ∀ s : ℝ, 0 < s → s < t → dist (AffineMap.lineMap a e s) c < r) ∧
    (∀ f e : Pt, f ≠ a → inner ℝ (f - a) (c - a) = 0 → line[ℝ, a, f].SSameSide e c → ∠ f a e < π / 2 →
      ∃ t > 0, ∀ s : ℝ, 0 < s → s < t → dist (AffineMap.lineMap a e s) c < r)

/-- **euclid-elements-iii-16c** (porism to III.16): "the straight line drawn at right angles to the diameter of a
circle from its extremity touches the circle; and a straight line touches a circle at one point only." -/
def c33 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r →
    (∀ a e : Pt, dist a c = r → e ≠ a → inner ℝ (e - a) (c - a) = 0 → HB.TouchLine c r line[ℝ, a, e]) ∧
    (∀ u v : Pt, u ≠ v → HB.TouchLine c r line[ℝ, u, v] →
      ∀ p q : Pt, p ∈ line[ℝ, u, v] → q ∈ line[ℝ, u, v] → dist p c = r → dist q c = r → p = q)

/-- **euclid-elements-iii-17** (III.17): "From a given point to draw a straight line touching a given circle." The
circle has centre `c` and passes through `r₀`; the given point `A` is not inside it. A point `E ≠ A`, constructible
from `c`, `r₀`, `A`, gives the touching line `AE`. -/
def c34 : Prop :=
  ∀ c r₀ A : Pt, r₀ ≠ c → dist r₀ c ≤ dist A c →
    ∃ E : Pt, Constructible {c, r₀, A} E ∧ E ≠ A ∧ HB.TouchLine c (dist r₀ c) line[ℝ, A, E]

/-- **euclid-elements-iii-18** (III.18): "If a straight line touch a circle, and a straight line be joined from the
centre to the point of contact, the straight line so joined will be perpendicular to the tangent." -/
def c35 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ u v p : Pt, u ≠ v → HB.TouchLine c r line[ℝ, u, v] →
    p ∈ line[ℝ, u, v] → dist p c = r → ∀ x ∈ line[ℝ, u, v], x ≠ p → ∠ c p x = π / 2

/-- **euclid-elements-iii-19** (III.19): "If a straight line touch a circle, and from the point of contact a straight
line be drawn at right angles to the tangent, the centre of the circle will be on the straight line so drawn." -/
def c36 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ u v p q : Pt, u ≠ v → HB.TouchLine c r line[ℝ, u, v] →
    p ∈ line[ℝ, u, v] → dist p c = r → q ≠ p → inner ℝ (q - p) (v - u) = 0 → c ∈ line[ℝ, p, q]

/-- **euclid-elements-iii-20** (III.20): "In a circle the angle at the centre is double of the angle at the
circumference, when the angles have the same circumference as base." The angle `a p b` at the circumference and
the angle `a c b` at the centre stand on the same arc `ab` (the one away from `p`); for the angle at the centre to
be an angle (less than two right angles) this arc is less than a semicircle, i.e. `p` and `c` are on the same side
of `ab`. -/
def c37 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a b p : Pt, dist a c = r → dist b c = r → dist p c = r → a ≠ b →
    line[ℝ, a, b].SSameSide p c → ∠ a c b = 2 * ∠ a p b

/-- **euclid-elements-iii-21** (III.21): "In a circle the angles in the same segment are equal to one another." -/
def c38 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a b p q : Pt, dist a c = r → dist b c = r → dist p c = r → dist q c = r →
    a ≠ b → line[ℝ, a, b].SSameSide p q → ∠ a p b = ∠ a q b

/-- **euclid-elements-iii-22** (III.22): "The opposite angles of quadrilaterals in circles are equal to two right
angles." The quadrilateral `abcd` has its vertices on the circle, in this order (each diagonal separates the other
two vertices). -/
def c39 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ a b c d : Pt,
    dist a O = r → dist b O = r → dist c O = r → dist d O = r → a ≠ c → b ≠ d →
    line[ℝ, b, d].SOppSide a c → line[ℝ, a, c].SOppSide b d →
    ∠ d a b + ∠ b c d = π ∧ ∠ a b c + ∠ c d a = π

/-- **euclid-elements-iii-23** (III.23): "On the same straight line there cannot be constructed two similar and
unequal segments of circles on the same side." Two similar segments on the chord `ab`, on the same side, are equal
(in area). -/
def c40 : Prop :=
  ∀ a b : Pt, a ≠ b → ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    dist a c₁ = r₁ → dist b c₁ = r₁ → dist a c₂ = r₂ → dist b c₂ = r₂ →
    ∀ p₁ p₂ : Pt, dist p₁ c₁ = r₁ → dist p₂ c₂ = r₂ → line[ℝ, a, b].SSameSide p₁ p₂ →
    (∀ x ∈ HB.arcS c₁ r₁ a b p₁, ∀ y ∈ HB.arcS c₂ r₂ a b p₂, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      ∠ a x b = ∠ a y b) →
    area (HB.segS c₁ r₁ a b p₁) = area (HB.segS c₂ r₂ a b p₂)

/-- **euclid-elements-iii-24** (III.24): "Similar segments of circles on equal straight lines are equal to one
another." -/
def c41 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → ∀ a₁ b₁ a₂ b₂ p₁ p₂ : Pt,
    dist a₁ c₁ = r₁ → dist b₁ c₁ = r₁ → dist a₂ c₂ = r₂ → dist b₂ c₂ = r₂ → a₁ ≠ b₁ → a₂ ≠ b₂ →
    dist p₁ c₁ = r₁ → dist p₂ c₂ = r₂ → p₁ ∉ line[ℝ, a₁, b₁] → p₂ ∉ line[ℝ, a₂, b₂] →
    dist a₁ b₁ = dist a₂ b₂ →
    (∀ x ∈ HB.arcS c₁ r₁ a₁ b₁ p₁, ∀ y ∈ HB.arcS c₂ r₂ a₂ b₂ p₂, x ≠ a₁ → x ≠ b₁ → y ≠ a₂ → y ≠ b₂ →
      ∠ a₁ x b₁ = ∠ a₂ y b₂) →
    area (HB.segS c₁ r₁ a₁ b₁ p₁) = area (HB.segS c₂ r₂ a₂ b₂ p₂)

/-- **euclid-elements-iii-25** (III.25): "Given a segment of a circle, to describe the complete circle of which it
is a segment." The segment is given by its chord `ab` and a point `p` of its arc; a centre `o`, constructible from
them, describes (through `a`) exactly the original circle. -/
def c42 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a b p : Pt, dist a c = r → dist b c = r → dist p c = r → a ≠ b →
    p ∉ line[ℝ, a, b] →
    ∃ o : Pt, Constructible {a, b, p} o ∧ ∀ x : Pt, dist x o = dist a o ↔ dist x c = r

/-- **euclid-elements-iii-26** (III.26): "In equal circles equal angles stand on equal circumferences, whether they
stand at the centres or at the circumferences." -/
def c43 : Prop :=
  ∀ (c₁ c₂ : Pt) (r : ℝ), 0 < r → ∀ a₁ b₁ a₂ b₂ : Pt,
    dist a₁ c₁ = r → dist b₁ c₁ = r → dist a₂ c₂ = r → dist b₂ c₂ = r → a₁ ≠ b₁ → a₂ ≠ b₂ →
    ((c₁ ∉ line[ℝ, a₁, b₁] → c₂ ∉ line[ℝ, a₂, b₂] → ∠ a₁ c₁ b₁ = ∠ a₂ c₂ b₂ →
        μH[1] (HB.arcO c₁ r a₁ b₁ c₁) = μH[1] (HB.arcO c₂ r a₂ b₂ c₂)) ∧
      (∀ p₁ p₂ : Pt, dist p₁ c₁ = r → dist p₂ c₂ = r → p₁ ∉ line[ℝ, a₁, b₁] → p₂ ∉ line[ℝ, a₂, b₂] →
        ∠ a₁ p₁ b₁ = ∠ a₂ p₂ b₂ → μH[1] (HB.arcO c₁ r a₁ b₁ p₁) = μH[1] (HB.arcO c₂ r a₂ b₂ p₂)))

/-- **euclid-elements-iii-27** (III.27): "In equal circles angles standing on equal circumferences are equal to one
another, whether they stand at the centres or at the circumferences." -/
def c44 : Prop :=
  ∀ (c₁ c₂ : Pt) (r : ℝ), 0 < r → ∀ a₁ b₁ a₂ b₂ : Pt,
    dist a₁ c₁ = r → dist b₁ c₁ = r → dist a₂ c₂ = r → dist b₂ c₂ = r → a₁ ≠ b₁ → a₂ ≠ b₂ →
    ((c₁ ∉ line[ℝ, a₁, b₁] → c₂ ∉ line[ℝ, a₂, b₂] →
        μH[1] (HB.arcO c₁ r a₁ b₁ c₁) = μH[1] (HB.arcO c₂ r a₂ b₂ c₂) → ∠ a₁ c₁ b₁ = ∠ a₂ c₂ b₂) ∧
      (∀ p₁ p₂ : Pt, dist p₁ c₁ = r → dist p₂ c₂ = r → p₁ ∉ line[ℝ, a₁, b₁] → p₂ ∉ line[ℝ, a₂, b₂] →
        μH[1] (HB.arcO c₁ r a₁ b₁ p₁) = μH[1] (HB.arcO c₂ r a₂ b₂ p₂) → ∠ a₁ p₁ b₁ = ∠ a₂ p₂ b₂))

/-- **euclid-elements-iii-28** (III.28): "In equal circles equal straight lines cut off equal circumferences, the
greater equal to the greater and the less to the less." Of the two arcs of each chord, the greater arcs are equal
and the less arcs are equal. -/
def c45 : Prop :=
  ∀ (c₁ c₂ : Pt) (r : ℝ), 0 < r → ∀ a₁ b₁ a₂ b₂ q₁ q₂ : Pt,
    dist a₁ c₁ = r → dist b₁ c₁ = r → dist a₂ c₂ = r → dist b₂ c₂ = r → a₁ ≠ b₁ → a₂ ≠ b₂ →
    q₁ ∉ line[ℝ, a₁, b₁] → q₂ ∉ line[ℝ, a₂, b₂] → dist a₁ b₁ = dist a₂ b₂ →
    max (μH[1] (HB.arcS c₁ r a₁ b₁ q₁)) (μH[1] (HB.arcO c₁ r a₁ b₁ q₁)) =
        max (μH[1] (HB.arcS c₂ r a₂ b₂ q₂)) (μH[1] (HB.arcO c₂ r a₂ b₂ q₂)) ∧
      min (μH[1] (HB.arcS c₁ r a₁ b₁ q₁)) (μH[1] (HB.arcO c₁ r a₁ b₁ q₁)) =
        min (μH[1] (HB.arcS c₂ r a₂ b₂ q₂)) (μH[1] (HB.arcO c₂ r a₂ b₂ q₂))

/-- **euclid-elements-iii-29** (III.29): "In equal circles equal circumferences are subtended by equal straight
lines." -/
def c46 : Prop :=
  ∀ (c₁ c₂ : Pt) (r : ℝ), 0 < r → ∀ a₁ b₁ a₂ b₂ q₁ q₂ : Pt,
    dist a₁ c₁ = r → dist b₁ c₁ = r → dist a₂ c₂ = r → dist b₂ c₂ = r → a₁ ≠ b₁ → a₂ ≠ b₂ →
    q₁ ∉ line[ℝ, a₁, b₁] → q₂ ∉ line[ℝ, a₂, b₂] →
    μH[1] (HB.arcS c₁ r a₁ b₁ q₁) = μH[1] (HB.arcS c₂ r a₂ b₂ q₂) → dist a₁ b₁ = dist a₂ b₂

/-- **euclid-elements-iii-30** (III.30): "To bisect a given circumference." The arc `ab` through `p` is cut at a
constructible point `m` of it into the arcs `am` and `mb`, of equal length. -/
def c47 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a b p : Pt, dist a c = r → dist b c = r → dist p c = r → a ≠ b →
    p ∉ line[ℝ, a, b] →
    ∃ m : Pt, Constructible {a, b, p} m ∧ dist m c = r ∧ line[ℝ, a, b].SSameSide m p ∧
      μH[1] (HB.arcO c r a m b) = μH[1] (HB.arcO c r m b a)

/-- **euclid-elements-iii-31** (III.31): "In a circle the angle in the semicircle is right, that in a greater segment
less than a right angle, and that in a less segment greater than a right angle; and further the angle of the
greater segment is greater than a right angle, and the angle of the less segment less than a right angle." The
angle of a segment at the end `a` of its chord is compared with the right angle between the chord and the
perpendicular `ae` on the segment's side. -/
def c48 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a b : Pt, dist a c = r → dist b c = r → a ≠ b →
    (Wbtw ℝ a c b → ∀ p : Pt, dist p c = r → p ≠ a → p ≠ b → ∠ a p b = π / 2) ∧
    (∀ p : Pt, dist p c = r → line[ℝ, a, b].SSameSide p c → ∠ a p b < π / 2) ∧
    (∀ p : Pt, dist p c = r → line[ℝ, a, b].SOppSide p c → π / 2 < ∠ a p b) ∧
    (∀ e : Pt, inner ℝ (e - a) (b - a) = 0 → line[ℝ, a, b].SSameSide e c →
      ∃ t > 0, ∀ s : ℝ, 0 < s → s < t → dist (AffineMap.lineMap a e s) c < r) ∧
    (∀ e : Pt, inner ℝ (e - a) (b - a) = 0 → line[ℝ, a, b].SOppSide e c →
      ∃ t > 0, ∀ s : ℝ, 0 < s → s < t → r < dist (AffineMap.lineMap a e s) c)

/-- **euclid-elements-iii-31c** (porism to III.31): "if one angle of a triangle be equal to the other two, it is
right, because the exterior angle of it is equal to the same angles; and when the adjacent angles are equal, they
are right." -/
def c49 : Prop :=
  (∀ a b c : Pt, AffineIndependent ℝ ![a, b, c] → ∠ b a c = ∠ a b c + ∠ b c a → ∠ b a c = π / 2) ∧
    (∀ a b c d : Pt, Sbtw ℝ b a d → ∠ b a c = ∠ c a d → ∠ b a c = π / 2 ∧ ∠ c a d = π / 2)

/-- **euclid-elements-iii-32** (III.32): "If a straight line touch a circle, and from the point of contact there be
drawn across, in the circle, a straight line cutting the circle, the angles which it makes with the tangent will be
equal to the angles in the alternate segments of the circle." For any point `f ≠ a` of the tangent at `a` (either
side, so both angles), the angle `f a b` equals the angle in the segment on the other side of `ab` from `f`. -/
def c50 : Prop :=
  ∀ (c : Pt) (r : ℝ), 0 < r → ∀ a f b p : Pt, dist a c = r → f ≠ a → HB.TouchLine c r line[ℝ, a, f] →
    dist b c = r → b ≠ a → dist p c = r → line[ℝ, a, b].SOppSide p f → ∠ f a b = ∠ a p b

/-! ### Helper lemmas -/

private lemma inner_coord (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma dist_sq_coord (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- In the plane, two vectors perpendicular to the same nonzero vector are parallel. -/
private lemma perp2 {u w v : Pt} (hv : v ≠ 0) (hw : w ≠ 0) (hu : inner ℝ u v = 0)
    (hwv : inner ℝ w v = 0) : ∃ s : ℝ, u = s • w := by
  rw [inner_coord] at hu hwv
  have hdet : u 0 * w 1 - u 1 * w 0 = 0 := by
    have h0 : (u 0 * w 1 - u 1 * w 0) * v 0 = 0 := by linear_combination w 1 * hu - u 1 * hwv
    have h1 : (u 0 * w 1 - u 1 * w 0) * v 1 = 0 := by linear_combination -(w 0) * hu + u 0 * hwv
    by_contra hne
    apply hv
    ext i
    fin_cases i
    · simpa using (mul_eq_zero.1 h0).resolve_left hne
    · simpa using (mul_eq_zero.1 h1).resolve_left hne
  by_cases hw0 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := by
      intro h
      apply hw
      ext i
      fin_cases i
      · simpa using hw0
      · simpa using h
    refine ⟨u 1 / w 1, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      rw [hw0] at hdet ⊢
      have : u 0 = 0 := by
        have := mul_eq_zero.1 (show u 0 * w 1 = 0 by linarith)
        exact this.resolve_right hw1
      rw [this]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp
  · refine ⟨u 0 / w 0, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith

private lemma mem_line_iff {a b x : Pt} : x ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel⟩

private lemma inner_line {a b x n : Pt} (hx : x ∈ line[ℝ, a, b]) (hn : inner ℝ n (b - a) = 0) :
    inner ℝ (x - a) n = 0 := by
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hx
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm, hn, mul_zero]

private lemma inner_ne_of_notMem {a b x n : Pt} (hab : a ≠ b) (hn : n ≠ 0)
    (hnb : inner ℝ n (b - a) = 0) (hx : x ∉ line[ℝ, a, b]) : inner ℝ (x - a) n ≠ 0 := by
  intro h
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨s, hs⟩ := perp2 hn hba h (by rw [real_inner_comm]; exact hnb)
  exact hx (mem_line_iff.2 ⟨s, by rw [← hs]; abel⟩)

private lemma side_pos {a b x y n : Pt} (hab : a ≠ b) (hn : n ≠ 0) (hnb : inner ℝ n (b - a) = 0)
    (h : line[ℝ, a, b].SSameSide x y) : 0 < inner ℝ (x - a) n * inner ℝ (y - a) n := by
  have hy0 := inner_ne_of_notMem hab hn hnb h.2.2
  rw [AffineSubspace.sSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ a b)] at h
  obtain ⟨hx, hy, p₂, hp₂, hray⟩ := h
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hrr⟩
  · exact absurd (by simpa [vsub_eq_sub, sub_eq_zero] using h0 : x = a)
      (fun h => hx (h ▸ left_mem_affineSpan_pair ℝ a b))
  · exact absurd (by simpa [vsub_eq_sub, sub_eq_zero] using h0 : y = p₂) (fun h => hy (h ▸ hp₂))
  · simp only [vsub_eq_sub] at hrr
    have hp := inner_line hp₂ hnb
    have e : r₁ * inner ℝ (x - a) n = r₂ * inner ℝ (y - a) n := by
      rw [← real_inner_smul_left, hrr, real_inner_smul_left,
        show y - p₂ = (y - a) - (p₂ - a) by abel, inner_sub_left, hp, sub_zero]
    have hpos : 0 < r₂ * inner ℝ (y - a) n ^ 2 := by positivity
    have h3 : 0 < r₁ * (inner ℝ (x - a) n * inner ℝ (y - a) n) := by
      rw [← mul_assoc, e]; linarith
    exact pos_of_mul_pos_right h3 hr₁.le

private lemma side_neg {a b x y n : Pt} (hab : a ≠ b) (hn : n ≠ 0) (hnb : inner ℝ n (b - a) = 0)
    (h : line[ℝ, a, b].SOppSide x y) : inner ℝ (x - a) n * inner ℝ (y - a) n < 0 := by
  have hy0 := inner_ne_of_notMem hab hn hnb h.2.2
  rw [AffineSubspace.sOppSide_iff_exists_left (left_mem_affineSpan_pair ℝ a b)] at h
  obtain ⟨hx, hy, p₂, hp₂, hray⟩ := h
  rcases hray with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hrr⟩
  · exact absurd (by simpa [vsub_eq_sub, sub_eq_zero] using h0 : x = a)
      (fun h => hx (h ▸ left_mem_affineSpan_pair ℝ a b))
  · exact absurd (by simpa [vsub_eq_sub, sub_eq_zero] using h0 : p₂ = y) (fun h => hy (h ▸ hp₂))
  · simp only [vsub_eq_sub] at hrr
    have hp := inner_line hp₂ hnb
    have e : r₁ * inner ℝ (x - a) n = -(r₂ * inner ℝ (y - a) n) := by
      rw [← real_inner_smul_left, hrr, real_inner_smul_left,
        show p₂ - y = (p₂ - a) - (y - a) by abel, inner_sub_left, hp]
      ring
    have hpos : 0 < r₂ * inner ℝ (y - a) n ^ 2 := by positivity
    have h3 : r₁ * (inner ℝ (x - a) n * inner ℝ (y - a) n) < 0 := by
      rw [← mul_assoc, e]; linarith
    exact neg_of_mul_neg_right h3 hr₁.le

private lemma ray_sq (a c e : Pt) (s : ℝ) :
    dist (AffineMap.lineMap a e s) c ^ 2 =
      dist a c ^ 2 - 2 * s * inner ℝ (e - a) (c - a) + s ^ 2 * dist e a ^ 2 := by
  rw [AffineMap.lineMap_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [show s • (e - a) + a - c = s • (e - a) - (c - a) by abel, norm_sub_sq_real, norm_smul,
    real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev a c]
  ring

private lemma lt_of_sq_lt {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h : x ^ 2 < r ^ 2) : x < r := by
  nlinarith

private lemma inside_line {a c e : Pt} {r : ℝ} (hr : 0 < r) (ha : dist a c = r)
    (hk : inner ℝ (e - a) (c - a) ≠ 0) :
    dist (AffineMap.lineMap a e (inner ℝ (e - a) (c - a) / dist e a ^ 2)) c < r := by
  have hea : e ≠ a := by
    rintro rfl
    simp at hk
  have hN : 0 < dist e a ^ 2 := by have := dist_pos.2 hea; positivity
  set k := inner ℝ (e - a) (c - a)
  refine lt_of_sq_lt dist_nonneg hr ?_
  rw [ray_sq, ha]
  have : 0 < k ^ 2 / dist e a ^ 2 := by positivity
  have e2 : 2 * (k / dist e a ^ 2) * k - (k / dist e a ^ 2) ^ 2 * dist e a ^ 2 = k ^ 2 / dist e a ^ 2 := by
    field_simp
    ring
  linarith

private lemma inside_ray {a c e : Pt} {r : ℝ} (hr : 0 < r) (ha : dist a c = r)
    (hk : 0 < inner ℝ (e - a) (c - a)) :
    ∃ t > 0, ∀ s : ℝ, 0 < s → s < t → dist (AffineMap.lineMap a e s) c < r := by
  have hea : e ≠ a := by
    rintro rfl
    simp at hk
  have hN : 0 < dist e a ^ 2 := by have := dist_pos.2 hea; positivity
  set k := inner ℝ (e - a) (c - a)
  refine ⟨2 * k / dist e a ^ 2, by positivity, fun s hs hst => ?_⟩
  refine lt_of_sq_lt dist_nonneg hr ?_
  rw [ray_sq, ha]
  have h1 : s * dist e a ^ 2 < 2 * k := by rwa [lt_div_iff₀ hN] at hst
  nlinarith

private lemma touch_perp {c a e : Pt} {r : ℝ} (ha : dist a c = r) (hperp : inner ℝ (e - a) (c - a) = 0) :
    HB.TouchLine c r line[ℝ, a, e] := by
  refine ⟨⟨a, left_mem_affineSpan_pair ℝ a e, ha⟩, fun x hx => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
  obtain ⟨t, rfl⟩ := hx
  have h := ray_sq a c e t
  rw [hperp, ha] at h
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  nlinarith [dist_nonneg (x := AffineMap.lineMap a e t) (y := c), sq_nonneg (t * dist e a)]

private lemma perp_of_touch {c p x : Pt} {r : ℝ} {l : AffineSubspace ℝ Pt} (hr : 0 < r)
    (ht : HB.TouchLine c r l) (hp : p ∈ l) (hpc : dist p c = r) (hx : x ∈ l) :
    inner ℝ (x - p) (c - p) = 0 := by
  by_contra hk
  have h := inside_line hr hpc hk
  have hmem : AffineMap.lineMap p x (inner ℝ (x - p) (c - p) / dist x p ^ 2) ∈ l :=
    AffineMap.lineMap_mem _ hp hx
  exact absurd (ht.2 _ hmem) (not_le.2 h)

private lemma wbtw_eq_lineMap {x y z : Pt} (h : Wbtw ℝ x y z) (hxz : x ≠ z) :
    y = AffineMap.lineMap x z (dist x y / dist x z) := by
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := h
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht0, mul_div_assoc,
    div_self (dist_ne_zero.2 hxz), mul_one]

private lemma lineMap_inj {x p q : Pt} {t : ℝ} (ht : t ≠ 0)
    (h : AffineMap.lineMap x p t = AffineMap.lineMap x q t) : p = q := by
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at h
  have h1 := (vadd_right_cancel_iff x).1 h
  have h2 := smul_right_injective Pt ht h1
  exact vsub_left_cancel h2

private lemma sign_ne_zero_of_notMem {a b p : Pt} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b]) :
    (∡ a p b).sign ≠ 0 := by
  rw [Ne, oangle_sign_eq_zero_iff_collinear]
  intro hcol
  exact hp (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)

private lemma ne_of_side {a b p : Pt} (hp : p ∉ line[ℝ, a, b]) : p ≠ a ∧ p ≠ b :=
  ⟨fun h => hp (h ▸ left_mem_affineSpan_pair ℝ a b), fun h => hp (h ▸ right_mem_affineSpan_pair ℝ a b)⟩

private lemma oangle_eq_of_angle_eq {a p b a' q b' : Pt} (hap : a ≠ p) (hbp : b ≠ p) (haq : a' ≠ q)
    (hbq : b' ≠ q) (h : ∠ a p b = ∠ a' q b') (hs : (∡ a p b).sign = (∡ a' q b').sign)
    (hne : (∡ a p b).sign ≠ 0) : ∡ a p b = ∡ a' q b' := by
  have hc : Real.Angle.cos (∡ a p b) = Real.Angle.cos (∡ a' q b') := by
    rw [cos_oangle_eq_cos_angle hap hbp, cos_oangle_eq_cos_angle haq hbq, h]
  rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.1 hc with h1 | h1
  · exact h1
  · exfalso
    rw [h1, Real.Angle.sign_neg] at hs hne
    have h0 := SignType.neg_eq_self_iff.1 hs
    rw [h0] at hne
    exact hne rfl

/-- Two circles with three distinct common points coincide (III.10). -/
private lemma circ_eq {c₁ c₂ x y z : Pt} {r₁ r₂ : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx1 : dist x c₁ = r₁) (hy1 : dist y c₁ = r₁) (hz1 : dist z c₁ = r₁)
    (hx2 : dist x c₂ = r₂) (hy2 : dist y c₂ = r₂) (hz2 : dist z c₂ = r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    exact ⟨rfl, hx1.symm.trans hx2⟩
  · rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hc hxy hx1 hy1 hz1 hx2 hy2
      hz2 with h | h
    · exact absurd h.symm hxz
    · exact absurd h.symm hyz

private lemma opp_sum {c a b p q : Pt} {r : ℝ} (ha : dist a c = r) (hb : dist b c = r)
    (hp : dist p c = r) (hq : dist q c = r) (hab : a ≠ b) (hside : line[ℝ, a, b].SOppSide p q) :
    ∠ a p b + ∠ a q b = π := by
  let s : Sphere Pt := ⟨c, r⟩
  have hsa : a ∈ s := by simpa [s, mem_sphere] using ha
  have hsb : b ∈ s := by simpa [s, mem_sphere] using hb
  have hsp : p ∈ s := by simpa [s, mem_sphere] using hp
  have hsq : q ∈ s := by simpa [s, mem_sphere] using hq
  obtain ⟨hpa, hpb⟩ := ne_of_side hside.2.1
  obtain ⟨hqa, hqb⟩ := ne_of_side hside.2.2
  have h2 := Sphere.two_zsmul_oangle_eq hsa hsp hsq hsb hpa hpb hqa hqb
  have hsign : (∡ a q b).sign = -(∡ a p b).sign :=
    hside.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hne := sign_ne_zero_of_notMem hab hside.2.1
  rcases Real.Angle.two_zsmul_eq_iff.1 h2 with h | h
  · exfalso
    rw [h] at hsign hne
    have h0 := SignType.neg_eq_self_iff.1 hsign.symm
    exact hne h0
  · have hcos : Real.cos (∠ a p b) = Real.cos (π - ∠ a q b) := by
      rw [← cos_oangle_eq_cos_angle hpa.symm hpb.symm, Real.cos_pi_sub,
        ← cos_oangle_eq_cos_angle hqa.symm hqb.symm, h, Real.Angle.cos_add_pi]
    have := Real.injOn_cos ⟨angle_nonneg a p b, angle_le_pi a p b⟩
      ⟨by linarith [angle_le_pi a q b], by linarith [angle_nonneg a q b]⟩ hcos
    linarith

/-! ### Proofs -/

theorem c26_true : c26 := by
  rintro c₁ c₂ r₁ r₂ - - - ⟨w, hw1, hw2⟩ - ⟨x, y, z, hxy, hyz, hxz, hx1, hy1, hz1, hx2, hy2, hz2⟩
  obtain ⟨h1, h2⟩ := circ_eq hxy hyz hxz hx1 hy1 hz1 hx2 hy2 hz2
  rw [← h1, hw1, h2] at hw2
  exact lt_irrefl _ hw2

theorem c27_true : c27 := by
  rintro c₁ r₁ c₂ r₂ - hr₂ ⟨-, -, hin⟩ p hp1 hp2
  by_cases hc : c₁ = c₂
  · subst hc
    simp
  set d := dist c₁ c₂ with hd
  have hd0 : 0 < d := dist_pos.2 hc
  have hcc : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
  have hq2 : dist (c₂ + (r₂ / d) • (c₂ - c₁)) c₂ = r₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr₂ hd0), hcc]
    field_simp
  have hq1 : dist (c₂ + (r₂ / d) • (c₂ - c₁)) c₁ = d + r₂ := by
    rw [dist_eq_norm, show c₂ + (r₂ / d) • (c₂ - c₁) - c₁ = (1 + r₂ / d) • (c₂ - c₁) by module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity), hcc]
    field_simp
  have h1 := hin _ hq2
  have h2 : dist p c₁ ≤ dist p c₂ + dist c₂ c₁ := dist_triangle _ _ _
  apply dist_add_dist_eq_iff.1
  rw [dist_comm c₂ p, dist_comm c₁ p]
  rw [dist_comm c₂ c₁] at h2
  linarith [dist_triangle c₁ p c₂, dist_comm c₁ p, dist_comm p c₂]

private lemma touchOut_ge {c₁ c₂ : Pt} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂)) : r₁ + r₂ ≤ dist c₁ c₂ := by
  by_contra hlt
  push Not at hlt
  have hsum : 0 < r₁ + r₂ := by positivity
  have hm1 : dist (AffineMap.lineMap c₁ c₂ (r₁ / (r₁ + r₂))) c₁ < r₁ := by
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ hsum]
    nlinarith
  have hm2 : dist (AffineMap.lineMap c₁ c₂ (r₁ / (r₁ + r₂))) c₂ < r₂ := by
    rw [dist_lineMap_right, show (1 : ℝ) - r₁ / (r₁ + r₂) = r₂ / (r₁ + r₂) by field_simp; ring,
      Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hsum]
    nlinarith
  exact Set.disjoint_left.1 hdisj (Metric.mem_ball.2 hm1) (Metric.mem_ball.2 hm2)

theorem c28_true : c28 := by
  rintro c₁ r₁ c₂ r₂ hr₁ hr₂ ⟨-, hdisj⟩ p hp1 hp2
  have hge := touchOut_ge hr₁ hr₂ hdisj
  have htri : dist c₁ c₂ ≤ dist c₁ p + dist p c₂ := dist_triangle _ _ _
  apply dist_add_dist_eq_iff.1
  rw [dist_comm c₁ p] at htri ⊢
  linarith

theorem c29_true : c29 := by
  intro c₁ r₁ c₂ r₂ hr₁ hr₂ h p q hp1 hp2 hq1 hq2
  rcases h with hin | hout
  · have hc : c₁ ≠ c₂ := by
      rintro rfl
      rcases hin.1 with h | h
      · exact h rfl
      · exact h (hp1.symm.trans hp2)
    have hwp := c27_true c₁ r₁ c₂ r₂ hr₁ hr₂ hin p hp1 hp2
    have hwq := c27_true c₁ r₁ c₂ r₂ hr₁ hr₂ hin q hq1 hq2
    have hpc : c₁ ≠ p := fun h => by rw [← h, dist_self] at hp1; linarith
    have hqc : c₁ ≠ q := fun h => by rw [← h, dist_self] at hq1; linarith
    have e1 := wbtw_eq_lineMap hwp hpc
    have e2 := wbtw_eq_lineMap hwq hqc
    rw [dist_comm c₁ p, hp1] at e1
    rw [dist_comm c₁ q, hq1] at e2
    have hne : dist c₁ c₂ / r₁ ≠ 0 := div_ne_zero (dist_ne_zero.2 hc) hr₁.ne'
    exact lineMap_inj hne (e1.symm.trans e2)
  · have hge := touchOut_ge hr₁ hr₂ hout.2
    have hc : c₁ ≠ c₂ := by
      rintro rfl
      rw [dist_self] at hge
      linarith
    have hwp := c28_true c₁ r₁ c₂ r₂ hr₁ hr₂ hout p hp1 hp2
    have hwq := c28_true c₁ r₁ c₂ r₂ hr₁ hr₂ hout q hq1 hq2
    rw [wbtw_eq_lineMap hwp hc, wbtw_eq_lineMap hwq hc, dist_comm c₁ p, dist_comm c₁ q, hp1, hq1]

private lemma chord_sq {c a b f : Pt} {r : ℝ} (ha : dist a c = r) (hb : dist b c = r) (_hab : a ≠ b)
    (hf : f ∈ line[ℝ, a, b]) (hperp : inner ℝ (c - f) (b - a) = 0) :
    dist a b ^ 2 = 4 * (r ^ 2 - dist c f ^ 2) := by
  obtain ⟨t, rfl⟩ := mem_line_iff.1 hf
  set w := b - a
  set u := c - (a + t • w)
  have e1 : c - a = u + t • w := by simp only [u]; abel
  have e2 : c - b = u + (t - 1) • w := by simp only [u, w]; module
  have h1 : ‖c - a‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
    rw [e1, norm_add_sq_real, real_inner_smul_right, hperp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h2 : ‖c - b‖ ^ 2 = ‖u‖ ^ 2 + (t - 1) ^ 2 * ‖w‖ ^ 2 := by
    rw [e2, norm_add_sq_real, real_inner_smul_right, hperp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [← dist_eq_norm, dist_comm, ha] at h1
  rw [← dist_eq_norm, dist_comm, hb] at h2
  rw [dist_eq_norm a b, norm_sub_rev, dist_eq_norm c]
  linear_combination (2 * t - 3) * h1 + (-1 - 2 * t) * h2

theorem c30_true : c30 := by
  intro c r hr a b a' b' f f' ha hb ha' hb' hab hab' hf hfp hf' hfp'
  have h1 := chord_sq ha hb hab hf hfp
  have h2 := chord_sq ha' hb' hab' hf' hfp'
  constructor
  · intro h
    have : dist c f ^ 2 = dist c f' ^ 2 := by rw [h] at h1; linarith
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
  · intro h
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, h1, h2, h]

theorem c31_true : c31 := by
  intro c r hr
  refine ⟨fun a b a' b' ha hb ha' hb' hw hab' hnw => ?_, fun a₁ b₁ a₂ b₂ f₁ f₂ ha₁ hb₁ ha₂ hb₂ h₁ h₂ _ _
    hf₁ hp₁ hf₂ hp₂ hlt => ?_⟩
  · have e := dist_add_dist_eq_iff.2 hw
    have hle : dist a' b' ≤ dist a' c + dist c b' := dist_triangle _ _ _
    have hne : dist a' c + dist c b' ≠ dist a' b' := fun h => hnw (dist_add_dist_eq_iff.1 h)
    rw [dist_comm c b'] at hle hne
    rw [dist_comm c b] at e
    rw [← e, ha, hb]
    rw [ha', hb'] at hle hne
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · have e1 := chord_sq ha₁ hb₁ h₁ hf₁ hp₁
    have e2 := chord_sq ha₂ hb₂ h₂ hf₂ hp₂
    have hsq : dist c f₁ ^ 2 < dist c f₂ ^ 2 := by nlinarith [dist_nonneg (x := c) (y := f₁)]
    have : dist a₂ b₂ ^ 2 < dist a₁ b₁ ^ 2 := by rw [e1, e2]; linarith
    nlinarith [dist_nonneg (x := a₂) (y := b₂), dist_nonneg (x := a₁) (y := b₁)]

theorem c32_true : c32 := by
  intro c r hr a ha
  have hca : c - a ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, dist_self] at ha
    linarith
  refine ⟨fun q hq hperp => ?_, fun e _ hk => ?_, fun e _ hang => ?_, fun f e hf hperp hside _ => ?_⟩
  · have h := ray_sq a c q 1
    rw [AffineMap.lineMap_apply_one, hperp, ha] at h
    have : 0 < dist q a := dist_pos.2 hq
    nlinarith [dist_nonneg (x := q) (y := c)]
  · exact ⟨_, AffineMap.lineMap_mem_affineSpan_pair _ _ _, inside_line hr ha hk⟩
  · apply inside_ray hr ha
    by_contra hk
    push Not at hk
    have := InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.1 hk
    exact absurd hang (not_lt.2 this)
  · apply inside_ray hr ha
    have hfa : a ≠ f := hf.symm
    have h := side_pos hfa hca (by rw [real_inner_comm]; exact hperp) hside
    have hcc : 0 < inner ℝ (c - a) (c - a) := real_inner_self_pos.2 hca
    nlinarith

theorem c33_true : c33 := by
  intro c r hr
  refine ⟨fun a e ha _ hperp => touch_perp ha hperp, fun u v _ ht p q hp hq hpc hqc => ?_⟩
  by_contra hpq
  have h1 := ray_sq p c q 1
  rw [AffineMap.lineMap_apply_one, hpc, hqc] at h1
  have h2 := ray_sq p c q (1 / 2)
  rw [hpc] at h2
  have hmem : AffineMap.lineMap p q (1 / 2 : ℝ) ∈ line[ℝ, u, v] := AffineMap.lineMap_mem _ hp hq
  have hle := ht.2 _ hmem
  have hd : 0 < dist q p := dist_pos.2 (Ne.symm hpq)
  nlinarith [dist_nonneg (x := AffineMap.lineMap p q (1 / 2 : ℝ)) (y := c)]

theorem c34_true : c34 := by
  intro c r₀ A hr₀ hle
  set r := dist r₀ c with hr
  have hr0 : 0 < r := dist_pos.2 hr₀
  have hcA : c ≠ A := by
    rintro rfl
    rw [dist_self] at hle
    linarith
  have hc : Constructible {c, r₀, A} c := .base (by simp)
  have hA : Constructible {c, r₀, A} A := .base (by simp)
  have hR : Constructible {c, r₀, A} r₀ := .base (by simp)
  rcases eq_or_lt_of_le hle with heq | hlt
  · -- the given point is on the circle: the perpendicular to the radius at it (I.11)
    obtain ⟨F, hF, hFA, hperp⟩ := BookI.Prop11_true c A A hcA (right_mem_affineSpan_pair ℝ c A)
    refine ⟨F, hF.mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto),
      hFA.symm.symm, ?_⟩
    apply touch_perp heq.symm
    simp only [vsub_eq_sub] at hperp
    rw [show c - A = -(A - c) by abel, inner_neg_right, hperp, neg_zero]
  · -- the given point is outside: the circle on the diameter `cA` meets the given circle at the contact `T`
    set d := dist A c with hd
    set M := midpoint ℝ c A
    have hM : Constructible {c, r₀, A} M := BookI.Prop09to12Aux.constructible_midpoint hc hA hcA
    have hcM : dist c M = d / 2 := by
      rw [dist_left_midpoint, Real.norm_eq_abs, dist_comm]; norm_num; ring
    obtain ⟨T, hTc, hTM⟩ := BookI.Prop20to23Aux.exists_dist_eq_dist_eq c M (a := r) (c := d / 2)
      (by rw [hcM]; linarith) (by rw [hcM]; linarith) (by rw [hcM]; linarith)
    have hcM' : c ≠ M := by
      intro h
      rw [← h, dist_self] at hcM
      have : 0 < d := lt_of_lt_of_le hr0 hle
      linarith
    have hT : Constructible {c, r₀, A} T := .circleCircle hc hR hM hc hcM' (by rw [hTc]) (by rw [hTM, hcM])
    have hTA : T ≠ A := by
      rintro rfl
      linarith
    refine ⟨T, hT, hTA, ?_⟩
    rw [Set.pair_comm]
    apply touch_perp hTc
    -- Thales: `T` is on the circle with diameter `cA`
    have h1 := dist_sq_coord T c
    have h2 := dist_sq_coord T M
    have h3 := dist_sq_coord A c
    have hMc : ∀ i, M i = (c i + A i) / 2 := by
      intro i
      simp [M, midpoint_eq_smul_add]
      ring
    rw [hTc] at h1
    rw [hTM, hMc 0, hMc 1] at h2
    rw [← hd] at h3
    rw [inner_coord]
    simp only [PiLp.sub_apply]
    nlinarith

theorem c35_true : c35 := by
  intro c r hr u v p _ ht hp hpc x hx _
  have h := perp_of_touch hr ht hp hpc hx
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp only [vsub_eq_sub]
  rw [real_inner_comm]
  exact h

theorem c36_true : c36 := by
  intro c r hr u v p q huv ht hp hpc hqp hperp
  have hx : (v - u) + p ∈ line[ℝ, u, v] :=
    AffineSubspace.vadd_mem_of_mem_direction
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ u v) (left_mem_affineSpan_pair ℝ u v)) hp
  have h := perp_of_touch hr ht hp hpc hx
  rw [add_sub_cancel_right] at h
  obtain ⟨s, hs⟩ := perp2 (sub_ne_zero.2 huv.symm) (sub_ne_zero.2 hqp)
    (by rw [real_inner_comm]; exact h) hperp
  exact mem_line_iff.2 ⟨s, by rw [← hs]; abel⟩

private lemma center_double {c a b p : Pt} {r : ℝ} (ha : dist a c = r) (hb : dist b c = r)
    (hp : dist p c = r) (hside : line[ℝ, a, b].SSameSide p c) : ∠ a c b = 2 * ∠ a p b := by
  let s : Sphere Pt := ⟨c, r⟩
  have hsa : a ∈ s := by simpa [s, mem_sphere] using ha
  have hsb : b ∈ s := by simpa [s, mem_sphere] using hb
  have hsp : p ∈ s := by simpa [s, mem_sphere] using hp
  obtain ⟨hpa, hpb⟩ := ne_of_side hside.2.1
  have key := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi hsa hsp hsb hpa hpb ?_
  · simpa [s] using key
  have hsign : (∡ a c b).sign = (∡ a p b).sign :=
    hside.oangle_sign_eq (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hc := Sphere.oangle_center_eq_two_zsmul_oangle hsa hsp hsb hpa hpb
  have hc' : ∡ a c b = (2 : ℤ) • ∡ a p b := hc
  rw [hc'] at hsign
  rcases Real.Angle.sign_two_zsmul_eq_sign_iff.1 hsign with h | h
  · exact absurd ((oangle_eq_pi_iff_sbtw.1 h).wbtw.mem_affineSpan) hside.2.1
  · rw [angle_eq_abs_oangle_toReal hpa.symm hpb.symm]
    linarith

theorem c37_true : c37 := by
  intro c r _ a b p ha hb hp _ hside
  exact center_double ha hb hp hside

theorem c38_true : c38 := by
  intro c r _ a b p q ha hb hp hq hab hside
  let s : Sphere Pt := ⟨c, r⟩
  have hsa : a ∈ s := by simpa [s, mem_sphere] using ha
  have hsb : b ∈ s := by simpa [s, mem_sphere] using hb
  have hsp : p ∈ s := by simpa [s, mem_sphere] using hp
  have hsq : q ∈ s := by simpa [s, mem_sphere] using hq
  obtain ⟨hpa, hpb⟩ := ne_of_side hside.2.1
  obtain ⟨hqa, hqb⟩ := ne_of_side hside.2.2
  have h2 := Sphere.two_zsmul_oangle_eq hsa hsp hsq hsb hpa hpb hqa hqb
  have hsign : (∡ a q b).sign = (∡ a p b).sign :=
    hside.oangle_sign_eq (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hne := sign_ne_zero_of_notMem hab hside.2.1
  have heq := (Real.Angle.two_zsmul_eq_iff_eq hne hsign.symm).1 h2
  rw [angle_eq_abs_oangle_toReal hpa.symm hpb.symm, angle_eq_abs_oangle_toReal hqa.symm hqb.symm, heq]

theorem c39_true : c39 := by
  intro O r _ a b c d ha hb hc hd hac hbd' hbd hac'
  have h1 := opp_sum hb hd ha hc hbd' hbd
  have h2 := opp_sum ha hc hb hd hac hac'
  rw [angle_comm d a b]
  rw [angle_comm c d a]
  exact ⟨h1, h2⟩

theorem c40_true : c40 := by
  intro a b hab c₁ c₂ r₁ r₂ _ _ ha1 hb1 ha2 hb2 p₁ p₂ hp1 hp2 hside hsim
  have hmem1 : p₁ ∈ HB.arcS c₁ r₁ a b p₁ :=
    ⟨hp1, AffineSubspace.wSameSide_self_iff.2 ⟨a, left_mem_affineSpan_pair ℝ a b⟩⟩
  have hmem2 : p₂ ∈ HB.arcS c₂ r₂ a b p₂ :=
    ⟨hp2, AffineSubspace.wSameSide_self_iff.2 ⟨a, left_mem_affineSpan_pair ℝ a b⟩⟩
  obtain ⟨hpa, hpb⟩ := ne_of_side hside.2.1
  obtain ⟨hqa, hqb⟩ := ne_of_side hside.2.2
  have hang := hsim p₁ hmem1 p₂ hmem2 hpa hpb hqa hqb
  have hsign : (∡ a p₂ b).sign = (∡ a p₁ b).sign :=
    hside.oangle_sign_eq (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hne := sign_ne_zero_of_notMem hab hside.2.1
  have heq := oangle_eq_of_angle_eq hpa.symm hpb.symm hqa.symm hqb.symm hang hsign.symm hne
  have hcol : ¬ Collinear ℝ ({a, p₁, b} : Set Pt) := by
    intro hcol
    exact hside.2.1 (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)
  have hcos := cospherical_of_two_zsmul_oangle_eq_of_not_collinear (congrArg ((2 : ℤ) • ·) heq) hcol
  obtain ⟨o, R, hR⟩ := hcos
  have hoa := hR a (by simp)
  have hob := hR b (by simp)
  have hop := hR p₁ (by simp)
  have hoq := hR p₂ (by simp)
  obtain ⟨e1, f1⟩ := circ_eq hab hpb.symm hpa.symm ha1 hb1 hp1 hoa hob hop
  obtain ⟨e2, f2⟩ := circ_eq hab hqb.symm hqa.symm hoa hob hoq ha2 hb2 hp2
  subst e1 e2 f1 f2
  congr 1
  ext x
  simp only [HB.segS, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => ⟨fun h => h.trans_sSameSide hside, fun h => h.trans_sSameSide hside.symm⟩

theorem c48_true : c48 := by
  intro c r hr a b ha hb hab
  refine ⟨fun hw p hp hpa hpb => ?_, fun p hp hside => ?_, fun p hp hside => ?_, fun e hperp hside => ?_,
    fun e hperp hside => ?_⟩
  · -- the centre is the midpoint of the diameter
    have hm := wbtw_eq_lineMap hw hab
    rw [← dist_add_dist_eq_iff.2 hw, ha, dist_comm c b, hb] at hm
    rw [show r / (r + r) = 1 / 2 by field_simp; ring] at hm
    have hci : ∀ i, c i = (a i + b i) / 2 := by
      intro i
      rw [hm]
      simp [AffineMap.lineMap_apply]
      ring
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, inner_coord]
    have h1 := dist_sq_coord p c
    have h2 := dist_sq_coord a c
    rw [hp] at h1
    rw [ha] at h2
    rw [hci 0, hci 1] at h1 h2
    simp only [vsub_eq_sub, PiLp.sub_apply]
    nlinarith
  · have hd := center_double ha hb hp hside
    have hlt : ∠ a c b < π := by
      rcases (angle_le_pi a c b).lt_or_eq with h | h
      · exact h
      · exact absurd (angle_eq_pi_iff_sbtw.1 h).wbtw.mem_affineSpan hside.2.2
    linarith
  · -- the inner product `⟪a - p, b - p⟫` is `-⟪N, p - a⟫` with `N = (a - c) + (b - c)` normal to `ab`
    set N : Pt := (a - c) + (b - c) with hN
    have hNb : inner ℝ N (b - a) = 0 := by
      rw [inner_coord]
      have h1 := dist_sq_coord a c
      have h2 := dist_sq_coord b c
      rw [ha] at h1
      rw [hb] at h2
      simp only [hN, PiLp.add_apply, PiLp.sub_apply]
      nlinarith
    have hN0 : N ≠ 0 := by
      intro h0
      apply hside.2.2
      refine mem_line_iff.2 ⟨1 / 2, ?_⟩
      ext i
      have := congrArg (· i) h0
      simp only [hN, PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply] at this
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linarith
    have hs := side_neg hab hN0 hNb hside
    have h1 := dist_sq_coord a c
    have h2 := dist_sq_coord b c
    have h3 := dist_sq_coord p c
    rw [ha] at h1
    rw [hb] at h2
    rw [hp] at h3
    have hN2 : 0 < N 0 ^ 2 + N 1 ^ 2 := by
      by_contra hle
      apply hN0
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.zero_apply]; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1)]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply]; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1)]
    have hcN : inner ℝ (c - a) N < 0 := by
      rw [inner_coord]
      simp only [hN, PiLp.add_apply, PiLp.sub_apply] at hN2 ⊢
      nlinarith
    have hpN : 0 < inner ℝ (p - a) N := by
      by_contra hle
      push Not at hle
      nlinarith
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle]
    simp only [vsub_eq_sub]
    rw [inner_coord] at hpN ⊢
    simp only [hN, PiLp.add_apply, PiLp.sub_apply] at hpN ⊢
    nlinarith
  · apply inside_ray hr ha
    have hea : e - a ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      exact hside.2.1 (h ▸ left_mem_affineSpan_pair ℝ a b)
    have h := side_pos hab hea hperp hside
    have hee : 0 < inner ℝ (e - a) (e - a) := real_inner_self_pos.2 hea
    rw [← real_inner_comm (e - a) (c - a)]
    nlinarith
  · have hea : e - a ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      exact hside.2.1 (h ▸ left_mem_affineSpan_pair ℝ a b)
    have h := side_neg hab hea hperp hside
    have hee : 0 < inner ℝ (e - a) (e - a) := real_inner_self_pos.2 hea
    have hk : inner ℝ (e - a) (c - a) < 0 := by
      rw [← real_inner_comm (e - a) (c - a)]
      nlinarith
    refine ⟨1, one_pos, fun s hs _ => ?_⟩
    have h2 := ray_sq a c e s
    rw [ha] at h2
    nlinarith [dist_nonneg (x := AffineMap.lineMap a e s) (y := c), sq_nonneg (s * dist e a)]

theorem c49_true : c49 := by
  refine ⟨fun a b c hind h => ?_, fun a b c d hs h => ?_⟩
  · have hba : b ≠ a := fun e => by
      have := hind.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
      simp [e] at this
    have hsum := angle_add_angle_add_angle_eq_pi c hba
    rw [angle_comm c a b] at hsum
    linarith
  · have h13 := BookI.Prop13_of_sbtw c a b d hs
    constructor <;> linarith

theorem c50_true : c50 := by
  intro c r hr a f b p ha hfa ht hb hba hp hside
  have hperp := perp_of_touch hr ht (left_mem_affineSpan_pair ℝ a f) ha (right_mem_affineSpan_pair ℝ a f)
  let s : Sphere Pt := ⟨c, r⟩
  have hsa : a ∈ s := by simpa [s, mem_sphere] using ha
  have hsb : b ∈ s := by simpa [s, mem_sphere] using hb
  have hsp : p ∈ s := by simpa [s, mem_sphere] using hp
  obtain ⟨hpa, hpb⟩ := ne_of_side hside.2.1
  have htan : s.IsTangentAt a line[ℝ, a, f] := by
    refine ⟨hsa, left_mem_affineSpan_pair ℝ a f, ?_⟩
    rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, Sphere.mem_orthRadius_iff_inner_left]
    rcases hx with rfl | rfl
    · simp
    · simp only [vsub_eq_sub]
      rw [show a - s.center = -(c - a) by simp [s]]
      rw [inner_neg_right, hperp, neg_zero]
  have h2 := Sphere.two_zsmul_oangle_tangent_eq hsa hsb hsp htan hfa hpa hpb
  have hab : a ≠ b := hba.symm
  have hne := sign_ne_zero_of_notMem hab hside.2.1
  have hs1 : (∡ a p b).sign = -(∡ a f b).sign :=
    hside.symm.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hs2 : (∡ f a b).sign = -(∡ a f b).sign := by
    rw [oangle_rev, Real.Angle.sign_neg, oangle_rotate_sign f b a, oangle_rotate_sign a f b]
  have hsign : (∡ f a b).sign = (∡ a p b).sign := by rw [hs1, hs2]
  have heq := (Real.Angle.two_zsmul_eq_iff_eq (by rw [hsign]; exact hne) hsign).1 h2
  rw [angle_eq_abs_oangle_toReal hfa hba, angle_eq_abs_oangle_toReal hpa.symm hpb.symm, heq]


/-! ### Constructions and congruences (III.25, III.28, III.30) -/

private lemma mid_coord (P Q : Pt) (i : Fin 2) : (midpoint ℝ P Q) i = (P i + Q i) / 2 := by
  simp [midpoint_eq_smul_add]
  ring

private lemma eqdist_perp {P Q x : Pt} (h : dist P x = dist Q x) :
    inner ℝ (x - midpoint ℝ P Q) (Q - P) = 0 := by
  have h2 : dist P x ^ 2 = dist Q x ^ 2 := by rw [h]
  rw [dist_sq_coord, dist_sq_coord] at h2
  rw [inner_coord]
  simp only [PiLp.sub_apply, mid_coord]
  linear_combination (1 / 2 : ℝ) * h2

private lemma perp_eqdist {P Q x : Pt} (h : inner ℝ (x - midpoint ℝ P Q) (Q - P) = 0) :
    dist P x = dist Q x := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_coord, dist_sq_coord]
  rw [inner_coord] at h
  simp only [PiLp.sub_apply, mid_coord] at h
  linear_combination 2 * h

private lemma mem_bis_iff {m w x : Pt} : x ∈ line[ℝ, m + w, m + -w] ↔ ∃ t : ℝ, x = m + t • w := by
  rw [mem_line_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨1 - 2 * t, by module⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(1 - t) / 2, by module⟩

private lemma bisector {S : Set Pt} {P Q : Pt} (hP : Constructible S P) (hQ : Constructible S Q)
    (hPQ : P ≠ Q) : ∃ w : Pt, w ≠ 0 ∧ inner ℝ w (Q - P) = 0 ∧
      Constructible S (midpoint ℝ P Q + w) ∧ Constructible S (midpoint ℝ P Q + -w) ∧
      midpoint ℝ P Q + w ≠ midpoint ℝ P Q + -w := by
  obtain ⟨w, hw, hn⟩ := BookI.Prop09to12Aux.exists_apex_vector P Q
  have hQP : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hn
    nlinarith
  have hw' : inner ℝ (-w) (Q - P) = 0 := by rw [inner_neg_left, hw, neg_zero]
  have hn' : ‖-w‖ ^ 2 = 3 / 4 * ‖Q - P‖ ^ 2 := by rw [norm_neg, hn]
  refine ⟨w, hw0, hw, BookI.Prop09to12Aux.constructible_apex hP hQ hPQ hw hn,
    BookI.Prop09to12Aux.constructible_apex hP hQ hPQ hw' hn', ?_⟩
  intro h
  apply hw0
  have h1 : w = -w := add_left_cancel h
  have h2 : (2 : ℝ) • w = 0 := by rw [two_smul]; nth_rw 1 [h1]; exact neg_add_cancel w
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma center_constr {c a b p : Pt} {r : ℝ} (ha : dist a c = r) (hb : dist b c = r)
    (hp : dist p c = r) (hab : a ≠ b) (hpl : p ∉ line[ℝ, a, b]) : Constructible {a, b, p} c := by
  obtain ⟨hpa, hpb⟩ := ne_of_side hpl
  have hA : Constructible {a, b, p} a := .base (by simp)
  have hB : Constructible {a, b, p} b := .base (by simp)
  have hP : Constructible {a, b, p} p := .base (by simp)
  obtain ⟨w₁, hw₁, hw₁p, hX₁, hX₂, hX⟩ := bisector hA hP hpa.symm
  obtain ⟨w₂, hw₂, hw₂p, hY₁, hY₂, hY⟩ := bisector hP hB hpb
  have hc1 : c ∈ line[ℝ, midpoint ℝ a p + w₁, midpoint ℝ a p + -w₁] := by
    have h := eqdist_perp (P := a) (Q := p) (x := c) (by rw [ha, hp])
    obtain ⟨s, hs⟩ := perp2 (sub_ne_zero.2 hpa) hw₁ h hw₁p
    exact mem_bis_iff.2 ⟨s, by rw [← hs]; abel⟩
  have hc2 : c ∈ line[ℝ, midpoint ℝ p b + w₂, midpoint ℝ p b + -w₂] := by
    have h := eqdist_perp (P := p) (Q := b) (x := c) (by rw [hp, hb])
    obtain ⟨s, hs⟩ := perp2 (sub_ne_zero.2 hpb.symm) hw₂ h hw₂p
    exact mem_bis_iff.2 ⟨s, by rw [← hs]; abel⟩
  refine .lineLine hX₁ hX₂ hY₁ hY₂ hX hY ?_ hc1 hc2
  intro heq
  have hm2 := (mem_bis_iff (m := midpoint ℝ p b) (w := w₂) (x := midpoint ℝ p b)).2 ⟨0, by simp⟩
  rw [← heq] at hm2
  have hm1 := (mem_bis_iff (m := midpoint ℝ a p) (w := w₁) (x := midpoint ℝ a p)).2 ⟨0, by simp⟩
  rw [heq] at hm1
  obtain ⟨t₁, ht₁⟩ := mem_bis_iff.1 hm2
  obtain ⟨t₂, ht₂⟩ := mem_bis_iff.1 hm1
  have e1 : inner ℝ (midpoint ℝ p b - midpoint ℝ a p) (p - a) = 0 := by
    rw [ht₁, add_sub_cancel_left, real_inner_smul_left, hw₁p, mul_zero]
  have e2 : inner ℝ (midpoint ℝ a p - midpoint ℝ p b) (b - p) = 0 := by
    rw [ht₂, add_sub_cancel_left, real_inner_smul_left, hw₂p, mul_zero]
  apply hab
  rw [inner_coord] at e1 e2
  simp only [PiLp.sub_apply, mid_coord] at e1 e2
  have h0 : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 0 := by linear_combination 2 * e1 - 2 * e2
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
  · simp only [Fin.mk_one, Fin.isValue]; nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]

theorem c42_true : c42 := by
  intro c r _ a b p ha hb hp hab hpl
  exact ⟨c, center_constr ha hb hp hab hpl, fun x => by rw [ha]⟩

private lemma notMem_of_inner {a b x n : Pt} (hnb : inner ℝ n (b - a) = 0)
    (hx : inner ℝ (x - a) n ≠ 0) : x ∉ line[ℝ, a, b] :=
  fun h => hx (inner_line h hnb)

private lemma side_of_pos {a b x y n : Pt} (hab : a ≠ b) (hn : n ≠ 0) (hnb : inner ℝ n (b - a) = 0)
    (h : 0 < inner ℝ (x - a) n * inner ℝ (y - a) n) : line[ℝ, a, b].SSameSide x y := by
  have hX : inner ℝ (x - a) n ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have hY : inner ℝ (y - a) n ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
  rw [AffineSubspace.sSameSide_iff_exists_left (left_mem_affineSpan_pair ℝ a b)]
  obtain ⟨X, hXd⟩ : ∃ X, X = inner ℝ (x - a) n := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = inner ℝ (y - a) n := ⟨_, rfl⟩
  rw [← hXd, ← hYd] at h
  rw [← hXd] at hX
  have hl : 0 < Y / X := by
    rcases lt_or_gt_of_ne hX with hX' | hX'
    · exact div_pos_of_neg_of_neg (by nlinarith) hX'
    · exact div_pos (by nlinarith) hX'
  refine ⟨notMem_of_inner hnb (hXd ▸ hX), notMem_of_inner hnb hY, y - (Y / X) • (x - a), ?_, ?_⟩
  · have hperp : inner ℝ ((y - (Y / X) • (x - a)) - a) n = 0 := by
      rw [show (y - (Y / X) • (x - a)) - a = (y - a) - (Y / X) • (x - a) by abel, inner_sub_left,
        real_inner_smul_left, ← hXd, ← hYd]
      field_simp
      ring
    obtain ⟨s, hs⟩ := perp2 hn (sub_ne_zero.2 hab.symm) hperp (by rw [real_inner_comm]; exact hnb)
    exact mem_line_iff.2 ⟨s, by rw [← hs]; abel⟩
  · simp only [vsub_eq_sub, sub_sub_cancel]
    exact SameRay.sameRay_nonneg_smul_right _ hl.le

private lemma side_of_neg {a b x y n : Pt} (hab : a ≠ b) (hn : n ≠ 0) (hnb : inner ℝ n (b - a) = 0)
    (h : inner ℝ (x - a) n * inner ℝ (y - a) n < 0) : line[ℝ, a, b].SOppSide x y := by
  have hX : inner ℝ (x - a) n ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have hY : inner ℝ (y - a) n ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
  rw [AffineSubspace.sOppSide_iff_exists_left (left_mem_affineSpan_pair ℝ a b)]
  obtain ⟨X, hXd⟩ : ∃ X, X = inner ℝ (x - a) n := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = inner ℝ (y - a) n := ⟨_, rfl⟩
  rw [← hXd, ← hYd] at h
  rw [← hXd] at hX
  have hl : 0 < -(Y / X) := by
    rcases lt_or_gt_of_ne hX with hX' | hX'
    · have : 0 < Y := by nlinarith
      have := div_neg_of_pos_of_neg this hX'
      linarith
    · have : Y < 0 := by nlinarith
      have := div_neg_of_neg_of_pos this hX'
      linarith
  refine ⟨notMem_of_inner hnb (hXd ▸ hX), notMem_of_inner hnb hY, y + (-(Y / X)) • (x - a), ?_, ?_⟩
  · have hperp : inner ℝ ((y + (-(Y / X)) • (x - a)) - a) n = 0 := by
      rw [show (y + (-(Y / X)) • (x - a)) - a = (y - a) + (-(Y / X)) • (x - a) by abel, inner_add_left,
        real_inner_smul_left, ← hXd, ← hYd]
      field_simp
      ring
    obtain ⟨s, hs⟩ := perp2 hn (sub_ne_zero.2 hab.symm) hperp (by rw [real_inner_comm]; exact hnb)
    exact mem_line_iff.2 ⟨s, by rw [← hs]; abel⟩
  · simp only [vsub_eq_sub, add_sub_cancel_left]
    exact SameRay.sameRay_nonneg_smul_right _ hl.le

private noncomputable def J (v : Pt) : Pt := !₂[-(v 1), v 0]

private lemma J0 (v : Pt) : J v 0 = -(v 1) := by simp [J]

private lemma J1 (v : Pt) : J v 1 = v 0 := by simp [J]

private lemma tri {a b x y : Pt} (hab : a ≠ b) (hx : x ∉ line[ℝ, a, b]) (hy : y ∉ line[ℝ, a, b]) :
    line[ℝ, a, b].SSameSide x y ∨ line[ℝ, a, b].SOppSide x y := by
  have hn : J (b - a) ≠ 0 := by
    intro h
    apply hab
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp only [J0, J1, PiLp.sub_apply, PiLp.zero_apply] at h0 h1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith
    · simp only [Fin.mk_one, Fin.isValue]; linarith
  have hnb : inner ℝ (J (b - a)) (b - a) = 0 := by rw [inner_coord, J0, J1]; ring
  have hX := inner_ne_of_notMem hab hn hnb hx
  have hY := inner_ne_of_notMem hab hn hnb hy
  rcases lt_or_gt_of_ne (mul_ne_zero hX hY) with h | h
  · exact Or.inr (side_of_neg hab hn hnb h)
  · exact Or.inl (side_of_pos hab hn hnb h)

private lemma orth_frame (A : Pt) (ρ ε : ℝ) (hρ : 0 < ρ) (hA : A 0 ^ 2 + A 1 ^ 2 = ρ ^ 2)
    (hε : ε ^ 2 = 1) : Orthonormal ℝ ![ρ⁻¹ • A, (ε * ρ⁻¹) • J A] := by
  have hε' : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
  have hρne : ρ ≠ 0 := hρ.ne'
  rw [orthonormal_iff_ite]
  intro i j
  rcases mul_eq_zero.1 hε' with h | h
  · obtain rfl : ε = 1 := by linarith
    fin_cases i <;> fin_cases j <;> simp only [inner_coord] <;> simp [J0, J1] <;> field_simp <;>
      linarith [hA]
  · obtain rfl : ε = -1 := by linarith
    fin_cases i <;> fin_cases j <;> simp only [inner_coord] <;> simp [J0, J1] <;> field_simp <;>
      linarith [hA]

private lemma exists_linIso {u v u' v' : Pt} (h : Orthonormal ℝ ![u, v]) (h' : Orthonormal ℝ ![u', v']) :
    ∃ L : Pt ≃ₗᵢ[ℝ] Pt, L u = u' ∧ L v = v' := by
  have hsp : ∀ {x y : Pt}, Orthonormal ℝ ![x, y] → ⊤ ≤ Submodule.span ℝ (Set.range ![x, y]) :=
    fun hxy => (hxy.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  let B := OrthonormalBasis.mk h (hsp h)
  let B' := OrthonormalBasis.mk h' (hsp h')
  have hB : ∀ i, B i = ![u, v] i := fun i => by simp [B]
  have hB' : ∀ i, B' i = ![u', v'] i := fun i => by simp [B']
  refine ⟨B.repr.trans B'.repr.symm, ?_, ?_⟩
  · have e : u = B 0 := by rw [hB]; rfl
    rw [e, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single, hB']
    rfl
  · have e : v = B 1 := by rw [hB]; rfl
    rw [e, LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single, hB']
    rfl

/-- Congruent triangles (SSS) are carried one onto the other by an isometry of the plane. -/
private lemma rigid {c a b c' a' b' : Pt} (hac : a ≠ c) (h1 : dist a c = dist a' c')
    (h2 : dist b c = dist b' c') (h3 : dist a b = dist a' b') :
    ∃ f : Pt ≃ᵃⁱ[ℝ] Pt, f c = c' ∧ f a = a' ∧ f b = b' := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = dist a c := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ dist_pos.2 hac
  obtain ⟨A, hAd⟩ : ∃ A : Pt, A = a - c := ⟨_, rfl⟩
  obtain ⟨A', hAd'⟩ : ∃ A' : Pt, A' = a' - c' := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B : Pt, B = b - c := ⟨_, rfl⟩
  obtain ⟨B', hBd'⟩ : ∃ B' : Pt, B' = b' - c' := ⟨_, rfl⟩
  have hA : A 0 ^ 2 + A 1 ^ 2 = ρ ^ 2 := by
    have := dist_sq_coord a c
    rw [← hρ] at this
    rw [hAd, PiLp.sub_apply, PiLp.sub_apply]
    linarith
  have hA' : A' 0 ^ 2 + A' 1 ^ 2 = ρ ^ 2 := by
    have := dist_sq_coord a' c'
    rw [← h1, ← hρ] at this
    rw [hAd', PiLp.sub_apply, PiLp.sub_apply]
    linarith
  have hB : B 0 ^ 2 + B 1 ^ 2 = B' 0 ^ 2 + B' 1 ^ 2 := by
    have e1 := dist_sq_coord b c
    have e2 := dist_sq_coord b' c'
    rw [h2] at e1
    rw [hBd, hBd', PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply]
    linarith
  have hC : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 = (A' 0 - B' 0) ^ 2 + (A' 1 - B' 1) ^ 2 := by
    have e1 := dist_sq_coord a b
    have e2 := dist_sq_coord a' b'
    rw [h3] at e1
    rw [hAd, hAd', hBd, hBd']
    simp only [PiLp.sub_apply]
    nlinarith
  have hD : A' 0 * B' 0 + A' 1 * B' 1 = A 0 * B 0 + A 1 * B 1 := by nlinarith
  have hK : (A' 0 * B' 1 - A' 1 * B' 0) ^ 2 = (A 0 * B 1 - A 1 * B 0) ^ 2 := by
    have l1 : (A 0 * B 1 - A 1 * B 0) ^ 2 =
        (A 0 ^ 2 + A 1 ^ 2) * (B 0 ^ 2 + B 1 ^ 2) - (A 0 * B 0 + A 1 * B 1) ^ 2 := by ring
    have l2 : (A' 0 * B' 1 - A' 1 * B' 0) ^ 2 =
        (A' 0 ^ 2 + A' 1 ^ 2) * (B' 0 ^ 2 + B' 1 ^ 2) - (A' 0 * B' 0 + A' 1 * B' 1) ^ 2 := by ring
    rw [l1, l2, hA, hA', hD, hB]
  obtain ⟨ε, hε, hKε⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧
      A' 0 * B' 1 - A' 1 * B' 0 = ε * (A 0 * B 1 - A 1 * B 0) := by
    have : ((A' 0 * B' 1 - A' 1 * B' 0) - (A 0 * B 1 - A 1 * B 0)) *
        ((A' 0 * B' 1 - A' 1 * B' 0) + (A 0 * B 1 - A 1 * B 0)) = 0 := by linear_combination hK
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨L, hLu, hLv⟩ := exists_linIso (orth_frame A ρ 1 hρ0 hA (by norm_num))
    (orth_frame A' ρ ε hρ0 hA' hε)
  have hρne : ρ ≠ 0 := hρ0.ne'
  have hLA : L A = A' := by
    have e : A = ρ • (ρ⁻¹ • A) := by rw [smul_smul, mul_inv_cancel₀ hρne, one_smul]
    rw [e, L.map_smul, hLu, smul_smul, mul_inv_cancel₀ hρne, one_smul]
  have hLJ : L (J A) = ε • J A' := by
    have e : J A = ρ • ((1 * ρ⁻¹) • J A) := by rw [smul_smul, one_mul, mul_inv_cancel₀ hρne, one_smul]
    rw [e, L.map_smul, hLv, smul_smul]
    congr 1
    field_simp
  have dec : ρ ^ 2 • B = (A 0 * B 0 + A 1 * B 1) • A + (A 0 * B 1 - A 1 * B 0) • J A := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, J0]
      linear_combination (-(B 0)) * hA
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, J1]
      linear_combination (-(B 1)) * hA
  have dec' : ρ ^ 2 • B' = (A 0 * B 0 + A 1 * B 1) • A' + (A 0 * B 1 - A 1 * B 0) • (ε • J A') := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, J0]
      linear_combination (-(B' 0)) * hA' + A' 0 * hD - A' 1 * hKε
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, J1]
      linear_combination (-(B' 1)) * hA' + A' 1 * hD + A' 0 * hKε
  have hLB : L B = B' := by
    have e : L (ρ ^ 2 • B) = ρ ^ 2 • B' := by
      rw [dec, dec', L.map_add, L.map_smul, L.map_smul, hLA, hLJ]
    rw [L.map_smul] at e
    exact smul_right_injective Pt (pow_ne_zero 2 hρne) e
  let f : Pt ≃ᵃⁱ[ℝ] Pt := ((AffineIsometryEquiv.vaddConst ℝ c).symm.trans L.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.vaddConst ℝ c')
  have hf : ∀ x, f x = L (x - c) + c' := fun x => rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hf, sub_self, map_zero, zero_add]
  · rw [hf, ← hAd, hLA, hAd', sub_add_cancel]
  · rw [hf, ← hBd, hLB, hBd', sub_add_cancel]

private lemma line_map (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b : Pt) :
    (line[ℝ, a, b]).map (f.toAffineEquiv : Pt →ᵃ[ℝ] Pt) = line[ℝ, f a, f b] := by
  rw [AffineSubspace.map_span, Set.image_pair]
  rfl

private lemma sideO_iff (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b x q : Pt) :
    line[ℝ, f a, f b].WOppSide (f x) (f q) ↔ line[ℝ, a, b].WOppSide x q := by
  rw [← line_map]
  exact f.toAffineEquiv.wOppSide_map_iff

private lemma sideS_iff (f : Pt ≃ᵃⁱ[ℝ] Pt) (a b x q : Pt) :
    line[ℝ, f a, f b].WSameSide (f x) (f q) ↔ line[ℝ, a, b].WSameSide x q := by
  rw [← line_map]
  exact f.toAffineEquiv.wSameSide_map_iff

private lemma image_arcO (f : Pt ≃ᵃⁱ[ℝ] Pt) (c : Pt) (r : ℝ) (a b q : Pt) :
    f '' HB.arcO c r a b q = HB.arcO (f c) r (f a) (f b) (f q) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨by rw [f.dist_map]; exact hx1, (sideO_iff f a b x q).2 hx2⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨f.symm y, ⟨?_, ?_⟩, f.apply_symm_apply y⟩
    · rw [← f.dist_map, f.apply_symm_apply]; exact hy1
    · rw [← sideO_iff f, f.apply_symm_apply]; exact hy2

private lemma image_arcS (f : Pt ≃ᵃⁱ[ℝ] Pt) (c : Pt) (r : ℝ) (a b q : Pt) :
    f '' HB.arcS c r a b q = HB.arcS (f c) r (f a) (f b) (f q) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨by rw [f.dist_map]; exact hx1, (sideS_iff f a b x q).2 hx2⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨f.symm y, ⟨?_, ?_⟩, f.apply_symm_apply y⟩
    · rw [← f.dist_map, f.apply_symm_apply]; exact hy1
    · rw [← sideS_iff f, f.apply_symm_apply]; exact hy2

private lemma notMem_map (f : Pt ≃ᵃⁱ[ℝ] Pt) {a b q : Pt} (hq : q ∉ line[ℝ, a, b]) :
    f q ∉ line[ℝ, f a, f b] := by
  intro h
  rw [← line_map, AffineSubspace.mem_map] at h
  obtain ⟨y, hy, hyq⟩ := h
  have : y = q := f.injective hyq
  exact hq (this ▸ hy)

private lemma arcS_same {c a b x y : Pt} {r : ℝ} (h : line[ℝ, a, b].SSameSide x y) :
    HB.arcS c r a b x = HB.arcS c r a b y := by
  ext z
  exact and_congr_right fun _ => ⟨fun hz => hz.trans_sSameSide h, fun hz => hz.trans_sSameSide h.symm⟩

private lemma arcO_same {c a b x y : Pt} {r : ℝ} (h : line[ℝ, a, b].SSameSide x y) :
    HB.arcO c r a b x = HB.arcO c r a b y := by
  ext z
  exact and_congr_right fun _ => ⟨fun hz => hz.trans_sSameSide h, fun hz => hz.trans_sSameSide h.symm⟩

private lemma arcS_opp {c a b x y : Pt} {r : ℝ} (h : line[ℝ, a, b].SOppSide x y) :
    HB.arcS c r a b x = HB.arcO c r a b y := by
  ext z
  exact and_congr_right fun _ => ⟨fun hz => hz.trans_sOppSide h, fun hz => hz.trans_sOppSide h.symm⟩

private lemma arcO_opp {c a b x y : Pt} {r : ℝ} (h : line[ℝ, a, b].SOppSide x y) :
    HB.arcO c r a b x = HB.arcS c r a b y := by
  ext z
  exact and_congr_right fun _ => ⟨fun hz => hz.trans_sOppSide h, fun hz => hz.trans_sOppSide h.symm⟩

private lemma muH_image (f : Pt ≃ᵃⁱ[ℝ] Pt) (s : Set Pt) : μH[1] (f '' s) = μH[1] s :=
  f.isometry.hausdorffMeasure_image (Or.inl zero_le_one) s

theorem c45_true : c45 := by
  intro c₁ c₂ r hr a₁ b₁ a₂ b₂ q₁ q₂ ha₁ hb₁ ha₂ hb₂ _ h₂ hq₁ hq₂ hd
  have hac : a₁ ≠ c₁ := fun h => by rw [h, dist_self] at ha₁; linarith
  obtain ⟨f, hfc, hfa, hfb⟩ := rigid hac (by rw [ha₁, ha₂]) (by rw [hb₁, hb₂]) hd
  have eS : μH[1] (HB.arcS c₁ r a₁ b₁ q₁) = μH[1] (HB.arcS c₂ r a₂ b₂ (f q₁)) := by
    rw [← muH_image f, image_arcS, hfc, hfa, hfb]
  have eO : μH[1] (HB.arcO c₁ r a₁ b₁ q₁) = μH[1] (HB.arcO c₂ r a₂ b₂ (f q₁)) := by
    rw [← muH_image f, image_arcO, hfc, hfa, hfb]
  have hfq : f q₁ ∉ line[ℝ, a₂, b₂] := by
    have := notMem_map f hq₁
    rwa [hfa, hfb] at this
  rw [eS, eO]
  rcases tri h₂ hfq hq₂ with hs | hs
  · rw [arcS_same hs, arcO_same hs]
    exact ⟨rfl, rfl⟩
  · rw [arcS_opp hs, arcO_opp hs]
    exact ⟨max_comm _ _, min_comm _ _⟩

theorem c47_true : c47 := by
  intro c r hr a b p ha hb hp hab hpl
  have hc := center_constr ha hb hp hab hpl
  have hA : Constructible {a, b, p} a := .base (by simp)
  have hB : Constructible {a, b, p} b := .base (by simp)
  obtain ⟨w, hw0, hwp, hX₁, hX₂, hX⟩ := bisector hA hB hab
  obtain ⟨m₀, hm₀d⟩ : ∃ m₀ : Pt, m₀ = midpoint ℝ a b := ⟨_, rfl⟩
  rw [← hm₀d] at hX₁ hX₂ hX
  have hperp0 : inner ℝ (c - m₀) (b - a) = 0 := by
    rw [hm₀d]; exact eqdist_perp (by rw [ha, hb])
  obtain ⟨s, hs⟩ := perp2 (sub_ne_zero.2 hab.symm) hw0 hperp0 hwp
  have hcm : c = m₀ + s • w := (sub_eq_iff_eq_add').1 hs
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hm₀l : m₀ ∈ line[ℝ, a, b] := by
    refine mem_line_iff.2 ⟨1 / 2, ?_⟩
    rw [hm₀d, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hch := chord_sq ha hb hab hm₀l hperp0
  have hdist : dist c m₀ = |s| * ‖w‖ := by
    rw [dist_eq_norm, hs, norm_smul, Real.norm_eq_abs]
  have hlt : |s| * ‖w‖ < r := by
    have h0 : 0 < dist a b := dist_pos.2 hab
    rw [← hdist]
    have : dist c m₀ ^ 2 < r ^ 2 := by nlinarith
    exact lt_of_sq_lt dist_nonneg hr this
  have hP := inner_ne_of_notMem hab hw0 hwp hpl
  obtain ⟨σ, hσabs, hσp, hσt⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 < σ * inner ℝ (p - a) w ∧
      0 < σ * (s + σ * r / ‖w‖) := by
    rcases lt_or_gt_of_ne hP with h | h
    · refine ⟨-1, by norm_num, by linarith, ?_⟩
      have h1 : s * ‖w‖ < r := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self s) hwn.le) hlt
      have h2 : s < r / ‖w‖ := by rw [lt_div_iff₀ hwn]; exact h1
      have : -1 * r / ‖w‖ = -(r / ‖w‖) := by ring
      rw [this]
      linarith
    · refine ⟨1, by norm_num, by linarith, ?_⟩
      have h1 : -s * ‖w‖ < r :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_abs s) hwn.le) hlt
      have h2 : -s < r / ‖w‖ := by rw [lt_div_iff₀ hwn]; exact h1
      rw [one_mul, one_mul]
      linarith
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = s + σ * r / ‖w‖ := ⟨_, rfl⟩
  rw [← htd] at hσt
  obtain ⟨m, hmd⟩ : ∃ m : Pt, m = m₀ + t • w := ⟨_, rfl⟩
  have hmc : dist m c = r := by
    rw [dist_eq_norm, hmd, hcm, show m₀ + t • w - (m₀ + s • w) = (t - s) • w by module, norm_smul,
      Real.norm_eq_abs, htd, show s + σ * r / ‖w‖ - s = σ * r / ‖w‖ by ring, abs_div, abs_mul, hσabs,
      abs_of_pos hr, abs_of_pos hwn]
    field_simp
  have hmline : m ∈ line[ℝ, m₀ + w, m₀ + -w] := mem_bis_iff.2 ⟨t, hmd⟩
  have hmC : Constructible {a, b, p} m := .lineCircle hX₁ hX₂ hc hA hX hmline (by rw [hmc, ha])
  have hmside : line[ℝ, a, b].SSameSide m p := by
    apply side_of_pos hab hw0 hwp
    have e0 : inner ℝ (m₀ - a) w = 0 := by
      rw [show m₀ - a = (1 / 2 : ℝ) • (b - a) by rw [hm₀d, midpoint_eq_smul_add, invOf_eq_inv]; module,
        real_inner_smul_left, real_inner_comm, hwp, mul_zero]
    have e : inner ℝ (m - a) w = t * ‖w‖ ^ 2 := by
      rw [hmd, show m₀ + t • w - a = (m₀ - a) + t • w by abel, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, e0, zero_add]
    rw [e]
    have hσσ : σ * σ = 1 := by
      have := sq_abs σ
      rw [hσabs] at this
      nlinarith
    have : t * ‖w‖ ^ 2 * inner ℝ (p - a) w = (σ * t) * (σ * inner ℝ (p - a) w) * ‖w‖ ^ 2 := by
      linear_combination (-(t * ‖w‖ ^ 2 * inner ℝ (p - a) w)) * hσσ
    rw [this]
    have : 0 < ‖w‖ ^ 2 := by positivity
    exact mul_pos (mul_pos hσt hσp) this
  refine ⟨m, hmC, hmc, hmside, ?_⟩
  have hmc' : m ≠ c := fun h => by rw [h, dist_self] at hmc; linarith
  have hma : dist m a = dist m b := by
    have h := perp_eqdist (P := a) (Q := b) (x := m)
      (by rw [← hm₀d, hmd, add_sub_cancel_left, real_inner_smul_left, hwp, mul_zero])
    rw [dist_comm m a, dist_comm m b]
    exact h
  obtain ⟨f, hfc, hfm, hfa⟩ := rigid (c := c) (a := m) (b := a) (c' := c) (a' := m) (b' := b) hmc' rfl
    (by rw [ha, hb]) hma
  have hfb : f b = a := by
    have d1 : dist (f b) c = r := by rw [← hfc, f.dist_map, hb]
    have d2 : dist (f b) m = dist a m := by
      calc dist (f b) m = dist (f b) (f m) := by rw [hfm]
        _ = dist b m := f.dist_map b m
        _ = dist a m := by rw [dist_comm b m, ← hma, dist_comm]
    have d3 : f b ≠ b := by
      intro h
      have e := f.dist_map b a
      rw [h, hfa, dist_self] at e
      exact hab (dist_eq_zero.1 e.symm).symm
    rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hmc'.symm hab ha hb d1 rfl
      (by rw [dist_comm b m, ← hma, dist_comm]) d2 with h | h
    · exact h
    · exact absurd h d3
  have e := image_arcO f c r a m b
  rw [hfc, hfa, hfm, hfb] at e
  rw [← muH_image f, e]
  unfold HB.arcO
  rw [Set.pair_comm b m]


/-! ### III.24 and III.26 -/

private lemma mp_iso (f : Pt ≃ᵃⁱ[ℝ] Pt) : MeasurePreserving (f : Pt → Pt) volume volume := by
  have e : (f : Pt → Pt) = (fun y => y + f 0) ∘ (f.linearIsometryEquiv : Pt → Pt) := by
    funext x
    simpa using f.map_vadd 0 x
  rw [e]
  exact (measurePreserving_add_right volume (f 0)).comp f.linearIsometryEquiv.measurePreserving

private lemma area_image (f : Pt ≃ᵃⁱ[ℝ] Pt) (s : Set Pt) : area (f '' s) = area s := by
  unfold area
  congr 1
  let e : Pt ≃ᵐ Pt := f.symm.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := mp_iso f.symm
  have hs : f '' s = e ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show f.symm (f x) ∈ s
      rwa [f.symm_apply_apply]
    · intro hy
      exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
  rw [hs]
  exact he.measure_preimage_equiv s

private lemma image_segS (f : Pt ≃ᵃⁱ[ℝ] Pt) (c : Pt) (r : ℝ) (a b q : Pt) :
    f '' HB.segS c r a b q = HB.segS (f c) r (f a) (f b) (f q) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨by rw [f.dist_map]; exact hx1, (sideS_iff f a b x q).2 hx2⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨f.symm y, ⟨?_, ?_⟩, f.apply_symm_apply y⟩
    · rw [← f.dist_map, f.apply_symm_apply]; exact hy1
    · rw [← sideS_iff f, f.apply_symm_apply]; exact hy2

private lemma segS_same {c a b x y : Pt} {r : ℝ} (h : line[ℝ, a, b].SSameSide x y) :
    HB.segS c r a b x = HB.segS c r a b y := by
  ext z
  exact and_congr_right fun _ => ⟨fun hz => hz.trans_sSameSide h, fun hz => hz.trans_sSameSide h.symm⟩

private lemma arcO_swap {c a b q : Pt} {r : ℝ} : HB.arcO c r b a q = HB.arcO c r a b q := by
  unfold HB.arcO
  rw [Set.pair_comm]

private lemma segS_swap {c a b q : Pt} {r : ℝ} : HB.segS c r b a q = HB.segS c r a b q := by
  unfold HB.segS
  rw [Set.pair_comm]

/-- On a diameter `ab` the point reflection in the centre swaps `a` and `b` and the two sides. -/
private lemma diam_refl {c a b : Pt} (hd : dist a c = dist b c) (hab : a ≠ b) (hc : c ∈ line[ℝ, a, b]) :
    ∃ g : Pt ≃ᵃⁱ[ℝ] Pt, g c = c ∧ g a = b ∧ g b = a ∧
      ∀ x, x ∉ line[ℝ, a, b] → line[ℝ, a, b].SOppSide x (g x) := by
  refine ⟨AffineIsometryEquiv.pointReflection ℝ c, by simp, ?_, ?_,
    fun x hx => AffineSubspace.sOppSide_pointReflection hc hx⟩ <;>
  · obtain ⟨t, rfl⟩ := mem_line_iff.1 hc
    have hsq : dist a (a + t • (b - a)) ^ 2 = dist b (a + t • (b - a)) ^ 2 := by rw [hd]
    rw [dist_sq_coord, dist_sq_coord] at hsq
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hsq
    have hab2 : 0 < dist a b ^ 2 := by have := dist_pos.2 hab; positivity
    rw [dist_sq_coord] at hab2
    have ht : t = 1 / 2 := by
      have : (2 * t - 1) * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    subst ht
    rw [AffineIsometryEquiv.pointReflection_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    module

private lemma central_eq {c a b p : Pt} {r : ℝ} (ha : dist a c = r) (hb : dist b c = r) (hp : dist p c = r)
    (hpa : p ≠ a) (hpb : p ≠ b) :
    ∠ a c b = if 2 * ∠ a p b ≤ π then 2 * ∠ a p b else 2 * π - 2 * ∠ a p b := by
  let s : Sphere Pt := ⟨c, r⟩
  have hsa : a ∈ s := by simpa [s, mem_sphere] using ha
  have hsb : b ∈ s := by simpa [s, mem_sphere] using hb
  have hsp : p ∈ s := by simpa [s, mem_sphere] using hp
  split_ifs with h
  · have key := Sphere.angle_center_eq_two_mul_angle_of_two_mul_angle_le_pi hsa hsp hsb hpa hpb h
    simpa [s] using key
  · have h' : π ≤ 2 * ∠ a p b := by linarith
    have key := Sphere.angle_center_eq_two_pi_sub_two_mul_angle_of_pi_le_two_mul_angle hsa hsp hsb hpa hpb h'
    simpa [s] using key

private lemma chord_eq {c₁ c₂ a₁ b₁ a₂ b₂ : Pt} {r : ℝ} (ha₁ : dist a₁ c₁ = r) (hb₁ : dist b₁ c₁ = r)
    (ha₂ : dist a₂ c₂ = r) (hb₂ : dist b₂ c₂ = r) (h : ∠ a₁ c₁ b₁ = ∠ a₂ c₂ b₂) :
    dist a₁ b₁ = dist a₂ b₂ := by
  have l1 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle a₁ c₁ b₁
  have l2 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle a₂ c₂ b₂
  rw [ha₁, hb₁, h] at l1
  rw [ha₂, hb₂] at l2
  exact (mul_self_inj dist_nonneg dist_nonneg).1 (by rw [l1, l2])

/-- In circle `(c, r)`, two points `x`, `y` off the chord `ab` subtending equal angles at it are on the same side,
unless `ab` is a diameter. -/
private lemma same_side_of_angle {c a b x y : Pt} {r : ℝ} (hr : 0 < r) (ha : dist a c = r)
    (hb : dist b c = r) (hab : a ≠ b) (hx : dist x c = r) (hy : dist y c = r) (hxl : x ∉ line[ℝ, a, b])
    (hyl : y ∉ line[ℝ, a, b]) (hc : c ∉ line[ℝ, a, b]) (h : ∠ a x b = ∠ a y b) :
    line[ℝ, a, b].SSameSide x y := by
  have key := c48_true c r hr a b ha hb hab
  rcases tri hab hxl hc with hs1 | hs1 <;> rcases tri hab hyl hc with hs2 | hs2
  · exact hs1.trans hs2.symm
  · exfalso
    have := key.2.1 _ hx hs1
    have := key.2.2.1 _ hy hs2
    linarith
  · exfalso
    have := key.2.2.1 _ hx hs1
    have := key.2.1 _ hy hs2
    linarith
  · exact hs1.trans hs2.symm

theorem c43_true : c43 := by
  intro c₁ c₂ r hr a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ h₁ h₂
  have hac : a₁ ≠ c₁ := fun h => by rw [h, dist_self] at ha₁; linarith
  refine ⟨fun _ _ hang => ?_, fun p₁ p₂ hp₁ hp₂ hl₁ hl₂ hang => ?_⟩
  · obtain ⟨f, hfc, hfa, hfb⟩ := rigid hac (by rw [ha₁, ha₂]) (by rw [hb₁, hb₂])
      (chord_eq ha₁ hb₁ ha₂ hb₂ hang)
    rw [← muH_image f, image_arcO, hfc, hfa, hfb]
  · obtain ⟨hpa₁, hpb₁⟩ := ne_of_side hl₁
    obtain ⟨hpa₂, hpb₂⟩ := ne_of_side hl₂
    have hcen : ∠ a₁ c₁ b₁ = ∠ a₂ c₂ b₂ := by
      rw [central_eq ha₁ hb₁ hp₁ hpa₁ hpb₁, central_eq ha₂ hb₂ hp₂ hpa₂ hpb₂, hang]
    obtain ⟨f, hfc, hfa, hfb⟩ := rigid hac (by rw [ha₁, ha₂]) (by rw [hb₁, hb₂])
      (chord_eq ha₁ hb₁ ha₂ hb₂ hcen)
    rw [← muH_image f, image_arcO, hfc, hfa, hfb]
    have hfp : f p₁ ∉ line[ℝ, a₂, b₂] := by
      have := notMem_map f hl₁
      rwa [hfa, hfb] at this
    have hfang : ∠ a₂ (f p₁) b₂ = ∠ a₂ p₂ b₂ := by
      have := f.toAffineIsometry.angle_map a₁ p₁ b₁
      simp only [AffineIsometryEquiv.coe_toAffineIsometry] at this
      rw [hfa, hfb] at this
      rw [this, hang]
    have hfpc : dist (f p₁) c₂ = r := by rw [← hfc, f.dist_map]; exact hp₁
    by_cases hc₂ : c₂ ∈ line[ℝ, a₂, b₂]
    · rcases tri h₂ hfp hl₂ with hs | hs
      · rw [arcO_same hs]
      · obtain ⟨g, hgc, hga, hgb, hgs⟩ := diam_refl (by rw [ha₂, hb₂]) h₂ hc₂
        have hs' : line[ℝ, a₂, b₂].SSameSide (g (f p₁)) p₂ := (hgs _ hfp).symm.trans hs
        rw [← muH_image g, image_arcO, hgc, hga, hgb, arcO_swap, arcO_same hs']
    · rw [arcO_same (same_side_of_angle hr ha₂ hb₂ h₂ hfpc hp₂ hfp hl₂ hc₂ hfang)]


theorem c41_true : c41 := by
  intro c₁ c₂ r₁ r₂ hr₁ hr₂ a₁ b₁ a₂ b₂ p₁ p₂ ha₁ hb₁ ha₂ hb₂ h₁ h₂ hp₁ hp₂ hl₁ hl₂ hd hsim
  obtain ⟨hpa₁, hpb₁⟩ := ne_of_side hl₁
  obtain ⟨hpa₂, hpb₂⟩ := ne_of_side hl₂
  have hmem1 : p₁ ∈ HB.arcS c₁ r₁ a₁ b₁ p₁ :=
    ⟨hp₁, AffineSubspace.wSameSide_self_iff.2 ⟨a₁, left_mem_affineSpan_pair ℝ a₁ b₁⟩⟩
  have hmem2 : p₂ ∈ HB.arcS c₂ r₂ a₂ b₂ p₂ :=
    ⟨hp₂, AffineSubspace.wSameSide_self_iff.2 ⟨a₂, left_mem_affineSpan_pair ℝ a₂ b₂⟩⟩
  have hang := hsim p₁ hmem1 p₂ hmem2 hpa₁ hpb₁ hpa₂ hpb₂
  have hcen : ∠ a₁ c₁ b₁ = ∠ a₂ c₂ b₂ := by
    rw [central_eq ha₁ hb₁ hp₁ hpa₁ hpb₁, central_eq ha₂ hb₂ hp₂ hpa₂ hpb₂, hang]
  -- the radii are equal: the chords are equal and subtend equal angles at the centres
  have l1 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle a₁ c₁ b₁
  have l2 := dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle a₂ c₂ b₂
  rw [ha₁, hb₁] at l1
  rw [ha₂, hb₂, ← hcen, ← hd] at l2
  have hcos : Real.cos (∠ a₁ c₁ b₁) ≠ 1 := by
    intro h
    rw [h] at l1
    have : dist a₁ b₁ * dist a₁ b₁ = 0 := by linarith
    exact h₁ (dist_eq_zero.1 (mul_self_eq_zero.1 this))
  have hr : r₁ = r₂ := by
    have : (r₁ * r₁ - r₂ * r₂) * (2 - 2 * Real.cos (∠ a₁ c₁ b₁)) = 0 := by linear_combination l2 - l1
    rcases mul_eq_zero.1 this with h | h
    · nlinarith
    · exact absurd (by linarith) hcos
  subst hr
  have hac : a₁ ≠ c₁ := fun h => by rw [h, dist_self] at ha₁; linarith
  obtain ⟨f, hfc, hfa, hfb⟩ := rigid hac (by rw [ha₁, ha₂]) (by rw [hb₁, hb₂]) hd
  rw [← area_image f, image_segS, hfc, hfa, hfb]
  have hfp : f p₁ ∉ line[ℝ, a₂, b₂] := by
    have := notMem_map f hl₁
    rwa [hfa, hfb] at this
  have hfang : ∠ a₂ (f p₁) b₂ = ∠ a₂ p₂ b₂ := by
    have := f.toAffineIsometry.angle_map a₁ p₁ b₁
    simp only [AffineIsometryEquiv.coe_toAffineIsometry] at this
    rw [hfa, hfb] at this
    rw [this, hang]
  have hfpc : dist (f p₁) c₂ = r₁ := by rw [← hfc, f.dist_map]; exact hp₁
  by_cases hc₂ : c₂ ∈ line[ℝ, a₂, b₂]
  · rcases tri h₂ hfp hl₂ with hs | hs
    · rw [segS_same hs]
    · obtain ⟨g, hgc, hga, hgb, hgs⟩ := diam_refl (by rw [ha₂, hb₂]) h₂ hc₂
      have hs' : line[ℝ, a₂, b₂].SSameSide (g (f p₁)) p₂ := (hgs _ hfp).symm.trans hs
      rw [← area_image g, image_segS, hgc, hga, hgb, segS_swap, segS_same hs']
  · rw [segS_same (same_side_of_angle hr₁ ha₂ hb₂ h₂ hfpc hp₂ hfp hl₂ hc₂ hfang)]

end OldestOpen.Listed.r2u04
