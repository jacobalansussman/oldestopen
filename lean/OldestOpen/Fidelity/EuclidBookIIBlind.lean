import OldestOpen.Euclid.Basic

/-!
# Euclid, *Elements* Book II — blind restatement (fidelity check)

Formalized from Heiberg's Greek enunciations. Lines are segments between points of `Pt`; "the rectangle contained
by `XY` and `ZW`" is `dist X Y * dist Z W`, "the square on `XY`" is `dist X Y ^ 2`. Statements only.
-/

namespace OldestOpen.Euclid.BookII.Blind

open EuclideanGeometry RealInnerProductSpace Real

/-- `a b c d` (in order) are the vertices of a square. -/
def IsSquare (a b c d : Pt) : Prop :=
  a ≠ b ∧ c -ᵥ b = d -ᵥ a ∧ dist a b = dist a d ∧ ⟪b -ᵥ a, d -ᵥ a⟫ = 0

/-- II.1: two lines, one cut into any number of segments: the rectangle by the two lines equals the sum of the
rectangles by the uncut line and each segment. -/
def Prop01 : Prop :=
  ∀ (a b : Pt) (n : ℕ) (p : Fin (n + 2) → Pt),
    (∀ i j k : Fin (n + 2), i < j → j < k → Sbtw ℝ (p i) (p j) (p k)) →
    dist a b * dist (p 0) (p (Fin.last (n + 1))) =
      ∑ i : Fin (n + 1), dist a b * dist (p i.castSucc) (p i.succ)

/-- II.2: a line cut at random: the rectangles by the whole and each segment together equal the square on the
whole. -/
def Prop02 : Prop :=
  ∀ a b c : Pt, Sbtw ℝ a c b →
    dist a b * dist a c + dist a b * dist c b = dist a b ^ 2

/-- II.3: a line cut at random: the rectangle by the whole and one segment equals the rectangle by the segments
plus the square on that segment. -/
def Prop03 : Prop :=
  ∀ a b c : Pt, Sbtw ℝ a c b →
    dist a b * dist a c = dist a c * dist c b + dist a c ^ 2

/-- II.4: a line cut at random: the square on the whole equals the squares on the segments plus twice the
rectangle by the segments. -/
def Prop04 : Prop :=
  ∀ a b c : Pt, Sbtw ℝ a c b →
    dist a b ^ 2 = dist a c ^ 2 + dist c b ^ 2 + 2 * (dist a c * dist c b)

/-- II.4 porism: in a square, the parallelograms about the diameter are squares. Square `abcd`, diameter `ac`;
parallelogram `aegf` with `e` on `ab`, `f` on `ad`, and `g` on the diameter. -/
def Prop04Cor : Prop :=
  ∀ a b c d e f g : Pt, IsSquare a b c d →
    e ∈ line[ℝ, a, b] → f ∈ line[ℝ, a, d] → Wbtw ℝ a g c → g -ᵥ e = f -ᵥ a → e ≠ a →
    IsSquare a e g f

/-- II.5: a line cut equally (at `c`) and unequally (at `d`): the rectangle by the unequal segments plus the
square on the stretch between the cuts equals the square on the half. -/
def Prop05 : Prop :=
  ∀ a b c d : Pt, c = midpoint ℝ a b → Sbtw ℝ a d b → d ≠ c → a ≠ b →
    dist a d * dist d b + dist c d ^ 2 = dist c b ^ 2

/-- II.6: a line `ab` bisected at `c`, with `bd` added in a straight line: the rectangle by the whole with the
added line and the added line, plus the square on the half, equals the square on half plus added. -/
def Prop06 : Prop :=
  ∀ a b c d : Pt, c = midpoint ℝ a b → Sbtw ℝ a b d →
    dist a d * dist b d + dist c b ^ 2 = dist c d ^ 2

/-- II.7: a line cut at random: the squares on the whole and on one segment together equal twice the rectangle
by the whole and that segment plus the square on the other segment. -/
def Prop07 : Prop :=
  ∀ a b c : Pt, Sbtw ℝ a c b →
    dist a b ^ 2 + dist c b ^ 2 = 2 * (dist a b * dist c b) + dist a c ^ 2

/-- II.8: a line cut at random: four times the rectangle by the whole and one segment plus the square on the
other segment equals the square on the whole and that segment taken as one line. -/
def Prop08 : Prop :=
  ∀ a b c : Pt, Sbtw ℝ a c b →
    4 * (dist a b * dist c b) + dist a c ^ 2 = (dist a b + dist c b) ^ 2

/-- II.9: a line cut equally (at `c`) and unequally (at `d`): the squares on the unequal segments are double the
square on the half plus the square on the stretch between the cuts. -/
def Prop09 : Prop :=
  ∀ a b c d : Pt, c = midpoint ℝ a b → Sbtw ℝ a d b → d ≠ c → a ≠ b →
    dist a d ^ 2 + dist d b ^ 2 = 2 * (dist a c ^ 2 + dist c d ^ 2)

/-- II.10: `ab` bisected at `c`, `bd` added in a straight line: the squares on the whole-with-added and on the
added are double the square on the half plus the square on half-plus-added. -/
def Prop10 : Prop :=
  ∀ a b c d : Pt, c = midpoint ℝ a b → Sbtw ℝ a b d →
    dist a d ^ 2 + dist b d ^ 2 = 2 * (dist a c ^ 2 + dist c d ^ 2)

/-- II.11 (construction): to cut a given line so that the rectangle by the whole and one segment equals the
square on the other segment. -/
def Prop11 : Prop :=
  ∀ a b : Pt, a ≠ b →
    ∃ h : Pt, Constructible {a, b} h ∧ Sbtw ℝ a h b ∧
      dist a b * dist h b = dist a h ^ 2

/-- II.12: in an obtuse-angled triangle (obtuse at `a`), with `d` the foot of the perpendicular from `b` onto
line `ca`, the square on `bc` exceeds the squares on `ba`, `ac` by twice the rectangle by `ca` and `ad`. -/
def Prop12 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] → π / 2 < ∠ b a c →
    d ∈ line[ℝ, c, a] → ⟪b -ᵥ d, c -ᵥ a⟫ = 0 →
    dist b c ^ 2 = dist b a ^ 2 + dist a c ^ 2 + 2 * (dist c a * dist a d)

/-- II.13: in an acute-angled triangle, with `d` the foot of the perpendicular from `a` onto `bc`, the square on
`ac` (opposite the acute angle at `b`) is less than the squares on `ab`, `bc` by twice the rectangle by `cb` and
`bd`. -/
def Prop13 : Prop :=
  ∀ a b c d : Pt, AffineIndependent ℝ ![a, b, c] →
    ∠ b a c < π / 2 → ∠ a b c < π / 2 → ∠ a c b < π / 2 →
    d ∈ line[ℝ, b, c] → ⟪a -ᵥ d, c -ᵥ b⟫ = 0 →
    dist a c ^ 2 + 2 * (dist c b * dist b d) = dist a b ^ 2 + dist b c ^ 2

/-- II.14 (construction): to construct a square equal to a given rectilineal figure. The figure is a finite union
of (nondegenerate) triangles; the square is constructed from their vertices. -/
def Prop14 : Prop :=
  ∀ (n : ℕ) (t : Fin (n + 1) → Pt × Pt × Pt),
    (∀ i, AffineIndependent ℝ ![(t i).1, (t i).2.1, (t i).2.2]) →
    let S : Set Pt := {p | ∃ i, p = (t i).1 ∨ p = (t i).2.1 ∨ p = (t i).2.2}
    ∃ a b c d : Pt, Constructible S a ∧ Constructible S b ∧ Constructible S c ∧ Constructible S d ∧
      IsSquare a b c d ∧
      area (convexHull ℝ {a, b, c, d}) =
        area (⋃ i, convexHull ℝ {(t i).1, (t i).2.1, (t i).2.2})

end OldestOpen.Euclid.BookII.Blind
