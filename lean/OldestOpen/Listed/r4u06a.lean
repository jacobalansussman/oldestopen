import Mathlib
import OldestOpen.Euclid.BookII

/-!
# Unit r4u06, half a: Hero's commentary on Euclid (an-Nairīzī, ed. Curtze), Elements II.5 to III.21

Conventions (beyond the shared ones in `OldestOpen.Euclid.Basic` and `OldestOpen.Euclid.BookII`):

- Book II: "the rectangle contained by `XY`, `ZW`" is `dist X Y * dist Z W`, "the square on `XY`" is `dist X Y ^ 2`
  (as in `OldestOpen.Euclid.BookII`); "a line cut at `C`" is `Sbtw ℝ A C B`; "a line added in a straight line" to
  `AB` is `D` with `Sbtw ℝ A B D`.
- A circle is given by its centre `c` and radius `r > 0`; `x` is on it when `dist x c = r`. A diameter `pq` is a
  pair of points of the circle with the centre between them.
- "Touch" by Euclid's definitions (III Def. 2, 3): a straight line touches a circle when it meets it and has no point
  inside it (`Ha.TouchLine`); circles touch internally (`Ha.TouchIn`: distinct, meeting, the second in the closed
  disc of the first) or externally (`Ha.TouchOut`: meeting, open discs disjoint). Two circles cut one another when
  they meet and the first has points both inside and outside the second.
- "Equal" circles are circles carried onto one another by an isometry (Hero: a circle is described by its radius).
- The distance of a straight line from the centre ("nearer the centre") is the perpendicular drawn from the centre
  to it (III Def. 4, 5), given by its foot.
- The angle at the centre on the arc on which an inscribed angle `a p b` stands is `∠ a c b` when `p` and the centre
  are on the same side of `ab`; when they are on opposite sides it is the remaining angle at the centre,
  `2π - ∠ a c b` ("completing four right angles").
- The centre lies "between" two chords when it is strictly on the side of each chord's line on which the other
  chord lies.
-/

namespace OldestOpen.Listed.r4u06

open EuclideanGeometry OldestOpen.Euclid MeasureTheory
open scoped Real EuclideanSpace Module.Oriented.Arbitrary

namespace Ha

/-- Circle `(c₂, r₂)` touches circle `(c₁, r₁)` internally: the circles are distinct, meet, and the second lies in
the closed disc of the first. -/
def TouchIn (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ) : Prop :=
  (c₁ ≠ c₂ ∨ r₁ ≠ r₂) ∧ (∃ p : Pt, dist p c₁ = r₁ ∧ dist p c₂ = r₂) ∧
    ∀ q : Pt, dist q c₂ = r₂ → dist q c₁ ≤ r₁

/-- Circles `(c₁, r₁)` and `(c₂, r₂)` touch externally: they meet and their open discs are disjoint. -/
def TouchOut (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ) : Prop :=
  (∃ p : Pt, dist p c₁ = r₁ ∧ dist p c₂ = r₂) ∧ Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂)

/-- The straight line `l` touches the circle `(c, r)`: it meets the circle and no point of it is inside. -/
def TouchLine (c : Pt) (r : ℝ) (l : AffineSubspace ℝ Pt) : Prop :=
  (∃ p ∈ l, dist p c = r) ∧ ∀ x ∈ l, r ≤ dist x c

end Ha

/-! ### Statements -/

/-- **hero-commentary-on-euclid-n-ii-5** (Curtze p. 95–96). Hero's proof of II.5: "the square on `gb` is equal to
the surface contained by the two lines `ad`, `db` with the square of `gd`" (`ab` bisected at `g`, cut unequally at
`d`). -/
def c01 : Prop :=
  ∀ a b g d : Pt, Sbtw ℝ a g b → dist a g = dist g b → Sbtw ℝ a d b → d ≠ g →
    dist a d * dist d b + dist g d ^ 2 = dist g b ^ 2

/-- **hero-commentary-on-euclid-n-ii-6** (Curtze p. 96–97). II.6: "the figure contained by the two lines `ad`, `db`
with the square on `gb` is equal to the square on `gd`" (`ab` bisected at `g`, `bd` added in a straight line). -/
def c02 : Prop :=
  ∀ a b g d : Pt, Sbtw ℝ a g b → dist a g = dist g b → Sbtw ℝ a b d →
    dist a d * dist d b + dist g b ^ 2 = dist g d ^ 2

/-- **hero-commentary-on-euclid-n-ii-7** (Curtze p. 98–99). II.7: "the sum of the two squares on `ab`, `bg` is equal
to twice the surface contained by `ab`, `bg` with the square on `ag`" (`ab` cut at `g`). -/
def c03 : Prop :=
  ∀ a b g : Pt, Sbtw ℝ a g b → dist a b ^ 2 + dist b g ^ 2 = 2 * (dist a b * dist b g) + dist a g ^ 2

/-- **hero-commentary-on-euclid-n-ii-8** (Curtze p. 100–102). II.8: `ab` cut at `g` anyhow, `bd` equal to `gb` added
to it; "four times the surface contained by `ab`, `bg` with the square on `ag` is equal to the square on `ad`". -/
def c04 : Prop :=
  ∀ a b g d : Pt, Sbtw ℝ a g b → Sbtw ℝ a b d → dist b d = dist b g →
    4 * (dist a b * dist b g) + dist a g ^ 2 = dist a d ^ 2

/-- **hero-commentary-on-euclid-n-ii-9** (Curtze p. 102–104). II.9: "the sum of the two squares on `ad`, `db` is
equal to twice the two squares on `ag`, `gd`" (`ab` bisected at `g`, cut unequally at `d`). -/
def c05 : Prop :=
  ∀ a b g d : Pt, Sbtw ℝ a g b → dist a g = dist g b → Sbtw ℝ a d b → d ≠ g →
    dist a d ^ 2 + dist d b ^ 2 = 2 * (dist a g ^ 2 + dist g d ^ 2)

/-- **hero-commentary-on-euclid-n-ii-10** (Curtze p. 104–106). II.10: "the sum of the two squares on `ad`, `db` is
equal to twice the two squares on `ag`, `gd`" (`ab` bisected at `g`, `bd` added in a straight line). -/
def c06 : Prop :=
  ∀ a b g d : Pt, Sbtw ℝ a g b → dist a g = dist g b → Sbtw ℝ a b d →
    dist a d ^ 2 + dist d b ^ 2 = 2 * (dist a g ^ 2 + dist g d ^ 2)

/-- **hero-commentary-on-euclid-n-ii-11** (Curtze p. 106–108). II.11: "how the line `ab` is to be divided into
sections so that the surface contained by the whole line and one section is equal to the square of the other
section": the point `e` (`be = bd`, `gd = ga`, `ag` perpendicular, half of `ab`) is constructible from `a`, `b`. -/
def c07 : Prop :=
  ∀ a b : Pt, a ≠ b →
    ∃ e : Pt, Constructible {a, b} e ∧ Sbtw ℝ a e b ∧ dist a b * dist a e = dist b e ^ 2

/-- **hero-commentary-on-euclid-n-ii-12c** (Curtze p. 109–110). "Of every triangle in which the square of one side
is greater than the sum of the squares on the two remaining sides, the angle contained by those two sides is
obtuse": triangle `abg`, square on `bg` greater than those on `ba`, `ag`, then the angle `bag` is obtuse. -/
def c08 : Prop :=
  ∀ a b g : Pt, AffineIndependent ℝ ![a, b, g] → dist b a ^ 2 + dist a g ^ 2 < dist b g ^ 2 → π / 2 < ∠ b a g

/-- **hero-commentary-on-euclid-n-ii-13c** (Curtze p. 110). "Of every triangle in which the square of one side is
less than the two squares of the remaining sides, the angle contained by those sides is acute." -/
def c09 : Prop :=
  ∀ a b g : Pt, AffineIndependent ℝ ![a, b, g] → dist b g ^ 2 < dist b a ^ 2 + dist a g ^ 2 → ∠ b a g < π / 2

/-- **hero-commentary-on-euclid-n-iii-def1** (Curtze p. 111). "When the diameters are equal, the lines drawn from
the centres to the circumferences are equal ...; when the lines drawn from the centres to the circumferences are
equal, the circles are equal, since circles are described only according to the distances between the centres and
the circumferences": circles with equal radii are equal in the sense that one is carried onto the other by an
isometry (they coincide when placed on one another). -/
def c10 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    (∀ p₁ q₁ p₂ q₂ : Pt, dist p₁ c₁ = r₁ → dist q₁ c₁ = r₁ → Wbtw ℝ p₁ c₁ q₁ →
      dist p₂ c₂ = r₂ → dist q₂ c₂ = r₂ → Wbtw ℝ p₂ c₂ q₂ → dist p₁ q₁ = dist p₂ q₂ → r₁ = r₂) ∧
    (r₁ = r₂ → ∃ f : Pt ≃ᵢ Pt, f '' Metric.sphere c₁ r₁ = Metric.sphere c₂ r₂)

/-- **hero-commentary-on-euclid-n-iii-def-seg** (Curtze p. 113). "We must know that, when segments of circles are
similar, the angles described in them are equal; and its converse, that when the angles which fall in segments of
circles are equal, those segments are similar." A segment is the closed region cut off from the disc by the chord
`ab` on the side of the arc point `p`; segments are similar when a similarity (a map multiplying all distances by
one positive factor) carries one onto the other. -/
def c11 : Prop :=
  ∀ (o a b p o' a' b' p' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
    dist a o = r → dist b o = r → dist p o = r → a ≠ b → p ≠ a → p ≠ b →
    dist a' o' = r' → dist b' o' = r' → dist p' o' = r' → a' ≠ b' → p' ≠ a' → p' ≠ b' →
    ((∃ f : Pt → Pt, ∃ k : ℝ, 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧
        f '' {x | dist x o ≤ r ∧ (x ∈ line[ℝ, a, b] ∨ (line[ℝ, a, b]).SSameSide x p)} =
          {x | dist x o' ≤ r' ∧ (x ∈ line[ℝ, a', b'] ∨ (line[ℝ, a', b']).SSameSide x p')}) ↔
      ∠ a p b = ∠ a' p' b')

/-- **hero-commentary-on-euclid-n-iii-7** (Curtze p. 114–116). Hero's III.7 for two lines on the two sides of the
diameter: circle with centre `d`, diameter `bg`, point `e` on it (not the centre), lines `ea`, `ez` to the
circumference on opposite sides of the diameter, `ea` nearer the centre (perpendicular `dh` less than `dt`):
"the line `ea` is greater than the line `ez`". As in Hero's proof (both cases), the perpendicular `dh` falls on
`ea` itself; the perpendicular `dt` may fall on `ez` or on its extension. -/
def c12 : Prop :=
  ∀ (d : Pt) (r : ℝ), 0 < r → ∀ b g e a z h t : Pt,
    dist b d = r → dist g d = r → Sbtw ℝ b d g → Sbtw ℝ b e g → e ≠ d →
    dist a d = r → dist z d = r → line[ℝ, b, g].SOppSide a z →
    h ∈ line[ℝ, e, a] → inner ℝ (d - h) (a - e) = 0 → t ∈ line[ℝ, e, z] → inner ℝ (d - t) (z - e) = 0 →
    Wbtw ℝ e h a → dist d h < dist d t → dist e z < dist e a

/-- **hero-commentary-on-euclid-n-iii-8a** (Curtze p. 116–118). III.8 for two lines on the two sides of the
diameter: diameter `bg` produced to the outside point `d`; lines `da`, `de` drawn from `d` cutting the circle
(meeting it first at `a'`, `e'`) on the two sides of the diameter, `da` nearer the centre `z` (perpendicular `zh`
less than `zt`): "the line `ad` is greater than the line `de`". -/
def c13 : Prop :=
  ∀ (z : Pt) (r : ℝ), 0 < r → ∀ b g d a e a' e' h t : Pt,
    dist b z = r → dist g z = r → Sbtw ℝ b z g → Sbtw ℝ b g d →
    dist a z = r → dist e z = r → dist a' z = r → dist e' z = r → Sbtw ℝ d a' a → Sbtw ℝ d e' e →
    line[ℝ, b, g].SOppSide a e →
    h ∈ line[ℝ, d, a] → inner ℝ (z - h) (a - d) = 0 → t ∈ line[ℝ, d, e] → inner ℝ (z - t) (e - d) = 0 →
    dist z h < dist z t → dist d e < dist d a

/-- **hero-commentary-on-euclid-n-iii-8b** (Curtze p. 118–120). "Of the lines which meet the circumference, the
one nearer the line between the point and the diameter is less than the one more remote", for two lines on the two
sides: from `d` on the diameter `bg` produced, lines meeting the convex circumference at `e`, `z` and produced to
`a`, `h`; centre `t`, perpendiculars `tk`, `tl`. As in Hero's proof, the line `dea` is the nearer one by being
nearer the centre (`tk < tl`); then "the line `de` is less than the line `dz`". -/
def c14 : Prop :=
  ∀ (t : Pt) (r : ℝ), 0 < r → ∀ b g d e a z h k l : Pt,
    dist b t = r → dist g t = r → Sbtw ℝ b t g → Sbtw ℝ b g d →
    dist e t = r → dist a t = r → dist z t = r → dist h t = r → Sbtw ℝ d e a → Sbtw ℝ d z h →
    line[ℝ, b, g].SOppSide a h →
    k ∈ line[ℝ, d, a] → inner ℝ (t - k) (a - d) = 0 → l ∈ line[ℝ, d, h] → inner ℝ (t - l) (h - d) = 0 →
    dist t k < dist t l → dist d e < dist d z

/-- **hero-commentary-on-euclid-n-iii-10** (Curtze p. 120–121). III.10 proved from III.9: "a circle does not cut a
circle in more than two points": two circles that cut one another have no three distinct common points. -/
def c15 : Prop :=
  ∀ (c₁ c₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → (∃ p : Pt, dist p c₁ = r₁ ∧ dist p c₂ = r₂) →
    (∃ x : Pt, dist x c₁ = r₁ ∧ dist x c₂ < r₂) → (∃ y : Pt, dist y c₁ = r₁ ∧ r₂ < dist y c₂) →
    ¬ ∃ x y w : Pt, x ≠ y ∧ y ≠ w ∧ x ≠ w ∧ dist x c₁ = r₁ ∧ dist y c₁ = r₁ ∧ dist w c₁ = r₁ ∧
      dist x c₂ = r₂ ∧ dist y c₂ = r₂ ∧ dist w c₂ = r₂

/-- **hero-commentary-on-euclid-n-iii-11ext** (Curtze p. 121–122). "Let two circles `ab` and `gd` touch at `g`
[externally], the centre of `ab` being `z` and of `gd` `h`: the straight line which passes through the two points `z`
and `h` passes through the point `g`." -/
def c16 : Prop :=
  ∀ (z : Pt) (r₁ : ℝ) (h : Pt) (r₂ : ℝ), 0 < r₁ → 0 < r₂ → Ha.TouchOut z r₁ h r₂ →
    ∀ g : Pt, dist g z = r₁ → dist g h = r₂ → g ∈ line[ℝ, z, h]

/-- **hero-commentary-on-euclid-n-iii-12-lem** (Curtze p. 122–123). "A straight line does not cut a circle in more
than two points." -/
def c17 : Prop :=
  ∀ (e : Pt) (r : ℝ), 0 < r → ∀ u v : Pt, u ≠ v →
    ¬ ∃ x y w : Pt, x ≠ y ∧ y ≠ w ∧ x ≠ w ∧ x ∈ line[ℝ, u, v] ∧ y ∈ line[ℝ, u, v] ∧ w ∈ line[ℝ, u, v] ∧
      dist x e = r ∧ dist y e = r ∧ dist w e = r

/-- **hero-commentary-on-euclid-n-iii-12** (Curtze p. 123–124). Two circles touching internally do not touch in
more than one point; and what Hero demonstrates for Euclid's proof: "the centre of the circle `bd` does not fall
outside the circle `ag` ... nor on its circumference ... therefore it falls inside it". -/
def c18 : Prop :=
  ∀ (c₁ : Pt) (r₁ : ℝ) (c₂ : Pt) (r₂ : ℝ), 0 < r₁ → 0 < r₂ → Ha.TouchIn c₁ r₁ c₂ r₂ →
    (∀ p q : Pt, dist p c₁ = r₁ → dist p c₂ = r₂ → dist q c₁ = r₁ → dist q c₂ = r₂ → p = q) ∧
      dist c₂ c₁ < r₁

/-- **hero-commentary-on-euclid-n-iii-13a** (Curtze p. 124–125). "The centre of the circle falls within the two
[equal] lines `ab` and `gd`": not on either, and not outside either. The chords do not meet (the meeting cases are
the next records). -/
def c19 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r → ∀ a b g d : Pt,
    dist a o = r → dist b o = r → dist g o = r → dist d o = r → a ≠ b → g ≠ d → dist a b = dist g d →
    Disjoint (segment ℝ a b) (segment ℝ g d) →
    line[ℝ, a, b].SSameSide o g ∧ line[ℝ, a, b].SSameSide o d ∧
      line[ℝ, g, d].SSameSide o a ∧ line[ℝ, g, d].SSameSide o b

/-- **hero-commentary-on-euclid-n-iii-13b** (Curtze p. 125–127). The direct proof that the centre lies between the
equal chords `ab`, `gd` (not meeting): if they are parallel, `ag` and `bd` cut one another at the centre; if not,
the lines `ab`, `gd` meet at `e`, `ag` and `bd` cut one another at `t`, and the centre is on the line `et`. -/
def c20 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r → ∀ a b g d : Pt,
    dist a o = r → dist b o = r → dist g o = r → dist d o = r → a ≠ b → g ≠ d → dist a b = dist g d →
    Disjoint (segment ℝ a b) (segment ℝ g d) →
    (line[ℝ, a, b].Parallel line[ℝ, g, d] → ∀ e : Pt, e ∈ segment ℝ a g → e ∈ segment ℝ b d → e = o) ∧
    (¬ line[ℝ, a, b].Parallel line[ℝ, g, d] → ∀ e t : Pt, e ∈ line[ℝ, a, b] → e ∈ line[ℝ, g, d] →
      t ∈ segment ℝ a g → t ∈ segment ℝ b d → o ∈ line[ℝ, e, t])

/-- **hero-commentary-on-euclid-n-iii-13c** (Curtze p. 127–128). "If we put the two lines `ab` and `ad` not cutting
within the circle but meeting on its circumference, the centre of the circle lies between the two lines `ab` and
`ad`": with `e` the midpoint of `bd`, "the centre of the circle is on the line `ag`" (`ae` produced), on the side
of `a` towards `e`. -/
def c21 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r → ∀ a b d : Pt, dist a o = r → dist b o = r → dist d o = r → b ≠ d →
    dist a b = dist a d → ∃ s : ℝ, 0 < s ∧ o = a + s • (midpoint ℝ b d - a)

/-- **hero-commentary-on-euclid-n-iii-16** (Curtze p. 130). "If the given point is inside the circle, no line
touching the circle can be drawn from it, since it will cut the circle; if it is on the circumference, ... the
perpendicular [to the diameter] at that point touches the circle"; "if we wish to draw from the point `a` two lines
touching the circle ..." (from a point outside, two touching lines can be drawn: their points of contact are
constructible from the centre, a point of the circle and the given point); and "the two lines drawn from any given
point touching a given circle are equal". -/
def c22 : Prop :=
  ∀ (o : Pt) (r : ℝ), 0 < r →
    (∀ p : Pt, dist p o < r → ∀ u v : Pt, u ≠ v → p ∈ line[ℝ, u, v] → ¬ Ha.TouchLine o r line[ℝ, u, v]) ∧
    (∀ t q : Pt, dist t o = r → q ≠ t → inner ℝ (q - t) (o - t) = 0 → Ha.TouchLine o r line[ℝ, t, q]) ∧
    (∀ c p : Pt, dist c o = r → r < dist p o →
      ∃ t₁ t₂ : Pt, t₁ ≠ t₂ ∧ Constructible {o, c, p} t₁ ∧ Constructible {o, c, p} t₂ ∧
        dist t₁ o = r ∧ dist t₂ o = r ∧ Ha.TouchLine o r line[ℝ, p, t₁] ∧ Ha.TouchLine o r line[ℝ, p, t₂]) ∧
    (∀ p : Pt, r < dist p o → ∀ t₁ t₂ : Pt, dist t₁ o = r → dist t₂ o = r →
      Ha.TouchLine o r line[ℝ, p, t₁] → Ha.TouchLine o r line[ℝ, p, t₂] → dist p t₁ = dist p t₂)

/-- **hero-commentary-on-euclid-n-iii-19case** (Curtze p. 130–131). On III.20 (centre `d`): "when the angle of the
segment on the circumference is `gab` and `ad` is joined to `db` in a straight line, the angle `gdb` is double the
angle `gab`. But if the position of the angle on the circumference is like that of `geb`, so that `gd` cuts `eb`,
... the angle `bdg` remains double the angle `beg`." -/
def c23 : Prop :=
  ∀ (d : Pt) (r : ℝ), 0 < r → ∀ a b g e : Pt,
    dist a d = r → dist b d = r → dist g d = r → dist e d = r → g ≠ b →
    (Sbtw ℝ a d b → a ≠ g → ∠ g d b = 2 * ∠ g a b) ∧
    (e ≠ g → e ≠ b → (∃ x : Pt, Sbtw ℝ g x d ∧ Sbtw ℝ e x b) → ∠ b d g = 2 * ∠ b e g)

/-- **hero-commentary-on-euclid-n-iii-19gen** (Curtze p. 131–132). "The angle at the centre of every circle is double
the angle at its circumference when their base is one arc, and the remaining angles at the centre, completing four
right angles, are double the angle on the circumference of the arc subtended by the angle at the centre": centre
`e`, angle at the centre `geb`; every angle `gpb` in the arc on the centre's side is half of `geb`, every angle in
the other arc half of the remaining angles `2π - ∠ g e b`. -/
def c24 : Prop :=
  ∀ (e : Pt) (r : ℝ), 0 < r → ∀ g b : Pt, dist g e = r → dist b e = r → g ≠ b → e ∉ line[ℝ, g, b] →
    (∀ p : Pt, dist p e = r → line[ℝ, g, b].SSameSide p e → ∠ g e b = 2 * ∠ g p b) ∧
    (∀ p : Pt, dist p e = r → line[ℝ, g, b].SOppSide p e → 2 * π - ∠ g e b = 2 * ∠ g p b)

/-- **hero-commentary-on-euclid-n-iii-20** (Curtze p. 133). "All the angles which fall in one segment are equal",
universally. -/
def c25 : Prop :=
  ∀ (e : Pt) (r : ℝ), 0 < r → ∀ g b p q : Pt, dist g e = r → dist b e = r → dist p e = r → dist q e = r →
    g ≠ b → line[ℝ, g, b].SSameSide p q → ∠ g p b = ∠ g q b

/-! ### Helpers -/

namespace Ha

lemma inner_coord (x y : Pt) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- In the plane, two vectors perpendicular to the same nonzero vector are parallel. -/
lemma perp2 {u w v : Pt} (hv : v ≠ 0) (hw : w ≠ 0) (hu : inner ℝ u v = 0)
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

lemma mem_line_iff {a b x : Pt} : x ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; abel⟩

lemma ray_sq (a c e : Pt) (s : ℝ) :
    dist (AffineMap.lineMap a e s) c ^ 2 =
      dist a c ^ 2 - 2 * s * inner ℝ (e - a) (c - a) + s ^ 2 * dist e a ^ 2 := by
  rw [AffineMap.lineMap_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [show s • (e - a) + a - c = s • (e - a) - (c - a) by abel, norm_sub_sq_real, norm_smul,
    real_inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev a c]
  ring

lemma lt_of_sq_lt {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (h : x ^ 2 < r ^ 2) : x < r := by
  nlinarith

lemma inside_line {a c e : Pt} {r : ℝ} (hr : 0 < r) (ha : dist a c = r)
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

lemma touch_perp {c a e : Pt} {r : ℝ} (ha : dist a c = r) (hperp : inner ℝ (e - a) (c - a) = 0) :
    TouchLine c r line[ℝ, a, e] := by
  refine ⟨⟨a, left_mem_affineSpan_pair ℝ a e, ha⟩, fun x hx => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx
  obtain ⟨t, rfl⟩ := hx
  have h := ray_sq a c e t
  rw [hperp, ha] at h
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  nlinarith [dist_nonneg (x := AffineMap.lineMap a e t) (y := c), sq_nonneg (t * dist e a)]

lemma perp_of_touch {c p x : Pt} {r : ℝ} {l : AffineSubspace ℝ Pt} (hr : 0 < r)
    (ht : TouchLine c r l) (hp : p ∈ l) (hpc : dist p c = r) (hx : x ∈ l) :
    inner ℝ (x - p) (c - p) = 0 := by
  by_contra hk
  have h := inside_line hr hpc hk
  have hmem : AffineMap.lineMap p x (inner ℝ (x - p) (c - p) / dist x p ^ 2) ∈ l :=
    AffineMap.lineMap_mem _ hp hx
  exact absurd (ht.2 _ hmem) (not_le.2 h)

lemma wbtw_eq_lineMap {x y z : Pt} (h : Wbtw ℝ x y z) (hxz : x ≠ z) :
    y = AffineMap.lineMap x z (dist x y / dist x z) := by
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := h
  rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht0, mul_div_assoc,
    div_self (dist_ne_zero.2 hxz), mul_one]

lemma lineMap_inj {x p q : Pt} {t : ℝ} (ht : t ≠ 0)
    (h : AffineMap.lineMap x p t = AffineMap.lineMap x q t) : p = q := by
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at h
  have h1 := (vadd_right_cancel_iff x).1 h
  have h2 := smul_right_injective Pt ht h1
  exact vsub_left_cancel h2

lemma sign_ne_zero_of_notMem {a b p : Pt} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b]) :
    (∡ a p b).sign ≠ 0 := by
  rw [Ne, oangle_sign_eq_zero_iff_collinear]
  intro hcol
  exact hp (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)

lemma ne_of_side {a b p : Pt} (hp : p ∉ line[ℝ, a, b]) : p ≠ a ∧ p ≠ b :=
  ⟨fun h => hp (h ▸ left_mem_affineSpan_pair ℝ a b), fun h => hp (h ▸ right_mem_affineSpan_pair ℝ a b)⟩

/-- Two circles with three distinct common points coincide. -/
lemma circ_eq {c₁ c₂ x y z : Pt} {r₁ r₂ : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx1 : dist x c₁ = r₁) (hy1 : dist y c₁ = r₁) (hz1 : dist z c₁ = r₁)
    (hx2 : dist x c₂ = r₂) (hy2 : dist y c₂ = r₂) (hz2 : dist z c₂ = r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  by_cases hc : c₁ = c₂
  · subst hc
    exact ⟨rfl, hx1.symm.trans hx2⟩
  · rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hc hxy hx1 hy1 hz1 hx2 hy2
      hz2 with h | h
    · exact absurd h.symm hxz
    · exact absurd h.symm hyz

lemma touchIn_wbtw {c₁ c₂ : Pt} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hin : TouchIn c₁ r₁ c₂ r₂) (p : Pt)
    (hp1 : dist p c₁ = r₁) (hp2 : dist p c₂ = r₂) : Wbtw ℝ c₁ c₂ p := by
  obtain ⟨-, -, hin⟩ := hin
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

lemma touchOut_ge {c₁ c₂ : Pt} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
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

lemma center_double {c a b p : Pt} {r : ℝ} (ha : dist a c = r) (hb : dist b c = r)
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

lemma center_double_opp {c a b p : Pt} {r : ℝ} (hr : 0 < r) (ha : dist a c = r) (hb : dist b c = r)
    (hp : dist p c = r) (hab : a ≠ b) (hside : line[ℝ, a, b].SOppSide p c) :
    2 * π - ∠ a c b = 2 * ∠ a p b := by
  let s : Sphere Pt := ⟨c, r⟩
  have hsa : a ∈ s := by simpa [s, mem_sphere] using ha
  have hsb : b ∈ s := by simpa [s, mem_sphere] using hb
  have hsp : p ∈ s := by simpa [s, mem_sphere] using hp
  obtain ⟨hpa, hpb⟩ := ne_of_side hside.left_notMem
  have hac : a ≠ c := fun h => by rw [h, dist_self] at ha; linarith
  have hbc : b ≠ c := fun h => by rw [h, dist_self] at hb; linarith
  have hsign : (∡ a c b).sign = -(∡ a p b).sign :=
    hside.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hc := Sphere.oangle_center_eq_two_zsmul_oangle hsa hsp hsb hpa hpb
  have hc' : ∡ a c b = (2 : ℤ) • ∡ a p b := hc
  have hne := sign_ne_zero_of_notMem hab hside.left_notMem
  rw [hc'] at hsign
  rw [angle_eq_abs_oangle_toReal hac hbc, angle_eq_abs_oangle_toReal hpa.symm hpb.symm, hc']
  set θ := ∡ a p b
  rcases Real.Angle.sign_two_zsmul_eq_neg_sign_iff.1 hsign with h | h
  · exact absurd (by rw [h]; simp) hne
  · have hle := Real.Angle.toReal_le_pi θ
    have hlt := Real.Angle.neg_pi_lt_toReal θ
    rcases lt_abs.1 h with h1 | h1
    · rw [Real.Angle.two_zsmul_toReal_eq_two_mul_sub_two_pi.2 h1,
        abs_of_nonpos (by linarith), abs_of_pos (by linarith [Real.pi_pos])]
      ring
    · rw [Real.Angle.two_zsmul_toReal_eq_two_mul_add_two_pi.2 (by linarith),
        abs_of_pos (by linarith), abs_of_neg (by linarith [Real.pi_pos])]
      ring

/-- Three distinct points of a circle are not on a line. -/
lemma notMem_line {c x y z : Pt} {r : ℝ} (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : z ∉ line[ℝ, x, y] := by
  intro hmem
  have hcos : Cospherical ({x, y, z} : Set Pt) := ⟨c, r, by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption⟩
  have hind := hcos.affineIndependent_of_ne hxy hxz hyz
  rw [affineIndependent_iff_not_collinear_set] at hind
  exact hind (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ x y)
    (right_mem_affineSpan_pair ℝ x y) hmem)

/-- Pythagoras along a line: `x` is the foot of the perpendicular from `c` to the line `pq`, `y` on the line. -/
lemma pyth {p q x y c : Pt} (hx : x ∈ line[ℝ, p, q]) (hy : y ∈ line[ℝ, p, q])
    (hperp : inner ℝ (c - x) (q - p) = 0) : dist c y ^ 2 = dist c x ^ 2 + dist x y ^ 2 := by
  obtain ⟨s, rfl⟩ := mem_line_iff.1 hx
  obtain ⟨u, rfl⟩ := mem_line_iff.1 hy
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show c - (p + u • (q - p)) = (c - (p + s • (q - p))) - (u - s) • (q - p) by module,
    norm_sub_sq_real, real_inner_smul_right, hperp,
    show p + s • (q - p) - (p + u • (q - p)) = (s - u) • (q - p) by module,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- The comparison at the heart of Hero's III.7 and III.8: from `p`, the line to `x` whose perpendicular from `c`
falls on it at `h`, and the line to `y` (foot `t`), with `x`, `y` equally distant from `c`; if `ch < ct` then
`py < px`. -/
lemma core {p x y h t c : Pt} (hW : Wbtw ℝ p h x) (hperp1 : inner ℝ (c - h) (x - p) = 0)
    (ht : t ∈ line[ℝ, p, y]) (hperp2 : inner ℝ (c - t) (y - p) = 0) (hxy : dist x c = dist y c)
    (hlt : dist c h < dist c t) : dist p y < dist p x := by
  have hh : h ∈ line[ℝ, p, x] := hW.mem_affineSpan
  have h1 := pyth hh (left_mem_affineSpan_pair ℝ p x) hperp1
  have h2 := pyth hh (right_mem_affineSpan_pair ℝ p x) hperp1
  have h3 := pyth ht (left_mem_affineSpan_pair ℝ p y) hperp2
  have h4 := pyth ht (right_mem_affineSpan_pair ℝ p y) hperp2
  have hsum := hW.dist_add_dist
  have htri : dist p y ≤ dist p t + dist t y := dist_triangle _ _ _
  have hsq : dist c h ^ 2 < dist c t ^ 2 := pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero
  have e1 : dist p t < dist p h := by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [dist_comm p t, dist_comm p h]
    rw [dist_comm c p] at h1 h3
    linarith
  have e2 : dist t y < dist h x := by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [dist_comm c x, hxy, dist_comm y c] at h2
    linarith
  linarith

/-- The foot of the perpendicular from the centre to a line from `d` cutting the circle at `a'` and then `a` lies
between `d` and `a`. -/
lemma foot_wbtw {d a a' z h : Pt} {r : ℝ} (ha : dist a z = r) (ha' : dist a' z = r) (hs : Sbtw ℝ d a' a)
    (hh : h ∈ line[ℝ, d, a]) (hperp : inner ℝ (z - h) (a - d) = 0) : Wbtw ℝ d h a := by
  have hmem : a' ∈ line[ℝ, d, a] := hs.wbtw.mem_affineSpan
  have h1 := pyth hh hmem hperp
  have h2 := pyth hh (right_mem_affineSpan_pair ℝ d a) hperp
  have hda : d ≠ a := hs.left_ne_right
  obtain ⟨⟨u, ⟨hu0, hu1⟩, hu⟩, hne1, hne2⟩ := hs
  obtain ⟨s, rfl⟩ := mem_line_iff.1 hh
  have hD : 0 < dist a d := dist_pos.2 hda.symm
  have ea : dist (d + s • (a - d)) a = |s - 1| * dist a d := by
    rw [dist_eq_norm, show d + s • (a - d) - a = (s - 1) • (a - d) by module, norm_smul, Real.norm_eq_abs,
      dist_eq_norm]
  have ea' : dist (d + s • (a - d)) a' = |s - u| * dist a d := by
    rw [← hu, AffineMap.lineMap_apply, dist_eq_norm,
      show d + s • (a - d) - (u • (a -ᵥ d) +ᵥ d) = (s - u) • (a - d) by simp only [vsub_eq_sub, vadd_eq_add]; module,
      norm_smul, Real.norm_eq_abs, dist_eq_norm]
  rw [dist_comm z a, ha] at h2
  rw [dist_comm z a', ha'] at h1
  have hsq : (|s - 1| * dist a d) ^ 2 = (|s - u| * dist a d) ^ 2 := by rw [← ea, ← ea']; linarith
  have hu1' : u ≠ 1 := by
    rintro rfl
    exact hne2 (by rw [← hu, AffineMap.lineMap_apply_one])
  have hu0' : u ≠ 0 := by
    rintro rfl
    exact hne1 (by rw [← hu, AffineMap.lineMap_apply_zero])
  have hD2 : 0 < dist a d ^ 2 := by positivity
  have hsq' : (s - 1) ^ 2 = (s - u) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at hsq
    exact mul_right_cancel₀ hD2.ne' hsq
  have hs2 : s = (1 + u) / 2 := by
    have : (u - 1) * (2 * s - 1 - u) = 0 := by linear_combination hsq'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith) hu1'
    · linarith
  refine ⟨s, ⟨by rw [hs2]; linarith [lt_of_le_of_ne hu0 (Ne.symm hu0')], by rw [hs2]; linarith⟩, ?_⟩
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  abel

/-- Points on the negative side of a normal `n` to the line `ab` are on the same side of it. -/
lemma same_side {a b x y n : Pt} (hab : a ≠ b) (hn : n ≠ 0) (hnb : inner ℝ (b - a) n = 0)
    (hx : inner ℝ (x - a) n < 0) (hy : inner ℝ (y - a) n < 0) : line[ℝ, a, b].SSameSide x y := by
  have proj : ∀ z : Pt, ∃ p ∈ line[ℝ, a, b], z - p = (inner ℝ (z - a) n / ‖n‖ ^ 2) • n := by
    intro z
    have hN : ‖n‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hn; positivity
    refine ⟨z - (inner ℝ (z - a) n / ‖n‖ ^ 2) • n, ?_, by abel⟩
    have h0 : inner ℝ (z - (inner ℝ (z - a) n / ‖n‖ ^ 2) • n - a) n = 0 := by
      rw [show z - (inner ℝ (z - a) n / ‖n‖ ^ 2) • n - a = (z - a) - (inner ℝ (z - a) n / ‖n‖ ^ 2) • n by abel,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
      ring
    obtain ⟨s, hs⟩ := perp2 hn (sub_ne_zero.2 hab.symm) h0 hnb
    exact mem_line_iff.2 ⟨s, by rw [← hs]; abel⟩
  have notin : ∀ z : Pt, inner ℝ (z - a) n < 0 → z ∉ line[ℝ, a, b] := by
    intro z hz hmem
    obtain ⟨t, rfl⟩ := mem_line_iff.1 hmem
    rw [add_sub_cancel_left, real_inner_smul_left, hnb, mul_zero] at hz
    exact lt_irrefl _ hz
  refine ⟨?_, notin x hx, notin y hy⟩
  obtain ⟨p₁, hp₁, e₁⟩ := proj x
  obtain ⟨p₂, hp₂, e₂⟩ := proj y
  refine ⟨p₁, hp₁, p₂, hp₂, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub, e₁, e₂]
  refine Or.inr (Or.inr ⟨-inner ℝ (y - a) n, -inner ℝ (x - a) n, by linarith, by linarith, ?_⟩)
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- Hero's III.13 addition for one end: of two equal chords `ab`, `gd` that do not meet, the centre is on the side
of `ab` where `g` is. -/
lemma side_g {o a b g d : Pt} {r : ℝ} (hr : 0 < r) (ha : dist a o = r) (hb : dist b o = r)
    (hg : dist g o = r) (hd : dist d o = r) (hab : a ≠ b) (_hgd : g ≠ d) (heq : dist a b = dist g d)
    (hdisj : Disjoint (segment ℝ a b) (segment ℝ g d)) : line[ℝ, a, b].SSameSide o g := by
  have na : ‖a - o‖ = r := by rw [← dist_eq_norm]; exact ha
  have nb : ‖b - o‖ = r := by rw [← dist_eq_norm]; exact hb
  have ng : ‖g - o‖ = r := by rw [← dist_eq_norm]; exact hg
  have nd : ‖d - o‖ = r := by rw [← dist_eq_norm]; exact hd
  set P := inner ℝ (a - o) (b - o) with hP
  set Q := inner ℝ (g - o) (d - o) with hQ
  have hab2 : ‖b - a‖ ^ 2 = 2 * r ^ 2 - 2 * P := by
    rw [show b - a = (b - o) - (a - o) by abel, norm_sub_sq_real, nb, na, real_inner_comm]; ring
  have hgd2 : ‖d - g‖ ^ 2 = 2 * r ^ 2 - 2 * Q := by
    rw [show d - g = (d - o) - (g - o) by abel, norm_sub_sq_real, nd, ng, real_inner_comm]; ring
  have hPQ : P = Q := by
    have h1 : ‖b - a‖ = ‖d - g‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm b a, dist_comm d g]; exact heq
    have h2 : ‖b - a‖ ^ 2 = ‖d - g‖ ^ 2 := by rw [h1]
    linarith
  set n := (a - o) + (b - o) with hn
  set n' := (g - o) + (d - o) with hn'
  have hn2 : ‖n‖ ^ 2 = 2 * r ^ 2 + 2 * P := by rw [hn, norm_add_sq_real, na, nb]; ring
  have hn'2 : ‖n'‖ ^ 2 = 2 * r ^ 2 + 2 * Q := by rw [hn', norm_add_sq_real, ng, nd]; ring
  have hnb : inner ℝ (b - a) n = 0 := by
    rw [hn, show b - a = (b - o) - (a - o) by abel, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, na, nb, real_inner_comm (b - o) (a - o)]
    ring
  have hao : inner ℝ (a - o) n = r ^ 2 + P := by
    rw [hn, inner_add_right, real_inner_self_eq_norm_sq, na]
  have hf : ∀ x : Pt, inner ℝ (x - a) n = inner ℝ (x - o) n - (r ^ 2 + P) := by
    intro x
    rw [show x - a = (x - o) - (a - o) by abel, inner_sub_left, hao]
  -- a point of the line `ab` not outside the circle is on the chord `ab`
  have hseg : ∀ s : ℝ, ‖a + s • (b - a) - o‖ ≤ r → a + s • (b - a) ∈ segment ℝ a b := by
    intro s hs
    have hba : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
    have h2 : ‖a - o‖ ^ 2 + 2 * inner ℝ (a - o) (b - a) + ‖b - a‖ ^ 2 = r ^ 2 := by
      rw [← norm_add_sq_real, show a - o + (b - a) = b - o by abel, nb]
    have e1 : ‖a + s • (b - a) - o‖ ^ 2 =
        ‖a - o‖ ^ 2 + 2 * (s * inner ℝ (a - o) (b - a)) + s ^ 2 * ‖b - a‖ ^ 2 := by
      rw [show a + s • (b - a) - o = (a - o) + s • (b - a) by abel, norm_add_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hs2 : ‖a + s • (b - a) - o‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    rw [na] at h2 e1
    have hpos : 0 < ‖b - a‖ ^ 2 := by positivity
    have h3 : inner ℝ (a - o) (b - a) = -‖b - a‖ ^ 2 / 2 := by linarith
    have e2 : ‖a + s • (b - a) - o‖ ^ 2 = r ^ 2 + (s ^ 2 - s) * ‖b - a‖ ^ 2 := by rw [e1, h3]; ring
    have key : (s ^ 2 - s) * ‖b - a‖ ^ 2 ≤ 0 := by linarith
    have hss : s ^ 2 - s ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc hpos]
    have hs0 : 0 ≤ s := by nlinarith
    have hs1 : s ≤ 1 := by nlinarith
    exact ⟨1 - s, s, by linarith, hs0, by ring, by module⟩
  -- the chord `ab` is not a diameter
  have hn0 : n ≠ 0 := by
    intro h0
    have hP' : P = -r ^ 2 := by
      have := hn2
      rw [h0, norm_zero] at this
      nlinarith
    have hn'0 : n' = 0 := by
      have h3 : ‖n'‖ ^ 2 = 0 := by rw [hn'2, ← hPQ, hP']; ring
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
    rw [hn] at h0
    rw [hn'] at hn'0
    have ho1 : o ∈ segment ℝ a b := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      have := congrArg (fun v : Pt => (1 / 2 : ℝ) • v) h0
      simp only [smul_zero] at this
      rw [← sub_eq_zero, ← this]
      module
    have ho2 : o ∈ segment ℝ g d := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      have := congrArg (fun v : Pt => (1 / 2 : ℝ) • v) hn'0
      simp only [smul_zero] at this
      rw [← sub_eq_zero, ← this]
      module
    exact Set.disjoint_left.1 hdisj ho1 ho2
  have hline : ∀ x : Pt, inner ℝ (x - a) n = 0 → ∃ s : ℝ, x = a + s • (b - a) := by
    intro x hx
    obtain ⟨s, hs⟩ := perp2 hn0 (sub_ne_zero.2 hab.symm) hx hnb
    exact ⟨s, by rw [← hs]; abel⟩
  -- the two ends of `gd` are not both on the far side
  have hsum : inner ℝ (g - a) n + inner ℝ (d - a) n ≤ 0 := by
    rw [hf g, hf d]
    have h1 : inner ℝ (g - o) n + inner ℝ (d - o) n = inner ℝ n' n := by rw [hn', inner_add_left]
    have hcs : inner ℝ n' n ≤ ‖n'‖ * ‖n‖ := real_inner_le_norm _ _
    have h2 : ‖n'‖ = ‖n‖ := by
      have h3 : ‖n'‖ ^ 2 = ‖n‖ ^ 2 := by rw [hn'2, hn2, hPQ]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
    rw [h2] at hcs
    have h4 : ‖n‖ * ‖n‖ = 2 * r ^ 2 + 2 * P := by rw [← hn2]; ring
    linarith
  have hfg : inner ℝ (g - a) n < 0 := by
    by_contra hc
    push Not at hc
    rcases lt_or_eq_of_le hc with hpos | hzero
    · have hfd : inner ℝ (d - a) n < 0 := by linarith
      obtain ⟨lam, hlam⟩ : ∃ l : ℝ, l = inner ℝ (g - a) n / (inner ℝ (g - a) n - inner ℝ (d - a) n) :=
        ⟨_, rfl⟩
      have hden : 0 < inner ℝ (g - a) n - inner ℝ (d - a) n := by linarith
      have hl0 : 0 < lam := by rw [hlam]; exact div_pos hpos hden
      have hl1 : lam < 1 := by rw [hlam, div_lt_one hden]; linarith
      obtain ⟨x, hx⟩ : ∃ x : Pt, x = g + lam • (d - g) := ⟨_, rfl⟩
      have hfx : inner ℝ (x - a) n = 0 := by
        rw [show x - a = (g - a) + lam • ((d - a) - (g - a)) by rw [hx]; module, inner_add_left,
          real_inner_smul_left, inner_sub_left (d - a) (g - a) n]
        have h6 : lam * (inner ℝ (g - a) n - inner ℝ (d - a) n) = inner ℝ (g - a) n := by
          rw [hlam, div_mul_cancel₀ _ hden.ne']
        linear_combination -h6
      have hxgd : x ∈ segment ℝ g d :=
        ⟨1 - lam, lam, by linarith, hl0.le, by ring, by rw [hx]; module⟩
      have hxo : ‖x - o‖ ≤ r := by
        have hQr : Q ≤ r ^ 2 := by
          have := real_inner_le_norm (g - o) (d - o)
          rw [ng, nd] at this
          have h7 : r * r = r ^ 2 := by ring
          linarith
        have e : ‖x - o‖ ^ 2 = (1 - lam) ^ 2 * r ^ 2 + 2 * ((1 - lam) * lam) * Q + lam ^ 2 * r ^ 2 := by
          rw [show x - o = (1 - lam) • (g - o) + lam • (d - o) by rw [hx]; module, norm_add_sq_real,
            norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, ng, nd]
          ring
        have hm : 0 < (1 - lam) * lam := mul_pos (by linarith) hl0
        have h8 : (1 - lam) ^ 2 * r ^ 2 + 2 * ((1 - lam) * lam) * Q + lam ^ 2 * r ^ 2 =
            r ^ 2 + 2 * ((1 - lam) * lam) * (Q - r ^ 2) := by ring
        have h9 := mul_nonneg hm.le (sub_nonneg.2 hQr)
        have h4 : ‖x - o‖ ^ 2 ≤ r ^ 2 := by
          rw [e, h8]; nlinarith
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 h4
      obtain ⟨s, hs⟩ := hline x hfx
      have hxab : x ∈ segment ℝ a b := by rw [hs]; exact hseg s (by rw [← hs]; exact hxo)
      exact Set.disjoint_left.1 hdisj hxab hxgd
    · obtain ⟨s, hs⟩ := hline g hzero.symm
      have hgab : g ∈ segment ℝ a b := by rw [hs]; exact hseg s (by rw [← hs, ng])
      exact Set.disjoint_left.1 hdisj hgab (left_mem_segment ℝ g d)
  have hfo : inner ℝ (o - a) n < 0 := by
    rw [hf o, sub_self, inner_zero_left]
    have : 0 < ‖n‖ ^ 2 := by have := norm_pos_iff.2 hn0; positivity
    linarith
  exact same_side hab hn0 hnb hfo hfg

end Ha

/-! ### Proofs -/

theorem c01_true : c01 := fun a b g d h1 h2 h3 h4 => BookII.Prop05_true a b g d h1 h2 h3 h4

theorem c02_true : c02 := by
  intro a b g d h1 h2 h3
  have := BookII.Prop06_true a b g d h1 h2 h3
  rwa [dist_comm b d] at this

theorem c03_true : c03 := by
  intro a b g h1
  have := BookII.Prop07_true a b g h1
  rw [dist_comm g b] at this
  linarith

theorem c04_true : c04 := by
  intro a b g d h1 h2 h3
  have := BookII.Prop08_true a b g h1
  have hs := h2.wbtw.dist_add_dist
  rw [← hs, h3, dist_comm b g]
  linarith

theorem c05_true : c05 := fun a b g d h1 h2 h3 h4 => BookII.Prop09_true a b g d h1 h2 h3 h4

theorem c06_true : c06 := by
  intro a b g d h1 h2 h3
  have := BookII.Prop10_true a b g d h1 h2 h3
  rwa [dist_comm b d] at this

theorem c07_true : c07 := by
  intro a b hab
  obtain ⟨H, hc, hs, heq⟩ := BookII.Prop11_true b a hab.symm
  refine ⟨H, by rwa [Set.pair_comm], hs.symm, ?_⟩
  rw [dist_comm a b, dist_comm a H]
  exact heq

theorem c08_true : c08 := by
  intro a b g _ h
  have hc := law_cos b a g
  by_contra hn
  push Not at hn
  have hcos : 0 ≤ Real.cos (∠ b a g) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [angle_nonneg b a g, Real.pi_pos]) hn
  have : 0 ≤ dist b a * dist g a * Real.cos (∠ b a g) := by positivity
  rw [dist_comm g a] at hc this
  nlinarith

theorem c09_true : c09 := by
  intro a b g _ h
  have hc := law_cos b a g
  by_contra hn
  push Not at hn
  have hcos : Real.cos (∠ b a g) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hn (by linarith [angle_le_pi b a g, Real.pi_pos])
  have : dist b a * dist g a * Real.cos (∠ b a g) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos
  rw [dist_comm g a] at hc this
  nlinarith

theorem c10_true : c10 := by
  intro c₁ c₂ r₁ r₂ _ _
  refine ⟨fun p₁ q₁ p₂ q₂ hp₁ hq₁ hw₁ hp₂ hq₂ hw₂ heq => ?_, fun h => ?_⟩
  · have e1 := hw₁.dist_add_dist
    have e2 := hw₂.dist_add_dist
    rw [hp₁, dist_comm c₁ q₁, hq₁] at e1
    rw [hp₂, dist_comm c₂ q₂, hq₂] at e2
    linarith
  · subst h
    refine ⟨IsometryEquiv.addRight (c₂ - c₁), ?_⟩
    rw [IsometryEquiv.image_sphere]
    congr 1
    simp

theorem c12_true : c12 := by
  intro d r _ b g e a z h t _ _ _ _ _ ha hz _ _ hperp1 ht hperp2 hW hlt
  have hxy : dist a d = dist z d := by rw [ha, hz]
  exact Ha.core hW hperp1 ht hperp2 hxy hlt

theorem c13_true : c13 := by
  intro z r _ b g d a e a' e' h t _ _ _ _ ha he ha' he' hsa hse _ hh hperp1 ht hperp2 hlt
  have hW := Ha.foot_wbtw ha ha' hsa hh hperp1
  have hxy : dist a z = dist e z := by rw [ha, he]
  exact Ha.core hW hperp1 ht hperp2 (hxy) hlt

theorem c14_true : c14 := by
  intro t r hr b g d e a z h k l _ _ _ _ he ha hz hh hsa hsz _ hk hperp1 hl hperp2 hlt
  have hW := Ha.foot_wbtw ha he hsa hk hperp1
  have hxy : dist a t = dist h t := by rw [ha, hh]
  have hlt2 : dist d h < dist d a :=
    Ha.core hW hperp1 hl hperp2 hxy hlt
  have hcos : Cospherical ({e, a, z, h} : Set Pt) := ⟨t, r, by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption⟩
  have hpow := mul_dist_eq_mul_dist_of_cospherical_of_angle_eq_zero hcos hsa.ne_right hsz.ne_right
    hsa.angle₂₁₃_eq_zero hsz.angle₂₁₃_eq_zero
  have hzd : 0 < dist z d := dist_pos.2 hsz.ne_left
  have had : 0 < dist d a := dist_pos.2 hsa.left_ne_right
  rw [dist_comm e d, dist_comm a d, dist_comm z d, dist_comm h d] at hpow
  rw [dist_comm z d] at hzd
  by_contra hn
  push Not at hn
  nlinarith

theorem c15_true : c15 := by
  rintro c₁ c₂ r₁ r₂ - - - ⟨w, hw1, hw2⟩ - ⟨x, y, z, hxy, hyz, hxz, hx1, hy1, hz1, hx2, hy2, hz2⟩
  obtain ⟨h1, h2⟩ := Ha.circ_eq hxy hyz hxz hx1 hy1 hz1 hx2 hy2 hz2
  rw [← h1, hw1, h2] at hw2
  exact lt_irrefl _ hw2

theorem c16_true : c16 := by
  rintro z r₁ h r₂ hr₁ hr₂ ⟨-, hdisj⟩ g hg1 hg2
  have hge := Ha.touchOut_ge hr₁ hr₂ hdisj
  have htri : dist z h ≤ dist z g + dist g h := dist_triangle _ _ _
  have hW : Wbtw ℝ z g h := by
    apply dist_add_dist_eq_iff.1
    rw [dist_comm z g] at htri ⊢
    linarith
  exact hW.mem_affineSpan

theorem c17_true : c17 := by
  rintro e r - u v - ⟨x, y, w, hxy, hyw, hxw, hx, hy, hw, hxe, hye, hwe⟩
  have hcos : Cospherical ({x, y, w} : Set Pt) := ⟨e, r, by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption⟩
  have hind := hcos.affineIndependent_of_ne hxy hxw hyw
  rw [affineIndependent_iff_not_collinear_set] at hind
  exact hind (collinear_triple_of_mem_affineSpan_pair hx hy hw)

private lemma c18_centre {c₁ c₂ : Pt} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂) (hin : Ha.TouchIn c₁ r₁ c₂ r₂) :
    dist c₂ c₁ < r₁ := by
  obtain ⟨hne, ⟨p, hp1, hp2⟩, hin⟩ := hin
  have hc : c₁ ≠ c₂ := by
    rintro rfl
    rcases hne with h | h
    · exact h rfl
    · exact h (hp1.symm.trans hp2)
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
  rw [dist_comm]
  linarith

theorem c18_true : c18 := by
  intro c₁ r₁ c₂ r₂ hr₁ hr₂ hin
  refine ⟨fun p q hp1 hp2 hq1 hq2 => ?_, c18_centre hr₂ hin⟩
  have hc : c₁ ≠ c₂ := by
    rintro rfl
    rcases hin.1 with h | h
    · exact h rfl
    · exact h (hp1.symm.trans hp2)
  have hwp := Ha.touchIn_wbtw hr₂ hin p hp1 hp2
  have hwq := Ha.touchIn_wbtw hr₂ hin q hq1 hq2
  have hpc : c₁ ≠ p := fun h => by rw [← h, dist_self] at hp1; linarith
  have hqc : c₁ ≠ q := fun h => by rw [← h, dist_self] at hq1; linarith
  have e1 := Ha.wbtw_eq_lineMap hwp hpc
  have e2 := Ha.wbtw_eq_lineMap hwq hqc
  rw [dist_comm c₁ p, hp1] at e1
  rw [dist_comm c₁ q, hq1] at e2
  have hne : dist c₁ c₂ / r₁ ≠ 0 := div_ne_zero (dist_ne_zero.2 hc) hr₁.ne'
  exact Ha.lineMap_inj hne (e1.symm.trans e2)

theorem c19_true : c19 := by
  intro o r hr a b g d ha hb hg hd hab hgd heq hdisj
  refine ⟨Ha.side_g hr ha hb hg hd hab hgd heq hdisj,
    Ha.side_g hr ha hb hd hg hab hgd.symm (by rw [heq, dist_comm]) (by rwa [segment_symm ℝ d g]),
    Ha.side_g hr hg hd ha hb hgd hab heq.symm hdisj.symm,
    Ha.side_g hr hg hd hb ha hgd hab.symm (by rw [← heq, dist_comm])
      (by rw [segment_symm ℝ b a]; exact hdisj.symm)⟩

theorem c21_true : c21 := by
  intro o r hr a b d ha hb hd hbd hab
  set e := midpoint ℝ b d
  have hdb : d - b ≠ 0 := sub_ne_zero.2 hbd.symm
  -- `a`, `o`, `e` are all equidistant from `b` and `d`
  have key : ∀ x : Pt, dist x b = dist x d → inner ℝ (x - e) (d - b) = 0 := by
    intro x hx
    have h2 : ‖x - b‖ ^ 2 = ‖x - d‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hx]
    have he : e = (2⁻¹ : ℝ) • (b + d) := by
      simp only [e, midpoint_eq_smul_add, invOf_eq_inv]
    rw [he, Ha.inner_coord]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Ha.inner_coord, Ha.inner_coord] at h2
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h2 ⊢
    linear_combination (1 / 2 : ℝ) * h2
  have hoa : inner ℝ (o - e) (d - b) = 0 := key o (by rw [dist_comm o b, dist_comm o d, hb, hd])
  have haa : inner ℝ (a - e) (d - b) = 0 := key a (by simpa [dist_comm] using hab)
  -- `⟪e - a, o - a⟫ > 0`
  have hpos : 0 < inner ℝ (e - a) (o - a) := by
    have hb' : inner ℝ (b - a) (o - a) = ‖b - a‖ ^ 2 / 2 := by
      have h1 : ‖b - o‖ ^ 2 = ‖a - o‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hb, ha]
      rw [show b - o = (b - a) - (o - a) by abel, norm_sub_sq_real, show a - o = -(o - a) by abel,
        norm_neg] at h1
      linarith
    have hd' : inner ℝ (d - a) (o - a) = ‖d - a‖ ^ 2 / 2 := by
      have h1 : ‖d - o‖ ^ 2 = ‖a - o‖ ^ 2 := by rw [← dist_eq_norm, ← dist_eq_norm, hd, ha]
      rw [show d - o = (d - a) - (o - a) by abel, norm_sub_sq_real, show a - o = -(o - a) by abel,
        norm_neg] at h1
      linarith
    have hea : e - a = (2⁻¹ : ℝ) • ((b - a) + (d - a)) := by
      simp only [e, midpoint_eq_smul_add, invOf_eq_inv]
      module
    have hba : 0 < ‖b - a‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      rintro rfl
      rw [dist_self] at hab
      exact hbd (dist_eq_zero.1 hab.symm)
    rw [hea, real_inner_smul_left, inner_add_left, hb', hd']
    have : 0 ≤ ‖d - a‖ ^ 2 := by positivity
    nlinarith
  have hea : e - a ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  -- `a - e` and `o - e` are parallel
  have hae : a - e ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.2 hea
  obtain ⟨k, hk⟩ := Ha.perp2 hdb hae hoa haa
  have hoa' : o - a = (1 - k) • (e - a) := by
    rw [show o - a = (o - e) + (e - a) by abel, hk]
    module
  refine ⟨1 - k, ?_, by rw [← hoa']; abel⟩
  rw [hoa', real_inner_smul_right] at hpos
  have : 0 < inner ℝ (e - a) (e - a) := real_inner_self_pos.2 hea
  by_contra hk1
  push Not at hk1
  nlinarith

/-- The two points of contact from an outside point `p`: the meets of the circle with the circle on `op` as
diameter (centre the midpoint `m` of `op`, through `o`). -/
private lemma c22_pts {o p : Pt} {r : ℝ} (hr : 0 < r) (hp : r < dist p o) :
    ∃ t₁ t₂ : Pt, t₁ ≠ t₂ ∧ dist t₁ o = r ∧ dist t₂ o = r ∧
      dist t₁ (midpoint ℝ o p) = dist o (midpoint ℝ o p) ∧ dist t₂ (midpoint ℝ o p) = dist o (midpoint ℝ o p) := by
  have hD := OldestOpen.Euclid.BookI.Prop47to48Aux.dist_sq_coord p o
  set u₀ := p 0 - o 0
  set u₁ := p 1 - o 1
  set D := u₀ ^ 2 + u₁ ^ 2 with hDdef
  have hDr : r ^ 2 < D := by rw [← hD]; nlinarith
  have hD0 : 0 < D := by nlinarith
  set a := r ^ 2 / D
  set k := r * √(D - r ^ 2) / D
  have hsq : (√(D - r ^ 2)) ^ 2 = D - r ^ 2 := Real.sq_sqrt (by linarith)
  have hk : k ^ 2 * D ^ 2 = r ^ 2 * (D - r ^ 2) := by
    simp only [k, div_pow, mul_pow, hsq]; field_simp
  have ha : a * D = r ^ 2 := by simp only [a]; field_simp
  have hk0 : k ≠ 0 := by
    have : 0 < √(D - r ^ 2) := Real.sqrt_pos.2 (by linarith)
    positivity
  have hm0 : (midpoint ℝ o p) 0 = (o 0 + p 0) / 2 := by
    rw [midpoint_eq_smul_add]; simp; ring
  have hm1 : (midpoint ℝ o p) 1 = (o 1 + p 1) / 2 := by
    rw [midpoint_eq_smul_add]; simp; ring
  have hd : ∀ x y z w : Pt, dist x y ^ 2 = dist z w ^ 2 → dist x y = dist z w := fun x y z w h =>
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h
  let t₁ : Pt := WithLp.toLp 2 ![o 0 + a * u₀ - k * u₁, o 1 + a * u₁ + k * u₀]
  let t₂ : Pt := WithLp.toLp 2 ![o 0 + a * u₀ + k * u₁, o 1 + a * u₁ - k * u₀]
  have e10 : t₁ 0 = o 0 + a * u₀ - k * u₁ := rfl
  have e11 : t₁ 1 = o 1 + a * u₁ + k * u₀ := rfl
  have e20 : t₂ 0 = o 0 + a * u₀ + k * u₁ := rfl
  have e21 : t₂ 1 = o 1 + a * u₁ - k * u₀ := rfl
  have key : (a ^ 2 + k ^ 2) * D = r ^ 2 := by
    have h : ((a ^ 2 + k ^ 2) * D - r ^ 2) * D = 0 := by linear_combination (a * D + r ^ 2) * ha + hk
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hD0.ne'
  have hp0 : p 0 = o 0 + u₀ := by simp [u₀]
  have hp1 : p 1 = o 1 + u₁ := by simp [u₁]
  refine ⟨t₁, t₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun x : Pt => x 0) h
    have h1 := congrArg (fun x : Pt => x 1) h
    simp only [e10, e20, e11, e21] at h0 h1
    have hu₁ : u₁ = 0 := (mul_eq_zero.1 (show k * u₁ = 0 by linarith)).resolve_left hk0
    have hu₀ : u₀ = 0 := (mul_eq_zero.1 (show k * u₀ = 0 by linarith)).resolve_left hk0
    rw [hDdef, hu₀, hu₁] at hD0
    norm_num at hD0
  · refine (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 ?_
    rw [OldestOpen.Euclid.BookI.Prop47to48Aux.dist_sq_coord, e10, e11]
    linear_combination key - (a ^ 2 + k ^ 2) * hDdef
  · refine (pow_left_inj₀ dist_nonneg hr.le two_ne_zero).1 ?_
    rw [OldestOpen.Euclid.BookI.Prop47to48Aux.dist_sq_coord, e20, e21]
    linear_combination key - (a ^ 2 + k ^ 2) * hDdef
  · apply hd _ _ _ _
    rw [OldestOpen.Euclid.BookI.Prop47to48Aux.dist_sq_coord, OldestOpen.Euclid.BookI.Prop47to48Aux.dist_sq_coord, e10, e11, hm0, hm1, hp0, hp1]
    linear_combination key - ha - (a ^ 2 + k ^ 2 - a) * hDdef
  · apply hd _ _ _ _
    rw [OldestOpen.Euclid.BookI.Prop47to48Aux.dist_sq_coord, OldestOpen.Euclid.BookI.Prop47to48Aux.dist_sq_coord, e20, e21, hm0, hm1, hp0, hp1]
    linear_combination key - ha - (a ^ 2 + k ^ 2 - a) * hDdef

theorem c22_true : c22 := by
  intro o r hr
  refine ⟨fun p hp u v _ hpl ht => ?_, fun t q ht _ hperp => Ha.touch_perp ht hperp, ?_, ?_⟩
  · exact absurd (ht.2 p hpl) (not_le.2 hp)
  · intro c p hc hp
    obtain ⟨t₁, t₂, hne, h1, h2, hm1, hm2⟩ := c22_pts hr hp
    have hpo : p ≠ o := fun h => by rw [h, dist_self] at hp; linarith
    have hS : ∀ x ∈ ({o, c, p} : Set Pt), Constructible {o, c, p} x := fun x hx => .base hx
    have hmc : Constructible {o, c, p} (midpoint ℝ o p) :=
      OldestOpen.Euclid.BookI.Prop09to12Aux.constructible_midpoint (hS o (by simp)) (hS p (by simp)) hpo.symm
    have hom : o ≠ midpoint ℝ o p := by
      intro h
      apply hpo
      have := congrArg (fun x => (2 : ℝ) • x) h
      rw [midpoint_eq_smul_add] at h
      have h' : (2 : ℝ) • o = o + p := by
        conv_lhs => rw [h]
        rw [smul_smul]; norm_num
      rw [two_smul] at h'
      exact (add_left_cancel h').symm
    have hcon : ∀ t, dist t o = r → dist t (midpoint ℝ o p) = dist o (midpoint ℝ o p) →
        Constructible {o, c, p} t := fun t ht htm =>
      .circleCircle (hS o (by simp)) (hS c (by simp)) hmc (hS o (by simp)) hom (by rw [ht, hc]) htm
    have htouch : ∀ t, dist t o = r → dist t (midpoint ℝ o p) = dist o (midpoint ℝ o p) →
        Ha.TouchLine o r line[ℝ, p, t] := by
      intro t ht htm
      rw [Set.pair_comm]
      apply Ha.touch_perp ht
      have hpm : p - midpoint ℝ o p = midpoint ℝ o p - o := by
        have h1 := right_vsub_midpoint (R := ℝ) o p
        have h2 := midpoint_vsub_left (R := ℝ) o p
        simp only [vsub_eq_sub] at h1 h2
        rw [h1, h2]
      have e : p - t = (midpoint ℝ o p - t) + (midpoint ℝ o p - o) := by rw [← hpm]; abel
      have e' : o - t = (midpoint ℝ o p - t) - (midpoint ℝ o p - o) := by abel
      rw [e, e', real_inner_add_sub_eq_zero_iff, ← dist_eq_norm, ← dist_eq_norm, dist_comm _ t, dist_comm _ o]
      exact htm
    exact ⟨t₁, t₂, hne, hcon t₁ h1 hm1, hcon t₂ h2 hm2, h1, h2, htouch t₁ h1 hm1, htouch t₂ h2 hm2⟩
  · intro p hp t₁ t₂ h1 h2 ht1 ht2
    have hsq : ∀ t : Pt, dist t o = r → Ha.TouchLine o r line[ℝ, p, t] →
        dist p o ^ 2 = dist p t ^ 2 + r ^ 2 := by
      intro t htr htl
      have hperp := Ha.perp_of_touch hr htl (right_mem_affineSpan_pair ℝ p t) htr
        (left_mem_affineSpan_pair ℝ p t)
      rw [dist_eq_norm, dist_eq_norm, ← htr, dist_eq_norm, show p - o = (p - t) - (o - t) by abel,
        norm_sub_sq_real, hperp, norm_sub_rev o t]
      ring
    have e1 := hsq t₁ h1 ht1
    have e2 := hsq t₂ h2 ht2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by linarith)

theorem c23_true : c23 := by
  intro d r hr a b g e ha hb hg he hgb
  have hgd : g ≠ d := fun h => by rw [h, dist_self] at hg; linarith
  refine ⟨fun hs hag => ?_, fun heg heb hx => ?_⟩
  · have hab : a ≠ b := hs.left_ne_right
    have haL : a ∉ line[ℝ, g, b] := Ha.notMem_line hg hb ha hgb (Ne.symm hag) (fun h => hab h.symm)
    obtain ⟨⟨t, ⟨ht0, _⟩, hdt⟩, hne, _⟩ := hs.symm
    have ht : 0 < t := by
      rcases lt_or_eq_of_le ht0 with h | h
      · exact h
      · rw [← h, AffineMap.lineMap_apply_zero] at hdt; exact absurd hdt.symm hne
    have hss : line[ℝ, g, b].SSameSide d a := by
      rw [← hdt]; exact AffineSubspace.sSameSide_lineMap_left (right_mem_affineSpan_pair ℝ g b) haL ht
    exact Ha.center_double hg hb ha hss.symm
  · obtain ⟨x, hgx, hex⟩ := hx
    have heL : e ∉ line[ℝ, b, g] := Ha.notMem_line hb hg he hgb.symm heb.symm heg.symm
    obtain ⟨⟨t, ⟨ht0, _⟩, hxt⟩, hne, _⟩ := hex.symm
    have ht : 0 < t := by
      rcases lt_or_eq_of_le ht0 with h | h
      · exact h
      · rw [← h, AffineMap.lineMap_apply_zero] at hxt; exact absurd hxt.symm hne
    have hxe : line[ℝ, b, g].SSameSide x e := by
      rw [← hxt]; exact AffineSubspace.sSameSide_lineMap_left (left_mem_affineSpan_pair ℝ b g) heL ht
    obtain ⟨⟨t', ⟨ht0', _⟩, hxt'⟩, hne', _⟩ := hgx
    have ht' : 0 < t' := by
      rcases lt_or_eq_of_le ht0' with h | h
      · exact h
      · rw [← h, AffineMap.lineMap_apply_zero] at hxt'; exact absurd hxt'.symm hne'
    have hdL : d ∉ line[ℝ, b, g] := by
      intro hd
      apply hxe.2.1
      rw [← hxt']
      exact AffineMap.lineMap_mem _ (right_mem_affineSpan_pair ℝ b g) hd
    have hxd : line[ℝ, b, g].SSameSide x d := by
      rw [← hxt']; exact AffineSubspace.sSameSide_lineMap_left (right_mem_affineSpan_pair ℝ b g) hdL ht'
    exact Ha.center_double hb hg he (hxe.symm.trans hxd)

theorem c24_true : c24 := by
  intro e r hr g b hg hb hgb _
  exact ⟨fun p hp hs => Ha.center_double hg hb hp hs,
    fun p hp hs => Ha.center_double_opp hr hg hb hp hgb hs⟩

theorem c25_true : c25 := by
  intro c r _ a b p q ha hb hp hq hab hside
  let s : Sphere Pt := ⟨c, r⟩
  have hsa : a ∈ s := by simpa [s, mem_sphere] using ha
  have hsb : b ∈ s := by simpa [s, mem_sphere] using hb
  have hsp : p ∈ s := by simpa [s, mem_sphere] using hp
  have hsq : q ∈ s := by simpa [s, mem_sphere] using hq
  obtain ⟨hpa, hpb⟩ := Ha.ne_of_side hside.2.1
  obtain ⟨hqa, hqb⟩ := Ha.ne_of_side hside.2.2
  have h2 := Sphere.two_zsmul_oangle_eq hsa hsp hsq hsb hpa hpb hqa hqb
  have hsign : (∡ a q b).sign = (∡ a p b).sign :=
    hside.oangle_sign_eq (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have hne := Ha.sign_ne_zero_of_notMem hab hside.2.1
  have heq := (Real.Angle.two_zsmul_eq_iff_eq hne hsign.symm).1 h2
  rw [angle_eq_abs_oangle_toReal hpa.symm hpb.symm, angle_eq_abs_oangle_toReal hqa.symm hqb.symm, heq]

end OldestOpen.Listed.r4u06
