import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r4u06, half b: Hero (in an-Nayrizi's commentary on Euclid) and Menelaus, *Sphaerica* I.1–I.12

Conventions (beyond the shared ones in `OldestOpen.Euclid.Basic`):

Plane (Hero):
- A circle is its centre `O` and radius `r > 0`. A quadrilateral inscribed in a circle has its vertices on the circle
  in cyclic order: each diagonal separates the other two vertices.
- In Hero's completion of a segment (c27) the segment is the closed part of the disc cut off by its chord `AG` on the
  side of the arc point `B`; its size is its area, compared with half the disc.
- A rectilinear figure with equal sides and equal angles is `P : ZMod n → Pt`, `n ≥ 3`, sides `P i P (i+1)`,
  convex (every other vertex strictly on the same side of each side's line), with `P 0 ≠ P 1`.

Numbers (Hero on Elements VII–VIII): numbers are positive naturals. "Proportional" `a : b = b : c` is equality of
rational ratios. A plane number is a product `p * q` of two numbers (its sides), a solid number a product of three;
similar plane (solid) numbers have their corresponding sides proportional (VII def. 21). A square (cube) number is
`m ^ 2` (`m ^ 3`). Units are allowed as sides (R8: without them the addition after VIII.25 would fail for `2 : 2`).

Sphere (Menelaus): the sphere is the unit sphere of `E3 = ℝ³` about the origin.
- Great circles are its sections by planes through the centre; the great-circle arc between `P`, `Q` (less than a
  semicircle) has measure `Hb.arc P Q`, the angle `∠POQ` at the centre.
- The spherical angle at `A` contained by the great arcs `AB`, `AC` is `Hb.sang A B C`, the angle between their
  tangents at `A` (equivalently the dihedral angle of their planes).
- A spherical triangle (Menelaus' definition: a figure contained by three great-circle arcs, each less than a
  semicircle) is `Hb.Tri A B C`: three unit vectors not on one great circle (linearly independent).
- Producing the side `AC` beyond `C` runs towards the antipode `-A` of `A`; so the exterior angle at `C` is
  `Hb.sang C B (-A)`.
- A point inside triangle `ABC` is a unit vector which is a positive combination of `A`, `B`, `C`.
- Arcs described about two vertices as poles at the same distance (I.1 corollary) are compared by their chords
  (equal arcs of equal circles have equal chords and conversely).
- No straightedge-and-compass notion is set up on the sphere: Menelaus' construction (I.1) asserts existence.
-/

namespace OldestOpen.Listed.r4u06

open EuclideanGeometry OldestOpen.Euclid
open scoped Real

namespace Hb

/-- Euclidean 3-space; the sphere is its unit sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The great-circle arc from `P` to `Q` (measured by the angle at the centre). -/
noncomputable def arc (P Q : E3) : ℝ := InnerProductGeometry.angle P Q

/-- The spherical angle at `A` contained by the great arcs `AB` and `AC`. -/
noncomputable def sang (A B C : E3) : ℝ :=
  InnerProductGeometry.angle (B - inner ℝ A B • A) (C - inner ℝ A C • A)

/-- A spherical triangle `ABC`. -/
def Tri (A B C : E3) : Prop := ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖C‖ = 1 ∧ LinearIndependent ℝ ![A, B, C]

/-- `D` is a point of the sphere strictly inside the triangle `ABC`. -/
def Inside (A B C D : E3) : Prop :=
  ‖D‖ = 1 ∧ ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ D = α • A + β • B + γ • C

/-- A convex rectilinear figure with equal sides and equal angles. -/
def Regular (n : ℕ) (P : ZMod n → Pt) : Prop :=
  P 0 ≠ P 1 ∧
  (∀ i j : ZMod n, j ≠ i → j ≠ i + 1 → line[ℝ, P i, P (i + 1)].SSameSide (P j) (P (i + 2))) ∧
  (∀ i : ZMod n, dist (P i) (P (i + 1)) = dist (P 0) (P 1)) ∧
  (∀ i : ZMod n, ∠ (P (i - 1)) (P i) (P (i + 1)) = ∠ (P (-1)) (P 0) (P 1))

end Hb

/-! ### Hero, in an-Nayrizi's commentary -/

/-- `hero-commentary-on-euclid-n-iii-21` (Curtze p. 133): "And since this is now manifest, the figure which follows
is proved by it ... therefore the two angles `big`, `bag` together are equal to two right angles. Therefore any two
opposite angles of figures having four sides which are in any circle are equal to two right angles." -/
def c26 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∀ a b c d : Pt,
    dist a O = r → dist b O = r → dist c O = r → dist d O = r → a ≠ c → b ≠ d →
    line[ℝ, b, d].SOppSide a c → line[ℝ, a, c].SOppSide b d →
    ∠ d a b + ∠ b c d = π ∧ ∠ a b c + ∠ c d a = π

/-- `hero-commentary-on-euclid-n-iii-24` (Curtze p. 135–137): "When a segment of a circle is given and I wish to show
how the circle of which it is a segment is completed, let the given segment be that on which are `a, b, g`; I divide
the arc `abg` in two halves at `b`, draw from `b` to the chord `ag` the perpendicular `bd`, and construct at the point
`g` of the line `bg` an angle equal to the angle `gbd`. If the angle made falls on the line `gda`, the centre of the
circle is at `d` and the segment is a semicircle; if it falls outside the segment, as the angle `bge`, the centre falls
outside the segment, as the point `e`, and the segment is less than a semicircle; if it falls inside, as `bgz`, the
centre falls inside at `z`, and the segment is greater than a semicircle." The completion is a construction: the
centre is constructible from the three points `a, b, g` of the segment (R6). With `b` the midpoint of the arc, a point
`E` of the line `bd` making the angle `BGE` equal to `GBD` is the centre; the centre is at `d`, outside the segment
(beyond the chord from `b`) or inside it as the segment (the closed region cut off on `b`'s side, measured by its
area, R11) equals, falls short of or exceeds half the disc. -/
def c27 : Prop :=
  ∀ (O A B G : Pt) (r : ℝ), 0 < r → dist A O = r → dist B O = r → dist G O = r →
    A ≠ G → B ≠ A → B ≠ G →
    Constructible {A, B, G} O ∧
    (dist B A = dist B G →
      (∀ E : Pt, E ∈ line[ℝ, B, midpoint ℝ A G] → ∠ B G E = ∠ G B (midpoint ℝ A G) → E = O) ∧
      (O = midpoint ℝ A G ↔
        area {x | dist x O ≤ r ∧ (x ∈ line[ℝ, A, G] ∨ (line[ℝ, A, G]).SSameSide x B)} = π * r ^ 2 / 2) ∧
      ((line[ℝ, A, G]).SOppSide O B ↔
        area {x | dist x O ≤ r ∧ (x ∈ line[ℝ, A, G] ∨ (line[ℝ, A, G]).SSameSide x B)} < π * r ^ 2 / 2) ∧
      ((line[ℝ, A, G]).SSameSide O B ↔
        area {x | dist x O ≤ r ∧ (x ∈ line[ℝ, A, G] ∨ (line[ℝ, A, G]).SSameSide x B)} > π * r ^ 2 / 2))

/-- `hero-commentary-on-euclid-n-iv-2` (Curtze p. 140–141): "If we make at the point `a` of the line `ht` an angle
equal to the angle `dze`, and the line completing the angle covers the line `ab`, ... the two angles `hab`, `tab`
are equal to the two angles `dez`, `dze` ... and two angles of a triangle are equal to two right angles, which is
impossible ... If the line ... falls outside the line `ab`, the two angles `hab`, `tag` are greater than two right
angles, ... more impossible." With `hat` a straight line and `∠hab = ∠dez`, the angle at `a` equal to `dze` on the
side of `t` is less than the angle `tab`, so its arm falls strictly inside the angle `tab`. -/
def c28 : Prop :=
  ∀ H A T B D E Z : Pt, Sbtw ℝ H A T → B ≠ A → AffineIndependent ℝ ![D, E, Z] →
    ∠ H A B = ∠ D E Z → ∠ D Z E < ∠ T A B

/-- `hero-commentary-on-euclid-n-iv-reg` (Curtze p. 152–154): "Within every figure of equal sides and angles
contained by straight lines there is a point from which all straight lines drawn to the angles of the figure are
equal; and this point is the centre of the figure, and the centre of the circle described about it and of the circle
described within it ... all perpendiculars drawn from it to the sides of the figure are equal." -/
def c29 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ P : ZMod n → Pt, Hb.Regular n P →
    ∃ H : Pt, (∀ i : ZMod n, line[ℝ, P i, P (i + 1)].SSameSide H (P (i + 2))) ∧
      (∀ i : ZMod n, dist H (P i) = dist H (P 0)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ i : ZMod n, ∃ F : Pt, Wbtw ℝ (P i) F (P (i + 1)) ∧
        inner ℝ (H -ᵥ F) (P (i + 1) -ᵥ P i) = 0 ∧ dist H F = ρ

/-- `hero-commentary-on-euclid-n-iv-reg2` (Curtze p. 154–155): "Let the figure of equal sides and angles be that on
which are `a, b, g, d, e, z`; ... the line dividing the angle `abg` arrives at the angle `e` and divides it in two
halves, and cuts the line `zd` at the point `h`" (at right angles: "the angle `zhb` is right"). Here
`a, b, g, d, e, z = P 0, …, P 5`. -/
def c30 : Prop :=
  ∀ P : ZMod 6 → Pt, Hb.Regular 6 P →
    (∠ (P 0) (P 1) (P 4) = ∠ (P 0) (P 1) (P 2) / 2 ∧ ∠ (P 4) (P 1) (P 2) = ∠ (P 0) (P 1) (P 2) / 2) ∧
    (∠ (P 3) (P 4) (P 1) = ∠ (P 3) (P 4) (P 5) / 2 ∧ ∠ (P 1) (P 4) (P 5) = ∠ (P 3) (P 4) (P 5) / 2) ∧
    ∃ T : Pt, T ∈ line[ℝ, P 1, P 4] ∧ Sbtw ℝ (P 5) T (P 3) ∧ ∠ (P 1) T (P 5) = π / 2

/-- `hero-commentary-on-euclid-n-vii-2cor` (Curtze p. 191): "And from this it is manifest that, when a number
measures two numbers, it will measure their whole, namely both numbers together; and also that, when a number
measures a number, a part of which it measures, it will measure its remainder." -/
def c31 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    (a ∣ b → a ∣ c → a ∣ b + c) ∧ (a ∣ b → a ∣ c → c < b → a ∣ b - c)

/-- `hero-commentary-on-euclid-n-vii-3` (Curtze p. 191): "One must not think it possible to find the common number
for three numbers not prime only, but for however many numbers are proposed. For it has been proved that every
number measuring other numbers measures the greatest common measure of them. When we do as Euclid did, we shall find
for the given numbers, however many they are, the greatest common measure." -/
def c32 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ a : Fin n → ℕ, (∀ i, 0 < a i) → (∃ d, 1 < d ∧ ∀ i, d ∣ a i) →
    ∃ g : ℕ, 0 < g ∧ (∀ i, g ∣ a i) ∧ ∀ d : ℕ, (∀ i, d ∣ a i) → d ∣ g ∧ d ≤ g

/-- `hero-commentary-on-euclid-n-vii-19` (Curtze p. 191–192): "If three numbers are proportional, the product of the
first into the third is equal to the product of the second into itself. And likewise, when the product of the first
into the third is equal to the product of the second into itself, the numbers are proportional." -/
def c33 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ((a : ℚ) / b = b / c ↔ a * c = b * b)

/-- `hero-commentary-on-euclid-n-viii-25a` (Curtze p. 194–195): "When there are two numbers, the ratio of one of which
to the other is as the ratio of a square number to a square number, they will be similar plane numbers." -/
def c34 : Prop :=
  ∀ a b m n : ℕ, 0 < a → 0 < b → 0 < m → 0 < n → (a : ℚ) / b = (m ^ 2 : ℚ) / (n ^ 2) →
    ∃ p q r s : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ a = p * q ∧ b = r * s ∧ (p : ℚ) / r = q / s

/-- `hero-commentary-on-euclid-n-viii-25b` (Curtze p. 194–195): "When there are two numbers, the ratio of one of which
to the other is as the ratio of a cube to a cube, they are similar solid numbers." -/
def c35 : Prop :=
  ∀ a b m n : ℕ, 0 < a → 0 < b → 0 < m → 0 < n → (a : ℚ) / b = (m ^ 3 : ℚ) / (n ^ 3) →
    ∃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ, 0 < p₁ ∧ 0 < p₂ ∧ 0 < p₃ ∧ 0 < q₁ ∧ 0 < q₂ ∧ 0 < q₃ ∧
      a = p₁ * p₂ * p₃ ∧ b = q₁ * q₂ * q₃ ∧ (p₁ : ℚ) / q₁ = p₂ / q₂ ∧ (p₂ : ℚ) / q₂ = p₃ / q₃

/-! ### Menelaus, *Sphaerica* I -/

/-- `menelaus-sphaerica-i-1` (I.1): "At a given point on an arc of a given great circle on the surface of the sphere,
to make an angle equal to a given angle contained by two arcs of great circles on that surface." The point `B`, the
arc `BA`, the given angle `GDE` (at `D`); the angle `ABZ` is made. -/
def c36 : Prop :=
  ∀ A B D G E : Hb.E3, ‖A‖ = 1 → ‖B‖ = 1 → LinearIndependent ℝ ![A, B] → Hb.Tri D G E →
    ∃ Z : Hb.E3, Hb.Tri B A Z ∧ Hb.sang B A Z = Hb.sang D G E

/-- `menelaus-sphaerica-i-1-cor` (I.1, corollary): "Hence it is manifest that if at two points any two angles are
set, contained by two great circles on the sphere, and two equal arcs described at any given distance subtend them,
those angles will be equal; and conversely, if the angles are equal, the arcs too will be equal." -/
def c37 : Prop :=
  ∀ (P X Y P' X' Y' : Hb.E3) (ρ : ℝ), Hb.Tri P X Y → Hb.Tri P' X' Y' → 0 < ρ → ρ < π →
    Hb.arc P X = ρ → Hb.arc P Y = ρ → Hb.arc P' X' = ρ → Hb.arc P' Y' = ρ →
    (Hb.sang P X Y = Hb.sang P' X' Y' ↔ dist X Y = dist X' Y')

/-- `menelaus-sphaerica-i-2` (I.2): "In every spherical triangle having two equal legs, the two angles at the third
side will be equal." (`AB = BC`; the angles `BAC`, `ACB`.) -/
def c38 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C → Hb.arc A B = Hb.arc B C → Hb.sang A B C = Hb.sang C A B

/-- `menelaus-sphaerica-i-3` (I.3): "If two angles of a spherical triangle are equal, the legs opposite the equal
angles will also be equal." (Angle `A` = angle `C`; arc `AB` = arc `CB`.) -/
def c39 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C → Hb.sang A B C = Hb.sang C A B → Hb.arc A B = Hb.arc C B

/-- `menelaus-sphaerica-i-4` (I.4): "If in two spherical triangles an angle of the one is equal to an angle of the
other, and the arcs which contain the equal angles are equal, each to each, the two remaining arcs will be equal."
(Triangles `ABC`, `DEZ`, angle `B` = angle `E`.) -/
def c40 : Prop :=
  ∀ A B C D E Z : Hb.E3, Hb.Tri A B C → Hb.Tri D E Z → Hb.sang B A C = Hb.sang E D Z →
    Hb.arc B A = Hb.arc E D → Hb.arc B C = Hb.arc E Z → Hb.arc A C = Hb.arc D Z

/-- `menelaus-sphaerica-i-4-conv` (I.4, second part): "And if the two remaining arcs are equal, the angles contained
by the equal arcs in each triangle will be equal." -/
def c41 : Prop :=
  ∀ A B C D E Z : Hb.E3, Hb.Tri A B C → Hb.Tri D E Z →
    Hb.arc B A = Hb.arc E D → Hb.arc B C = Hb.arc E Z → Hb.arc A C = Hb.arc D Z →
    Hb.sang B A C = Hb.sang E D Z

/-- `menelaus-sphaerica-i-5` (I.5): "In any spherical triangle any two arcs taken together are greater than the
remaining one." -/
def c42 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C →
    Hb.arc A C < Hb.arc A B + Hb.arc B C ∧ Hb.arc A B < Hb.arc A C + Hb.arc B C ∧
      Hb.arc B C < Hb.arc A B + Hb.arc A C

/-- `menelaus-sphaerica-i-6` (I.6): "If from the ends of any side of a spherical triangle two arcs are drawn meeting
at some point within the triangle, those arcs taken together will be less than the two remaining sides of the
triangle." (Side `AC`, the arcs `AD`, `DC`.) -/
def c43 : Prop :=
  ∀ A B C D : Hb.E3, Hb.Tri A B C → Hb.Inside A B C D →
    Hb.arc A D + Hb.arc D C < Hb.arc A B + Hb.arc B C

/-- `menelaus-sphaerica-i-7` (I.7): "In every spherical triangle, if some angle is greater than another, the arc
which subtends the greater angle will be greater than the arc which subtends the less." (Angle `C` greater than
angle `B`; arc `AB` greater than arc `AC`.) -/
def c44 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C → Hb.sang B A C < Hb.sang C A B → Hb.arc A C < Hb.arc A B

/-- `menelaus-sphaerica-i-8` (I.8): "If two spherical triangles have two sides equal to two sides, each to each, and
the angle of the one contained by those equal sides greater than the angle of the other, the arc which subtends the
greater angle will be greater than that which subtends the less; and if the arc is greater, the angle will also be
greater." -/
def c45 : Prop :=
  ∀ A B C D E Z : Hb.E3, Hb.Tri A B C → Hb.Tri D E Z → Hb.arc A B = Hb.arc D E → Hb.arc B C = Hb.arc E Z →
    (Hb.sang E D Z < Hb.sang B A C → Hb.arc D Z < Hb.arc A C) ∧
      (Hb.arc D Z < Hb.arc A C → Hb.sang E D Z < Hb.sang B A C)

/-- `menelaus-sphaerica-i-9` (I.9): "In every spherical triangle the greater arc subtends the greater angle." (Arc
`BC` greater than arc `BA`; angle `A` greater than angle `C`.) -/
def c46 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C → Hb.arc B A < Hb.arc B C → Hb.sang C A B < Hb.sang A B C

/-- `menelaus-sphaerica-i-10` (I.10): "In every spherical triangle, if two sides taken together are equal to a
semicircle and the remaining side is produced, the exterior angle will be equal to the interior and opposite angle;
if the two sides together are less than a semicircle, the exterior angle will be greater than the interior and
opposite; and if greater, less." (Sides `AB`, `BC`; `AC` produced beyond `C`; exterior angle `BCD`; angle `A`.) -/
def c47 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C →
    (Hb.arc A B + Hb.arc B C = π → Hb.sang C B (-A) = Hb.sang A B C) ∧
    (Hb.arc A B + Hb.arc B C < π → Hb.sang A B C < Hb.sang C B (-A)) ∧
    (π < Hb.arc A B + Hb.arc B C → Hb.sang C B (-A) < Hb.sang A B C)

/-- `menelaus-sphaerica-i-10-conv` (I.10, converse): "And its converse is manifest: if in a spherical triangle, one
side being produced, the exterior angle is equal to the interior and opposite, the remaining two arcs taken together
are equal to a semicircle; if the exterior angle is greater than the interior and opposite, the remaining arcs
together are less than a semicircle; if less, the remaining sides of the triangle together are greater than a
semicircle." -/
def c48 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C →
    (Hb.sang C B (-A) = Hb.sang A B C → Hb.arc A B + Hb.arc B C = π) ∧
    (Hb.sang A B C < Hb.sang C B (-A) → Hb.arc A B + Hb.arc B C < π) ∧
    (Hb.sang C B (-A) < Hb.sang A B C → π < Hb.arc A B + Hb.arc B C)

/-- `menelaus-sphaerica-i-11` (I.11): "In every spherical triangle, one side being produced, the exterior angle will
be less than the two interior angles opposite to it taken together; and the three angles of the triangle taken
together will be greater than two right angles." (`AC` produced beyond `C`.) -/
def c49 : Prop :=
  ∀ A B C : Hb.E3, Hb.Tri A B C →
    Hb.sang C B (-A) < Hb.sang A B C + Hb.sang B A C ∧
      π < Hb.sang A B C + Hb.sang B A C + Hb.sang C A B

/-- `menelaus-sphaerica-i-12` (I.12): "If two spherical triangles have two right angles, and two other angles equal
but not right, and the two arcs subtending the right angles also equal, the two remaining angles will be equal, and
the remaining two sides in each triangle equal, each to each." (Right angles at `A`, `D`; angles `C`, `Z` equal, not
right; `BC = EZ`; then `AC = DZ`, `AB = DE`, angle `B` = angle `E`.) -/
def c50 : Prop :=
  ∀ A B C D E Z : Hb.E3, Hb.Tri A B C → Hb.Tri D E Z →
    Hb.sang A B C = π / 2 → Hb.sang D E Z = π / 2 → Hb.sang C A B = Hb.sang Z D E → Hb.sang C A B ≠ π / 2 →
    Hb.arc B C = Hb.arc E Z →
    Hb.arc A C = Hb.arc D Z ∧ Hb.arc A B = Hb.arc D E ∧ Hb.sang B A C = Hb.sang E D Z

/-! ### Helper lemmas -/

namespace Hb

open InnerProductGeometry

/-! #### Plane -/

lemma ne_of_side {a b p : Pt} (hp : p ∉ line[ℝ, a, b]) : p ≠ a ∧ p ≠ b :=
  ⟨fun h => hp (h ▸ left_mem_affineSpan_pair ℝ a b), fun h => hp (h ▸ right_mem_affineSpan_pair ℝ a b)⟩

lemma sign_ne_zero_of_notMem [Module.Oriented ℝ Pt (Fin 2)] [Fact (Module.finrank ℝ Pt = 2)] {a b p : Pt}
    (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b]) : (∡ a p b).sign ≠ 0 := by
  rw [Ne, oangle_sign_eq_zero_iff_collinear]
  intro hcol
  exact hp (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab)

lemma opp_sum {c a b p q : Pt} {r : ℝ} (ha : dist a c = r) (hb : dist b c = r)
    (hp : dist p c = r) (hq : dist q c = r) (hab : a ≠ b) (hside : line[ℝ, a, b].SOppSide p q) :
    ∠ a p b + ∠ a q b = π := by
  haveI : Fact (Module.finrank ℝ Pt = 2) := ⟨finrank_euclideanSpace_fin⟩
  haveI : Module.Oriented ℝ Pt (Fin 2) := ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩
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

lemma circ_eq {c₁ c₂ x y z : Pt} {r₁ r₂ : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx1 : dist x c₁ = r₁) (hy1 : dist y c₁ = r₁) (hz1 : dist z c₁ = r₁)
    (hx2 : dist x c₂ = r₂) (hy2 : dist y c₂ = r₂) (hz2 : dist z c₂ = r₂) : c₁ = c₂ := by
  by_cases hc : c₁ = c₂
  · exact hc
  · rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hc hxy hx1 hy1 hz1 hx2 hy2
      hz2 with h | h
    · exact absurd h.symm hxz
    · exact absurd h.symm hyz

/-! #### Sphere -/

lemma arc_comm (P Q : E3) : arc P Q = arc Q P := angle_comm P Q

lemma arc_mem (P Q : E3) : arc P Q ∈ Set.Icc 0 π := ⟨angle_nonneg _ _, angle_le_pi _ _⟩

lemma sang_mem (A B C : E3) : sang A B C ∈ Set.Icc 0 π := ⟨angle_nonneg _ _, angle_le_pi _ _⟩

lemma sang_comm (A B C : E3) : sang A B C = sang A C B := angle_comm _ _

lemma sang_ext (A B C : E3) : sang C B (-A) = π - sang C A B := by
  have e : -A - inner ℝ C (-A) • C = -(A - inner ℝ C A • C) := by
    rw [inner_neg_right, neg_smul]; abel
  rw [sang, e, angle_neg_right, sang_comm C A B, sang]

lemma inner_one {P : E3} (hP : ‖P‖ = 1) : inner ℝ P P = 1 := by
  rw [real_inner_self_eq_norm_sq, hP]; norm_num

lemma cos_arc {P Q : E3} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1) : Real.cos (arc P Q) = inner ℝ P Q := by
  rw [arc, cos_angle, hP, hQ]; simp

lemma proj_inner {A B C : E3} (hA : ‖A‖ = 1) :
    inner ℝ (B - inner ℝ A B • A) (C - inner ℝ A C • A) = inner ℝ B C - inner ℝ A B * inner ℝ A C := by
  have h1 := inner_one hA
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1,
    real_inner_comm A B]
  ring

lemma sin_arc_nonneg (P Q : E3) : 0 ≤ Real.sin (arc P Q) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (arc_mem P Q).1 (arc_mem P Q).2

lemma proj_norm {A B : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) :
    ‖B - inner ℝ A B • A‖ = Real.sin (arc A B) := by
  have h1 : ‖B - inner ℝ A B • A‖ ^ 2 = 1 - inner ℝ A B ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, proj_inner hA, inner_one hB]; ring
  have h2 : Real.sin (arc A B) ^ 2 = 1 - inner ℝ A B ^ 2 := by
    rw [Real.sin_sq, cos_arc hA hB]
  exact (pow_left_inj₀ (norm_nonneg _) (sin_arc_nonneg A B) two_ne_zero).1 (h1.trans h2.symm)

/-- The spherical law of cosines. -/
lemma law {A B C : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) :
    Real.cos (arc B C) = Real.cos (arc A B) * Real.cos (arc A C) +
      Real.sin (arc A B) * Real.sin (arc A C) * Real.cos (sang A B C) := by
  have h := cos_angle_mul_norm_mul_norm (B - inner ℝ A B • A) (C - inner ℝ A C • A)
  rw [proj_inner hA, proj_norm hA hB, proj_norm hA hC] at h
  rw [cos_arc hB hC, cos_arc hA hB, cos_arc hA hC, sang]
  linear_combination -h

lemma sinlaw {A B C : E3} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) :
    Real.sin (sang A B C) * (Real.sin (arc A B) * Real.sin (arc A C)) =
      √(1 - Real.cos (arc B C) ^ 2 - Real.cos (arc A B) ^ 2 - Real.cos (arc A C) ^ 2 +
        2 * Real.cos (arc B C) * Real.cos (arc A B) * Real.cos (arc A C)) := by
  have h := sin_angle_mul_norm_mul_norm (B - inner ℝ A B • A) (C - inner ℝ A C • A)
  rw [proj_inner hA, proj_inner hA, proj_inner hA, proj_norm hA hB, proj_norm hA hC, inner_one hB,
    inner_one hC] at h
  rw [sang, h, cos_arc hB hC, cos_arc hA hB, cos_arc hA hC]
  congr 1
  ring

lemma li3 {A B C : E3} (h : LinearIndependent ℝ ![A, B, C]) {a b c : ℝ}
    (hs : a • A + b • B + c • C = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have := Fintype.linearIndependent_iff.1 h ![a, b, c] (by simpa [Fin.sum_univ_three] using hs)
  exact ⟨by simpa using this 0, by simpa using this 1, by simpa using this 2⟩

lemma delta_pos {A B C : E3} (h : Tri A B C) :
    0 < 1 - Real.cos (arc B C) ^ 2 - Real.cos (arc A B) ^ 2 - Real.cos (arc A C) ^ 2 +
        2 * Real.cos (arc B C) * Real.cos (arc A B) * Real.cos (arc A C) := by
  obtain ⟨hA, hB, hC, hli⟩ := h
  rw [cos_arc hB hC, cos_arc hA hB, cos_arc hA hC]
  have key : 1 - inner ℝ B C ^ 2 - inner ℝ A B ^ 2 - inner ℝ A C ^ 2 +
        2 * inner ℝ B C * inner ℝ A B * inner ℝ A C =
      inner ℝ (B - inner ℝ A B • A) (B - inner ℝ A B • A) * inner ℝ (C - inner ℝ A C • A) (C - inner ℝ A C • A)
        - inner ℝ (B - inner ℝ A B • A) (C - inner ℝ A C • A) *
          inner ℝ (B - inner ℝ A B • A) (C - inner ℝ A C • A) := by
    rw [proj_inner hA, proj_inner hA, proj_inner hA, inner_one hB, inner_one hC]; ring
  rw [key]
  rcases (real_inner_mul_inner_self_le (B - inner ℝ A B • A) (C - inner ℝ A C • A)).lt_or_eq with hlt | heq
  · linarith
  · exfalso
    by_cases hu0 : B - inner ℝ A B • A = 0
    · have : (-inner ℝ A B) • A + (1 : ℝ) • B + (0 : ℝ) • C = 0 := by
        rw [← hu0]; module
      exact one_ne_zero (li3 hli this).2.1
    by_cases hv0 : C - inner ℝ A C • A = 0
    · have : (-inner ℝ A C) • A + (0 : ℝ) • B + (1 : ℝ) • C = 0 := by
        rw [← hv0]; module
      exact one_ne_zero (li3 hli this).2.2
    have hn : ‖inner ℝ (B - inner ℝ A B • A) (C - inner ℝ A C • A)‖ =
        ‖B - inner ℝ A B • A‖ * ‖C - inner ℝ A C • A‖ := by
      have h2 : ‖inner ℝ (B - inner ℝ A B • A) (C - inner ℝ A C • A)‖ ^ 2 =
          (‖B - inner ℝ A B • A‖ * ‖C - inner ℝ A C • A‖) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sq]
        exact heq
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hu0 hv0).1 hn
    have : (r * inner ℝ A B - inner ℝ A C) • A + (-r) • B + (1 : ℝ) • C = 0 := by
      have e : (r * inner ℝ A B - inner ℝ A C) • A + (-r) • B + (1 : ℝ) • C =
          (C - inner ℝ A C • A) - r • (B - inner ℝ A B • A) := by module
      rw [e, hr, sub_self]
    exact one_ne_zero (li3 hli this).2.2

lemma pos_of_sin {t : ℝ} (ht : t ∈ Set.Icc 0 π) (hs : 0 < Real.sin t) : 0 < t ∧ t < π := by
  constructor
  · rcases ht.1.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.sin_zero] at hs; exact absurd hs (lt_irrefl 0)
  · rcases ht.2.lt_or_eq with h | h
    · exact h
    · rw [h, Real.sin_pi] at hs; exact absurd hs (lt_irrefl 0)

lemma vert {A B C : E3} (h : Tri A B C) :
    0 < Real.sin (arc A B) ∧ 0 < Real.sin (arc A C) ∧ 0 < Real.sin (sang A B C) := by
  have hd := delta_pos h
  obtain ⟨hA, hB, hC, -⟩ := h
  have cs : ∀ {P Q : E3}, ‖P‖ = 1 → ‖Q‖ = 1 → Real.cos (arc P Q) ^ 2 ≤ 1 := fun {P Q} hP hQ => by
    rw [cos_arc hP hQ]
    have := abs_real_inner_le_norm P Q
    rw [hP, hQ, one_mul] at this
    nlinarith [abs_nonneg (inner ℝ P Q), sq_abs (inner ℝ P Q)]
  have hs := sinlaw hA hB hC
  have hx := cs hB hC
  have hy := cs hA hB
  have hz := cs hA hC
  set x := Real.cos (arc B C)
  set y := Real.cos (arc A B)
  set z := Real.cos (arc A C)
  have sy : 0 < Real.sin (arc A B) := by
    have h2 : Real.sin (arc A B) ^ 2 = 1 - y ^ 2 := Real.sin_sq _
    have : 0 < 1 - y ^ 2 := by
      by_contra hh
      push Not at hh
      nlinarith [sq_nonneg (x - y * z), mul_nonneg (sub_nonneg.2 hz) (by linarith : (0 : ℝ) ≤ y ^ 2 - 1)]
    nlinarith [sin_arc_nonneg A B]
  have sz : 0 < Real.sin (arc A C) := by
    have h2 : Real.sin (arc A C) ^ 2 = 1 - z ^ 2 := Real.sin_sq _
    have : 0 < 1 - z ^ 2 := by
      by_contra hh
      push Not at hh
      nlinarith [sq_nonneg (x - y * z), mul_nonneg (sub_nonneg.2 hy) (by linarith : (0 : ℝ) ≤ z ^ 2 - 1)]
    nlinarith [sin_arc_nonneg A C]
  refine ⟨sy, sz, ?_⟩
  have hq : 0 < √(1 - x ^ 2 - y ^ 2 - z ^ 2 + 2 * x * y * z) := Real.sqrt_pos.2 hd
  have hp : 0 < Real.sin (arc A B) * Real.sin (arc A C) := mul_pos sy sz
  by_contra hh
  push Not at hh
  nlinarith

lemma tri_swap01 {A B C : E3} (h : Tri A B C) : Tri B A C := by
  obtain ⟨hA, hB, hC, hli⟩ := h
  refine ⟨hB, hA, hC, ?_⟩
  have := hli.comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _)
  convert this using 1
  funext i
  fin_cases i <;> first | rfl | simp [Equiv.swap_apply_def]

lemma tri_swap12 {A B C : E3} (h : Tri A B C) : Tri A C B := by
  obtain ⟨hA, hB, hC, hli⟩ := h
  refine ⟨hA, hC, hB, ?_⟩
  have := hli.comp (Equiv.swap (1 : Fin 3) 2) (Equiv.injective _)
  convert this using 1
  funext i
  fin_cases i <;> first | rfl | simp [Equiv.swap_apply_def]

/-- All sides and angles of a spherical triangle lie strictly between `0` and `π`. -/
lemma bounds {A B C : E3} (h : Tri A B C) :
    (0 < arc B C ∧ arc B C < π) ∧ (0 < arc A C ∧ arc A C < π) ∧ (0 < arc A B ∧ arc A B < π) ∧
    (0 < sang A B C ∧ sang A B C < π) ∧ (0 < sang B A C ∧ sang B A C < π) ∧
    (0 < sang C A B ∧ sang C A B < π) := by
  obtain ⟨h1, h2, h3⟩ := vert h
  obtain ⟨-, h5, h6⟩ := vert (tri_swap01 h)
  obtain ⟨-, -, h9⟩ := vert (tri_swap01 (tri_swap12 h))
  exact ⟨pos_of_sin (arc_mem _ _) h5, pos_of_sin (arc_mem _ _) h2, pos_of_sin (arc_mem _ _) h1,
    pos_of_sin (sang_mem _ _ _) h3, pos_of_sin (sang_mem _ _ _) h6, pos_of_sin (sang_mem _ _ _) h9⟩

/-- The three laws of cosines of a triangle, with `a = BC`, `b = AC`, `c = AB`. -/
lemma laws {A B C : E3} (h : Tri A B C) :
    Real.cos (arc B C) = Real.cos (arc A B) * Real.cos (arc A C) +
      Real.sin (arc A B) * Real.sin (arc A C) * Real.cos (sang A B C) ∧
    Real.cos (arc A C) = Real.cos (arc A B) * Real.cos (arc B C) +
      Real.sin (arc A B) * Real.sin (arc B C) * Real.cos (sang B A C) ∧
    Real.cos (arc A B) = Real.cos (arc A C) * Real.cos (arc B C) +
      Real.sin (arc A C) * Real.sin (arc B C) * Real.cos (sang C A B) := by
  obtain ⟨hA, hB, hC, -⟩ := h
  refine ⟨law hA hB hC, ?_, ?_⟩
  · have := law hB hA hC
    rwa [arc_comm B A] at this
  · have := law hC hA hB
    rwa [arc_comm C A, arc_comm C B] at this

/-! #### Real trigonometric lemmas -/

lemma cos_bounds {B : ℝ} (hB : 0 < B) (hB' : B < π) : -1 < Real.cos B ∧ Real.cos B < 1 := by
  constructor
  · have := Real.strictAntiOn_cos ⟨hB.le, hB'.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hB'
    rwa [Real.cos_pi] at this
  · have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hB.le, hB'.le⟩ hB
    rwa [Real.cos_zero] at this

lemma R1 {a b c B : ℝ} (ha : 0 < a) (ha' : a < π) (hc : 0 < c) (hc' : c < π) (hB : 0 < B) (hB' : B < π)
    (L : Real.cos b = Real.cos a * Real.cos c + Real.sin a * Real.sin c * Real.cos B) :
    Real.cos (a + c) < Real.cos b ∧ Real.cos b < Real.cos (a - c) := by
  have hs : 0 < Real.sin a * Real.sin c :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha ha') (Real.sin_pos_of_pos_of_lt_pi hc hc')
  obtain ⟨h1, h2⟩ := cos_bounds hB hB'
  have k1 := mul_pos hs (by linarith : 0 < Real.cos B + 1)
  have k2 := mul_pos hs (by linarith : 0 < 1 - Real.cos B)
  rw [Real.cos_add, Real.cos_sub]
  constructor <;> nlinarith

lemma R1s {a b c B : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π) (hc : 0 < c) (hc' : c < π)
    (hB : 0 < B) (hB' : B < π)
    (L : Real.cos b = Real.cos a * Real.cos c + Real.sin a * Real.sin c * Real.cos B) :
    b < a + c ∧ |a - c| < b := by
  obtain ⟨k1, k2⟩ := R1 ha ha' hc hc' hB hB' L
  constructor
  · by_contra hh
    push Not at hh
    have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hb.le, hb'.le⟩ hh
    linarith
  · by_contra hh
    push Not at hh
    have hlt : |a - c| < π := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    have := Real.strictAntiOn_cos.antitoneOn ⟨hb.le, hb'.le⟩ ⟨abs_nonneg _, hlt.le⟩ hh
    rw [Real.cos_abs] at this
    linarith

lemma G {p q r X Y Z : ℝ} (hp : 0 < p) (hp' : p < π) (hq : 0 < q) (hq' : q < π) (hr : 0 < r) (hr' : r < π)
    (hX : 0 < X) (hX' : X < π) (hY : 0 < Y) (hY' : Y < π) (hZ : 0 < Z) (hZ' : Z < π)
    (LX : Real.cos p = Real.cos q * Real.cos r + Real.sin q * Real.sin r * Real.cos X)
    (LY : Real.cos q = Real.cos p * Real.cos r + Real.sin p * Real.sin r * Real.cos Y)
    (LZ : Real.cos r = Real.cos p * Real.cos q + Real.sin p * Real.sin q * Real.cos Z) :
    (X < Y ↔ p < q) ∧ (X = Y ↔ p = q) := by
  have key : (Real.cos X - Real.cos Y) * (Real.sin p * Real.sin q * Real.sin r) =
      Real.sin (p - q) * (Real.cos (p + q) - Real.cos r) := by
    rw [Real.sin_sub, Real.cos_add]
    linear_combination (-Real.sin p) * LX + Real.sin q * LY
      - (Real.sin p * Real.cos p) * Real.sin_sq_add_cos_sq q + (Real.sin q * Real.cos q) * Real.sin_sq_add_cos_sq p
  have hneg : Real.cos (p + q) - Real.cos r < 0 := by linarith [(R1 hp hp' hq hq' hZ hZ' LZ).1]
  have hpos : 0 < Real.sin p * Real.sin q * Real.sin r :=
    mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hp hp') (Real.sin_pos_of_pos_of_lt_pi hq hq'))
      (Real.sin_pos_of_pos_of_lt_pi hr hr')
  have k1 : p < q → X < Y := fun h => by
    have hs : Real.sin (p - q) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have hm := mul_pos_of_neg_of_neg hs hneg
    have : Real.cos Y < Real.cos X := by nlinarith
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hY.le, hY'.le⟩ ⟨hX.le, hX'.le⟩).1 this
  have k2 : p = q → X = Y := fun h => by
    have key' : (Real.cos X - Real.cos Y) * (Real.sin p * Real.sin q * Real.sin r) = 0 := by
      rw [key, h, sub_self, Real.sin_zero, zero_mul]
    have : Real.cos X = Real.cos Y := by
      rcases mul_eq_zero.1 key' with h1 | h1
      · linarith
      · exact absurd h1 hpos.ne'
    exact Real.injOn_cos ⟨hX.le, hX'.le⟩ ⟨hY.le, hY'.le⟩ this
  have k3 : q < p → Y < X := fun h => by
    have hs : 0 < Real.sin (p - q) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hm := mul_neg_of_pos_of_neg hs hneg
    have : Real.cos X < Real.cos Y := by nlinarith
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨hX.le, hX'.le⟩ ⟨hY.le, hY'.le⟩).1 this
  refine ⟨⟨fun h => ?_, k1⟩, ⟨fun h => ?_, k2⟩⟩
  · rcases lt_trichotomy p q with h' | h' | h'
    · exact h'
    · exact absurd (k2 h') (ne_of_lt h)
    · exact absurd h (lt_asymm (k3 h'))
  · rcases lt_trichotomy p q with h' | h' | h'
    · exact absurd h (ne_of_lt (k1 h'))
    · exact h'
    · exact absurd h.symm (ne_of_lt (k3 h'))

lemma H10 {p q r X Y Z : ℝ} (hp : 0 < p) (hp' : p < π) (hq : 0 < q) (hq' : q < π) (hr : 0 < r) (hr' : r < π)
    (hX : 0 < X) (hX' : X < π) (hY : 0 < Y) (hY' : Y < π) (hZ : 0 < Z) (hZ' : Z < π)
    (LX : Real.cos p = Real.cos q * Real.cos r + Real.sin q * Real.sin r * Real.cos X)
    (LY : Real.cos q = Real.cos p * Real.cos r + Real.sin p * Real.sin r * Real.cos Y)
    (LZ : Real.cos r = Real.cos p * Real.cos q + Real.sin p * Real.sin q * Real.cos Z) :
    (p + q < π → X < π - Y) ∧ (p + q = π → X = π - Y) ∧ (π < p + q → π - Y < X) := by
  have key : (Real.cos X + Real.cos Y) * (Real.sin p * Real.sin q * Real.sin r) =
      Real.sin (p + q) * (Real.cos (p - q) - Real.cos r) := by
    rw [Real.sin_add, Real.cos_sub]
    linear_combination (-Real.sin p) * LX + (-Real.sin q) * LY
      - (Real.sin p * Real.cos p) * Real.sin_sq_add_cos_sq q - (Real.sin q * Real.cos q) * Real.sin_sq_add_cos_sq p
  have hposN : 0 < Real.cos (p - q) - Real.cos r := by linarith [(R1 hp hp' hq hq' hZ hZ' LZ).2]
  have hpos : 0 < Real.sin p * Real.sin q * Real.sin r :=
    mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hp hp') (Real.sin_pos_of_pos_of_lt_pi hq hq'))
      (Real.sin_pos_of_pos_of_lt_pi hr hr')
  have hcY : Real.cos (π - Y) = -Real.cos Y := Real.cos_pi_sub Y
  have mY : π - Y ∈ Set.Icc 0 π := ⟨by linarith, by linarith⟩
  have mX : X ∈ Set.Icc 0 π := ⟨hX.le, hX'.le⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hs : 0 < Real.sin (p + q) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h
    have hm := mul_pos hs hposN
    have : Real.cos (π - Y) < Real.cos X := by nlinarith
    exact (Real.strictAntiOn_cos.lt_iff_gt mY mX).1 this
  · rw [h, Real.sin_pi, zero_mul] at key
    have : Real.cos X = Real.cos (π - Y) := by
      rcases mul_eq_zero.1 key with h1 | h1
      · linarith
      · exact absurd h1 hpos.ne'
    exact Real.injOn_cos mX mY this
  · have hs : Real.sin (p + q) < 0 := by
      have h1 : 0 < Real.sin (p + q - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h1
      linarith
    have hm := mul_neg_of_neg_of_pos hs hposN
    have : Real.cos X < Real.cos (π - Y) := by nlinarith
    exact (Real.strictAntiOn_cos.lt_iff_gt mX mY).1 this

lemma rt {a b c C : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hb' : b < π) (hc : 0 < c) (hc' : c < π)
    (LA : Real.cos a = Real.cos c * Real.cos b + Real.sin c * Real.sin b * Real.cos (π / 2))
    (LC : Real.cos c = Real.cos b * Real.cos a + Real.sin b * Real.sin a * Real.cos C)
    (hs : Real.sin C * (Real.sin b * Real.sin a) = √(1 - Real.cos c ^ 2 - Real.cos b ^ 2 - Real.cos a ^ 2 +
      2 * Real.cos c * Real.cos b * Real.cos a)) :
    Real.cos a = Real.cos c * Real.cos b ∧ Real.sin c = Real.sin C * Real.sin a ∧
      Real.cos c * Real.sin b = Real.sin a * Real.cos C := by
  rw [Real.cos_pi_div_two, mul_zero, add_zero] at LA
  have sb := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have sc := Real.sin_pos_of_pos_of_lt_pi hc hc'
  have hΔ : 1 - Real.cos c ^ 2 - Real.cos b ^ 2 - Real.cos a ^ 2 + 2 * Real.cos c * Real.cos b * Real.cos a =
      (Real.sin b * Real.sin c) ^ 2 := by
    rw [LA, mul_pow (Real.sin b), Real.sin_sq b, Real.sin_sq c]; ring
  rw [hΔ, Real.sqrt_sq (mul_pos sb sc).le] at hs
  refine ⟨LA, ?_, ?_⟩
  · have : Real.sin b * Real.sin c = Real.sin b * (Real.sin C * Real.sin a) := by linear_combination -hs
    exact mul_left_cancel₀ sb.ne' this
  · have : Real.sin b * (Real.cos c * Real.sin b) = Real.sin b * (Real.sin a * Real.cos C) := by
      linear_combination (Real.cos c) * Real.sin_sq b + LC + (Real.cos b) * LA
    exact mul_left_cancel₀ sb.ne' this

end Hb

/-! ### Proofs -/

open Hb in
theorem c26_true : c26 := by
  intro O r _ a b c d ha hb hc hd hac hbd' hbd hac'
  have h1 := opp_sum hb hd ha hc hbd' hbd
  have h2 := opp_sum ha hc hb hd hac hac'
  rw [angle_comm d a b, angle_comm c d a]
  exact ⟨h1, h2⟩

theorem c28_true : c28 := by
  intro H A T B D E Z hHAT hBA hind hang
  have hpi : ∠ H A T = π := hHAT.angle₁₂₃_eq_pi
  have hsup := angle_add_angle_eq_pi_of_angle_eq_pi B hpi
  have hED : E ≠ D := fun h => by
    have := hind.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    exact this (by simp [h])
  have hsum := angle_add_angle_add_angle_eq_pi Z hED
  have hcol : ¬ Collinear ℝ ({D, E, Z} : Set Pt) := (affineIndependent_iff_not_collinear_set).1 hind
  have hD : ∠ Z D E ≠ 0 := fun h0 => by
    have := collinear_of_angle_eq_zero h0
    apply hcol
    have hs : ({Z, D, E} : Set Pt) = {D, E, Z} := by ext; simp; tauto
    rwa [hs] at this
  have hD' : 0 < ∠ Z D E := lt_of_le_of_ne (angle_nonneg _ _ _) (Ne.symm hD)
  rw [angle_comm B A H, angle_comm B A T] at hsup
  rw [angle_comm E Z D] at hsum
  linarith

theorem c31_true : c31 := by
  intro a b c _ _ _
  refine ⟨fun h1 h2 => Nat.dvd_add h1 h2, fun h1 h2 _ => Nat.dvd_sub h1 h2⟩

theorem c32_true : c32 := by
  intro n hn a ha _
  refine ⟨Finset.univ.gcd a, ?_, fun i => Finset.gcd_dvd (Finset.mem_univ i), fun d hd => ?_⟩
  · exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ ⟨0, by omega⟩)) (ha _)
  · have h1 : d ∣ Finset.univ.gcd a := Finset.dvd_gcd (fun b _ => hd b)
    refine ⟨h1, Nat.le_of_dvd ?_ h1⟩
    exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_univ ⟨0, by omega⟩)) (ha _)

theorem c33_true : c33 := by
  intro a b c ha hb hc
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [div_eq_div_iff hb' hc']
  constructor <;> intro h <;> exact_mod_cast h

/-- From `a * n ^ k = b * m ^ k` (numbers), `a = t * u ^ k`, `b = t * v ^ k` for numbers `t, u, v`. -/
lemma Hb.split (k : ℕ) (_hk : 0 < k) {a b m n : ℕ} (ha : 0 < a) (_hb : 0 < b) (hm : 0 < m) (hn : 0 < n)
    (h : a * n ^ k = b * m ^ k) : ∃ t u v : ℕ, 0 < t ∧ 0 < u ∧ 0 < v ∧ a = t * u ^ k ∧ b = t * v ^ k := by
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨u, v, hcop, hmu, hnv⟩ := Nat.exists_coprime m n
  set g := Nat.gcd m n
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, zero_mul] at hmu; omega
    · exact h0
  have hv : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · rw [h0, zero_mul] at hnv; omega
    · exact h0
  have h2 : a * v ^ k = b * u ^ k := by
    rw [hmu, hnv, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hg k) h
  have hdvd : u ^ k ∣ a * v ^ k := ⟨b, by rw [h2, mul_comm]⟩
  obtain ⟨t, ht⟩ := (Nat.Coprime.pow k k hcop).dvd_of_dvd_mul_right hdvd
  have hb2 : b = t * v ^ k := by
    rw [ht] at h2
    have : u ^ k * (t * v ^ k) = u ^ k * b := by rw [mul_comm (u ^ k) b, ← h2]; ring
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hu k) this).symm
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht; omega
    · exact h0
  exact ⟨t, u, v, ht0, hu, hv, by rw [ht, mul_comm], hb2⟩

theorem c34_true : c34 := by
  intro a b m n ha hb hm hn h
  have hq : a * n ^ 2 = b * m ^ 2 := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hn' : ((n : ℚ) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
    rw [div_eq_div_iff hb' hn'] at h
    rw [mul_comm b]
    exact_mod_cast h
  obtain ⟨t, u, v, ht, hu, hv, rfl, rfl⟩ := Hb.split 2 (by norm_num) ha hb hm hn hq
  refine ⟨t * u, u, t * v, v, Nat.mul_pos ht hu, hu, Nat.mul_pos ht hv, hv, by ring, by ring, ?_⟩
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  rw [div_eq_div_iff (mul_ne_zero ht' hv') hv']
  ring

theorem c35_true : c35 := by
  intro a b m n ha hb hm hn h
  have hq : a * n ^ 3 = b * m ^ 3 := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hn' : ((n : ℚ) ^ 3) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn.ne')
    rw [div_eq_div_iff hb' hn'] at h
    rw [mul_comm b]
    exact_mod_cast h
  obtain ⟨t, u, v, ht, hu, hv, rfl, rfl⟩ := Hb.split 3 (by norm_num) ha hb hm hn hq
  refine ⟨t * u, u, u, t * v, v, v, Nat.mul_pos ht hu, hu, hu, Nat.mul_pos ht hv, hv, hv, by ring, by ring, ?_, rfl⟩
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  rw [div_eq_div_iff (mul_ne_zero ht' hv') hv']
  ring

open Hb in
theorem c36_true : c36 := by
  intro A B D G E hA hB hAB hT
  obtain ⟨-, -, -, ⟨θ0, θ1⟩, -, -⟩ := bounds hT
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = sang D G E := ⟨_, rfl⟩
  rw [← hθ] at θ0 θ1
  rw [← hθ]
  obtain ⟨t', ht'⟩ : ∃ t' : E3, t' = A - inner ℝ B A • B := ⟨_, rfl⟩
  have ht'0 : t' ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.1 hAB) 1 (-inner ℝ B A)
      (by rw [one_smul, neg_smul, ← sub_eq_add_neg, ← ht']; exact h0)
    exact one_ne_zero this.1
  have hBt' : inner ℝ B t' = 0 := by
    rw [ht', inner_sub_right, real_inner_smul_right, inner_one hB]; ring
  classical
  let K : Submodule ℝ E3 := Submodule.span ℝ (({B, A} : Finset E3) : Set E3)
  have hK : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card ({B, A} : Finset E3)).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hne : Kᗮ ≠ ⊥ := by
    intro hb
    have h3 := Submodule.finrank_add_finrank_orthogonal K
    rw [hb, finrank_bot, finrank_euclideanSpace_fin] at h3
    omega
  obtain ⟨w, hwK, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hBK : B ∈ K := Submodule.subset_span (by simp)
  have hAK : A ∈ K := Submodule.subset_span (by simp)
  obtain ⟨n, hn⟩ : ∃ n : E3, n = (‖w‖⁻¹ : ℝ) • w := ⟨_, rfl⟩
  have hn1 : ‖n‖ = 1 := by
    rw [hn, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  have hBn : inner ℝ B n = 0 := by
    rw [hn, real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hBK hwK, mul_zero]
  have hAn : inner ℝ A n = 0 := by
    rw [hn, real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hAK hwK, mul_zero]
  obtain ⟨u, hu⟩ : ∃ u : E3, u = (‖t'‖⁻¹ : ℝ) • t' := ⟨_, rfl⟩
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ht'0)]
  have hBu : inner ℝ B u = 0 := by rw [hu, real_inner_smul_right, hBt', mul_zero]
  have hun : inner ℝ u n = 0 := by
    rw [hu, real_inner_smul_left, ht', inner_sub_left, real_inner_smul_left, hAn, real_inner_comm, hBn]; ring
  have hnu : inner ℝ n u = 0 := by rw [real_inner_comm]; exact hun
  have huu : inner ℝ u u = 1 := inner_one hu1
  have hnn : inner ℝ n n = 1 := inner_one hn1
  obtain ⟨Z, hZ⟩ : ∃ Z : E3, Z = Real.cos θ • u + Real.sin θ • n := ⟨_, rfl⟩
  have hBZ : inner ℝ B Z = 0 := by
    rw [hZ, inner_add_right, real_inner_smul_right, real_inner_smul_right, hBu, hBn]; ring
  have hZZ : inner ℝ Z Z = 1 := by
    rw [hZ]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hnn, hun, hnu]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hZ1 : ‖Z‖ = 1 := by
    have h2 : ‖Z‖ ^ 2 = 1 ^ 2 := by rw [← real_inner_self_eq_norm_sq, hZZ, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 h2
  have hZn : inner ℝ Z n = Real.sin θ := by
    rw [hZ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hun, hnn]; ring
  refine ⟨Z, ⟨hB, hA, hZ1, ?_⟩, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three] at hg
    have hg' : g 0 • B + g 1 • A + g 2 • Z = 0 := by simpa using hg
    have h2 : g 2 = 0 := by
      have := congrArg (fun v => inner ℝ v n) hg'
      simp only [inner_add_left, real_inner_smul_left, hBn, hAn, hZn, inner_zero_left, mul_zero,
        zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (Real.sin_pos_of_pos_of_lt_pi θ0 θ1).ne'
    rw [h2, zero_smul, add_zero] at hg'
    have := (LinearIndependent.pair_iff.1 hAB) (g 1) (g 0) (by rw [add_comm]; exact hg')
    intro i
    fin_cases i
    · exact this.2
    · exact this.1
    · exact h2
  · show InnerProductGeometry.angle (A - inner ℝ B A • B) (Z - inner ℝ B Z • B) = θ
    rw [hBZ, zero_smul, sub_zero, ← ht']
    have e : t' = ‖t'‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 ht'0), one_smul]
    rw [e, InnerProductGeometry.angle_smul_left_of_pos _ _ (norm_pos_iff.2 ht'0)]
    unfold InnerProductGeometry.angle
    rw [hu1, hZ1, hZ, inner_add_right, real_inner_smul_right, real_inner_smul_right, huu, hun]
    simp only [mul_one, mul_zero, add_zero, div_one]
    exact Real.arccos_cos θ0.le θ1.le

open Hb in
theorem c37_true : c37 := by
  intro P X Y P' X' Y' ρ h1 h2 hρ hρ' hX hY hX' hY'
  have l1 := law h1.1 h1.2.1 h1.2.2.1
  have l2 := law h2.1 h2.2.1 h2.2.2.1
  rw [hX, hY] at l1
  rw [hX', hY'] at l2
  have sρ := Real.sin_pos_of_pos_of_lt_pi hρ hρ'
  have hs : 0 < Real.sin ρ * Real.sin ρ := mul_pos sρ sρ
  have dd : ∀ {U V : E3}, ‖U‖ = 1 → ‖V‖ = 1 → dist U V ^ 2 = 2 - 2 * Real.cos (arc U V) := fun {U V} hU hV => by
    rw [dist_eq_norm, norm_sub_sq_real, hU, hV, cos_arc hU hV]; ring
  have d1 := dd h1.2.1 h1.2.2.1
  have d2 := dd h2.2.1 h2.2.2.1
  constructor
  · intro he
    have : dist X Y ^ 2 = dist X' Y' ^ 2 := by rw [d1, d2, l1, l2, he]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  · intro he
    have hc : Real.cos (arc X Y) = Real.cos (arc X' Y') := by
      have : dist X Y ^ 2 = dist X' Y' ^ 2 := by rw [he]
      linarith
    rw [l1, l2] at hc
    have : Real.cos (sang P X Y) = Real.cos (sang P' X' Y') :=
      mul_left_cancel₀ hs.ne' (by linear_combination hc)
    exact Real.injOn_cos (sang_mem _ _ _) (sang_mem _ _ _) this

open Hb in
theorem c50_true : c50 := by
  intro A B C D E Z h1 h2 hA hD hCZ hCr hBC
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, -, -, ⟨C0, C1⟩⟩ := bounds h1
  obtain ⟨⟨a0', a1'⟩, ⟨b0', b1'⟩, ⟨c0', c1'⟩, -, -, -⟩ := bounds h2
  obtain ⟨LA, LB, LC⟩ := laws h1
  obtain ⟨LA', LB', LC'⟩ := laws h2
  have S1 := sinlaw h1.2.2.1 h1.1 h1.2.1
  have S2 := sinlaw h2.2.2.1 h2.1 h2.2.1
  rw [arc_comm C A, arc_comm C B] at S1
  rw [arc_comm Z D, arc_comm Z E] at S2
  rw [hA] at LA
  rw [hD] at LA'
  obtain ⟨e1, f1, g1⟩ := rt a0 a1 b0 b1 c0 c1 LA LC S1
  obtain ⟨e2, f2, g2⟩ := rt a0' a1' b0' b1' c0' c1' LA' LC' S2
  rw [← hBC] at e2 f2 g2
  rw [← hCZ] at f2 g2
  have sa := Real.sin_pos_of_pos_of_lt_pi a0 a1
  have sb := Real.sin_pos_of_pos_of_lt_pi b0 b1
  have sb' := Real.sin_pos_of_pos_of_lt_pi b0' b1'
  have hcC : Real.cos (sang C A B) ≠ 0 := by
    intro h0
    apply hCr
    exact Real.injOn_cos ⟨C0.le, C1.le⟩ ⟨Real.pi_div_two_pos.le, by linarith [Real.pi_pos]⟩
      (h0.trans Real.cos_pi_div_two.symm)
  have hsc : Real.sin (arc A B) = Real.sin (arc D E) := f1.trans f2.symm
  have hsq : Real.cos (arc A B) ^ 2 = Real.cos (arc D E) ^ 2 := by
    rw [Real.cos_sq', Real.cos_sq', hsc]
  have hcc : Real.cos (arc A B) = Real.cos (arc D E) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · exfalso
      rw [h] at g1
      have hz : Real.cos (arc D E) * (Real.sin (arc D Z) + Real.sin (arc A C)) = 0 := by
        linear_combination g2 - g1
      have hz2 : Real.cos (arc D E) = 0 :=
        (mul_eq_zero.1 hz).resolve_right (by linarith)
      rw [hz2, zero_mul] at g2
      exact hcC ((mul_eq_zero.1 g2.symm).resolve_left sa.ne')
  have hc_eq : arc A B = arc D E := Real.injOn_cos (arc_mem _ _) (arc_mem _ _) hcc
  have hc0 : Real.cos (arc A B) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at g1
    exact hcC ((mul_eq_zero.1 g1.symm).resolve_left sa.ne')
  have hb_eq : arc A C = arc D Z := by
    have : Real.cos (arc A B) * Real.cos (arc A C) = Real.cos (arc A B) * Real.cos (arc D Z) := by
      rw [← e1, e2, hcc]
    exact Real.injOn_cos (arc_mem _ _) (arc_mem _ _) (mul_left_cancel₀ hc0 this)
  refine ⟨hb_eq, hc_eq, ?_⟩
  rw [← hb_eq, ← hc_eq, ← hBC] at LB'
  have sc := Real.sin_pos_of_pos_of_lt_pi c0 c1
  have : Real.cos (sang B A C) = Real.cos (sang E D Z) :=
    mul_left_cancel₀ (mul_pos sc sa).ne' (by linear_combination LB' - LB)
  exact Real.injOn_cos (sang_mem _ _ _) (sang_mem _ _ _) this

open Hb in
theorem c38_true : c38 := by
  intro A B C h hAB
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  exact ((G a0 a1 c0 c1 b0 b1 A0 A1 C0 C1 B0 B1 LA (by linear_combination LC)
    (by linear_combination LB)).2).2 hAB.symm

open Hb in
theorem c39_true : c39 := by
  intro A B C h hang
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  have := ((G a0 a1 c0 c1 b0 b1 A0 A1 C0 C1 B0 B1 LA (by linear_combination LC)
    (by linear_combination LB)).2).1 hang
  rw [arc_comm C B]
  exact this.symm

open Hb in
theorem c40_true : c40 := by
  intro A B C D E Z h1 h2 hang hBA hBC
  have l1 := law h1.2.1 h1.1 h1.2.2.1
  have l2 := law h2.2.1 h2.1 h2.2.2.1
  rw [hang, hBA, hBC, ← l2] at l1
  exact Real.injOn_cos (arc_mem _ _) (arc_mem _ _) l1

open Hb in
theorem c41_true : c41 := by
  intro A B C D E Z h1 h2 hBA hBC hAC
  have l1 := law h1.2.1 h1.1 h1.2.2.1
  have l2 := law h2.2.1 h2.1 h2.2.2.1
  obtain ⟨s1, s2, -⟩ := vert (tri_swap01 h1)
  rw [hBA, hBC, hAC, l2] at l1
  have hs : 0 < Real.sin (arc E D) * Real.sin (arc E Z) := by rw [← hBA, ← hBC]; exact mul_pos s1 s2
  have : Real.cos (sang B A C) = Real.cos (sang E D Z) := by
    have := mul_left_cancel₀ hs.ne' (by linear_combination -l1 :
      Real.sin (arc E D) * Real.sin (arc E Z) * Real.cos (sang B A C) =
        Real.sin (arc E D) * Real.sin (arc E Z) * Real.cos (sang E D Z))
    exact this
  exact Real.injOn_cos (sang_mem _ _ _) (sang_mem _ _ _) this

open Hb in
theorem c42_true : c42 := by
  intro A B C h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  refine ⟨(R1s c0 c1 b0 b1 a0 a1 B0 B1 LB).1, ?_, ?_⟩
  · have := (R1s b0 b1 c0 c1 a0 a1 C0 C1 LC).1; linarith
  · exact (R1s c0 c1 a0 a1 b0 b1 A0 A1 LA).1

open Hb in
theorem c44_true : c44 := by
  intro A B C h hlt
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  exact ((G b0 b1 c0 c1 a0 a1 B0 B1 C0 C1 A0 A1 (by linear_combination LB) (by linear_combination LC)
    (by linear_combination LA)).1).1 hlt

open Hb in
theorem c45_true : c45 := by
  intro A B C D E Z h1 h2 hAB hBC
  have l1 := law h1.2.1 h1.1 h1.2.2.1
  have l2 := law h2.2.1 h2.1 h2.2.2.1
  obtain ⟨s1, s2, -⟩ := vert (tri_swap01 h1)
  rw [arc_comm B A, hAB, hBC] at l1
  rw [arc_comm B A, hAB] at s1
  rw [hBC] at s2
  rw [arc_comm E D] at l2
  have hs := mul_pos s1 s2
  constructor
  · intro hlt
    have hc : Real.cos (sang B A C) < Real.cos (sang E D Z) :=
      Real.strictAntiOn_cos (sang_mem _ _ _) (sang_mem _ _ _) hlt
    have : Real.cos (arc A C) < Real.cos (arc D Z) := by rw [l1, l2]; nlinarith
    exact (Real.strictAntiOn_cos.lt_iff_gt (arc_mem _ _) (arc_mem _ _)).1 this
  · intro hlt
    have hc : Real.cos (arc A C) < Real.cos (arc D Z) :=
      Real.strictAntiOn_cos (arc_mem _ _) (arc_mem _ _) hlt
    rw [l1, l2] at hc
    have : Real.cos (sang B A C) < Real.cos (sang E D Z) := by nlinarith
    exact (Real.strictAntiOn_cos.lt_iff_gt (sang_mem _ _ _) (sang_mem _ _ _)).1 this

open Hb in
theorem c46_true : c46 := by
  intro A B C h hlt
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  rw [arc_comm B A] at hlt
  exact ((G c0 c1 a0 a1 b0 b1 C0 C1 A0 A1 B0 B1 (by linear_combination LC) (by linear_combination LA)
    (by linear_combination LB)).1).2 hlt

open Hb in
theorem c47_true : c47 := by
  intro A B C h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  obtain ⟨k1, k2, k3⟩ := H10 a0 a1 c0 c1 b0 b1 A0 A1 C0 C1 B0 B1 (by linear_combination LA)
    (by linear_combination LC) (by linear_combination LB)
  rw [sang_ext]
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · have := k2 (by linarith); linarith
  · have := k1 (by linarith); linarith
  · have := k3 (by linarith); linarith

open Hb in
theorem c48_true : c48 := by
  intro A B C h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  obtain ⟨k1, k2, k3⟩ := H10 a0 a1 c0 c1 b0 b1 A0 A1 C0 C1 B0 B1 (by linear_combination LA)
    (by linear_combination LC) (by linear_combination LB)
  rw [sang_ext]
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · rcases lt_trichotomy (arc B C + arc A B) π with h' | h' | h'
    · have := k1 h'; linarith
    · linarith
    · have := k3 h'; linarith
  · rcases lt_trichotomy (arc B C + arc A B) π with h' | h' | h'
    · linarith
    · have := k2 h'; linarith
    · have := k3 h'; linarith
  · rcases lt_trichotomy (arc B C + arc A B) π with h' | h' | h'
    · have := k1 h'; linarith
    · have := k2 h'; linarith
    · linarith

open Hb in
theorem c49_true : c49 := by
  intro A B C h
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩, ⟨A0, A1⟩, ⟨B0, B1⟩, ⟨C0, C1⟩⟩ := bounds h
  obtain ⟨LA, LB, LC⟩ := laws h
  have hd := delta_pos h
  obtain ⟨hA, hB, hC, -⟩ := h
  have sA := sinlaw hA hB hC
  have sB := sinlaw hB hA hC
  rw [arc_comm B A] at sB
  set a := arc B C
  set b := arc A C
  set c := arc A B
  set Δ := 1 - Real.cos a ^ 2 - Real.cos c ^ 2 - Real.cos b ^ 2 + 2 * Real.cos a * Real.cos c * Real.cos b
    with hΔdef
  have hΔ : 1 - Real.cos b ^ 2 - Real.cos c ^ 2 - Real.cos a ^ 2 +
      2 * Real.cos b * Real.cos c * Real.cos a = Δ := by ring
  rw [hΔ] at sB
  have hs2 : √Δ * √Δ = Δ := Real.mul_self_sqrt hd.le
  have spa := Real.sin_pos_of_pos_of_lt_pi a0 a1
  have spb := Real.sin_pos_of_pos_of_lt_pi b0 b1
  have spc := Real.sin_pos_of_pos_of_lt_pi c0 c1
  have hsum : π < sang A B C + sang B A C + sang C A B := by
    by_cases hAB : π ≤ sang A B C + sang B A C
    · linarith
    · push Not at hAB
      have e1 : Real.sin (sang A B C) * Real.sin (sang B A C) *
          (Real.sin a * Real.sin b * Real.sin c ^ 2) = Δ := by
        linear_combination (Real.sin (sang B A C) * (Real.sin c * Real.sin a)) * sA + √Δ * sB + hs2
      have e2 : Real.cos (sang A B C) * Real.cos (sang B A C) * (Real.sin a * Real.sin b * Real.sin c ^ 2) =
          (Real.cos a - Real.cos c * Real.cos b) * (Real.cos b - Real.cos c * Real.cos a) := by
        linear_combination (-(Real.cos (sang B A C) * (Real.sin c * Real.sin a))) * LA
          - (Real.cos a - Real.cos c * Real.cos b) * LB
      have e3 : Real.cos (sang C A B) * (Real.sin a * Real.sin b * Real.sin c ^ 2) =
          (Real.cos c - Real.cos b * Real.cos a) * (1 - Real.cos c ^ 2) := by
        linear_combination (-(Real.sin c ^ 2)) * LC + (Real.cos c - Real.cos b * Real.cos a) * Real.sin_sq c
      have key : (Real.sin (sang A B C) * Real.sin (sang B A C) - Real.cos (sang A B C) * Real.cos (sang B A C)
          - Real.cos (sang C A B)) * (Real.sin a * Real.sin b * Real.sin c ^ 2) = (1 - Real.cos c) * Δ := by
        linear_combination e1 - e2 - e3 + Real.cos c * hΔdef
      have hc1 : Real.cos c < 1 := (cos_bounds c0 c1).2
      have hP : 0 < Real.sin a * Real.sin b * Real.sin c ^ 2 := mul_pos (mul_pos spa spb) (pow_pos spc 2)
      have hR : 0 < (1 - Real.cos c) * Δ := mul_pos (by linarith) hd
      have hpos : 0 < Real.sin (sang A B C) * Real.sin (sang B A C) - Real.cos (sang A B C) *
          Real.cos (sang B A C) - Real.cos (sang C A B) := by
        by_contra hh; push Not at hh; nlinarith
      have hu : Real.cos (π - (sang A B C + sang B A C)) =
          Real.sin (sang A B C) * Real.sin (sang B A C) - Real.cos (sang A B C) * Real.cos (sang B A C) := by
        rw [Real.cos_pi_sub, Real.cos_add]; ring
      have hlt : Real.cos (sang C A B) < Real.cos (π - (sang A B C + sang B A C)) := by rw [hu]; linarith
      have := (Real.strictAntiOn_cos.lt_iff_gt ⟨C0.le, C1.le⟩ ⟨by linarith, by linarith⟩).1 hlt
      linarith
  refine ⟨?_, hsum⟩
  rw [sang_ext]
  linarith

end OldestOpen.Listed.r4u06
