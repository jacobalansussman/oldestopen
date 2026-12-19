import Mathlib

/-!
# Unit r4u07, half b: Menelaus, *Sphaerica* I.31 corollary – III.1 (Halley's Latin edition, Oxford 1758)

Conventions (R15: the text's own objects):
- The sphere is the unit sphere of `E3 = ℝ³` about the origin (`Hb.OnS`). Great circles are its sections by planes
  through the centre. The great-circle arc between `P` and `Q` (less than a semicircle) is measured by the angle at
  the centre, `Hb.arc P Q`.
- The spherical angle at `V` contained by the great arcs `VP`, `VQ` is `Hb.sang V P Q`, the angle between their
  tangents at `V`.
- A spherical triangle (three great-circle arcs, each less than a semicircle) is `Hb.Tri A B C`: three points of the
  sphere not on one great circle (linearly independent).
- `Hb.Btw P Q X`: `X` lies strictly inside the minor arc `PQ` (a positive combination of `P`, `Q`).
  `Hb.Inside A B C D`: `D` is strictly inside the triangle (a positive combination of `A`, `B`, `C`).
- Book II, "arcs drawn from points of a side to the base making with it angles equal to the angle at `A`": the arc
  from `X` meets the base `AΓ` at `Y` and the angle at `Y` between `YX` and `YΓ` equals the angle at `A` between
  `AB` and `AΓ` (corresponding angles, as in Menelaus' figures). Two equal arcs taken on a side `BΓ`
  "continuous or disjoint" are `BΔ` and `EZ`, with `B, Δ, E, Z, Γ` in this order along the side (`Δ = E` allowed),
  as in the proofs: the first starts at the vertex, so the side itself is the first of the drawn arcs
  (`Hb.Chain`).
- Book II.10–13: the parallels are the circles about a pole `T`; the greatest of them is the great circle
  `⟪X, T⟫ = 0`. The arc of a meridian between two parallels is the difference of polar distances `arc T X`; the
  arc of the greatest parallel between the meridians through `X`, `Y` is the angle at the pole `sang T X Y`. A
  great circle touching the parallel through `P` at `P` is `{X | ⟪X, T⟫ = ⟪X, P⟫ ⟪P, T⟫}`; its quarter from
  the touching point down to the greatest parallel, run in the sense `σ = ±1`, is `Hb.Desc σ T P` (`σ` fixes
  "the parts to which it inclines").
- III.1 is read from the proof (the OCR letters `A`/`Δ` are confused): arcs `NME` (M between N and E) and `NΔA`,
  crossed by `EΘΔ` and `AΘM` at `Θ`; then `sin NΔ : sin ΔA` is compounded of `sin NE : sin EM` and
  `sin MΘ : sin ΘA` (the proof applies plane Menelaus to the triangle of the chords `NM, NA, MA`).
- No straightedge-and-compass notion is set up on the sphere: Menelaus' constructions assert existence.
-/

namespace OldestOpen.Listed.r4u07

open InnerProductGeometry Real

namespace Hb

/-- Euclidean 3-space; the sphere is its unit sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of the sphere. -/
def OnS (P : E3) : Prop := ‖P‖ = 1

/-- The great-circle arc from `P` to `Q`. -/
noncomputable def arc (P Q : E3) : ℝ := angle P Q

/-- The spherical angle at `V` contained by the great arcs `VP` and `VQ`. -/
noncomputable def sang (V P Q : E3) : ℝ :=
  angle (P - inner ℝ V P • V) (Q - inner ℝ V Q • V)

/-- Three vectors linearly independent. -/
def Indep (A B C : E3) : Prop := ∀ r s t : ℝ, r • A + s • B + t • C = 0 → r = 0 ∧ s = 0 ∧ t = 0

/-- A spherical triangle `ABC`. -/
def Tri (A B C : E3) : Prop := OnS A ∧ OnS B ∧ OnS C ∧ Indep A B C

/-- `X` lies strictly inside the minor great-circle arc `PQ`. -/
def Btw (P Q X : E3) : Prop := OnS X ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ X = s • P + t • Q

/-- `D` is a point of the sphere strictly inside the triangle `ABC`. -/
def Inside (A B C D : E3) : Prop :=
  OnS D ∧ ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ D = α • A + β • B + γ • C

/-- Points `D, E, Z` inside the side `VW`, in the order `V, D, E, Z, W` (`D = E` allowed). -/
def Chain (V W D E Z : E3) : Prop :=
  Btw V W D ∧ Btw V W E ∧ Btw V W Z ∧ arc V D ≤ arc V E ∧ arc V E < arc V Z

/-- The arc from `X` meets the base `PQ` at `Y`, making with `YQ` the angle `θ`. -/
def Drop (P Q : E3) (θ : ℝ) (X Y : E3) : Prop := Btw P Q Y ∧ sang Y X Q = θ

/-- The orientation determinant of three vectors. -/
noncomputable def det3 (u v w : E3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- `X` lies on the quarter of the great circle touching at `P` the parallel (pole `T`) through `P`, from `P`
down to the greatest parallel, run in the sense `σ`. -/
def Desc (σ : ℝ) (T P X : E3) : Prop :=
  OnS X ∧ inner ℝ X T = inner ℝ X P * inner ℝ P T ∧ 0 ≤ inner ℝ X T ∧ 0 ≤ σ * det3 T P X

/-- The great circle through the pole `Z` and `X` meets the great circle with pole `n` at `Y`, on the half from `Z`
through `X`. -/
def Cut (n Z X Y : E3) : Prop := OnS Y ∧ inner ℝ Y n = 0 ∧ ∃ a b : ℝ, 0 < b ∧ Y = a • Z + b • X

end Hb

open Hb

/-! ### Book I: the corollaries to I.31 and I.32–I.35 -/

/-- `menelaus-sphaerica-i-31-cor` (I.31 corollary, p. 40): "But if the sides taken together are greater than a
semicircle, the contrary will happen; and the greater part both of the angle and of the divided side will be
adjacent to the greater side, the lesser to the lesser." (I.31: the arc from `B` to the third side equal to half the
two sides.) -/
def c26 : Prop :=
  ∀ A B G D : E3, Tri A B G → arc A B < arc B G → π < arc A B + arc B G → Btw A G D →
    arc B D = (arc A B + arc B G) / 2 → sang B A D < sang B G D ∧ arc A D < arc G D

/-- `menelaus-sphaerica-i-32` (I.32): "If two sides of a spherical triangle are unequal and together less than a
semicircle, and from the angle contained by them an arc of a great circle is drawn bisecting the remaining side, and
on that arc a point is taken within the triangle, from which arcs of great circles are drawn to the ends of the
bisected side: they will contain with the first sides of the triangle unequal angles, of which the greater is with
the smaller side, the smaller with the greater." -/
def c27 : Prop :=
  ∀ A B G D E : E3, Tri A B G → arc A B < arc B G → arc A B + arc B G < π → Btw A G D → arc A D = arc D G →
    Btw B D E → sang G B E < sang A B E

/-- `menelaus-sphaerica-i-33` (I.33): "If a spherical triangle has two unequal sides together less than a
semicircle, and from each end of the remaining side two equal arcs are cut off, and from the points of section arcs
are drawn to the angle contained by the sides: they will contain with those sides unequal angles, the greater at the
smaller side; and the arcs drawn together will be less than the sides of the triangle together." -/
def c28 : Prop :=
  ∀ A B G D E : E3, Tri A B G → arc A B < arc B G → arc A B + arc B G < π → Btw A G D → Btw A G E →
    arc A D = arc E G → sang B E G < sang B A D ∧ arc B D + arc B E < arc A B + arc B G

/-- `menelaus-sphaerica-i-33-cor` (I.33 corollary): "But if the sides together are greater than a semicircle, I say
that the greater angle lies at the greater side, and the arcs [drawn together exceed the sides]." -/
def c29 : Prop :=
  ∀ A B G D E : E3, Tri A B G → arc A B < arc B G → π < arc A B + arc B G → Btw A G D → Btw A G E →
    arc A D = arc E G → sang B A D < sang B E G ∧ arc A B + arc B G < arc B D + arc B E

/-- `menelaus-sphaerica-i-34` (I.34): "In every spherical triangle having unequal sides together less than a
semicircle, if from the angle contained by them two arcs are drawn to the remaining side containing with the sides
two equal angles, these arcs cut off from each end of the remaining side unequal arcs, the smaller at the smaller
side, the greater at the greater; and the arcs [drawn] are together less than the sides." -/
def c30 : Prop :=
  ∀ A B G D E : E3, Tri A B G → arc A B < arc B G → arc A B + arc B G < π → Btw A G D → Btw A G E →
    sang B A D = sang B E G → arc A D < arc E G ∧ arc B D + arc B E < arc A B + arc B G

/-- `menelaus-sphaerica-i-34-cor` (I.34 corollary, p. 46): "But if the sides of the triangle together are greater
than a semicircle, then conversely the arc which is adjacent to the greater side will be greater, and the arcs drawn
together will be greater than the sides of the triangle." (Stated as written: the arc `EΓ` at the greater side `BΓ`
is the greater.) -/
def c31 : Prop :=
  ∀ A B G D E : E3, Tri A B G → arc A B < arc B G → π < arc A B + arc B G → Btw A G D → Btw A G E →
    sang B A D = sang B E G → arc A D < arc E G ∧ arc A B + arc B G < arc B D + arc B E

/-- `menelaus-sphaerica-i-35` (I.35): "In every spherical triangle whose two sides are unequal and less than a
semicircle, if from the angle contained by them two arcs are drawn to the remaining side which together are equal to
the two sides together, these arcs make with the sides unequal angles and cut off from the remaining side unequal
arcs; and both the greater angle and the greater arc cut off are at the smaller side." -/
def c32 : Prop :=
  ∀ A B G D E : E3, Tri A B G → arc A B < arc B G → arc A B + arc B G < π → Btw A G D → Btw A G E →
    arc A D < arc A E → arc B D + arc B E = arc A B + arc B G → sang B E G < sang B A D ∧ arc E G < arc A D

/-- `menelaus-sphaerica-i-35-cor` (I.35 corollary): "But if the sides of the triangle are greater than a semicircle,
then both the greater angle and the greater arc cut off will be at the greater side." -/
def c33 : Prop :=
  ∀ A B G D E : E3, Tri A B G → arc A B < arc B G → π < arc A B + arc B G → Btw A G D → Btw A G E →
    arc A D < arc A E → arc B D + arc B E = arc A B + arc B G → sang B A D < sang B E G ∧ arc A D < arc E G

/-! ### Book II -/

/-- `menelaus-sphaerica-ii-1` (II.1, problem): "From a point taken on a side of an obtuse-angled spherical
triangle, to draw an arc of a great circle [to the base] which comprehends an angle equal to the same obtuse angle."
(Triangle `ABΓ` obtuse at `A`, `ΓB, BA` together less than a semicircle, `Δ` on `BΓ`; the angle `ΔΘΓ` is made equal
to `BAΓ`.) -/
def c34 : Prop :=
  ∀ A B G D : E3, Tri A B G → π / 2 < sang A B G → arc A B + arc B G < π → Btw B G D →
    ∃ T : E3, Btw A G T ∧ sang T D G = sang A B G

/-- `menelaus-sphaerica-ii-2` (II.2): "In every spherical triangle having two acute angles, if a point is taken
either within the triangle or on one of the sides subtending those acute angles, we can draw from it to the side at
which the two acute angles are an arc of a great circle containing with it an angle equal to the angle contained by
the same and the remaining side of the triangle. ... I say also that if the arc `AB` is less than a quadrant, the arc
through the inner point `Δ` drawn to `AΓ` containing with it an angle equal to `BAΓ`, produced, meets `BΓ` between
`B` and `Γ`." -/
def c35 : Prop :=
  ∀ A B G : E3, Tri A B G → sang A B G < π / 2 → sang G A B < π / 2 →
    (∀ D : E3, Btw B G D → ∃ K : E3, Btw A G K ∧ sang K D G = sang A B G) ∧
    (∀ D : E3, Btw B A D → ∃ K : E3, Btw A G K ∧ sang K D A = sang G A B) ∧
    (∀ D : E3, Inside A B G D →
      (∃ K : E3, Btw A G K ∧ sang K D G = sang A B G) ∧ (∃ K : E3, Btw A G K ∧ sang K D A = sang G A B)) ∧
    (arc A B < π / 2 → ∀ D K : E3, Inside A B G D → Btw A G K → sang K D G = sang A B G →
      ∃ L : E3, Btw B G L ∧ Btw K L D)

/-- `menelaus-sphaerica-ii-3` (II.3): "If an angle of a spherical triangle is not greater than a right angle and each
side containing it is less than a quadrant, and a point is taken within the triangle through which two arcs of great
circles are drawn to the side subtending that angle, containing with it angles equal respectively to the remaining
angles of the triangle: each side of the quadrilateral at the vertex, cut off from the sides, is less than the side
opposite to it." (`ΘΔZ` with angle `ΔZΓ = A`, `Θ` on `BΓ`; `EΔI` with angle `ΔEA = Γ`, `I` on `AB`; then
`BΘ < ΔI` and `BI < ΘΔ`.) -/
def c36 : Prop :=
  ∀ A B G D Z T E I : E3, Tri A B G → sang B A G ≤ π / 2 → arc A B < π / 2 → arc B G < π / 2 →
    Inside A B G D → Btw A G Z → Btw B G T → Btw Z T D → sang Z D G = sang A B G →
    Btw A G E → Btw B A I → Btw E I D → sang E D A = sang G A B →
    arc B T < arc D I ∧ arc B I < arc T D

/-- `menelaus-sphaerica-ii-4` (II.4): "In a spherical triangle, if two legs are equal and the angle contained by
them not greater than a right angle and each of the remaining angles acute; and if on one leg two equal arcs are
taken, continuous or disjoint, and from their ends arcs of great circles are drawn to the base containing with it
angles equal to the angles at the base: the parts of the base will be unequal, the one adjacent to the undivided side
greater; and the two extreme arcs together will be equal to the two intermediate ones. And if equal arcs are taken
on the base and from their ends arcs are drawn to the other leg containing with the base angles equal to the angle at
the base: they cut off from that leg unequal segments, the one nearer the undivided leg less; and the undivided leg
together with the arc adjacent to the angle opposite it is less than the two intermediate arcs together." -/
def c37 : Prop :=
  ∀ A B G : E3, Tri A B G → arc A B = arc B G → sang B A G ≤ π / 2 → sang A B G < π / 2 →
    sang G A B < π / 2 →
    (∀ D E Z I T K : E3, Chain B G D E Z → arc B D = arc E Z → Drop A G (sang A B G) D I →
      Drop A G (sang A B G) E T → Drop A G (sang A B G) Z K →
      arc T K < arc A I ∧ arc A B + arc Z K = arc D I + arc E T) ∧
    (∀ D E Z I T K : E3, Chain A G D E Z → arc A D = arc E Z →
      Btw B G I → sang D I G = sang A B G → Btw B G T → sang E T G = sang A B G →
      Btw B G K → sang Z K G = sang A B G →
      arc B I < arc T K ∧ arc A B + arc Z K < arc D I + arc E T)

/-- `menelaus-sphaerica-ii-5` (II.5): "If in a spherical triangle an angle is not greater than a right angle, and the
arcs containing it are unequal, the greater not exceeding a quadrant; and if two equal arcs are taken anyhow on the
base, from whose ends arcs of circles are drawn to the greater arc containing with the base angles equal to that
contained by the base and the remaining arc: these cut off from the greater arc unequal segments, [`IB` less than
`ΘK`]; and the undivided arc with the one adjacent to the angle opposite it is less than the two intermediate arcs." -/
def c38 : Prop :=
  ∀ A B G D E Z I T K : E3, Tri A B G → sang B A G ≤ π / 2 → arc A B < arc B G → arc B G ≤ π / 2 →
    Chain A G D E Z → arc A D = arc E Z →
    Btw B G I → sang D I G = sang A B G → Btw B G T → sang E T G = sang A B G →
    Btw B G K → sang Z K G = sang A B G →
    arc B I < arc T K ∧ arc A B + arc Z K < arc D I + arc E T

/-- `menelaus-sphaerica-ii-6` (II.6): "If in a spherical triangle an angle is not greater than a right angle, the
arcs containing it unequal and the greater not exceeding a quadrant; and if from one of these arcs two equal arcs are
cut off, from whose ends arcs of great circles are drawn to the base making with it angles equal to the angle the
base contains with the remaining arc: they cut off from the base unequal segments, the one adjacent to the undivided
side greater. If the divided arc is the greater, the undivided arc with the drawn arc adjacent to the angle opposite
it is less than the two intermediate arcs; if the divided arc is the smaller, greater." -/
def c39 : Prop :=
  ∀ A B G D E Z I T K : E3, Tri A B G → sang B A G ≤ π / 2 → arc A B ≠ arc B G → arc A B ≤ π / 2 →
    arc B G ≤ π / 2 → Chain B G D E Z → arc B D = arc E Z →
    Drop A G (sang A B G) D I → Drop A G (sang A B G) E T → Drop A G (sang A B G) Z K →
    arc T K < arc A I ∧ (arc A B < arc B G → arc A B + arc Z K < arc D I + arc E T) ∧
      (arc B G < arc A B → arc D I + arc E T < arc A B + arc Z K)

/-- `menelaus-sphaerica-ii-7` (II.7): "If an angle of a spherical triangle is not greater than a right angle, and the
sides [unequal], the greater not exceeding a quadrant; and if from [the greater] arcs are drawn to the base containing
with it angles equal to the angle of the triangle under the base and the remaining side; and that remaining side
together with the third and least arc drawn is equal to the two intermediate arcs: these arcs cut off unequal
segments both from the base and from that side, those nearer the remaining undivided side greater." -/
def c40 : Prop :=
  ∀ A B G D E Z I T K : E3, Tri A B G → sang B A G ≤ π / 2 → arc A B < arc B G → arc B G ≤ π / 2 →
    Chain B G D E Z → Drop A G (sang A B G) D I → Drop A G (sang A B G) E T → Drop A G (sang A B G) Z K →
    arc A B + arc Z K = arc D I + arc E T → arc T K < arc A I ∧ arc E Z < arc B D

/-- `menelaus-sphaerica-ii-7-add` (II.7, the supplement to II.6): "What seems omitted in the sixth proposition may be
shown: if the divided side of the triangle is less than the undivided, the undivided side with the arc adjacent to the
angle opposite the undivided side is greater than the two remaining intermediate arcs. And if, the same being
supposed, the extreme arcs are equal to the intermediate together, the arc cut off from the smaller side adjacent to
the greater is less than the one adjacent to the angle opposite that greater side." (Divided side `AB`, the arcs drawn
to the base at the angle `Γ`.) -/
def c41 : Prop :=
  ∀ A B G D E Z I T K : E3, Tri A B G → sang B A G ≤ π / 2 → arc A B < arc B G → arc B G ≤ π / 2 →
    Chain B A D E Z → Drop G A (sang G A B) D I → Drop G A (sang G A B) E T → Drop G A (sang G A B) Z K →
    (arc B D = arc E Z → arc D I + arc E T < arc B G + arc Z K) ∧
    (arc B G + arc Z K = arc D I + arc E T → arc B D < arc E Z)

/-- `menelaus-sphaerica-ii-8` (II.8): "If an angle of a spherical triangle is not greater than a right angle, the arcs
containing it unequal, the greater not exceeding a quadrant; and from the greater three arcs of great circles are
drawn to the base, two of which contain with it angles equal to that under the base and the smaller side; and
segments are cut off from the greater side and from the base equal to those adjacent to the smaller side, and
through the points of division the third arc is drawn: the angle under that third arc and the base is greater than
that under the base and the smaller arc. ... And if [the first and the third] make angles equal to `A`, the rest
remaining, the remaining angle is less than `A`." -/
def c42 : Prop :=
  ∀ A B G D E Z I T K : E3, Tri A B G → sang B A G ≤ π / 2 → arc A B < arc B G → arc B G ≤ π / 2 →
    Chain B G D E Z → arc B D = arc E Z → Btw A G I → Btw A G T → Btw A G K → arc A T < arc A K →
    arc T K = arc A I →
    (sang I D G = sang A B G → sang T E G = sang A B G → sang A B G < sang K Z G) ∧
    (sang I D G = sang A B G → sang K Z G = sang A B G → sang T E G < sang A B G)

/-- `menelaus-sphaerica-ii-9` (II.9): "If each of the angles of a spherical triangle at the base is acute and each of
the arcs subtending them less than a quadrant; and on [one] of the same arcs equal arcs are taken, from whose ends
arcs are drawn to the base containing with it angles equal to that under the base and the undivided arc: these arcs
cut off from the base unequal portions, the one nearer the undivided arc of the triangle greater." (The proof takes
the equal arcs on `BΓ`, "which is not greater than the other".) -/
def c43 : Prop :=
  ∀ A B G D E Z I T K : E3, Tri A B G → sang A B G < π / 2 → sang G A B < π / 2 → arc A B < π / 2 →
    arc B G < π / 2 → arc B G ≤ arc A B → Chain B G D E Z → arc B D = arc E Z →
    Drop A G (sang A B G) D I → Drop A G (sang A B G) E T → Drop A G (sang A B G) Z K →
    arc T K < arc A I

/-- `menelaus-sphaerica-ii-10` (II.10): "If in a sphere there is a great circle which one of the parallel circles
touches, and two equal arcs are taken on it between the point of contact and the greatest of the parallels, and
through the ends of these arcs are described both parallel circles and great circles going out from the pole: the
parallels cut off from the circles drawn from the pole unequal arcs, of which the one nearer the greatest parallel is
greater than the more remote. And moreover [of the arcs of the greatest parallel], the one nearer the common section
of the oblique circle and the greatest parallel is less than the more remote." -/
def c44 : Prop :=
  ∀ (σ : ℝ) (T A Θ K L M : E3), (σ = 1 ∨ σ = -1) → OnS T → OnS A → 0 < inner ℝ A T → inner ℝ A T < 1 →
    Desc σ T A Θ → Desc σ T A K → Desc σ T A L → Desc σ T A M →
    arc A Θ < arc A K → arc A Θ < arc A L → arc A L < arc A M → arc Θ K = arc L M →
    arc T K - arc T Θ < arc T M - arc T L ∧ sang T L M < sang T Θ K

/-- `menelaus-sphaerica-ii-11` (II.11): "If two great circles in a sphere cut one another, and on one of them two arcs
are taken equally distant from the point of section of those circles, and through the ends of these arcs and through
the poles of either circle great circles pass: these circles cut off from the other of the first circles equal arcs."
(Circles `ABE` (through `Γ` and `u`) and `HΓΛ` (pole `n`); `ΓA = ΓE`, `ΓB = ΓΔ` on opposite sides of `Γ`.) -/
def c45 : Prop :=
  ∀ (G u n Z : E3) (a b : ℝ), OnS G → OnS u → OnS n → inner ℝ G u = 0 → inner ℝ G n = 0 → inner ℝ u n ≠ 0 →
    OnS Z → ((inner ℝ Z G = 0 ∧ inner ℝ Z u = 0) ∨ Z = n ∨ Z = -n) →
    0 < a → a < π → 0 < b → b < π → a ≠ b →
    ∀ H Θ K L : E3, Cut n Z (cos a • G + sin a • u) H → Cut n Z (cos b • G + sin b • u) Θ →
      Cut n Z (cos b • G - sin b • u) K → Cut n Z (cos a • G - sin a • u) L → arc H Θ = arc K L

/-- `menelaus-sphaerica-ii-12` (II.12): "If there is a great circle of the sphere which one of the parallels touches,
and between the point of contact and the greatest parallel two equal arcs are taken, and through the ends of the
arcs taken circles are drawn, some parallels, others great circles either passing through the poles of the parallels
or touching one and the same parallel smaller than the first and inclining to the same parts above the greatest
parallel as the oblique circle: the parallels so drawn cut off from the great circles drawn unequal arcs, the one
nearer the greatest parallel greater; and of the portions cut off on the greatest parallel those nearer the common
section of it with the oblique circle are less than those more remote." -/
def c46 : Prop :=
  ∀ (σ : ℝ) (T A Θ K L M : E3), (σ = 1 ∨ σ = -1) → OnS T → OnS A → 0 < inner ℝ A T → inner ℝ A T < 1 →
    Desc σ T A Θ → Desc σ T A K → Desc σ T A L → Desc σ T A M →
    arc A Θ < arc A K → arc A Θ < arc A L → arc A L < arc A M → arc Θ K = arc L M →
    (arc T K - arc T Θ < arc T M - arc T L ∧ sang T L M < sang T Θ K) ∧
    ∀ (ρ : ℝ) (PΘ PK PL PM Θ' L' NΘ NK NL NM : E3), 0 < ρ → ρ < arc T A →
      OnS PΘ → OnS PK → OnS PL → OnS PM → arc T PΘ = ρ → arc T PK = ρ → arc T PL = ρ → arc T PM = ρ →
      Desc σ T PΘ Θ → Desc σ T PK K → Desc σ T PL L → Desc σ T PM M →
      Desc σ T PΘ Θ' → arc T Θ' = arc T K → Desc σ T PL L' → arc T L' = arc T M →
      Desc σ T PΘ NΘ → inner ℝ NΘ T = 0 → Desc σ T PK NK → inner ℝ NK T = 0 →
      Desc σ T PL NL → inner ℝ NL T = 0 → Desc σ T PM NM → inner ℝ NM T = 0 →
      arc Θ Θ' < arc L L' ∧ arc NL NM < arc NΘ NK

/-- `menelaus-sphaerica-ii-13` (II.13): "If in a sphere there is a great circle which one of the parallels touches,
and between [the contact and] the greatest parallel two equal arcs are taken on it, through whose ends circles are
drawn, some parallels, others great circles touching one and the same parallel, larger than the first — nor need
their inclination be to the same parts as that of the first circle: then the parallels cut off from the great circles
drawn unequal arcs, of which the smaller is the one nearer the greatest parallel. The same great circles also cut off
from the greatest parallel unequal arcs, of which the one nearer the common section of the first great circle and the
greatest parallel is less than the more remote." -/
def c47 : Prop :=
  ∀ (σ τ : ℝ) (T A Θ K L M : E3), (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → OnS T → OnS A →
    0 < inner ℝ A T → inner ℝ A T < 1 →
    Desc σ T A Θ → Desc σ T A K → Desc σ T A L → Desc σ T A M →
    arc A Θ < arc A K → arc A Θ < arc A L → arc A L < arc A M → arc Θ K = arc L M →
    ∀ (ρ : ℝ) (PΘ PK PL PM Θ' L' NΘ NK NL NM : E3), arc T A < ρ → ρ < π / 2 →
      OnS PΘ → OnS PK → OnS PL → OnS PM → arc T PΘ = ρ → arc T PK = ρ → arc T PL = ρ → arc T PM = ρ →
      Desc τ T PΘ Θ → Desc τ T PK K → Desc τ T PL L → Desc τ T PM M →
      Desc τ T PΘ Θ' → arc T Θ' = arc T K → Desc τ T PL L' → arc T L' = arc T M →
      Desc τ T PΘ NΘ → inner ℝ NΘ T = 0 → Desc τ T PK NK → inner ℝ NK T = 0 →
      Desc τ T PL NL → inner ℝ NL T = 0 → Desc τ T PM NM → inner ℝ NM T = 0 →
      arc L L' < arc Θ Θ' ∧ arc NL NM < arc NΘ NK

/-! ### Book III.1 -/

/-- `menelaus-sphaerica-iii-1` (III.1): "Let there be on the surface of a sphere two arcs of great circles `NME`,
`NΔA`, between which two other arcs `EΘΔ`, `AΘM` are drawn meeting one another at `Θ`: I say that the sine of the
arc `NΔ` is to the sine of the arc `ΔA` in the ratio compounded of that which the sine of `NE` has to the sine of
`EM` and that which the sine of `MΘ` has to the sine of `ΘA`." -/
def c48 : Prop :=
  ∀ N E A M D Θ : E3, Tri N E A → Btw N E M → Btw N A D → Btw E D Θ → Btw A M Θ →
    sin (arc N D) / sin (arc D A) = (sin (arc N E) / sin (arc E M)) * (sin (arc M Θ) / sin (arc Θ A))

/-- `menelaus-sphaerica-iii-1-par` (III.1, parallel case): "Now put the straight line `ΞΛ` parallel to `MN` ... the
sine of `NΔ` is to the sine of `ΔA` as `MΘ`'s sine to `ΘA`'s; so the ratio of the sine of `NΔ` to that of `ΔA` is
compounded of the ratio of the sine of `MΘ` to that of `ΘA` and that of the sine of `NE` to that of `EM`, which in
this case, where the arcs `EM`, `NE` together equal a semicircle, is a ratio of equality." (`Ξ` is where the radius
to `Δ` meets the chord `NA`, `Λ` where the radius to `Θ` meets the chord `MA`.) -/
def c49 : Prop :=
  ∀ N E A M D Θ Ξ L : E3, Tri N E A → Btw N E M → Btw N A D → Btw E D Θ → Btw A M Θ →
    (∃ s : ℝ, 0 < s ∧ Ξ = s • D) → (∃ u : ℝ, 0 < u ∧ u < 1 ∧ Ξ = (1 - u) • N + u • A) →
    (∃ s : ℝ, 0 < s ∧ L = s • Θ) → (∃ v : ℝ, 0 < v ∧ v < 1 ∧ L = (1 - v) • M + v • A) →
    (∃ k : ℝ, Ξ - L = k • (N - M)) →
    arc N E + arc E M = π ∧ sin (arc N E) / sin (arc E M) = 1 ∧
      sin (arc N D) / sin (arc D A) = (sin (arc N E) / sin (arc E M)) * (sin (arc M Θ) / sin (arc Θ A))

/-- `menelaus-sphaerica-iii-1-alt` (III.1, further form, p. 82): "From the same diagram it can be proved that the sine
of the arc `ΔA` is to the sine of the arc `ΔN` in the ratio compounded of the ratio of the sine of `AΘ` to the sine of
`ΘM` and of the ratio of the sine of `ME` to the sine of `EN` ... by inversion." -/
def c50 : Prop :=
  ∀ N E A M D Θ : E3, Tri N E A → Btw N E M → Btw N A D → Btw E D Θ → Btw A M Θ →
    sin (arc D A) / sin (arc D N) = (sin (arc A Θ) / sin (arc Θ M)) * (sin (arc M E) / sin (arc E N))

/-! ### Proofs -/

namespace Hb

lemma arc_comm (P Q : E3) : arc P Q = arc Q P := angle_comm P Q

lemma inner_one {P : E3} (hP : OnS P) : inner ℝ P P = 1 := by
  rw [real_inner_self_eq_norm_sq, hP]; norm_num

lemma cos_arc {P Q : E3} (hP : OnS P) (hQ : OnS Q) : cos (arc P Q) = inner ℝ P Q := by
  rw [arc, cos_angle, hP, hQ]; simp

lemma arc_eq {P Q : E3} (hP : OnS P) (hQ : OnS Q) : arc P Q = arccos (inner ℝ P Q) := by
  rw [arc, angle, hP, hQ]; simp

lemma sin_arc_nonneg (P Q : E3) : 0 ≤ sin (arc P Q) :=
  sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)

lemma sin_arc_sqrt {X Z : E3} (hX : OnS X) (hZ : OnS Z) :
    sin (arc X Z) = √(1 - inner ℝ X Z ^ 2) := by
  have h2 : sin (arc X Z) ^ 2 = 1 - inner ℝ X Z ^ 2 := by rw [sin_sq, cos_arc hX hZ]
  rw [← h2, Real.sqrt_sq (sin_arc_nonneg X Z)]

lemma sin_lin {X Y Z : E3} (hX : OnS X) (hY : OnS Y) (hZ : OnS Z) {a b : ℝ} (h : Z = a • X + b • Y) :
    sin (arc X Z) = |b| * √(1 - inner ℝ X Y ^ 2) := by
  rw [sin_arc_sqrt hX hZ]
  have hXX := inner_one hX
  have hYY := inner_one hY
  have hZZ := inner_one hZ
  have e1 : inner ℝ X Z = a + b * inner ℝ X Y := by
    rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, hXX]; ring
  have e2 : (1 : ℝ) = a ^ 2 + 2 * a * b * inner ℝ X Y + b ^ 2 := by
    rw [← hZZ, h]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hXX, hYY,
      real_inner_comm X Y]
    ring
  rw [e1, show 1 - (a + b * inner ℝ X Y) ^ 2 = b ^ 2 * (1 - inner ℝ X Y ^ 2) by linear_combination e2,
    Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq_eq_abs]

lemma S_pos {X Y : E3} (hX : OnS X) (hY : OnS Y) (h : ∀ a b : ℝ, a • X + b • Y = 0 → b = 0) :
    0 < √(1 - inner ℝ X Y ^ 2) := by
  apply Real.sqrt_pos.2
  by_contra hle
  replace hle := not_lt.mp hle
  have hXX := inner_one hX
  have hYY := inner_one hY
  have e : ‖Y - inner ℝ X Y • X‖ ^ 2 = 1 - inner ℝ X Y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hXX, hYY,
      real_inner_comm X Y]
    ring
  have h0 : Y - inner ℝ X Y • X = 0 := by
    have : ‖Y - inner ℝ X Y • X‖ ^ 2 ≤ 0 := by rw [e]; exact hle
    have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    exact norm_eq_zero.1 this
  have := h (-inner ℝ X Y) 1 (by rw [neg_smul, one_smul, ← h0]; abel)
  norm_num at this

lemma men_core {N E A M D Θ : E3} (hT : Tri N E A) (h1 : Btw N E M) (h2 : Btw N A D) (h3 : Btw E D Θ)
    (h4 : Btw A M Θ) :
    ∃ α β c d p q S1 S2 S3 : ℝ, 0 < α ∧ 0 < β ∧ 0 < c ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < S1 ∧ 0 < S2 ∧
      0 < S3 ∧ M = α • N + β • E ∧ D = c • N + d • A ∧ Θ = p • A + q • M ∧ d * α * q = c * p ∧
      sin (arc N D) = d * S1 ∧ sin (arc D A) = c * S1 ∧ sin (arc N E) = S2 ∧ sin (arc E M) = α * S2 ∧
      sin (arc M Θ) = p * S3 ∧ sin (arc Θ A) = q * S3 := by
  obtain ⟨hN, hE, hA, hI⟩ := hT
  obtain ⟨hM, α, β, hα, hβ, hMe⟩ := h1
  obtain ⟨hD, c, d, hc, hd, hDe⟩ := h2
  obtain ⟨hΘ, r, s, hr, hs, hΘ1⟩ := h3
  obtain ⟨-, p, q, hp, hq, hΘ2⟩ := h4
  have key : (q * α - s * c) • N + (q * β - r) • E + (p - s * d) • A = 0 := by
    have : p • A + q • (α • N + β • E) = r • E + s • (c • N + d • A) := by
      rw [← hMe, ← hDe, ← hΘ2, ← hΘ1]
    calc (q * α - s * c) • N + (q * β - r) • E + (p - s * d) • A
        = p • A + q • (α • N + β • E) - (r • E + s • (c • N + d • A)) := by module
      _ = 0 := sub_eq_zero.2 this
  obtain ⟨k1, -, k3⟩ := hI _ _ _ key
  have hNA : ∀ a b : ℝ, a • N + b • A = 0 → b = 0 := fun a b h =>
    (hI a 0 b (by rw [zero_smul, add_zero]; exact h)).2.2
  have hNE : ∀ a b : ℝ, a • N + b • E = 0 → b = 0 := fun a b h =>
    (hI a b 0 (by rw [zero_smul, add_zero]; exact h)).2.1
  have hAM : ∀ a b : ℝ, a • A + b • M = 0 → b = 0 := fun a b h => by
    have := hI (b * α) (b * β) a (by
      calc (b * α) • N + (b * β) • E + a • A = a • A + b • (α • N + β • E) := by module
        _ = 0 := by rw [← hMe]; exact h)
    have h0 : b * α = 0 := this.1
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact h0
    · exact absurd h0 hα.ne'
  refine ⟨α, β, c, d, p, q, _, _, _, hα, hβ, hc, hd, hp, hq, S_pos hN hA hNA, S_pos hN hE hNE,
    S_pos hA hM hAM, hMe, hDe, hΘ2, by linear_combination d * k1 - c * k3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sin_lin hN hA hD hDe, abs_of_pos hd]
  · rw [arc_comm, sin_lin hA hN hD (a := d) (b := c) (by rw [hDe, add_comm]), abs_of_pos hc,
      real_inner_comm]
  · rw [sin_arc_sqrt hN hE]
  · rw [sin_lin hE hN hM (a := β) (b := α) (by rw [hMe, add_comm]), abs_of_pos hα, real_inner_comm]
  · rw [sin_lin hM hA hΘ (a := q) (b := p) (by rw [hΘ2, add_comm]), abs_of_pos hp, real_inner_comm]
  · rw [arc_comm, sin_lin hA hM hΘ hΘ2, abs_of_pos hq]

/-- The half-turn about the axis through `G`. -/
noncomputable def R (G v : E3) : E3 := (2 * inner ℝ v G) • G - v

lemma R_inner {G : E3} (hG : OnS G) (v w : E3) : inner ℝ (R G v) (R G w) = inner ℝ v w := by
  have := inner_one hG
  simp only [R, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, this,
    real_inner_comm G v, real_inner_comm G w]
  ring

lemma R_norm {G : E3} (hG : OnS G) (v : E3) : ‖R G v‖ = ‖v‖ := by
  have h : ‖R G v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, R_inner hG]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

lemma R_angle {G : E3} (hG : OnS G) (v w : E3) : angle (R G v) (R G w) = angle v w := by
  unfold angle; rw [R_inner hG, R_norm hG, R_norm hG]

lemma R_lin (G : E3) (a b : ℝ) (v w : E3) : R G (a • v + b • w) = a • R G v + b • R G w := by
  simp only [R, inner_add_left, real_inner_smul_left]
  module

lemma cut_unique {n Z X Y Y' : E3} (h1 : Cut n Z X Y) (h2 : Cut n Z X Y') (hX : inner ℝ X n ≠ 0) :
    Y = Y' := by
  obtain ⟨hY, hYn, α, β, hβ, e⟩ := h1
  obtain ⟨hY', hY'n, α', β', hβ', e'⟩ := h2
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hYn
  rw [e', inner_add_left, real_inner_smul_left, real_inner_smul_left] at hY'n
  have hz : inner ℝ Z n ≠ 0 := by
    intro hz; rw [hz] at hYn
    have : β * inner ℝ X n = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hβ.ne' h
    · exact hX h
  have hab : α * β' = α' * β := by
    have : inner ℝ Z n * (α * β' - α' * β) = 0 := by linear_combination β' * hYn - β * hY'n
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hz
    · linarith
  have hab' : β' * α = β * α' := by linarith
  have hs : β' • Y = β • Y' := by
    rw [e, e', smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hab', mul_comm β' β]
  have hn : β' = β := by
    have := congrArg norm hs
    rw [norm_smul, norm_smul, show ‖Y‖ = 1 from hY, show ‖Y'‖ = 1 from hY', Real.norm_of_nonneg hβ'.le, Real.norm_of_nonneg hβ.le] at this
    linarith
  rw [hn] at hs
  exact smul_right_injective E3 hβ.ne' hs

lemma cut_R {G n Z X Y : E3} (hG : OnS G) (hGn : inner ℝ G n = 0) (hZ : R G Z = -Z) (h : Cut n Z X Y) :
    Cut n Z (R G X) (R G Y) := by
  obtain ⟨hY, hYn, a, b, hb, e⟩ := h
  refine ⟨by unfold OnS; rw [R_norm hG]; exact hY, ?_, -a, b, hb, ?_⟩
  · simp [R, inner_sub_left, real_inner_smul_left, hGn, hYn]
  · rw [e, R_lin, hZ, smul_neg, neg_smul]

/-- A point of `E3` from its coordinates. -/
noncomputable def P (x y z : ℝ) : E3 := !₂[x, y, z]

lemma smul_P (r x y z : ℝ) : r • P x y z = P (r * x) (r * y) (r * z) := by
  ext i; fin_cases i <;> simp [P]

lemma add_P (x y z x' y' z' : ℝ) : P x y z + P x' y' z' = P (x + x') (y + y') (z + z') := by
  ext i; fin_cases i <;> simp [P]

lemma sub_P (x y z x' y' z' : ℝ) : P x y z - P x' y' z' = P (x - x') (y - y') (z - z') := by
  ext i; fin_cases i <;> simp [P]

lemma P_ext {x y z x' y' z' : ℝ} (h0 : x = x') (h1 : y = y') (h2 : z = z') :
    P x y z = P x' y' z' := by rw [h0, h1, h2]

lemma P_eq_zero {x y z : ℝ} (h : P x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨by simpa [P] using congrArg (fun v : E3 => v 0) h, by simpa [P] using congrArg (fun v : E3 => v 1) h,
    by simpa [P] using congrArg (fun v : E3 => v 2) h⟩

lemma inner_P (a b c d e f : ℝ) : inner ℝ (P a b c) (P d e f) = a * d + b * e + c * f := by
  simp [P, PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma norm_P {x y z r : ℝ} (h : x * x + y * y + z * z = r * r) (hr : 0 ≤ r) : ‖P x y z‖ = r := by
  have h2 : ‖P x y z‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_P, h]; ring
  exact (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 h2

lemma onS_P {x y z : ℝ} (h : x * x + y * y + z * z = 1) : OnS (P x y z) :=
  norm_P (r := 1) (by rw [h]; norm_num) zero_le_one

end Hb

theorem c48_true : c48 := by
  intro N E A M D Θ hT h1 h2 h3 h4
  obtain ⟨α, β, c, d, p, q, S1, S2, S3, hα, hβ, hc, hd, hp, hq, hS1, hS2, hS3, -, -, -, hk,
    e1, e2, e3, e4, e5, e6⟩ := men_core hT h1 h2 h3 h4
  rw [e1, e2, e3, e4, e5, e6]
  field_simp
  linear_combination hk

theorem c50_true : c50 := by
  intro N E A M D Θ hT h1 h2 h3 h4
  obtain ⟨α, β, c, d, p, q, S1, S2, S3, hα, hβ, hc, hd, hp, hq, hS1, hS2, hS3, -, -, -, hk,
    e1, e2, e3, e4, e5, e6⟩ := men_core hT h1 h2 h3 h4
  rw [arc_comm D N, arc_comm A Θ, arc_comm Θ M, arc_comm M E, arc_comm E N, e1, e2, e3, e4, e5, e6]
  field_simp
  linear_combination -hk

theorem c49_true : c49 := by
  intro N E A M D Θ Ξ L hT h1 h2 h3 h4 ⟨σ, hσ, hΞ1⟩ ⟨u, hu0, hu1, hΞ2⟩ ⟨τ, hτ, hL1⟩ ⟨v, hv0, hv1, hL2⟩ ⟨k, hk⟩
  obtain ⟨α, β, c, d, p, q, S1, S2, S3, hα, hβ, hc, hd, hp, hq, hS1, hS2, hS3, hMe, hDe, hΘe, hk',
    e1, e2, e3, e4, e5, e6⟩ := men_core hT h1 h2 h3 h4
  have hT' := hT
  obtain ⟨hN, hE, hA, hI⟩ := hT'
  have hM := h1.1
  -- `σ Δ = (1-u) N + u A`
  obtain ⟨a1, -, a3⟩ := hI (σ * c - (1 - u)) 0 (σ * d - u) (by
    have : σ • (c • N + d • A) = (1 - u) • N + u • A := by rw [← hDe, ← hΞ1, ← hΞ2]
    calc (σ * c - (1 - u)) • N + (0 : ℝ) • E + (σ * d - u) • A
        = σ • (c • N + d • A) - ((1 - u) • N + u • A) := by module
      _ = 0 := sub_eq_zero.2 this)
  -- `τ Θ = (1-v) M + v A`
  obtain ⟨b1, b2, b3⟩ := hI (τ * q * α - (1 - v) * α) (τ * q * β - (1 - v) * β) (τ * p - v) (by
    have : τ • (p • A + q • (α • N + β • E)) = (1 - v) • (α • N + β • E) + v • A := by
      rw [← hMe, ← hΘe, ← hL1, ← hL2]
    calc (τ * q * α - (1 - v) * α) • N + (τ * q * β - (1 - v) * β) • E + (τ * p - v) • A
        = τ • (p • A + q • (α • N + β • E)) - ((1 - v) • (α • N + β • E) + v • A) := by module
      _ = 0 := sub_eq_zero.2 this)
  -- the parallel
  obtain ⟨c1, c2, c3⟩ := hI ((1 - u) - (1 - v) * α - (k - k * α)) (-(1 - v) * β + k * β) (u - v) (by
    have : (1 - u) • N + u • A - ((1 - v) • (α • N + β • E) + v • A) = k • (N - (α • N + β • E)) := by
      rw [← hMe, ← hΞ2, ← hL2, hk]
    calc ((1 - u) - (1 - v) * α - (k - k * α)) • N + (-(1 - v) * β + k * β) • E + (u - v) • A
        = ((1 - u) • N + u • A - ((1 - v) • (α • N + β • E) + v • A)) - k • (N - (α • N + β • E)) := by
          module
      _ = 0 := sub_eq_zero.2 this)
  have hτq : τ * q = 1 - v := by
    have : (τ * q - (1 - v)) * α = 0 := by linear_combination b1
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hα.ne'
  have huv : u = v := by linarith
  have hσc : σ * c = 1 - u := by linarith
  have hσd : σ * d = u := by linarith
  have hτp : τ * p = v := by linarith
  have e1' : d * (1 - u) = c * u := by linear_combination (-d) * hσc + c * hσd
  have e2' : p * (1 - u) = q * u := by rw [huv]; linear_combination (-p) * hτq + q * hτp
  have hdq : d * q = c * p := by
    have e : d * q * (1 - u) = c * p * (1 - u) := by linear_combination q * e1' - c * e2'
    have h1u : (1 - u) ≠ 0 := by linarith
    exact mul_right_cancel₀ h1u e
  have hα1 : α = 1 := by
    have : d * q * (α - 1) = 0 := by linear_combination hk' - hdq
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos hd hq).ne'
    · linarith
  -- `M = N + β E`, so `⟪N, E⟫ = -β/2` and `⟪E, M⟫ = β/2`.
  have hNE : inner ℝ N E = -β / 2 := by
    have h := inner_one hM
    rw [hMe, hα1, one_smul] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_one hN,
      inner_one hE, real_inner_comm N E] at h
    have h' : β * (2 * inner ℝ N E + β) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd h0 hβ.ne'
    · linarith
  have hEM : inner ℝ E M = β / 2 := by
    rw [hMe, hα1, one_smul, inner_add_right, real_inner_smul_right, inner_one hE, real_inner_comm N E, hNE]; ring
  have hsum : arc N E + arc E M = π := by
    rw [arc_eq hN hE, arc_eq hE hM, hNE, hEM, show β / 2 = -(-β / 2) by ring, Real.arccos_neg]; ring
  have hsin : sin (arc E M) = sin (arc N E) := by
    rw [show arc E M = π - arc N E by linarith, Real.sin_pi_sub]
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsin, e3]; exact div_self hS2.ne'
  · rw [e1, e2, e3, e4, e5, e6]
    field_simp
    linear_combination hk'

theorem c45_true : c45 := by
  intro G u n Z a b hG hu hn hGu hGn hun hZ hZp ha0 ha1 hb0 hb1 hab H Θ K L hH hΘ hK hL
  have hGG := inner_one hG
  have hZG : inner ℝ Z G = 0 := by
    rcases hZp with ⟨h, -⟩ | rfl | rfl
    · exact h
    · rw [real_inner_comm]; exact hGn
    · rw [inner_neg_left, real_inner_comm, hGn, neg_zero]
  have hRZ : R G Z = -Z := by simp [R, hZG]
  have hRpm : ∀ t : ℝ, R G (cos t • G + sin t • u) = cos t • G - sin t • u := by
    intro t
    simp only [R, inner_add_left, real_inner_smul_left, hGG, real_inner_comm G u, hGu]
    module
  have hnX : ∀ t : ℝ, 0 < t → t < π → inner ℝ (cos t • G - sin t • u) n ≠ 0 := by
    intro t h0 h1
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hGn]
    have := Real.sin_pos_of_pos_of_lt_pi h0 h1
    intro h
    have : sin t * inner ℝ u n = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact hun h
  have hK' : K = R G Θ := cut_unique hK (by rw [← hRpm b]; exact cut_R hG hGn hRZ hΘ) (hnX b hb0 hb1)
  have hL' : L = R G H := cut_unique hL (by rw [← hRpm a]; exact cut_R hG hGn hRZ hH) (hnX a ha0 ha1)
  rw [hK', hL']; unfold arc; rw [R_angle hG, angle_comm]

open Hb in
/-- The corollary to I.34 as written fails: when the two sides exceed a semicircle the arc cut off at the greater
side is the smaller one. Counterexample: `B` the pole `(0,0,1)`, `A = (60/169, 144/169, -5/13)`,
`Γ = (4/13, -48/65, -3/5)`, and `Δ = E = (60/109, 0, -91/109)` on `AΓ` bisecting the angle at `B` (each half has
cosine `5/13`). Then `cos AB = -5/13`, `cos BΓ = -3/5`, `cos AΔ = 9515/18421 < cos ΔΓ = 4749/7085`, so `ΔΓ < AΔ`. -/
theorem c31_false : ¬ c31 := by
  intro h
  have hB : OnS (P 0 0 1) := onS_P (by norm_num)
  have hA : OnS (P (60 / 169) (144 / 169) (-5 / 13)) := onS_P (by norm_num)
  have hG : OnS (P (4 / 13) (-48 / 65) (-3 / 5)) := onS_P (by norm_num)
  have hD : OnS (P (60 / 109) 0 (-91 / 109)) := onS_P (by norm_num)
  have hTri : Tri (P (60 / 169) (144 / 169) (-5 / 13)) (P 0 0 1) (P (4 / 13) (-48 / 65) (-3 / 5)) := by
    refine ⟨hA, hB, hG, fun r s t hrst => ?_⟩
    rw [smul_P, smul_P, smul_P, add_P, add_P] at hrst
    obtain ⟨h0, h1, h2⟩ := P_eq_zero hrst
    refine ⟨by linarith, by linarith, by linarith⟩
  have hBtw : Btw (P (60 / 169) (144 / 169) (-5 / 13)) (P (4 / 13) (-48 / 65) (-3 / 5))
      (P (60 / 109) 0 (-91 / 109)) := by
    refine ⟨hD, 169 / 218, 195 / 218, by norm_num, by norm_num, ?_⟩
    rw [smul_P, smul_P, add_P]; exact P_ext (by norm_num) (by norm_num) (by norm_num)
  have v1 : P (60 / 169) (144 / 169) (-5 / 13) - inner ℝ (P 0 0 1) (P (60 / 169) (144 / 169) (-5 / 13)) • P 0 0 1
      = P (60 / 169) (144 / 169) 0 := by
    rw [inner_P, smul_P, sub_P]; exact P_ext (by norm_num) (by norm_num) (by norm_num)
  have v2 : P (60 / 109) 0 (-91 / 109) - inner ℝ (P 0 0 1) (P (60 / 109) 0 (-91 / 109)) • P 0 0 1
      = P (60 / 109) 0 0 := by
    rw [inner_P, smul_P, sub_P]; exact P_ext (by norm_num) (by norm_num) (by norm_num)
  have v3 : P (4 / 13) (-48 / 65) (-3 / 5) - inner ℝ (P 0 0 1) (P (4 / 13) (-48 / 65) (-3 / 5)) • P 0 0 1
      = P (4 / 13) (-48 / 65) 0 := by
    rw [inner_P, smul_P, sub_P]; exact P_ext (by norm_num) (by norm_num) (by norm_num)
  have n1 : ‖P (60 / 169) (144 / 169) 0‖ = 12 / 13 := norm_P (by norm_num) (by norm_num)
  have n2 : ‖P (60 / 109) 0 0‖ = 60 / 109 := norm_P (by norm_num) (by norm_num)
  have n3 : ‖P (4 / 13) (-48 / 65) 0‖ = 4 / 5 := norm_P (by norm_num) (by norm_num)
  have hang : sang (P 0 0 1) (P (60 / 169) (144 / 169) (-5 / 13)) (P (60 / 109) 0 (-91 / 109)) =
      sang (P 0 0 1) (P (60 / 109) 0 (-91 / 109)) (P (4 / 13) (-48 / 65) (-3 / 5)) := by
    unfold sang angle
    rw [v1, v2, v3, n1, n2, n3, inner_P, inner_P]
    congr 1; norm_num
  have hAB : arc (P (60 / 169) (144 / 169) (-5 / 13)) (P 0 0 1) = arccos (-5 / 13) := by
    rw [arc_eq hA hB, inner_P]; norm_num
  have hBG : arc (P 0 0 1) (P (4 / 13) (-48 / 65) (-3 / 5)) = arccos (-3 / 5) := by
    rw [arc_eq hB hG, inner_P]; norm_num
  have hlt : arccos (-5 / 13) < arccos (-3 / 5) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hpi : π < arccos (-5 / 13) + arccos (-3 / 5) := by
    rw [show (-5 / 13 : ℝ) = -(5 / 13) by norm_num, show (-3 / 5 : ℝ) = -(3 / 5) by norm_num,
      Real.arccos_neg, Real.arccos_neg]
    have := Real.arccos_lt_pi_div_two.2 (show (0 : ℝ) < 5 / 13 by norm_num)
    have := Real.arccos_lt_pi_div_two.2 (show (0 : ℝ) < 3 / 5 by norm_num)
    linarith
  have := (h _ _ _ _ _ hTri (by rw [hAB, hBG]; exact hlt) (by rw [hAB, hBG]; exact hpi) hBtw hBtw hang).1
  rw [arc_eq hA hD, arc_eq hD hG, inner_P, inner_P] at this
  norm_num at this
  have h2 : arccos (4749 / 7085 : ℝ) < arccos (9515 / 18421) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  linarith

end OldestOpen.Listed.r4u07
