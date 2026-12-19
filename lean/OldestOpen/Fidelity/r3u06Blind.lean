import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u06, independent statements (Euclid, *Phaenomena* 9–18; Euclid's *Porisms* and *Surface loci* via Pappus;
Zhuangzi; ps.-Aristotle, *Mechanica*; Aratus, *Phaenomena* 462–543)

Statements only. Conventions not fixed by the rules:

* Celestial sphere (Euclid, Aratus): the unit sphere about the origin, axis the third coordinate axis, north pole
  `(0,0,1)` (all claims are invariant under rotations, so this placing loses no generality). The zodiac is the
  great circle `ecl ε l = (cos l, sin l cos ε, sin l sin ε)`, `ε` the obliquity; longitude `l` runs in the order of
  the signs: Aries begins at `0`, Cancer at `π/2` (summer tropic junction), Libra at `π`, Capricorn at `3π/2`
  (winter tropic junction). The tropics are the parallels at heights `± sin ε` (those the zodiac touches), the
  equator the parallel at height `0`. The horizon of latitude `φ` has normal `(cos φ, 0, sin φ)`: altitude
  `alt φ p = cos φ p₀ + sin φ p₂`; visible means altitude `> 0`. The daily rotation turns the sphere by `t` about
  the axis (`spin t`), so one revolution takes `2π`.
* The "cosmos" of Euclid's *Phaenomena* 9 (north pole above the horizon, greatest always-visible circle less than
  the summer tropic) is `Kosmos ε φ : 0 < ε ∧ 0 < φ ∧ φ + ε < π/2`; it is assumed throughout Props. 9–18.
  Prop. 14's condition (the pole of the horizon, i.e. the zenith, lies between the arctic circle and the summer
  tropic) is `ZenithBetween ε φ : ε < φ ∧ φ < π/2 - φ`; Props. 16–18 (whose proofs use 14) assume it too.
* Arcs of the zodiac are `zArc ε a b`, the points of longitude in `[a, b]` (`b - a ≤ π`). Equal arcs have equal
  length; the arc opposite `[a, a+d]` is `[a+π, a+π+d]`. The distance of an arc from a point of the zodiac is that
  of its midpoint. Arcs equidistant from a tropic junction on either side are mirror images under `l ↦ π - l`
  (the same map for both junctions); arcs on either side of the equator equidistant from it are mirror images
  under `l ↦ -l`.
* Rising time of an arc: the least turn taking it from lying wholly in the closed invisible hemisphere to lying
  wholly in the closed visible one; setting time the reverse. The time in which an arc "crosses the visible
  (invisible) hemisphere" is the measure of the set of times in one revolution at which some point of the arc is
  visible (invisible), i.e. from the moment it begins to rise (set) until it has wholly set (risen).
* Porisms and Pappus: "given" as in R14 (`Constructible` from a set `S` of data points). The conic sections are
  defined by their Apollonian symptoms on an axis `ΘH` (foot `D` of the ordinate): ellipse `ΘD·DH = c·DΓ²` with `D`
  on the segment `ΘH`; hyperbola the same with `D` off the open segment (both branches); parabola with vertex `Z`,
  axis towards `W`, parameter `p`: `DΓ² = p·ZD` with `D` on the ray `ZW`.
* *Mechanica*: only the mathematics is stated (claims about forces, levers, mirrors and shadows are physics). The
  path of a point at distance `r` from the centre of a rotation by angle `θ` has length `r θ`; the "size" of a
  circle is its diameter (equivalently radius); lengths of curves are 1-dimensional Hausdorff measure. In Ch. 5 the
  "equal angle" stands between two equal lines (two positions of the rudder). In Ch. 23 the text has "B towards Δ";
  since the motion is on `AB` and the text concludes that B traverses the diagonal `BΓ`, B moves towards A; the
  angle at A is obtuse, as the text says A traverses the lesser diagonal; "many times" is stated as "greater".
* Aratus 541–543: the line cut off by the eye's ray is read as the radius of the circle.
-/

namespace OldestOpen.Listed.r3u06.Blind

open OldestOpen.Euclid EuclideanGeometry Real MeasureTheory

/-! ## The celestial sphere -/

/-- The point of the zodiac at longitude `l` (obliquity `ε`). -/
noncomputable def ecl (ε l : ℝ) : Fin 3 → ℝ := ![cos l, sin l * cos ε, sin l * sin ε]

/-- The daily rotation by angle `t` about the axis. -/
noncomputable def spin (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![cos t * p 0 + sin t * p 1, -sin t * p 0 + cos t * p 1, p 2]

/-- Altitude above the horizon of latitude `φ`. -/
noncomputable def alt (φ : ℝ) (p : Fin 3 → ℝ) : ℝ := cos φ * p 0 + sin φ * p 2

/-- The arc of the zodiac from longitude `a` to `b`. -/
noncomputable def zArc (ε a b : ℝ) : Set (Fin 3 → ℝ) := ecl ε '' Set.Icc a b

/-- Euclid's cosmos (Prop. 9). -/
def Kosmos (ε φ : ℝ) : Prop := 0 < ε ∧ 0 < φ ∧ φ + ε < π / 2

/-- The zenith lies between the arctic circle and the summer tropic (Prop. 14). -/
def ZenithBetween (ε φ : ℝ) : Prop := ε < φ ∧ φ < π / 2 - φ

/-- Rising time of an arc. -/
noncomputable def riseT (φ : ℝ) (A : Set (Fin 3 → ℝ)) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ ∃ t₀ : ℝ, (∀ x ∈ A, alt φ (spin t₀ x) ≤ 0) ∧ ∀ x ∈ A, 0 ≤ alt φ (spin (t₀ + T) x)}

/-- Setting time of an arc. -/
noncomputable def setT (φ : ℝ) (A : Set (Fin 3 → ℝ)) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ ∃ t₀ : ℝ, (∀ x ∈ A, 0 ≤ alt φ (spin t₀ x)) ∧ ∀ x ∈ A, alt φ (spin (t₀ + T) x) ≤ 0}

/-- Time in which an arc crosses the visible hemisphere. -/
noncomputable def visT (φ : ℝ) (A : Set (Fin 3 → ℝ)) : ℝ :=
  (volume {t ∈ Set.Ico 0 (2 * π) | ∃ x ∈ A, 0 < alt φ (spin t x)}).toReal

/-- Time in which an arc crosses the invisible hemisphere. -/
noncomputable def invT (φ : ℝ) (A : Set (Fin 3 → ℝ)) : ℝ :=
  (volume {t ∈ Set.Ico 0 (2 * π) | ∃ x ∈ A, alt φ (spin t x) < 0}).toReal

/-! ## Euclid, *Phaenomena* 9–18 -/

/-- `c01` (Prop. 9): semicircles not beginning on the same parallel rise in unequal times, longest the one after
Cancer, less those successively after it, least the one after Capricorn; those beginning on the same parallel rise
in equal times. -/
def c01 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ →
    let R := fun a : ℝ => riseT φ (zArc ε a (a + π))
    (∀ a a' : ℝ, sin a ≠ sin a' → R a ≠ R a') ∧ (∀ a a' : ℝ, sin a = sin a' → R a = R a') ∧
    (∀ a : ℝ, R a ≤ R (π / 2)) ∧ (∀ a : ℝ, R (3 * π / 2) ≤ R a) ∧
    (∀ a a' : ℝ, π / 2 ≤ a → a < a' → a' ≤ 3 * π / 2 → R a' < R a)

/-- `c02` (Prop. 10): two semicircles with a common arc; if they rise in unequal times, the opposite remaining
arcs rise in unequal times, with the same difference; if in equal times, so do the remaining arcs. -/
def c02 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ∀ a b : ℝ, a < b → b < a + π →
    (riseT φ (zArc ε a (a + π)) ≠ riseT φ (zArc ε b (b + π)) →
      riseT φ (zArc ε a b) ≠ riseT φ (zArc ε (a + π) (b + π)) ∧
      |riseT φ (zArc ε a (a + π)) - riseT φ (zArc ε b (b + π))| =
        |riseT φ (zArc ε a b) - riseT φ (zArc ε (a + π) (b + π))|) ∧
    (riseT φ (zArc ε a (a + π)) = riseT φ (zArc ε b (b + π)) →
      riseT φ (zArc ε a b) = riseT φ (zArc ε (a + π) (b + π)))

/-- `c03` (Prop. 11): of equal and opposite arcs, in the time one rises the other sets, and conversely. -/
def c03 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ∀ a d : ℝ, 0 < d → d ≤ π →
    riseT φ (zArc ε a (a + d)) = setT φ (zArc ε (a + π) (a + π + d)) ∧
    setT φ (zArc ε a (a + d)) = riseT φ (zArc ε (a + π) (a + π + d))

/-- `c04` (Prop. 12): equal arcs of the semicircle after Cancer set in unequal times, longer the farther from the
equator (longest at the tropic junctions, least at the equator); arcs equidistant from the equator set and rise in
equal times. -/
def c04 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ∀ a b d : ℝ, 0 < d → π / 2 ≤ a → a + d ≤ 3 * π / 2 → π / 2 ≤ b → b + d ≤ 3 * π / 2 →
    (|a + d / 2 - π| < |b + d / 2 - π| → setT φ (zArc ε a (a + d)) < setT φ (zArc ε b (b + d))) ∧
    (|a + d / 2 - π| = |b + d / 2 - π| →
      setT φ (zArc ε a (a + d)) = setT φ (zArc ε b (b + d)) ∧
      riseT φ (zArc ε a (a + d)) = riseT φ (zArc ε b (b + d)))

/-- `c05` (Prop. 13): equal arcs of the semicircle after Capricorn rise in unequal times, longer the farther from
the equator; arcs equidistant from the equator rise and set in equal times. -/
def c05 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ∀ a b d : ℝ, 0 < d → 3 * π / 2 ≤ a → a + d ≤ 5 * π / 2 → 3 * π / 2 ≤ b →
    b + d ≤ 5 * π / 2 →
    (|a + d / 2 - 2 * π| < |b + d / 2 - 2 * π| → riseT φ (zArc ε a (a + d)) < riseT φ (zArc ε b (b + d))) ∧
    (|a + d / 2 - 2 * π| = |b + d / 2 - 2 * π| →
      riseT φ (zArc ε a (a + d)) = riseT φ (zArc ε b (b + d)) ∧
      setT φ (zArc ε a (a + d)) = setT φ (zArc ε b (b + d)))

/-- `c06` (lemma after Prop. 13): of equal arcs equidistant from either tropic junction, in the time one rises
the other sets, and conversely. -/
def c06 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ∀ a d : ℝ, 0 < d → d ≤ π →
    riseT φ (zArc ε a (a + d)) = setT φ (zArc ε (π - a - d) (π - a)) ∧
    setT φ (zArc ε a (a + d)) = riseT φ (zArc ε (π - a - d) (π - a))

/-- `c07` (Prop. 14): with the zenith between the arctic circle and the summer tropic, equal arcs (of the
semicircle rising to the summer junction) cross the visible hemisphere in unequal times, always longer the one
nearer the summer tropic. -/
def c07 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ZenithBetween ε φ → ∀ a b d : ℝ, 0 < d → -(π / 2) ≤ b → b < a → a + d ≤ π / 2 →
    visT φ (zArc ε b (b + d)) < visT φ (zArc ε a (a + d))

/-- `c08` (Prop. 14, second part): likewise in the other semicircle, longer the one nearer the summer junction;
arcs equidistant from the junction on either side cross in equal times. -/
def c08 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ZenithBetween ε φ →
    (∀ a b d : ℝ, 0 < d → π / 2 ≤ a → a < b → b + d ≤ 3 * π / 2 →
      visT φ (zArc ε b (b + d)) < visT φ (zArc ε a (a + d))) ∧
    (∀ a d : ℝ, 0 < d → π / 2 ≤ a → a + d ≤ 3 * π / 2 →
      visT φ (zArc ε a (a + d)) = visT φ (zArc ε (π - a - d) (π - a)))

/-- `c09` (Prop. 15): of equal and opposite arcs, in the time one crosses the visible hemisphere the other crosses
the invisible, and conversely. -/
def c09 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ∀ a d : ℝ, 0 < d → d ≤ π →
    visT φ (zArc ε a (a + d)) = invT φ (zArc ε (a + π) (a + π + d)) ∧
    invT φ (zArc ε a (a + d)) = visT φ (zArc ε (a + π) (a + π + d))

/-- An arc `[a, a+d]` lying in one of the two semicircles bounded by the winter junction. -/
def InWinterHalf (a d : ℝ) : Prop :=
  (π / 2 ≤ a ∧ a + d ≤ 3 * π / 2) ∨ (3 * π / 2 ≤ a ∧ a + d ≤ 5 * π / 2)

/-- `c10` (Prop. 16): equal arcs cross the invisible hemisphere in unequal times, always longer the one nearer the
winter junction; equal those equidistant from the junction either way. -/
def c10 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ZenithBetween ε φ → ∀ a b d : ℝ, 0 < d → InWinterHalf a d → InWinterHalf b d →
    (|a + d / 2 - 3 * π / 2| < |b + d / 2 - 3 * π / 2| →
      invT φ (zArc ε b (b + d)) < invT φ (zArc ε a (a + d))) ∧
    (|a + d / 2 - 3 * π / 2| = |b + d / 2 - 3 * π / 2| →
      invT φ (zArc ε a (a + d)) = invT φ (zArc ε b (b + d)))

/-- `c11` (Prop. 17): of equal arcs on either side of the equator and equidistant from it, in the time one crosses
the visible hemisphere the other crosses the invisible, and conversely. -/
def c11 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ZenithBetween ε φ → ∀ a d : ℝ, 0 < d →
    ((0 ≤ a ∧ a + d ≤ π) ∨ (π ≤ a ∧ a + d ≤ 2 * π)) →
    visT φ (zArc ε a (a + d)) = invT φ (zArc ε (-a - d) (-a)) ∧
    invT φ (zArc ε a (a + d)) = visT φ (zArc ε (-a - d) (-a))

/-- `c12` (Prop. 18): of equal arcs in the semicircle cut off by the equator towards the summer tropic, any one
crosses the visible hemisphere in more time than any other crosses the invisible. -/
def c12 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ZenithBetween ε φ → ∀ a b d : ℝ, 0 < d → 0 ≤ a → a + d ≤ π → 0 ≤ b → b + d ≤ π →
    invT φ (zArc ε b (b + d)) < visT φ (zArc ε a (a + d))

/-- `c13` (Prop. 18, second part): in the semicircle towards the winter tropic, any one crosses the invisible
hemisphere in more time than any other crosses the visible. -/
def c13 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ZenithBetween ε φ → ∀ a b d : ℝ, 0 < d → π ≤ a → a + d ≤ 2 * π → π ≤ b →
    b + d ≤ 2 * π →
    visT φ (zArc ε b (b + d)) < invT φ (zArc ε a (a + d))

/-! ## Euclid, *Porisms* (Pappus VII.13) -/

/-- A line given in position: through two distinct points constructible from `S`. -/
def GivenLine (S : Set Pt) (P Q : Pt) : Prop := Constructible S P ∧ Constructible S Q ∧ P ≠ Q

/-- A ratio given: that of two positive lengths between constructible points. -/
def GivenRatio (S : Set Pt) (k : ℝ) : Prop :=
  ∃ K₁ K₂ K₃ K₄ : Pt, Constructible S K₁ ∧ Constructible S K₂ ∧ Constructible S K₃ ∧ Constructible S K₄ ∧
    K₁ ≠ K₂ ∧ K₃ ≠ K₄ ∧ k = dist K₁ K₂ / dist K₃ K₄

/-- `c14` (Porism I.1): if from two given points straight lines are inflected to a line given in position, and one
cuts off from a line given in position a segment to a given point on it, the other also cuts off from another
(given) line a segment, to a given point on it, having a given ratio to the first. -/
def c14 : Prop :=
  ∀ (S : Set Pt) (A B L₁ L₂ M₁ M₂ E : Pt), Constructible S A → Constructible S B → GivenLine S L₁ L₂ →
    GivenLine S M₁ M₂ → Constructible S E → A ≠ B → line[ℝ, L₁, L₂] ≠ line[ℝ, M₁, M₂] →
    A ∉ line[ℝ, L₁, L₂] → B ∉ line[ℝ, L₁, L₂] → A ∉ line[ℝ, M₁, M₂] → E ∈ line[ℝ, M₁, M₂] →
    ∃ N₁ N₂ F : Pt, ∃ k : ℝ, GivenLine S N₁ N₂ ∧ line[ℝ, N₁, N₂] ≠ line[ℝ, M₁, M₂] ∧ B ∉ line[ℝ, N₁, N₂] ∧
      Constructible S F ∧ F ∈ line[ℝ, N₁, N₂] ∧ GivenRatio S k ∧
      ∀ P X Y : Pt, P ∈ line[ℝ, L₁, L₂] → X ∈ line[ℝ, M₁, M₂] → X ∈ line[ℝ, A, P] →
        Y ∈ line[ℝ, N₁, N₂] → Y ∈ line[ℝ, B, P] → dist F Y = k * dist E X

/-- `c15` (Pappus's combined porism, four lines): in a system of four lines, no more than two through one point,
if the three points on one line are given (or, one line being parallel to it, the two points on it), and all the
remaining intersections but one lie on given lines, that one also lies on a given line. Hyptios: the lines through
the given points `P₁, P₂, P₃` meet in `X = ℓ₁ℓ₂`, `Y = ℓ₁ℓ₃`, `Z = ℓ₂ℓ₃`; paryptios: `ℓ₃` parallel to `P₁P₂`. -/
def c15 : Prop :=
  ∀ (S : Set Pt) (P₁ P₂ G₁ H₁ G₂ H₂ : Pt), Constructible S P₁ → Constructible S P₂ → P₁ ≠ P₂ →
    GivenLine S G₁ H₁ → GivenLine S G₂ H₂ →
    (∀ P₃ : Pt, Constructible S P₃ → P₃ ∈ line[ℝ, P₁, P₂] → P₃ ≠ P₁ → P₃ ≠ P₂ →
      ∃ G₃ H₃ : Pt, GivenLine S G₃ H₃ ∧ ∀ X Y Z : Pt, X ∉ line[ℝ, P₁, P₂] → Y ∉ line[ℝ, P₁, P₂] →
        Z ∉ line[ℝ, P₁, P₂] → X ≠ Y → X ≠ Z → Y ≠ Z →
        Collinear ℝ {P₁, X, Y} → Collinear ℝ {P₂, X, Z} → Collinear ℝ {P₃, Y, Z} →
        X ∈ line[ℝ, G₁, H₁] → Y ∈ line[ℝ, G₂, H₂] → Z ∈ line[ℝ, G₃, H₃]) ∧
    (∃ G₃ H₃ : Pt, GivenLine S G₃ H₃ ∧ ∀ X Y Z : Pt, X ∉ line[ℝ, P₁, P₂] → Y ∉ line[ℝ, P₁, P₂] →
        Z ∉ line[ℝ, P₁, P₂] → X ≠ Y → X ≠ Z → Y ≠ Z →
        Collinear ℝ {P₁, X, Y} → Collinear ℝ {P₂, X, Z} → (line[ℝ, Y, Z]).Parallel line[ℝ, P₁, P₂] →
        X ∈ line[ℝ, G₁, H₁] → Y ∈ line[ℝ, G₂, H₂] → Z ∈ line[ℝ, G₃, H₃]) ∧
    (∃ G₃ H₃ : Pt, GivenLine S G₃ H₃ ∧ ∀ X Y Z : Pt, X ∉ line[ℝ, P₁, P₂] → Y ∉ line[ℝ, P₁, P₂] →
        Z ∉ line[ℝ, P₁, P₂] → X ≠ Y → X ≠ Z → Y ≠ Z →
        Collinear ℝ {P₁, X, Y} → Collinear ℝ {P₂, X, Z} → (line[ℝ, Y, Z]).Parallel line[ℝ, P₁, P₂] →
        Y ∈ line[ℝ, G₁, H₁] → Z ∈ line[ℝ, G₂, H₂] → X ∈ line[ℝ, G₃, H₃])

/-! ## Euclid, *Surface loci* (Pappus VII.312–318) -/

/-- `D` is the foot on the line `XY` of the perpendicular from `G`. -/
def Foot (X Y G D : Pt) : Prop := D ∈ line[ℝ, X, Y] ∧ inner ℝ (G - D) (Y - X) = 0

/-- `G` lies on the ellipse with axis `ΘH` and symptom `ΘD·DH = c·DG²`. -/
def OnEllipse (Θ H : Pt) (c : ℝ) (G : Pt) : Prop :=
  ∃ D : Pt, Foot Θ H G D ∧ Wbtw ℝ Θ D H ∧ dist Θ D * dist D H = c * dist D G ^ 2

/-- `G` lies on the hyperbola (either branch) with transverse axis `ΘH` and symptom `ΘD·DH = c·DG²`. -/
def OnHyperbola (Θ H : Pt) (c : ℝ) (G : Pt) : Prop :=
  ∃ D : Pt, Foot Θ H G D ∧ ¬ Sbtw ℝ Θ D H ∧ dist Θ D * dist D H = c * dist D G ^ 2

/-- `G` lies on the parabola with vertex `Z`, axis towards `W`, parameter `p`. -/
def OnParabola (Z W : Pt) (p : ℝ) (G : Pt) : Prop :=
  ∃ D : Pt, Foot Z W G D ∧ (Wbtw ℝ Z D W ∨ Wbtw ℝ Z W D) ∧ dist D G ^ 2 = p * dist Z D

/-- `c16` (auxiliary locus, equal case): `ΓΔ` perpendicular to `AB`; if `AΔ² = ΓΔ² + ΔB²`, `Γ` lies on the
parabola through the midpoint `Z` of `AB` with axis `ZB` and parameter `2AB`; and (synthesis) the part of that
parabola over `ZB` makes the locus. -/
def c16 : Prop :=
  ∀ A B Γ Δ : Pt, A ≠ B → Γ ∉ line[ℝ, A, B] → Foot A B Γ Δ →
    (dist A Δ ^ 2 = dist Γ Δ ^ 2 + dist Δ B ^ 2 → OnParabola (midpoint ℝ A B) B (2 * dist A B) Γ) ∧
    (Wbtw ℝ (midpoint ℝ A B) Δ B → dist Γ Δ ^ 2 = 2 * dist A B * dist (midpoint ℝ A B) Δ →
      dist A Δ ^ 2 = dist Γ Δ ^ 2 + dist Δ B ^ 2)

/-- `c17` (auxiliary locus, unequal cases, as the manuscript has them): if the ratio of `AΔ²` to `BΔ² + ΔΓ²` is
of less to greater, `Γ` lies on an ellipse; if of greater to less, on a hyperbola. -/
def c17 : Prop :=
  ∀ A B : Pt, A ≠ B → ∀ k : ℝ, 0 < k →
    (k < 1 → ∃ Θ H : Pt, ∃ c : ℝ, Θ ≠ H ∧ 0 < c ∧ ∀ Γ Δ : Pt, Γ ∉ line[ℝ, A, B] → Foot A B Γ Δ →
      dist A Δ ^ 2 = k * (dist B Δ ^ 2 + dist Δ Γ ^ 2) → OnEllipse Θ H c Γ) ∧
    (1 < k → ∃ Θ H : Pt, ∃ c : ℝ, Θ ≠ H ∧ 0 < c ∧ ∀ Γ Δ : Pt, Γ ∉ line[ℝ, A, B] → Foot A B Γ Δ →
      dist A Δ ^ 2 = k * (dist B Δ ^ 2 + dist Δ Γ ^ 2) → OnHyperbola Θ H c Γ)

/-- `c18` (Lemma 2): `AB` a line given in position, `Γ` a given point; if `ΓΔ` has a given ratio to the
perpendicular `ΔE` on `AB`, `Δ` lies on a conic: a parabola if the ratio is of equal to equal, an ellipse if of
less to greater, a hyperbola if of greater to less. -/
def c18 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → Γ ∉ line[ℝ, A, B] → ∀ k : ℝ, 0 < k →
    (k = 1 → ∃ Z W : Pt, ∃ p : ℝ, Z ≠ W ∧ 0 < p ∧
      ∀ Δ E : Pt, Foot A B Δ E → dist Γ Δ = k * dist Δ E → OnParabola Z W p Δ) ∧
    (k < 1 → ∃ Θ H : Pt, ∃ c : ℝ, Θ ≠ H ∧ 0 < c ∧
      ∀ Δ E : Pt, Foot A B Δ E → dist Γ Δ = k * dist Δ E → OnEllipse Θ H c Δ) ∧
    (1 < k → ∃ Θ H : Pt, ∃ c : ℝ, Θ ≠ H ∧ 0 < c ∧
      ∀ Δ E : Pt, Foot A B Δ E → dist Γ Δ = k * dist Δ E → OnHyperbola Θ H c Δ)

/-! ## Zhuangzi 33 -/

/-- `c19`: a stick of one chi, half of what remains taken away each day, is never exhausted. -/
def c19 : Prop := ∀ n : ℕ, (0 : ℝ) < 1 * (1 / 2 : ℝ) ^ n

/-! ## ps.-Aristotle, *Mechanica* -/

/-- `c21`: of the points on one radius turning about its fixed end, no two move equally fast; the one farther from
the fixed end always faster (traverses more in the same turn). -/
def c21 : Prop := ∀ r₁ r₂ θ : ℝ, 0 ≤ r₁ → r₁ < r₂ → 0 < θ → r₁ * θ < r₂ * θ

/-- `c23` (Ch. 1): the line farther from the centre traverses more in equal time than the shorter, and describes
a greater circle; the outer circle is greater than the inner. -/
def c23 : Prop :=
  ∀ (O : Pt) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ →
    (∀ θ : ℝ, 0 < θ → r₁ * θ < r₂ * θ) ∧
    Measure.hausdorffMeasure 1 (Metric.sphere O r₁) < Measure.hausdorffMeasure 1 (Metric.sphere O r₂)

/-- `c24` (Ch. 1): a point carried by two motions (along `AB`, and with `AB` carried along `AC`) in the ratio of
`AB` to `AC` moves on the diagonal of the parallelogram on `AB, AC`; and what moves on the diagonal moves in the
ratio of the sides. `a t`, `c t` are the distances carried along the two sides by time `t`. -/
def c24 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∀ a c : ℝ → ℝ,
    ((∀ t, a t * dist A C = c t * dist A B) →
      ∀ t, A + (a t / dist A B) • (B - A) + (c t / dist A C) • (C - A) ∈ line[ℝ, A, B + C - A]) ∧
    ((∀ t, A + (a t / dist A B) • (B - A) + (c t / dist A C) • (C - A) ∈ line[ℝ, A, B + C - A]) →
      ∀ t, a t * dist A C = c t * dist A B)

/-- `c25` (Ch. 1): what is carried by two motions in no ratio during any time cannot move in a straight line
during any time. -/
def c25 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∀ a c : ℝ → ℝ,
    (∀ t₁ t₂ : ℝ, t₁ < t₂ → ¬ ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ t ∈ Set.Icc t₁ t₂, α * (a t - a t₁) = β * (c t - c t₁)) →
    ∀ t₁ t₂ : ℝ, t₁ < t₂ → ¬ ∃ Q₁ Q₂ : Pt, Q₁ ≠ Q₂ ∧
      ∀ t ∈ Set.Icc t₁ t₂, A + a t • (B - A) + c t • (C - A) ∈ line[ℝ, Q₁, Q₂]

/-- `c26` (Ch. 1): equal straight lines drawn in unequal circles at right angles to the diameter cut off a smaller
segment of the diameter in the larger circle. -/
def c26 : Prop :=
  ∀ (O₁ O₂ E₁ E₂ F₁ F₂ P₁ P₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ →
    dist E₁ O₁ = r₁ → dist P₁ O₁ = r₁ → dist E₂ O₂ = r₂ → dist P₂ O₂ = r₂ →
    Wbtw ℝ E₁ F₁ O₁ → Wbtw ℝ E₂ F₂ O₂ →
    inner ℝ (P₁ - F₁) (O₁ - E₁) = 0 → inner ℝ (P₂ - F₂) (O₂ - E₂) = 0 →
    P₁ ≠ F₁ → dist P₁ F₁ = dist P₂ F₂ → dist E₂ F₂ < dist E₁ F₁

/-- `c28` (Ch. 5): an equal angle stands on a greater base the greater its containing lines. -/
def c28 : Prop :=
  ∀ O A B O' A' B' : Pt, dist O A = dist O B → dist O' A' = dist O' B' → 0 < ∠ A O B → ∠ A O B < π →
    ∠ A O B = ∠ A' O' B' → 0 < dist O A → dist O A < dist O' A' → dist A B < dist A' B'

/-- `c33` (Ch. 23): in the rhombus `ABΔΓ` (`A` the obtuse angle), `A` carried towards `B` along `AB` and `B`
towards `A`, while `AB` is carried along `AΓ` at the same speed: `A` moves on the diagonal `AΔ`, `B` on `BΓ`, both
finishing as the side finishes `AΓ`; `B` traverses more than `A`, and the side, carried by one motion, more than
`A`. -/
def c33 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A B = dist A C → π / 2 < ∠ B A C →
    (∀ τ ∈ Set.Icc 0 (dist A B),
      A + (τ / dist A B) • (B - A) + (τ / dist A B) • (C - A) ∈ segment ℝ A (B + C - A) ∧
      B - (τ / dist A B) • (B - A) + (τ / dist A B) • (C - A) ∈ segment ℝ B C) ∧
    A + (1 : ℝ) • (B - A) + (1 : ℝ) • (C - A) = B + C - A ∧ B - (1 : ℝ) • (B - A) + (1 : ℝ) • (C - A) = C ∧
    dist A (B + C - A) < dist B C ∧ dist A (B + C - A) < dist A C

/-- `c34` (Ch. 24): two circles rolled out separately unroll lines in the ratio of their sizes. -/
def c34 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    Measure.hausdorffMeasure 1 (Metric.sphere O₁ r₁) * ENNReal.ofReal r₂ =
      Measure.hausdorffMeasure 1 (Metric.sphere O₂ r₂) * ENNReal.ofReal r₁

/-- `c37` (Ch. 25): in the oblong bed `AZHI` with `ZH` double `ZA`, `B` the midpoint of `ZH`: `ZB = ZA`, the
angle at `Z` is right, so the angle at `B` is half a right angle. -/
def c37 : Prop :=
  ∀ A Z H I : Pt, A ≠ Z → H ≠ Z → Z - A = H - I → inner ℝ (A - Z) (H - Z) = 0 → dist Z H = 2 * dist Z A →
    dist Z (midpoint ℝ Z H) = dist Z A ∧ ∠ A Z (midpoint ℝ Z H) = π / 2 ∧ ∠ Z (midpoint ℝ Z H) A = π / 4

/-! ## Aratus, *Phaenomena* 462–543 -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parallel at height `h` on the unit sphere. -/
def par (h : ℝ) : Set E3 := {x | ‖x‖ = 1 ∧ x.ofLp 2 = h}

/-- The zodiac (obliquity `ε`). -/
def zodiac (ε : ℝ) : Set E3 := {x | ‖x‖ = 1 ∧ cos ε * x.ofLp 2 = sin ε * x.ofLp 1}

/-- Altitude above the horizon of latitude `φ`. -/
noncomputable def alt3 (φ : ℝ) (x : E3) : ℝ := alt φ x.ofLp

/-- The daily rotation on `E3`. -/
noncomputable def spin3 (t : ℝ) (x : E3) : E3 := WithLp.toLp 2 (spin t x.ofLp)

/-- `p` rises (comes onto the horizon from below) at time `t`. -/
def RisesAt (φ : ℝ) (p : E3) (t : ℝ) : Prop :=
  alt3 φ (spin3 t p) = 0 ∧ ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, alt3 φ (spin3 s p) < 0

/-- `p` sets (comes onto the horizon from above) at time `t`. -/
def SetsAt (φ : ℝ) (p : E3) (t : ℝ) : Prop :=
  alt3 φ (spin3 t p) = 0 ∧ ∃ δ > 0, ∀ s ∈ Set.Ioo (t - δ) t, 0 < alt3 φ (spin3 s p)

/-- Places on the horizon where points of `A` rise. -/
def risePlaces (φ : ℝ) (A : Set E3) : Set E3 := {q | ∃ p ∈ A, ∃ t, RisesAt φ p t ∧ q = spin3 t p}

/-- Places on the horizon where points of `A` set. -/
def setPlaces (φ : ℝ) (A : Set E3) : Set E3 := {q | ∃ p ∈ A, ∃ t, SetsAt φ p t ∧ q = spin3 t p}

/-- `c45` (462–468): of the four circles, two are equal in measure to two: the two tropics to each other, the
equator and the zodiac to each other. -/
def c45 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    Measure.hausdorffMeasure 1 (par (sin ε)) = Measure.hausdorffMeasure 1 (par (-sin ε)) ∧
    Measure.hausdorffMeasure 1 (par 0) = Measure.hausdorffMeasure 1 (zodiac ε)

/-- `c46` (477–479): of the four circles two are as great as one another (the equator and the zodiac), the other
two (the tropics) are smaller. -/
def c46 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    Measure.hausdorffMeasure 1 (par 0) = Measure.hausdorffMeasure 1 (zodiac ε) ∧
    ∀ h ∈ ({sin ε, -sin ε} : Set ℝ),
      Measure.hausdorffMeasure 1 (par h) < Measure.hausdorffMeasure 1 (par 0) ∧
      Measure.hausdorffMeasure 1 (par h) < Measure.hausdorffMeasure 1 (zodiac ε)

/-- `c47` (511–514): the circle midway between the tropics is bisected by the horizon; a point on it is as long
above the horizon as below (days equal to nights). -/
def c47 : Prop :=
  ∀ φ : ℝ, 0 < φ → φ < π / 2 →
    Measure.hausdorffMeasure 1 (par 0 ∩ {x | 0 < alt3 φ x}) =
      Measure.hausdorffMeasure 1 (par 0 ∩ {x | alt3 φ x < 0}) ∧
    ∀ p ∈ par 0, volume {t ∈ Set.Ico 0 (2 * π) | 0 < alt3 φ (spin3 t p)} =
      volume {t ∈ Set.Ico 0 (2 * π) | alt3 φ (spin3 t p) < 0}

/-- `c48` (525–528): the axis passes perpendicularly through the centres of the three parallel circles; the
zodiac lies obliquely between the two tropics, touching each, and the equator cuts it in the middle. -/
def c48 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ h ∈ ({sin ε, 0, -sin ε} : Set ℝ), ∀ x ∈ par h,
      dist x (WithLp.toLp 2 ![0, 0, h]) = √(1 - h ^ 2) ∧
      inner ℝ (x - WithLp.toLp 2 ![0, 0, h]) (WithLp.toLp 2 ![0, 0, 1] : E3) = 0) ∧
    (∃! x, x ∈ zodiac ε ∩ par (sin ε)) ∧ (∃! x, x ∈ zodiac ε ∩ par (-sin ε)) ∧
    (∀ x ∈ zodiac ε, -sin ε ≤ x.ofLp 2 ∧ x.ofLp 2 ≤ sin ε) ∧
    Measure.hausdorffMeasure 1 (zodiac ε ∩ {x | 0 < x.ofLp 2}) =
      Measure.hausdorffMeasure 1 (zodiac ε ∩ {x | x.ofLp 2 < 0})

/-- `c49` (537–540): the zodiac rises along as much of the horizon as lies from the rising place of Capricorn to
that of Cancer, and occupies as much in setting as in rising. -/
def c49 : Prop :=
  ∀ ε φ : ℝ, Kosmos ε φ → ∀ q₁ q₂ : E3,
    q₁ ∈ risePlaces φ {WithLp.toLp 2 (ecl ε (3 * π / 2))} → q₂ ∈ risePlaces φ {WithLp.toLp 2 (ecl ε (π / 2))} →
    Measure.hausdorffMeasure 1 (risePlaces φ (zodiac ε)) = ENNReal.ofReal (InnerProductGeometry.angle q₁ q₂) ∧
    Measure.hausdorffMeasure 1 (risePlaces φ (zodiac ε)) = Measure.hausdorffMeasure 1 (setPlaces φ (zodiac ε))

/-- `c50` (541–543): six chords each equal to the radius run round the circle, each cutting off an arc of two of
the twelve signs. -/
def c50 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → ∃ P : Fin 6 → Pt, Function.Injective P ∧ (∀ i, dist (P i) O = r) ∧
    (∀ i, dist (P i) (P (i + 1)) = r) ∧ ∀ i, ∠ (P i) O (P (i + 1)) = 2 * (2 * π / 12)

end OldestOpen.Listed.r3u06.Blind
