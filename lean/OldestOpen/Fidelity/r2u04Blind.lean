import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r2u04, independent statements (Euclid, *Data* 82–94 and alternates; *Elements* III.1–32)

Conventions (beyond rules R1–R13).
* Plane `Pt` of `OldestOpen.Euclid.Basic`. A circle is a centre `O` and a radius `r > 0`; `OnC O r P` is
  `dist P O = r`.
* *Data*, "given": a magnitude / point / line is given when it is a function of the data given in the
  hypothesis (`∃ f, ∀ configuration, quantity = f data`). A circle "given in magnitude" contributes its radius,
  "given in position" its centre and radius; a given point contributes itself, a given angle its size, a given
  area or excess its value, a given ratio its value. Where a position is fixed by a given angle or tangent only
  up to the mirror image in a given line (Data 88, 89, 90), the side is part of the data (a point `Q` off that
  line), as Euclid's figures tacitly assume.
* "The rectangle contained by `a`, `b`" is the product `a * b`; a "given area contained in a given angle" by
  `AB`, `BC` is the area (Lebesgue measure) of the actual parallelogram `para A B C` on `BA`, `BC`.
* Circles cut one another when they meet and each has points strictly inside and strictly outside the other;
  they touch when they meet, are distinct and do not cut (*Elements* III def. 3). A line touches a circle when
  it meets it and has no point strictly inside it (III def. 2).
* Length of a circumference (arc) is its 1-dimensional Hausdorff measure. `arcOpp O r B C S` is the arc of the
  circle cut off by chord `BC` on the side away from `S`: the arc on which an angle at `S` stands, whether `S`
  is on the circumference or is the centre. A segment of a circle on chord `AB` on the side of `P` is the
  region `segRegion O r A B P`.
* Constructions with a "given circle": the circle is given by its centre and a point on it (III.17), except in
  III.1 and III.25, where only points on the circumference are given (three points). In III.30 a given arc is
  given by its ends and one point on it.
* Mixed (horn) angles (III.16, III.31): a curvilinear angle is greater than a rectilinear one when the arm of
  the rectilinear angle, near the vertex, falls inside the curvilinear angle, and less when it falls outside.
* III.20: "the angle at the centre" is a rectilinear angle (less than two right angles), so the centre is on
  the same side of the base chord as the angle at the circumference.
-/

namespace OldestOpen.Listed.r2u04.Blind

open EuclideanGeometry OldestOpen.Euclid Real

/-- `P` is on the circle with centre `O` and radius `r`. -/
def OnC (O : Pt) (r : ℝ) (P : Pt) : Prop := dist P O = r

/-- The parallelogram contained by `BA`, `BC` in the angle `ABC`. -/
def para (A B C : Pt) : Set Pt := convexHull ℝ {A, B, C, A + (C - B)}

/-- Two circles cut one another. -/
def Cut (O₁ : Pt) (r₁ : ℝ) (O₂ : Pt) (r₂ : ℝ) : Prop :=
  (∃ P, OnC O₁ r₁ P ∧ OnC O₂ r₂ P) ∧ (∃ X, OnC O₁ r₁ X ∧ dist X O₂ < r₂) ∧
    (∃ Y, OnC O₁ r₁ Y ∧ r₂ < dist Y O₂)

/-- Two circles touch one another. -/
def Touch (O₁ : Pt) (r₁ : ℝ) (O₂ : Pt) (r₂ : ℝ) : Prop :=
  (∃ P, OnC O₁ r₁ P ∧ OnC O₂ r₂ P) ∧ (O₁ ≠ O₂ ∨ r₁ ≠ r₂) ∧ ¬ Cut O₁ r₁ O₂ r₂ ∧ ¬ Cut O₂ r₂ O₁ r₁

/-- The circle `(O₂, r₂)` touches `(O₁, r₁)` internally (lies within it). -/
def TouchIn (O₁ : Pt) (r₁ : ℝ) (O₂ : Pt) (r₂ : ℝ) : Prop :=
  Touch O₁ r₁ O₂ r₂ ∧ ∀ X, OnC O₂ r₂ X → dist X O₁ ≤ r₁

/-- The circles touch externally. -/
def TouchOut (O₁ : Pt) (r₁ : ℝ) (O₂ : Pt) (r₂ : ℝ) : Prop :=
  Touch O₁ r₁ O₂ r₂ ∧ (∀ X, OnC O₂ r₂ X → r₁ ≤ dist X O₁) ∧ (∀ X, OnC O₁ r₁ X → r₂ ≤ dist X O₂)

/-- A line touches a circle. -/
def LTouch (l : AffineSubspace ℝ Pt) (O : Pt) (r : ℝ) : Prop :=
  (∃ P ∈ l, OnC O r P) ∧ ∀ X ∈ l, r ≤ dist X O

/-- Length of a curve (1-dimensional Hausdorff measure). -/
noncomputable def len (s : Set Pt) : ℝ := (MeasureTheory.Measure.hausdorffMeasure 1 s).toReal

/-- The arc cut off by chord `BC` on the side away from `S`. -/
def arcOpp (O : Pt) (r : ℝ) (B C S : Pt) : Set Pt :=
  {X | OnC O r X ∧ ¬ (line[ℝ, B, C]).SSameSide X S}

/-- The arc cut off by chord `BC` on the side of `S`. -/
def arcSame (O : Pt) (r : ℝ) (B C S : Pt) : Set Pt :=
  {X | OnC O r X ∧ ¬ (line[ℝ, B, C]).SOppSide X S}

/-- The segment of the circle on chord `AB` on the side of `P`. -/
def segRegion (O : Pt) (r : ℝ) (A B P : Pt) : Set Pt :=
  {X | dist X O ≤ r ∧ ¬ (line[ℝ, A, B]).SOppSide X P}

/-! ## Data -/

/-- c01 (Data 82): if `A : B = C : D`, then as `A` to the line `E` to which `B` has a given ratio, so is `C`
to a line to which `D` has a given ratio. -/
def c01 : Prop :=
  ∃ g : ℝ → ℝ, ∀ k : ℝ, 0 < k → ∀ A B C D E : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → 0 < E →
    A / B = C / D → B / E = k → ∃ F : ℝ, 0 < F ∧ D / F = g k ∧ A / E = C / F

/-- c02 (Data 83): if `A, B, C` with a line `E` to which `D` has a given ratio are proportional
(`A : B = C : E`), then as `D` to `C`, so is `B` to a line to which `A` has a given ratio. -/
def c02 : Prop :=
  ∃ g : ℝ → ℝ, ∀ k : ℝ, 0 < k → ∀ A B C D E : ℝ, 0 < A → 0 < B → 0 < C → 0 < D → 0 < E →
    D / E = k → A / B = C / E → ∃ F : ℝ, 0 < F ∧ A / F = g k ∧ D / C = B / F

/-- c03 (Data 84): `AB`, `BC` contain a given area in a given angle and one exceeds the other by a given
line: each is given. -/
def c03 : Prop :=
  ∃ f : ℝ → ℝ → ℝ → ℝ × ℝ, ∀ (A B C : Pt) (S θ d : ℝ), A ≠ B → C ≠ B → 0 < θ → θ < π → 0 < S →
    0 < d → ∠ A B C = θ → area (para A B C) = S → dist A B = dist B C + d →
      (dist A B, dist B C) = f S θ d

/-- c04 (Data 85): given area in a given angle, sum given: each is given. -/
def c04 : Prop :=
  ∃ f : ℝ → ℝ → ℝ → ℝ × ℝ, ∀ (A B C : Pt) (S θ s : ℝ), A ≠ B → C ≠ B → 0 < θ → θ < π → 0 < S →
    0 < s → ∠ A B C = θ → area (para A B C) = S → dist A B + dist B C = s →
      (dist A B, dist B C) = f S θ s

/-- c05 (Data 86): given area in a given angle, the square on `BC` exceeds the square on `BA` by a given
area more than in a given ratio: each is given. -/
def c05 : Prop :=
  ∃ f : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ, ∀ (A B C : Pt) (S θ c k : ℝ), A ≠ B → C ≠ B → 0 < θ → θ < π →
    0 < S → 0 < c → 0 < k → ∠ A B C = θ → area (para A B C) = S →
      dist B C ^ 2 = c + k * dist A B ^ 2 → (dist A B, dist B C) = f S θ c k

/-- c06 (Data 87): a chord in a circle given in magnitude cutting off a segment containing a given angle is
given in magnitude. -/
def c06 : Prop :=
  ∃ f : ℝ → ℝ → ℝ, ∀ (O A B P : Pt) (r α : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r P → A ≠ B →
    P ≠ A → P ≠ B → ∠ A P B = α → dist A B = f r α

/-- c07 (Data 88): a chord of given magnitude in a circle given in magnitude cuts off a segment containing a
given angle (the angle in each of the two segments, told apart by the side of the centre, is given). -/
def c07 : Prop :=
  ∃ f : ℝ → ℝ → Prop → ℝ, ∀ (O A B P : Pt) (r ℓ : ℝ), 0 < r → OnC O r A → OnC O r B → A ≠ B →
    dist A B = ℓ → OnC O r P → P ≠ A → P ≠ B →
      ∠ A P B = f r ℓ ((line[ℝ, A, B]).SOppSide P O)

/-- c08 (Data 89): from a given point `B` on a circle given in position a line `BA` is inflected at `A` on the
circumference to `C` on the circumference making a given angle `BAC`: `C` is given (on a given side of the
diameter through `B`). -/
def c08 : Prop :=
  ∃ f : Pt → Pt → ℝ → Pt → Pt, ∀ (O B Q A C : Pt) (α : ℝ), O ≠ B → Q ∉ line[ℝ, O, B] →
    OnC O (dist B O) A → OnC O (dist B O) C → A ≠ B → A ≠ C → C ≠ B → 0 < α → α < π →
      ∠ B A C = α → ¬ (line[ℝ, O, B]).SOppSide C Q → C = f O B α Q

/-- c09 (Data 90): a tangent `CA` drawn from a given point `C` to a circle given in position is given in
magnitude and (on a given side of `OC`) in position. -/
def c09 : Prop :=
  (∃ f : Pt → ℝ → Pt → ℝ, ∀ (O C A : Pt) (r : ℝ), 0 < r → OnC O r A → C ≠ A →
    LTouch line[ℝ, C, A] O r → dist C A = f O r C) ∧
  (∃ g : Pt → ℝ → Pt → Pt → AffineSubspace ℝ Pt, ∀ (O C A Q : Pt) (r : ℝ), 0 < r → OnC O r A →
    C ≠ A → O ≠ C → LTouch line[ℝ, C, A] O r → Q ∉ line[ℝ, O, C] →
      (line[ℝ, O, C]).SSameSide A Q → line[ℝ, C, A] = g O r C Q)

/-- c10 (Data 91): from a given point `D` outside a circle given in position a line `DCB` through the circle
(`C` on the convex side): the rectangle `BD·DC` is given. -/
def c10 : Prop :=
  ∃ f : Pt → ℝ → Pt → ℝ, ∀ (O D B C : Pt) (r : ℝ), 0 < r → r < dist D O → OnC O r B → OnC O r C →
    Sbtw ℝ D C B → dist B D * dist D C = f O r D

/-- c11 (Data 92): through a given point `A` inside a circle given in position a chord `CB`: the rectangle
`CA·AB` is given. -/
def c11 : Prop :=
  ∃ f : Pt → ℝ → Pt → ℝ, ∀ (O A B C : Pt) (r : ℝ), 0 < r → dist A O < r → OnC O r B → OnC O r C →
    Sbtw ℝ C A B → dist C A * dist A B = f O r A

/-- c12 (Data 93): in a circle given in magnitude, chord `BC` cuts off a segment containing the given angle
`BAC`; the bisector `AD` (meeting `BC` at `E`, the circle at `D`): `(BA + AC) : AD` is given, and the
rectangle `(BA + AC)·ED` is given. -/
def c12 : Prop :=
  ∃ f g : ℝ → ℝ → ℝ, ∀ (O A B C D E : Pt) (r α : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C →
    OnC O r D → A ≠ B → A ≠ C → B ≠ C → ∠ B A C = α → ∠ B A D = ∠ D A C → Sbtw ℝ B E C →
      Sbtw ℝ A E D → (dist B A + dist A C) / dist A D = f r α ∧
        (dist B A + dist A C) * dist E D = g r α

/-- c13 (Data 94): `D` a given point on the diameter `BC` of a circle given in position; `DA` to the circle,
`AE ⊥ DA` meeting the circle again at `E`, and `EZ ∥ AD` meeting the diameter at `Z`: `Z` is given and the
rectangle `AD·EZ` is given. -/
def c13 : Prop :=
  ∃ (f : Pt → ℝ → Pt → Pt) (g : Pt → ℝ → Pt → ℝ), ∀ (O B C D A E Z : Pt) (r : ℝ), 0 < r →
    OnC O r B → OnC O r C → O = midpoint ℝ B C → Wbtw ℝ B D C → D ≠ O → OnC O r A → A ≠ D →
      OnC O r E → E ≠ A → ∠ D A E = π / 2 → Z ∈ line[ℝ, B, C] → (∃ t : ℝ, Z -ᵥ E = t • (A -ᵥ D)) →
        Z = f O r D ∧ dist A D * dist E Z = g O r D

/-- c14 (Data, alternate proposition): given area in a given angle, the square on the greater exceeds the
square on the less by a given area: each is given. -/
def c14 : Prop :=
  ∃ f : ℝ → ℝ → ℝ → ℝ × ℝ, ∀ (A B C : Pt) (S θ c : ℝ), A ≠ B → C ≠ B → 0 < θ → θ < π → 0 < S →
    0 < c → ∠ A B C = θ → area (para A B C) = S → dist B C < dist A B →
      dist A B ^ 2 = dist B C ^ 2 + c → (dist A B, dist B C) = f S θ c

/-- c15 (Data, alternate lemma): when the given angle `ABC` is obtuse, the rectangle `AB·BC` is given (by the
given parallelogram `AC` and the angle). -/
def c15 : Prop :=
  ∃ f : ℝ → ℝ → ℝ, ∀ (A B C : Pt) (S θ : ℝ), A ≠ B → C ≠ B → π / 2 < θ → θ < π → 0 < S →
    ∠ A B C = θ → area (para A B C) = S → dist A B * dist B C = f S θ

/-! ## Elements III -/

/-- c16 (III.1): to find the centre of a given circle (given by points on it). -/
def c16 : Prop :=
  ∀ (O A B C : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C → A ≠ B → B ≠ C → A ≠ C →
    Constructible {A, B, C} O

/-- c17 (III.1 porism): a line bisecting a chord at right angles passes through the centre. -/
def c17 : Prop :=
  ∀ (O A B X : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → A ≠ B → X ≠ midpoint ℝ A B →
    ∠ X (midpoint ℝ A B) A = π / 2 → O ∈ line[ℝ, midpoint ℝ A B, X]

/-- c18 (III.2): the chord joining two points of the circumference falls within the circle. -/
def c18 : Prop :=
  ∀ (O A B P : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → A ≠ B → Sbtw ℝ A P B → dist P O < r

/-- c19 (III.3): a line through the centre bisecting a chord not through the centre cuts it at right angles,
and if at right angles, it bisects it. -/
def c19 : Prop :=
  ∀ (O A B X : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → A ≠ B → O ∉ line[ℝ, A, B] → X ≠ O →
    (midpoint ℝ A B ∈ line[ℝ, O, X] → ∠ O (midpoint ℝ A B) A = π / 2) ∧
    (∀ M, M ∈ line[ℝ, O, X] → Sbtw ℝ A M B → ∠ O M A = π / 2 → M = midpoint ℝ A B)

/-- c20 (III.4): two chords not through the centre cutting one another do not bisect one another. -/
def c20 : Prop :=
  ∀ (O A B C D E : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C → OnC O r D →
    A ≠ C → B ≠ D → line[ℝ, A, C] ≠ line[ℝ, B, D] → O ∉ line[ℝ, A, C] → O ∉ line[ℝ, B, D] →
      Sbtw ℝ A E C → Sbtw ℝ B E D → ¬ (E = midpoint ℝ A C ∧ E = midpoint ℝ B D)

/-- c21 (III.5): circles cutting one another have not the same centre. -/
def c21 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → Cut O₁ r₁ O₂ r₂ → O₁ ≠ O₂

/-- c22 (III.6): circles touching one another have not the same centre. -/
def c22 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → Touch O₁ r₁ O₂ r₂ → O₁ ≠ O₂

/-- c23 (III.7): `F` on the diameter `AD`, not the centre, with the centre on `FA`. -/
def c23 : Prop :=
  ∀ (O A D F : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r D → O = midpoint ℝ A D → Sbtw ℝ A O F →
    Sbtw ℝ O F D →
      (∀ P, OnC O r P → P ≠ A → dist F P < dist F A) ∧
      (∀ P, OnC O r P → P ≠ D → dist F D < dist F P) ∧
      (∀ P Q, OnC O r P → OnC O r Q → ∠ A F P < ∠ A F Q → dist F Q < dist F P) ∧
      (∀ P, OnC O r P → P ∉ line[ℝ, A, D] → ∃ Q, OnC O r Q ∧ Q ≠ P ∧ dist F Q = dist F P ∧
        (line[ℝ, A, D]).SOppSide P Q ∧ ∀ Q', OnC O r Q' → dist F Q' = dist F P → Q' = P ∨ Q' = Q)

/-- Concave side seen from `D`: some point of the circle lies strictly between `D` and `P`. -/
def Concave (O : Pt) (r : ℝ) (D P : Pt) : Prop := OnC O r P ∧ ∃ Q, OnC O r Q ∧ Sbtw ℝ D Q P

/-- Convex side seen from `D`. -/
def Convex (O : Pt) (r : ℝ) (D P : Pt) : Prop := OnC O r P ∧ ¬ ∃ Q, OnC O r Q ∧ Sbtw ℝ D Q P

/-- c24 (III.8): from `D` outside the circle; `A` far and `G` near end of the line through the centre. -/
def c24 : Prop :=
  ∀ (O D A G : Pt) (r : ℝ), 0 < r → r < dist D O → OnC O r A → OnC O r G → Sbtw ℝ D O A →
    Sbtw ℝ D G O →
      (∀ P, Concave O r D P → P ≠ A → dist D P < dist D A) ∧
      (∀ P Q, Concave O r D P → Concave O r D Q → ∠ A D P < ∠ A D Q → dist D Q < dist D P) ∧
      (∀ P, Convex O r D P → P ≠ G → dist D G < dist D P) ∧
      (∀ P Q, Convex O r D P → Convex O r D Q → ∠ G D P < ∠ G D Q → dist D P < dist D Q) ∧
      (∀ P, OnC O r P → P ∉ line[ℝ, D, O] → ∃ Q, OnC O r Q ∧ Q ≠ P ∧ dist D Q = dist D P ∧
        (line[ℝ, D, O]).SOppSide P Q ∧ ∀ Q', OnC O r Q' → dist D Q' = dist D P → Q' = P ∨ Q' = Q)

/-- c25 (III.9): a point within a circle from which more than two equal lines fall to the circle is the
centre. -/
def c25 : Prop :=
  ∀ (O D P₁ P₂ P₃ : Pt) (r : ℝ), 0 < r → dist D O < r → OnC O r P₁ → OnC O r P₂ → OnC O r P₃ →
    P₁ ≠ P₂ → P₂ ≠ P₃ → P₁ ≠ P₃ → dist D P₁ = dist D P₂ → dist D P₂ = dist D P₃ → D = O

/-- c26 (III.10): a circle does not cut a circle at more than two points. -/
def c26 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → Cut O₁ r₁ O₂ r₂ →
    ¬ ∃ P Q R : Pt, P ≠ Q ∧ Q ≠ R ∧ P ≠ R ∧ OnC O₁ r₁ P ∧ OnC O₂ r₂ P ∧ OnC O₁ r₁ Q ∧
      OnC O₂ r₂ Q ∧ OnC O₁ r₁ R ∧ OnC O₂ r₂ R

/-- c27 (III.11): circles touching internally: the line joining the centres, produced, falls on the
contact. -/
def c27 : Prop :=
  ∀ (O₁ O₂ P : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → TouchIn O₁ r₁ O₂ r₂ → OnC O₁ r₁ P → OnC O₂ r₂ P →
    O₁ ≠ O₂ ∧ Sbtw ℝ O₁ O₂ P

/-- c28 (III.12): circles touching externally: the line joining the centres passes through the contact. -/
def c28 : Prop :=
  ∀ (O₁ O₂ P : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → TouchOut O₁ r₁ O₂ r₂ → OnC O₁ r₁ P →
    OnC O₂ r₂ P → Sbtw ℝ O₁ P O₂

/-- c29 (III.13): a circle touches a circle (internally or externally) at one point only. -/
def c29 : Prop :=
  ∀ (O₁ O₂ P Q : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → Touch O₁ r₁ O₂ r₂ → OnC O₁ r₁ P → OnC O₂ r₂ P →
    OnC O₁ r₁ Q → OnC O₂ r₂ Q → P = Q

/-- c30 (III.14): equal chords are equally distant from the centre, and conversely. -/
def c30 : Prop :=
  ∀ (O A B C D : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C → OnC O r D → A ≠ B →
    C ≠ D → (dist A B = dist C D ↔
      Metric.infDist O (line[ℝ, A, B] : Set Pt) = Metric.infDist O (line[ℝ, C, D] : Set Pt))

/-- c31 (III.15): the diameter is greatest; of other chords the nearer to the centre is greater. -/
def c31 : Prop :=
  ∀ (O A B C D : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C → OnC O r D → A ≠ B →
    C ≠ D →
      (O ∈ line[ℝ, A, B] → O ∉ line[ℝ, C, D] → dist C D < dist A B) ∧
      (Metric.infDist O (line[ℝ, A, B] : Set Pt) < Metric.infDist O (line[ℝ, C, D] : Set Pt) →
        dist C D < dist A B)

/-- c32 (III.16): `AB` a diameter, `T ≠ A` on the perpendicular at `A`. -/
def c32 : Prop :=
  ∀ (O A B T : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → O = midpoint ℝ A B → T ≠ A →
    ∠ T A B = π / 2 →
      (∀ X ∈ line[ℝ, A, T], X ≠ A → r < dist X O) ∧
      (∀ X, X ≠ A → X ∉ line[ℝ, A, T] → ∃ P ∈ line[ℝ, A, X], dist P O < r) ∧
      (∀ X, X ≠ A → ∠ B A X < π / 2 →
        ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → dist (A + t • (X - A)) O < r) ∧
      (∀ X, X ≠ A → 0 < ∠ T A X → ∠ T A X < π / 2 → (line[ℝ, A, T]).SSameSide X B →
        ∃ ε > 0, ∀ P, OnC O r P → P ≠ A → dist P A < ε → ¬ (line[ℝ, A, B]).SOppSide P T →
          ∠ T A P < ∠ T A X)

/-- c33 (III.16 porism): the perpendicular to a diameter at its end touches the circle, and a line touches a
circle at one point only. -/
def c33 : Prop :=
  (∀ (O A B T : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → O = midpoint ℝ A B → T ≠ A →
    ∠ T A B = π / 2 → LTouch line[ℝ, A, T] O r) ∧
  (∀ (O P Q X Y : Pt) (r : ℝ), 0 < r → P ≠ Q → LTouch line[ℝ, P, Q] O r → X ∈ line[ℝ, P, Q] →
    Y ∈ line[ℝ, P, Q] → OnC O r X → OnC O r Y → X = Y)

/-- c34 (III.17): from a given point (not inside) to draw a line touching a given circle. -/
def c34 : Prop :=
  ∀ O R A : Pt, R ≠ O → dist R O ≤ dist A O →
    ∃ P, Constructible {O, R, A} P ∧ P ≠ A ∧ LTouch line[ℝ, A, P] O (dist R O)

/-- c35 (III.18): the radius to the point of contact is perpendicular to the tangent. -/
def c35 : Prop :=
  ∀ (O P X : Pt) (r : ℝ), 0 < r → OnC O r P → X ≠ P → LTouch line[ℝ, P, X] O r → ∠ O P X = π / 2

/-- c36 (III.19): the perpendicular to the tangent at the contact passes through the centre. -/
def c36 : Prop :=
  ∀ (O P X Y : Pt) (r : ℝ), 0 < r → OnC O r P → X ≠ P → LTouch line[ℝ, P, X] O r → Y ≠ P →
    ∠ X P Y = π / 2 → O ∈ line[ℝ, P, Y]

/-- c37 (III.20): the angle at the centre is double the angle at the circumference on the same base. -/
def c37 : Prop :=
  ∀ (O A B C : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C → A ≠ B → A ≠ C → B ≠ C →
    (line[ℝ, B, C]).SSameSide A O → ∠ B O C = 2 * ∠ B A C

/-- c38 (III.21): angles in the same segment are equal. -/
def c38 : Prop :=
  ∀ (O A D B C : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r D → OnC O r B → OnC O r C → B ≠ C →
    (line[ℝ, B, C]).SSameSide A D → ∠ B A C = ∠ B D C

/-- c39 (III.22): opposite angles of a quadrilateral in a circle make two right angles. -/
def c39 : Prop :=
  ∀ (O A B C D : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C → OnC O r D → A ≠ C →
    B ≠ D → (line[ℝ, A, C]).SOppSide B D → (line[ℝ, B, D]).SOppSide A C →
      ∠ A B C + ∠ C D A = π ∧ ∠ D A B + ∠ B C D = π

/-- c40 (III.23): on the same line, on the same side, there are not two similar and unequal segments. -/
def c40 : Prop :=
  ∀ (O₁ O₂ A B P₁ P₂ : Pt), A ≠ B → OnC O₁ (dist A O₁) B → OnC O₁ (dist A O₁) P₁ →
    OnC O₂ (dist A O₂) B → OnC O₂ (dist A O₂) P₂ → (line[ℝ, A, B]).SSameSide P₁ P₂ →
      ∠ A P₁ B = ∠ A P₂ B → O₁ = O₂

/-- c41 (III.24): similar segments on equal lines are equal. -/
def c41 : Prop :=
  ∀ (O₁ O₂ A B C D P Q : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → OnC O₁ r₁ A → OnC O₁ r₁ B →
    OnC O₁ r₁ P → OnC O₂ r₂ C → OnC O₂ r₂ D → OnC O₂ r₂ Q → A ≠ B → C ≠ D → P ∉ line[ℝ, A, B] →
      Q ∉ line[ℝ, C, D] → dist A B = dist C D → ∠ A P B = ∠ C Q D →
        area (segRegion O₁ r₁ A B P) = area (segRegion O₂ r₂ C D Q)

/-- c42 (III.25): given a segment of a circle, to describe the circle (find its centre). -/
def c42 : Prop :=
  ∀ (O A B C : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r C → A ≠ B → B ≠ C → A ≠ C →
    Constructible {A, B, C} O

/-- c43 (III.26): in equal circles equal angles, at the centres or at the circumferences, stand on equal
circumferences. -/
def c43 : Prop :=
  ∀ (O₁ O₂ B C E F : Pt) (r : ℝ), 0 < r → OnC O₁ r B → OnC O₁ r C → OnC O₂ r E → OnC O₂ r F →
    B ≠ C → E ≠ F → O₁ ∉ line[ℝ, B, C] → O₂ ∉ line[ℝ, E, F] →
      (∠ B O₁ C = ∠ E O₂ F → len (arcOpp O₁ r B C O₁) = len (arcOpp O₂ r E F O₂)) ∧
      (∀ A D, OnC O₁ r A → OnC O₂ r D → A ≠ B → A ≠ C → D ≠ E → D ≠ F →
        ∠ B A C = ∠ E D F → len (arcOpp O₁ r B C A) = len (arcOpp O₂ r E F D))

/-- c44 (III.27): in equal circles angles on equal circumferences are equal, at centres or circumferences. -/
def c44 : Prop :=
  ∀ (O₁ O₂ B C E F : Pt) (r : ℝ), 0 < r → OnC O₁ r B → OnC O₁ r C → OnC O₂ r E → OnC O₂ r F →
    B ≠ C → E ≠ F → O₁ ∉ line[ℝ, B, C] → O₂ ∉ line[ℝ, E, F] →
      (len (arcOpp O₁ r B C O₁) = len (arcOpp O₂ r E F O₂) → ∠ B O₁ C = ∠ E O₂ F) ∧
      (∀ A D, OnC O₁ r A → OnC O₂ r D → A ≠ B → A ≠ C → D ≠ E → D ≠ F →
        len (arcOpp O₁ r B C A) = len (arcOpp O₂ r E F D) → ∠ B A C = ∠ E D F)

/-- c45 (III.28): in equal circles equal chords cut off equal circumferences, greater to greater, less to
less. -/
def c45 : Prop :=
  ∀ (O₁ O₂ B C E F S T : Pt) (r : ℝ), 0 < r → OnC O₁ r B → OnC O₁ r C → OnC O₂ r E → OnC O₂ r F →
    B ≠ C → E ≠ F → S ∉ line[ℝ, B, C] → T ∉ line[ℝ, E, F] → dist B C = dist E F →
      max (len (arcSame O₁ r B C S)) (len (arcOpp O₁ r B C S)) =
          max (len (arcSame O₂ r E F T)) (len (arcOpp O₂ r E F T)) ∧
        min (len (arcSame O₁ r B C S)) (len (arcOpp O₁ r B C S)) =
          min (len (arcSame O₂ r E F T)) (len (arcOpp O₂ r E F T))

/-- c46 (III.29): in equal circles equal circumferences are subtended by equal chords. -/
def c46 : Prop :=
  ∀ (O₁ O₂ B C E F S T : Pt) (r : ℝ), 0 < r → OnC O₁ r B → OnC O₁ r C → OnC O₂ r E → OnC O₂ r F →
    B ≠ C → E ≠ F → S ∉ line[ℝ, B, C] → T ∉ line[ℝ, E, F] →
      len (arcOpp O₁ r B C S) = len (arcOpp O₂ r E F T) → dist B C = dist E F

/-- c47 (III.30): to bisect a given circumference `ADB`. -/
def c47 : Prop :=
  ∀ (O A B D : Pt) (r : ℝ), 0 < r → OnC O r A → OnC O r B → OnC O r D → A ≠ B → D ≠ A → D ≠ B →
    ∃ C, Constructible {A, B, D} C ∧ OnC O r C ∧ C ≠ A ∧ C ≠ B ∧
      ¬ (line[ℝ, A, B]).SOppSide C D ∧ len (arcOpp O r A C B) = len (arcOpp O r C B A)

/-- c48 (III.31): angle in a semicircle right, in the greater segment less, in the less greater; the angle
of the greater segment greater than right, of the less less. -/
def c48 : Prop :=
  ∀ (O B C : Pt) (r : ℝ), 0 < r → OnC O r B → OnC O r C → B ≠ C →
    (∀ A, OnC O r A → A ≠ B → A ≠ C →
      (O ∈ line[ℝ, B, C] → ∠ B A C = π / 2) ∧
      ((line[ℝ, B, C]).SSameSide A O → ∠ B A C < π / 2) ∧
      ((line[ℝ, B, C]).SOppSide A O → π / 2 < ∠ B A C)) ∧
    (∀ X, X ≠ C → ∠ B C X = π / 2 →
      ((line[ℝ, B, C]).SSameSide X O →
        ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → dist (C + t • (X - C)) O < r) ∧
      ((line[ℝ, B, C]).SOppSide X O →
        ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → r < dist (C + t • (X - C)) O))

/-- c49 (III.31 porism): if one angle of a triangle equals the other two it is right; if adjacent angles are
equal they are right. -/
def c49 : Prop :=
  (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C = ∠ A B C + ∠ B C A → ∠ B A C = π / 2) ∧
  (∀ A B C D : Pt, Sbtw ℝ D B C → A ∉ line[ℝ, D, C] → ∠ A B D = ∠ A B C →
    ∠ A B C = π / 2 ∧ ∠ A B D = π / 2)

/-- c50 (III.32): the angles a chord `BD` makes with the tangent `EBF` equal the angles in the alternate
segments. -/
def c50 : Prop :=
  ∀ (O B D E F : Pt) (r : ℝ), 0 < r → OnC O r B → OnC O r D → B ≠ D → Sbtw ℝ E B F →
    LTouch line[ℝ, E, F] O r →
      (∀ A, OnC O r A → (line[ℝ, B, D]).SOppSide A F → ∠ F B D = ∠ B A D) ∧
      (∀ C, OnC O r C → (line[ℝ, B, D]).SOppSide C E → ∠ E B D = ∠ B C D)

end OldestOpen.Listed.r2u04.Blind
