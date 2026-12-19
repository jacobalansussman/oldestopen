import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u20, independent statements (Apollonius, *Conics* II.37 – III.31)

Statements only. Conventions not fixed by the rules:

* Plane `Pt` of `OldestOpen.Euclid.Basic`. Conics are placed anywhere by an orthonormal frame `O, u, v`
  (`Orth u v`), coordinates `x = ⟪P - O, u⟫`, `y = ⟪P - O, v⟫`, by their symptoms on the axes: parabola
  `y² = a x` (parameter `a`), hyperbola `x²/a² - y²/b² = 1`, ellipse `x²/a² + y²/b² = 1` with `a ≠ b`, circle
  `a = b`. A "hyperbola" or "section" is one branch (`x > 0`); "opposite sections" are both branches
  (`HF.H`), the conjugate opposite sections add `y²/b² - x²/a² = 1` (`HF.C`). A "conic section" (*coni
  sectio*) excludes the circle; "conic section or circumference of a circle" includes it.
* A line through `T` in direction `d ≠ 0` touches the curve `f = 0` at `T` (`Touch`) when `t ↦ f (T + t d)` has a
  double root at `0`; this is Apollonius' tangent (meets without cutting) for these curves.
* Diameter (I def. 4, 6): a line bisecting all chords of the figure parallel to a direction (and some such chord
  exists), `IsDiam`. For opposite sections chords may join the two branches. A diameter of opposite sections is
  upright (*recta*) when it does not meet them, transverse when it does. Conjugate diameters: each bisects the
  chords parallel to the other. Axis (I def. 7): a diameter perpendicular to the chords it bisects. The diameter
  through a point `P` of a section is the line through `P` parallel to the axis (parabola) or through the centre.
  Upright side (*latus rectum*) of a diameter `AB` with ordinates in direction `d`: the `p` with
  `ordinate² · AB = p · AX · XB` for every point of the figure (I.20–21), `Upright`.
* Constructions (Book II problems): a given section is a drawn curve. The construction may start from any two of
  its points and may intersect constructed lines with it (`KCon`: straightedge, compass, and line ∩ curve); a given
  point or angle (three points) is added to the data.
* Lines through a point in a direction meet another such line in a unique point (`Meet`, non-parallel). Triangles
  are measured as regions (`area` of the convex hull). Quadrilaterals `ABCD` (vertices in order) are measured by
  the shoelace value `|…|/2`, which is the measure of the region for every simple quadrilateral; for crossed
  positions of the figure this is the signed reading of R8 (the classical theorems III.2–12 hold in it).
* "Differs from … by …": `|T₁ - T₂| = T₃`; "exceeds by": `T₁ = T₂ + T₃`. Ratios of squares and rectangles are
  stated cross-multiplied.
* Where Apollonius' configuration is fixed only up to the symmetries of the figure (III.13–15: two adjacent
  sections), the statement is made for one labelling (`H1`, `C1`); every frame is quantified, so the
  reflections `u ↦ -u`, `v ↦ -v` give the others.
* III.8–10 are III.7 with the points specialised as the text says; their quadrilaterals are those of III.7 (the
  lettered figure is lost; the text says "the same suppositions").
-/

namespace OldestOpen.Listed.r3u20.Blind

noncomputable section

open EuclideanGeometry OldestOpen.Euclid Real RealInnerProductSpace

/-! ## General notions -/

/-- Orthonormal pair. -/
def Orth (u v : Pt) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0

/-- `M` is on the line through `X` in direction `d`. -/
def onPar (X d M : Pt) : Prop := ∃ t : ℝ, M = X + t • d

/-- Cross product of two plane vectors. -/
def cr (d e : Pt) : ℝ := d 0 * e 1 - d 1 * e 0

/-- `M` is the meeting point of the line through `P` along `d` and the line through `Q` along `e`. -/
def Meet (P d Q e M : Pt) : Prop := onPar P d M ∧ onPar Q e M ∧ cr d e ≠ 0

/-- Area of a triangle. -/
def triA (A B C : Pt) : ℝ := area (convexHull ℝ {A, B, C})

/-- Twice the signed area of the quadrilateral `ABCD`. -/
def shoe (A B C D : Pt) : ℝ :=
  (A 0 * B 1 - B 0 * A 1) + (B 0 * C 1 - C 0 * B 1) + (C 0 * D 1 - D 0 * C 1) + (D 0 * A 1 - A 0 * D 1)

/-- Area of the quadrilateral `ABCD`. -/
def quadA (A B C D : Pt) : ℝ := |shoe A B C D| / 2

/-- The line through `T` in direction `d` touches the curve `f = 0` at `T`. -/
def Touch (f : Pt → ℝ) (T d : Pt) : Prop :=
  d ≠ 0 ∧ f T = 0 ∧ ∃ c : ℝ, ∀ t : ℝ, f (T + t • d) = c * t ^ 2

/-- `L` is a diameter of the figure `K` bisecting the chords parallel to `d`. -/
def IsDiam (K : Set Pt) (L : AffineSubspace ℝ Pt) (d : Pt) : Prop :=
  d ≠ 0 ∧ (∃ P ∈ K, ∃ Q ∈ K, P ≠ Q ∧ ∃ t : ℝ, Q - P = t • d) ∧
    ∀ P ∈ K, ∀ Q ∈ K, P ≠ Q → (∃ t : ℝ, Q - P = t • d) → midpoint ℝ P Q ∈ L

/-- The line `XY` is an axis of `K`. -/
def IsAxis (K : Set Pt) (X Y : Pt) : Prop :=
  X ≠ Y ∧ ∃ d : Pt, IsDiam K line[ℝ, X, Y] d ∧ ⟪Y - X, d⟫ = 0

/-- `p` is the upright side of the diameter `AB` of `K`, ordinates in direction `d`. -/
def Upright (K : Set Pt) (A B d : Pt) (p : ℝ) : Prop :=
  0 < p ∧ ∀ P ∈ K, ∀ X ∈ line[ℝ, A, B], (∃ t : ℝ, P - X = t • d) →
    dist P X ^ 2 * dist A B = p * (dist A X * dist X B)

/-- Points obtainable from `S` by straightedge, compass, and intersecting lines with the drawn curve `K`. -/
inductive KCon (S K : Set Pt) : Pt → Prop
  | base {p : Pt} : p ∈ S → KCon S K p
  | lineLine {a b c d p : Pt} :
      KCon S K a → KCon S K b → KCon S K c → KCon S K d →
      a ≠ b → c ≠ d → line[ℝ, a, b] ≠ line[ℝ, c, d] →
      p ∈ line[ℝ, a, b] → p ∈ line[ℝ, c, d] → KCon S K p
  | lineCircle {a b c r p : Pt} :
      KCon S K a → KCon S K b → KCon S K c → KCon S K r →
      a ≠ b → p ∈ line[ℝ, a, b] → dist p c = dist r c → KCon S K p
  | circleCircle {c₁ r₁ c₂ r₂ p : Pt} :
      KCon S K c₁ → KCon S K r₁ → KCon S K c₂ → KCon S K r₂ →
      c₁ ≠ c₂ → dist p c₁ = dist r₁ c₁ → dist p c₂ = dist r₂ c₂ → KCon S K p
  | lineCurve {a b p : Pt} :
      KCon S K a → KCon S K b → a ≠ b → p ∈ line[ℝ, a, b] → p ∈ K → KCon S K p

/-! ## Single sections -/

/-- Kinds of section. -/
inductive Kind
  | parab
  | hyp
  | ell
  | circ
  deriving DecidableEq

/-- A section placed by a frame. -/
structure Conic where
  kind : Kind
  O : Pt
  u : Pt
  v : Pt
  a : ℝ
  b : ℝ

namespace Conic

/-- First coordinate. -/
def x (c : Conic) (P : Pt) : ℝ := ⟪P - c.O, c.u⟫

/-- Second coordinate. -/
def y (c : Conic) (P : Pt) : ℝ := ⟪P - c.O, c.v⟫

/-- Defining function. -/
def f (c : Conic) (P : Pt) : ℝ :=
  match c.kind with
  | .parab => c.y P ^ 2 - c.a * c.x P
  | .hyp => (c.x P / c.a) ^ 2 - (c.y P / c.b) ^ 2 - 1
  | .ell => (c.x P / c.a) ^ 2 + (c.y P / c.b) ^ 2 - 1
  | .circ => (c.x P / c.a) ^ 2 + (c.y P / c.b) ^ 2 - 1

/-- The curve (for a hyperbola, one branch). -/
def K (c : Conic) : Set Pt := {P | c.f P = 0 ∧ (c.kind = .hyp → 0 < c.x P)}

/-- Well formed. -/
def ok (c : Conic) : Prop :=
  Orth c.u c.v ∧ 0 < c.a ∧ 0 < c.b ∧ (c.kind = .ell → c.a ≠ c.b) ∧ (c.kind = .circ → c.a = c.b)

/-- Direction of the diameter through `P`. -/
def dd (c : Conic) (P : Pt) : Pt :=
  match c.kind with
  | .parab => c.u
  | _ => P - c.O

/-- `P` lies inside the section (on its concave side). -/
def Inside (c : Conic) (P : Pt) : Prop :=
  match c.kind with
  | .hyp => 0 < c.f P ∧ 0 < c.x P
  | _ => c.f P < 0

end Conic

/-! ## Opposite and conjugate opposite sections -/

/-- Frame of a pair of conjugate opposite sections. -/
structure HF where
  O : Pt
  u : Pt
  v : Pt
  a : ℝ
  b : ℝ

namespace HF

def ok (F : HF) : Prop := Orth F.u F.v ∧ 0 < F.a ∧ 0 < F.b

def X (F : HF) (P : Pt) : ℝ := ⟪P - F.O, F.u⟫ / F.a

def Y (F : HF) (P : Pt) : ℝ := ⟪P - F.O, F.v⟫ / F.b

/-- The opposite sections `X² - Y² = 1`. -/
def hq (F : HF) (P : Pt) : ℝ := F.X P ^ 2 - F.Y P ^ 2 - 1

/-- Their conjugates `Y² - X² = 1`. -/
def cq (F : HF) (P : Pt) : ℝ := F.Y P ^ 2 - F.X P ^ 2 - 1

def H (F : HF) : Set Pt := {P | F.hq P = 0}
def H1 (F : HF) : Set Pt := {P | F.hq P = 0 ∧ 0 < F.X P}
def H2 (F : HF) : Set Pt := {P | F.hq P = 0 ∧ F.X P < 0}
def C (F : HF) : Set Pt := {P | F.cq P = 0}
def C1 (F : HF) : Set Pt := {P | F.cq P = 0 ∧ 0 < F.Y P}
def C2 (F : HF) : Set Pt := {P | F.cq P = 0 ∧ F.Y P < 0}

/-- The asymptotes. -/
def asy (F : HF) : Set Pt := {P | F.X P ^ 2 = F.Y P ^ 2}

/-- Direction of an asymptote (`s = ±1`). -/
def asyDir (F : HF) (s : ℝ) : Pt := F.a • F.u + s • (F.b • F.v)

end HF

/-! ## Book II.37–43 -/

/-- `c01` (II.37). -/
def c01 : Prop :=
  ∀ F : HF, F.ok → ∀ G ∈ F.H1, ∀ Z ∈ F.H2, F.O ∉ line[ℝ, G, Z] →
    IsDiam F.H line[ℝ, F.O, midpoint ℝ G Z] (Z - G) ∧
    (∀ P ∈ F.H, P ∉ line[ℝ, F.O, midpoint ℝ G Z]) ∧
    IsDiam F.H line[ℝ, F.O, F.O + (Z - G)] (midpoint ℝ G Z - F.O) ∧
    ∃ P ∈ F.H, P ∈ line[ℝ, F.O, F.O + (Z - G)]

/-- `c02` (II.38). -/
def c02 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H2, ∀ E : Pt, Touch F.hq A (E - A) → Touch F.hq B (E - B) →
    IsDiam F.H line[ℝ, E, midpoint ℝ A B] (B - A) ∧
    (∀ P ∈ F.H, P ∉ line[ℝ, E, midpoint ℝ A B]) ∧
    IsDiam F.H line[ℝ, F.O, F.O + (B - A)] (midpoint ℝ A B - E) ∧
    ∃ P ∈ F.H, P ∈ line[ℝ, F.O, F.O + (B - A)]

/-- `c03` (II.39). -/
def c03 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H2, ∀ E : Pt, Touch F.hq A (E - A) → Touch F.hq B (E - B) →
    midpoint ℝ A B ∈ line[ℝ, F.O, E]

/-- `c04` (II.40). -/
def c04 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H2, ∀ E : Pt, Touch F.hq A (E - A) → Touch F.hq B (E - B) →
    ∀ P ∈ F.H, onPar E (B - A) P → Touch F.hq P (midpoint ℝ A B - P)

/-- `c05` (II.41). -/
def c05 : Prop :=
  ∀ F : HF, F.ok → ∀ P ∈ F.H, ∀ Q ∈ F.H, ∀ R ∈ F.H, ∀ S ∈ F.H, P ≠ Q → R ≠ S →
    line[ℝ, P, Q] ≠ line[ℝ, R, S] → F.O ∉ line[ℝ, P, Q] → F.O ∉ line[ℝ, R, S] →
    (∃ E : Pt, Wbtw ℝ P E Q ∧ Wbtw ℝ R E S) → midpoint ℝ P Q ≠ midpoint ℝ R S

/-- `c06` (II.42). -/
def c06 : Prop :=
  ∀ F : HF, F.ok → ∀ P ∈ F.H ∪ F.C, ∀ Q ∈ F.H ∪ F.C, ∀ R ∈ F.H ∪ F.C, ∀ S ∈ F.H ∪ F.C, P ≠ Q → R ≠ S →
    line[ℝ, P, Q] ≠ line[ℝ, R, S] → F.O ∉ line[ℝ, P, Q] → F.O ∉ line[ℝ, R, S] →
    (∃ E : Pt, Wbtw ℝ P E Q ∧ Wbtw ℝ R E S) → midpoint ℝ P Q ≠ midpoint ℝ R S

/-- `c07` (II.43): the two lines are conjugate diameters (of both pairs of opposite sections). -/
def c07 : Prop :=
  ∀ F : HF, F.ok → ∀ B ∈ ({F.H1, F.H2, F.C1, F.C2} : Set (Set Pt)), ∀ P ∈ B, ∀ Q ∈ B, P ≠ Q →
    IsDiam F.H line[ℝ, F.O, midpoint ℝ P Q] (Q - P) ∧
    IsDiam F.H line[ℝ, F.O, F.O + (Q - P)] (midpoint ℝ P Q - F.O) ∧
    IsDiam F.C line[ℝ, F.O, midpoint ℝ P Q] (Q - P) ∧
    IsDiam F.C line[ℝ, F.O, F.O + (Q - P)] (midpoint ℝ P Q - F.O)

/-! ## Book II.44–53: problems -/

/-- `c08` (II.44): to find a diameter of a given conic section. -/
def c08 : Prop :=
  ∀ c : Conic, c.ok → c.kind ≠ .circ → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q →
    ∃ X Y : Pt, KCon {P, Q} c.K X ∧ KCon {P, Q} c.K Y ∧ X ≠ Y ∧ ∃ d : Pt, IsDiam c.K line[ℝ, X, Y] d

/-- `c09` (II.45): to find the centre of a given ellipse or hyperbola. -/
def c09 : Prop :=
  ∀ c : Conic, c.ok → (c.kind = .hyp ∨ c.kind = .ell) → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q →
    KCon {P, Q} c.K c.O

/-- `c10` (II.46): to find the axis of a given parabola. -/
def c10 : Prop :=
  ∀ c : Conic, c.ok → c.kind = .parab → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q →
    ∃ X Y : Pt, KCon {P, Q} c.K X ∧ KCon {P, Q} c.K Y ∧ IsAxis c.K X Y

/-- `c11` (II.46): a parabola has only one axis. -/
def c11 : Prop :=
  ∀ c : Conic, c.ok → c.kind = .parab → ∀ X Y X' Y' : Pt, IsAxis c.K X Y → IsAxis c.K X' Y' →
    line[ℝ, X, Y] = line[ℝ, X', Y']

/-- `c12` (II.47): to find the axis of a given hyperbola or ellipse. -/
def c12 : Prop :=
  ∀ c : Conic, c.ok → (c.kind = .hyp ∨ c.kind = .ell) → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q →
    ∃ X Y : Pt, KCon {P, Q} c.K X ∧ KCon {P, Q} c.K Y ∧ IsAxis c.K X Y

/-- `c13` (II.48): a hyperbola or ellipse has no axes other than the ones found. -/
def c13 : Prop :=
  ∀ c : Conic, c.ok → (c.kind = .hyp ∨ c.kind = .ell) → ∀ X Y : Pt, IsAxis c.K X Y →
    line[ℝ, X, Y] = line[ℝ, c.O, c.O + c.u] ∨ line[ℝ, X, Y] = line[ℝ, c.O, c.O + c.v]

/-- `c14` (II.49): from a given point not inside a conic section, to draw a tangent. -/
def c14 : Prop :=
  ∀ c : Conic, c.ok → c.kind ≠ .circ → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q → ∀ Z : Pt, ¬ c.Inside Z →
    ∃ T X : Pt, KCon {P, Q, Z} c.K T ∧ KCon {P, Q, Z} c.K X ∧ T ∈ c.K ∧ Z ∈ line[ℝ, T, X] ∧
      Touch c.f T (X - T)

/-- `c15` (II.49): from a point outside a hyperbola within the angle of the asymptotes containing it, a second
tangent can be drawn, on the other side. -/
def c15 : Prop :=
  ∀ c : Conic, c.ok → c.kind = .hyp → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q → ∀ Z : Pt,
    |c.y Z / c.b| < c.x Z / c.a → c.f Z < 0 →
    ∃ T₁ T₂ : Pt, T₁ ∈ c.K ∧ T₂ ∈ c.K ∧ T₁ ≠ T₂ ∧ KCon {P, Q, Z} c.K T₁ ∧ KCon {P, Q, Z} c.K T₂ ∧
      Touch c.f T₁ (Z - T₁) ∧ Touch c.f T₂ (Z - T₂) ∧ (line[ℝ, Z, c.O]).SOppSide T₁ T₂

/-- `c16` (II.50): a tangent making with the axis, towards the section, a given acute angle. -/
def c16 : Prop :=
  ∀ c : Conic, c.ok → c.kind ≠ .circ → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q → ∀ D₁ D₂ D₃ : Pt,
    0 < ∠ D₁ D₂ D₃ → ∠ D₁ D₂ D₃ < π / 2 →
    ∃ T X : Pt, KCon {P, Q, D₁, D₂, D₃} c.K T ∧ KCon {P, Q, D₁, D₂, D₃} c.K X ∧ T ∈ c.K ∧
      Touch c.f T (X - T) ∧
      ∃ A₁ A₂ N R : Pt, IsAxis c.K A₁ A₂ ∧ N ∈ line[ℝ, A₁, A₂] ∧ N ∈ line[ℝ, T, X] ∧ N ≠ T ∧
        R ∈ c.K ∧ R ∈ line[ℝ, A₁, A₂] ∧ R ≠ N ∧ ∠ T N R = ∠ D₁ D₂ D₃

/-- `c17` (II.51; parabola and hyperbola, as the proof treats them): a tangent making with the diameter through
the point of contact a given acute angle. -/
def c17 : Prop :=
  ∀ c : Conic, c.ok → (c.kind = .parab ∨ c.kind = .hyp) → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q →
    ∀ D₁ D₂ D₃ : Pt, 0 < ∠ D₁ D₂ D₃ → ∠ D₁ D₂ D₃ < π / 2 →
    ∃ T X : Pt, KCon {P, Q, D₁, D₂, D₃} c.K T ∧ KCon {P, Q, D₁, D₂, D₃} c.K X ∧ T ∈ c.K ∧
      Touch c.f T (X - T) ∧ ∃ Y : Pt, onPar T (c.dd T) Y ∧ Y ≠ T ∧ ∠ X T Y = ∠ D₁ D₂ D₃

/-- `c18` (II.52): the angle of a tangent of an ellipse with the diameter through the contact point is not less
than the supplement of the angle at the end of the minor axis subtended by the major axis. -/
def c18 : Prop :=
  ∀ c : Conic, c.ok → c.kind = .ell → c.b < c.a → ∀ T ∈ c.K, ∀ X Y : Pt, Touch c.f T (X - T) →
    Y ∈ line[ℝ, c.O, T] → Y ≠ T →
    π - ∠ (c.O + c.a • c.u) (c.O + c.b • c.v) (c.O - c.a • c.u) ≤ ∠ X T Y

/-- `c19` (II.53): the given angle must not be less than that limit, and then the tangent can be drawn. -/
def c19 : Prop :=
  ∀ c : Conic, c.ok → c.kind = .ell → c.b < c.a → ∀ P ∈ c.K, ∀ Q ∈ c.K, P ≠ Q → ∀ D₁ D₂ D₃ : Pt,
    0 < ∠ D₁ D₂ D₃ → ∠ D₁ D₂ D₃ < π / 2 →
    ((∀ T ∈ c.K, ∀ X Y : Pt, Touch c.f T (X - T) → Y ∈ line[ℝ, c.O, T] → Y ≠ T →
        ∠ X T Y = ∠ D₁ D₂ D₃ →
        π - ∠ (c.O + c.a • c.u) (c.O + c.b • c.v) (c.O - c.a • c.u) ≤ ∠ D₁ D₂ D₃) ∧
     (π - ∠ (c.O + c.a • c.u) (c.O + c.b • c.v) (c.O - c.a • c.u) ≤ ∠ D₁ D₂ D₃ →
        ∃ T X : Pt, KCon {P, Q, D₁, D₂, D₃} c.K T ∧ KCon {P, Q, D₁, D₂, D₃} c.K X ∧ T ∈ c.K ∧
          Touch c.f T (X - T) ∧ ∃ Y : Pt, Y ∈ line[ℝ, c.O, T] ∧ Y ≠ T ∧ ∠ X T Y = ∠ D₁ D₂ D₃))

/-! ## Book III.1–3 (a section or circle) -/

/-- Tangents at `A ≠ B` of the section meet at `E`. -/
def Tan2 (c : Conic) (A B E : Pt) : Prop :=
  A ∈ c.K ∧ B ∈ c.K ∧ A ≠ B ∧ Touch c.f A (E - A) ∧ Touch c.f B (E - B)

/-- `c20` (III.1). -/
def c20 : Prop :=
  ∀ c : Conic, c.ok → ∀ A B E G D : Pt, Tan2 c A B E →
    Meet A (E - A) B (c.dd B) G → Meet B (E - B) A (c.dd A) D → triA A D E = triA G B E

/-- `c21` (III.2): through `H` on the section, parallels to the tangents at `A` and `B`. -/
def c21 : Prop :=
  ∀ c : Conic, c.ok → ∀ A B E G H L I M : Pt, Tan2 c A B E → H ∈ c.K →
    Meet A (E - A) B (c.dd B) G → Meet H (E - A) B (c.dd B) L → Meet H (E - B) A (E - A) I →
    Meet H (E - B) A (c.dd A) M → triA A I M = quadA G L H I

/-- The quadrilateral identity of III.3 / III.7 for points `Z, H`, tangents at `A, B` meeting at `E`, diameter
directions `dA, dB` through `A, B`. -/
def QId (A B E dA dB Z H : Pt) : Prop :=
  ∀ X P₁ P₂ P₃ P₄ : Pt, Meet H (E - A) Z (E - B) X → Meet Z (E - B) A dA P₁ → Meet H (E - B) A dA P₂ →
    Meet H (E - A) B dB P₃ → Meet Z (E - A) B dB P₄ → quadA P₁ P₂ H X = quadA P₃ P₄ Z X

/-- `c22` (III.3). -/
def c22 : Prop :=
  ∀ c : Conic, c.ok → ∀ A B E Z H : Pt, Tan2 c A B E → Z ∈ c.K → H ∈ c.K →
    QId A B E (c.dd A) (c.dd B) Z H

/-! ## Book III.4–12 (opposite sections) -/

/-- Tangents at `A ≠ B` of the opposite sections meet at `E`. -/
def HTan2 (F : HF) (A B E : Pt) : Prop :=
  A ≠ B ∧ Touch F.hq A (E - A) ∧ Touch F.hq B (E - B)

/-- `c23` (III.4). -/
def c23 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H2, ∀ G Z H : Pt, HTan2 F A B G →
    Meet A (F.O - A) B (G - B) Z → Meet B (F.O - B) A (G - A) H →
    triA A H F.O = triA B F.O Z ∧ triA A G Z = triA B G H

/-- `c24` (III.5). Tangents at `A` and `D` (on the two sections) meet at `E`; through `X` on either section, a
parallel to the chord `AD` and a parallel to the tangent at `A`. -/
def c24 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ D ∈ F.H2, ∀ E : Pt, HTan2 F A D E → ∀ X ∈ F.H, ∀ Zc Mt K L : Pt,
    Meet X (D - A) F.O (E - F.O) Zc → Meet X (E - A) F.O (E - F.O) Mt → Meet X (D - A) A (E - A) K →
    Meet X (D - A) A (A - F.O) L →
    |triA X Zc Mt - triA E Zc K| = triA A K L

/-- `c25` (III.6). Tangents at `A, B` of one section meet at `E`; `K` on the opposite section. -/
def c25 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H1, ∀ E : Pt, HTan2 F A B E → ∀ K ∈ F.H2, ∀ G L I M : Pt,
    Meet A (E - A) B (B - F.O) G → Meet K (E - A) B (B - F.O) L → Meet K (E - B) A (E - A) I →
    Meet K (E - B) A (A - F.O) M → triA A I M = quadA G L K I

/-- `c26` (III.7): a point on each section. -/
def c26 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H1, ∀ E : Pt, HTan2 F A B E → ∀ Z ∈ F.H1, ∀ H ∈ F.H2,
    QId A B E (A - F.O) (B - F.O) Z H ∧ QId A B E (A - F.O) (B - F.O) H Z

/-- `c27` (III.8): the points are those where the diameters meet the opposite section. -/
def c27 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H1, ∀ E : Pt, HTan2 F A B E → ∀ G ∈ F.H2, ∀ D ∈ F.H2,
    G ∈ line[ℝ, F.O, A] → D ∈ line[ℝ, F.O, B] →
    QId A B E (A - F.O) (B - F.O) G D ∧ QId A B E (A - F.O) (B - F.O) D G

/-- `c28` (III.9): one point between the diameters, the other where a diameter meets the opposite section. -/
def c28 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H1, ∀ E : Pt, HTan2 F A B E → ∀ K ∈ F.H1, ∀ G ∈ F.H2,
    (∃ s t : ℝ, 0 < s ∧ 0 < t ∧ K - F.O = s • (A - F.O) + t • (B - F.O)) → G ∈ line[ℝ, F.O, A] →
    QId A B E (A - F.O) (B - F.O) K G ∧ QId A B E (A - F.O) (B - F.O) G K

/-- `c29` (III.10): the points not where the diameters meet the sections. -/
def c29 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H1, ∀ E : Pt, HTan2 F A B E → ∀ K ∈ F.H1, ∀ L ∈ F.H2,
    K ∉ line[ℝ, F.O, A] → K ∉ line[ℝ, F.O, B] → L ∉ line[ℝ, F.O, A] → L ∉ line[ℝ, F.O, B] →
    QId A B E (A - F.O) (B - F.O) K L

/-- `c30` (III.11). Same figure as `c24`. -/
def c30 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ D ∈ F.H2, ∀ E : Pt, HTan2 F A D E → ∀ X ∈ F.H, ∀ Zc Mt K L : Pt,
    Meet X (D - A) F.O (E - F.O) Zc → Meet X (E - A) F.O (E - F.O) Mt → Meet X (D - A) A (E - A) K →
    Meet X (D - A) A (A - F.O) L →
    |triA X Zc Mt - triA A K L| = triA E Zc K

/-- `c31` (III.12): two points on one section, parallels to the chord `AD` and to the tangent at `A`; the
quadrilaterals on the diameter through `E` and on the diameter through `A` are equal. -/
def c31 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ D ∈ F.H2, ∀ E : Pt, HTan2 F A D E → ∀ Z H : Pt,
    (Z ∈ F.H1 ∧ H ∈ F.H1 ∨ Z ∈ F.H2 ∧ H ∈ F.H2) → ∀ X Q₁ Q₂ Q₃ Q₄ : Pt,
    Meet H (D - A) Z (E - A) X → Meet Z (E - A) F.O (E - F.O) Q₁ → Meet H (E - A) F.O (E - F.O) Q₂ →
    Meet H (D - A) F.O (A - F.O) Q₃ → Meet Z (D - A) F.O (A - F.O) Q₄ →
    quadA Q₁ Q₂ H X = quadA Q₃ Q₄ Z X

/-! ## Book III.13–15 (conjugate opposite sections) -/

/-- `c32` (III.13): tangents to adjacent sections. -/
def c32 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H, ∀ B ∈ F.C, ∀ E Z H : Pt, Touch F.hq A (E - A) → Touch F.cq B (E - B) →
    Meet B (E - B) F.O (A - F.O) Z → Meet A (E - A) F.O (B - F.O) H → triA B Z F.O = triA A H F.O

/-- `c33` (III.14): the point on either of the two touched sections. -/
def c33 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.C1, ∀ E : Pt, Touch F.hq A (E - A) → Touch F.cq B (E - B) →
    ∀ X ∈ F.H1 ∪ F.C1, ∀ a₁ a₂ b₁ b₂ H Z : Pt,
    Meet X (E - A) F.O (A - F.O) a₁ → Meet X (E - A) F.O (B - F.O) a₂ →
    Meet X (E - B) F.O (A - F.O) b₁ → Meet X (E - B) F.O (B - F.O) b₂ →
    Meet A (E - A) F.O (B - F.O) H → Meet B (E - B) F.O (A - F.O) Z →
    |triA a₁ a₂ F.O - triA X a₁ b₁| = triA F.O A H ∧ |triA b₁ b₂ F.O - triA X a₂ b₂| = triA F.O B Z

/-- `c34` (III.15): tangents to one section, the point on any of the conjugate sections. -/
def c34 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H1, ∀ E : Pt, HTan2 F A B E →
    ∀ X ∈ F.C, ∀ a₁ a₂ b₁ b₂ H Z : Pt,
    Meet X (E - A) F.O (A - F.O) a₁ → Meet X (E - A) F.O (B - F.O) a₂ →
    Meet X (E - B) F.O (A - F.O) b₁ → Meet X (E - B) F.O (B - F.O) b₂ →
    Meet A (E - A) F.O (B - F.O) H → Meet B (E - B) F.O (A - F.O) Z →
    triA X a₁ b₁ = triA a₁ a₂ F.O + triA F.O A H ∧ triA X a₂ b₂ = triA b₁ b₂ F.O + triA F.O B Z

/-! ## Book III.16–23 (ratios) -/

/-- `c35` (III.16). -/
def c35 : Prop :=
  ∀ c : Conic, c.ok → ∀ A B G : Pt, Tan2 c A B G → ∀ D ∈ c.K, ∀ Z ∈ c.K, ∀ E : Pt, D ≠ Z →
    onPar D (G - B) Z → Meet D (G - B) A (G - A) E →
    dist B G ^ 2 * dist E A ^ 2 = dist A G ^ 2 * (dist E Z * dist E D)

/-- `c36` (III.17). -/
def c36 : Prop :=
  ∀ c : Conic, c.ok → ∀ A B G : Pt, Tan2 c A B G → ∀ E ∈ c.K, ∀ K ∈ c.K, ∀ D ∈ c.K, ∀ T ∈ c.K, ∀ Z : Pt,
    E ≠ K → onPar E (G - A) K → D ≠ T → onPar D (G - B) T → Meet E (G - A) D (G - B) Z →
    dist A G ^ 2 * (dist Z T * dist Z D) = dist G B ^ 2 * (dist Z K * dist Z E)

/-- `c37` (III.18). -/
def c37 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H, ∀ B ∈ F.H, ∀ G : Pt, HTan2 F A B G → ∀ P ∈ F.H, ∀ Q ∈ F.H, ∀ E : Pt,
    P ≠ Q → onPar P (G - B) Q → Meet P (G - B) A (G - A) E →
    dist B G ^ 2 * dist E A ^ 2 = dist A G ^ 2 * (dist E P * dist E Q)

/-- `c38` (III.19). -/
def c38 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H, ∀ D ∈ F.H, ∀ Z : Pt, HTan2 F A D Z →
    ∀ P₁ ∈ F.H, ∀ Q₁ ∈ F.H, ∀ P₂ ∈ F.H, ∀ Q₂ ∈ F.H, ∀ L : Pt,
    P₁ ≠ Q₁ → onPar P₁ (Z - A) Q₁ → P₂ ≠ Q₂ → onPar P₂ (Z - D) Q₂ → Meet P₁ (Z - A) P₂ (Z - D) L →
    dist A Z ^ 2 * (dist L P₂ * dist L Q₂) = dist Z D ^ 2 * (dist L P₁ * dist L Q₁)

/-- `c39` (III.20). -/
def c39 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ G ∈ F.H2, ∀ Z : Pt, HTan2 F A G Z →
    ∀ B ∈ F.H, ∀ D ∈ F.H, ∀ K ∈ F.H, ∀ M ∈ F.H, ∀ L : Pt,
    B ≠ D → onPar Z (G - A) B → onPar Z (G - A) D → K ≠ M → onPar K (G - A) M →
    Meet K (G - A) A (Z - A) L →
    dist Z B * dist Z D * dist L A ^ 2 = dist L K * dist L M * dist Z A ^ 2

/-- `c40` (III.21). -/
def c40 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ G ∈ F.H2, ∀ Z : Pt, HTan2 F A G Z →
    ∀ B ∈ F.H, ∀ D ∈ F.H, ∀ H ∈ F.H, ∀ H' ∈ F.H, ∀ K ∈ F.H, ∀ K' ∈ F.H, ∀ Q : Pt,
    B ≠ D → onPar Z (G - A) B → onPar Z (G - A) D →
    H ≠ H' → onPar H (Z - A) H' → K ≠ K' → onPar K (G - A) K' → Meet H (Z - A) K (G - A) Q →
    dist Z B * dist Z D * (dist Q H * dist Q H') = dist Q K * dist Q K' * dist Z A ^ 2

/-- `c41` (III.22). -/
def c41 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H2, ∀ d₁ d₂ : Pt, Touch F.hq A d₁ → Touch F.hq B d₂ →
    (∃ t : ℝ, d₂ = t • d₁) → ∀ p : ℝ, Upright F.H A B d₁ p →
    ∀ Ξ : Pt, ∀ E ∈ F.H, ∀ H ∈ F.H, ∀ K ∈ F.H, ∀ M ∈ F.H,
    E ≠ H → onPar Ξ (B - A) E → onPar Ξ (B - A) H → K ≠ M → onPar Ξ d₁ K → onPar Ξ d₁ M →
    dist A B * (dist Ξ K * dist Ξ M) = p * (dist Ξ E * dist Ξ H)

/-- `c42` (III.23). -/
def c42 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ E ∈ F.H2, ∀ L : Pt, HTan2 F A E L →
    ∀ X : Pt, ∀ P₁ ∈ F.C, ∀ Q₁ ∈ F.C, ∀ P₂ ∈ F.C, ∀ Q₂ ∈ F.C,
    P₁ ≠ Q₁ → onPar X (L - A) P₁ → onPar X (L - A) Q₁ → P₂ ≠ Q₂ → onPar X (L - E) P₂ → onPar X (L - E) Q₂ →
    dist A L ^ 2 * (dist X P₂ * dist X Q₂) = dist E L ^ 2 * (dist X P₁ * dist X Q₁)

/-! ## Book III.24–29 (conjugate diameters) -/

/-- The common hypotheses of III.24–26: `OA` transverse, `OB` the conjugate upright semi-diameter, lines through
`Ξ` parallel to them meeting the sections at `P₁, P₂` and `Q₁, Q₂`. -/
def CD (F : HF) (A B Ξ P₁ P₂ Q₁ Q₂ : Pt) : Prop :=
  A ∈ F.H ∧ B ∈ F.C ∧ IsDiam F.H line[ℝ, F.O, B] (A - F.O) ∧
    P₁ ∈ F.H ∧ P₂ ∈ F.H ∧ P₁ ≠ P₂ ∧ onPar Ξ (A - F.O) P₁ ∧ onPar Ξ (A - F.O) P₂ ∧
    Q₁ ∈ F.C ∧ Q₂ ∈ F.C ∧ Q₁ ≠ Q₂ ∧ onPar Ξ (B - F.O) Q₁ ∧ onPar Ξ (B - F.O) Q₂

/-- `c43` (III.24): meeting point in the space between the four sections. -/
def c43 : Prop :=
  ∀ F : HF, F.ok → ∀ A B Ξ P₁ P₂ Q₁ Q₂ : Pt, CD F A B Ξ P₁ P₂ Q₁ Q₂ → F.hq Ξ < 0 → F.cq Ξ < 0 →
    dist Ξ P₁ * dist Ξ P₂ + dist Ξ Q₁ * dist Ξ Q₂ * (dist F.O A ^ 2 / dist F.O B ^ 2) = 2 * dist F.O A ^ 2

/-- `c44` (III.25): meeting point inside one of the conjugate sections. -/
def c44 : Prop :=
  ∀ F : HF, F.ok → ∀ A B Ξ P₁ P₂ Q₁ Q₂ : Pt, CD F A B Ξ P₁ P₂ Q₁ Q₂ → 0 < F.cq Ξ →
    dist Ξ P₁ * dist Ξ P₂ = dist Ξ Q₁ * dist Ξ Q₂ * (dist F.O A ^ 2 / dist F.O B ^ 2) + 2 * dist F.O A ^ 2

/-- `c45` (III.26): meeting point inside one of the sections of the transverse diameter. -/
def c45 : Prop :=
  ∀ F : HF, F.ok → ∀ A B Ξ P₁ P₂ Q₁ Q₂ : Pt, CD F A B Ξ P₁ P₂ Q₁ Q₂ → 0 < F.hq Ξ →
    dist Ξ P₁ * dist Ξ P₂ + 2 * dist F.O A ^ 2 = dist Ξ Q₁ * dist Ξ Q₂ * (dist F.O A ^ 2 / dist F.O B ^ 2)

/-- `c46` (III.27): ellipse or circle; `AΓ` the upright diameter with upright side `p`, `BΔ` the transverse. -/
def c46 : Prop :=
  ∀ c : Conic, c.ok → (c.kind = .ell ∨ c.kind = .circ) →
    ∀ A ∈ c.K, ∀ G ∈ c.K, ∀ B ∈ c.K, ∀ D ∈ c.K, midpoint ℝ A G = c.O → midpoint ℝ B D = c.O →
    IsDiam c.K line[ℝ, c.O, B] (A - c.O) → ∀ p : ℝ, Upright c.K A G (B - c.O) p →
    ∀ Ξ : Pt, ∀ N ∈ c.K, ∀ N' ∈ c.K, ∀ K ∈ c.K, ∀ M ∈ c.K,
    N ≠ N' → onPar Ξ (B - c.O) N → onPar Ξ (B - c.O) N' → K ≠ M → onPar Ξ (A - c.O) K → onPar Ξ (A - c.O) M →
    dist Ξ N ^ 2 + dist Ξ N' ^ 2 + (dist Ξ K ^ 2 + dist Ξ M ^ 2) * (p / dist A G) = dist B D ^ 2

/-- `c47` (III.28). -/
def c47 : Prop :=
  ∀ F : HF, F.ok → ∀ A B Ξ P₁ P₂ Q₁ Q₂ : Pt, CD F A B Ξ P₁ P₂ Q₁ Q₂ →
    (dist Ξ Q₁ ^ 2 + dist Ξ Q₂ ^ 2) * (2 * dist F.O A) ^ 2 =
      (dist Ξ P₁ ^ 2 + dist Ξ P₂ ^ 2) * (2 * dist F.O B) ^ 2

/-- `c48` (III.29): the parallel to the upright diameter cuts the asymptotes at `S₁, S₂`. -/
def c48 : Prop :=
  ∀ F : HF, F.ok → ∀ A B Ξ P₁ P₂ Q₁ Q₂ : Pt, CD F A B Ξ P₁ P₂ Q₁ Q₂ → ∀ S₁ ∈ F.asy, ∀ S₂ ∈ F.asy,
    S₁ ≠ S₂ → onPar Ξ (B - F.O) S₁ → onPar Ξ (B - F.O) S₂ →
    (dist Ξ S₁ ^ 2 + dist Ξ S₂ ^ 2 + (2 * dist F.O B) ^ 2 / 2) * (2 * dist F.O A) ^ 2 =
      (dist Ξ P₁ ^ 2 + dist Ξ P₂ ^ 2) * (2 * dist F.O B) ^ 2

/-! ## Book III.30–31 -/

/-- `c49` (III.30). -/
def c49 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H1, ∀ E : Pt, HTan2 F A B E → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    ∀ P ∈ F.H, ∀ M ∈ line[ℝ, A, B], onPar E (F.asyDir s) P → onPar E (F.asyDir s) M → P = midpoint ℝ E M

/-- `c50` (III.31). -/
def c50 : Prop :=
  ∀ F : HF, F.ok → ∀ A ∈ F.H1, ∀ B ∈ F.H2, ∀ E : Pt, HTan2 F A B E → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    ∀ P ∈ F.H, ∀ M ∈ line[ℝ, A, B], onPar E (F.asyDir s) P → onPar E (F.asyDir s) M → P = midpoint ℝ E M

end

end OldestOpen.Listed.r3u20.Blind
