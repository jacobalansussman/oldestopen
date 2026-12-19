import Mathlib

/-!
# Unit r4u07, blind statements (Menelaus, Sphaerica I.13 - III.1, Halley's Latin)

Conventions not fixed by the rules:
* The sphere is the unit sphere in `ℝ³`; arcs are great-circle arcs measured by the central angle `arc`;
  the angle at a vertex `a` between arcs to `x`, `y` is the angle between their tangent vectors at `a`
  (the inclination of their planes, Sphaerica defs.). A spherical triangle has vertices not on one great circle
  (sides less than a semicircle).
* `SBtw x p q`: `x` lies strictly inside the minor arc `pq`; `SMid` is the midpoint of that arc; a point "inside"
  a triangle is a positive combination of its vertices.
* "Arcs drawn to the base containing with it an angle equal to the base angle" (Book II): the foot `i` of the arc
  from `d` satisfies `∠ d i g = ∠ b a g` (the angle at the foot on the side of the far end `g`). The divided points
  are taken in order from the vertex (`b, d, e, z, g`, with `d = e` allowed for "continuous" arcs), and the feet in
  the corresponding order from `a`.
* Spherical constructions (II.1-II.2) assert existence only (no compass framework on the sphere).
* Parallels (II.10-II.13): an orthonormal frame `q, r, p` (`p` the pole, `q` the node of the oblique circle,
  which ascends towards `r` with inclination `ε`, touching the parallel of latitude `ε`). `gcp q r p o λ α s` is the
  point at arc `s` from the node `eqp λ` on the great circle of inclination `α` ascending towards increasing
  longitude (`o = 1`) or decreasing longitude (`o = -1`); `α = π/2` gives the meridians. A great circle touching
  the parallel of latitude `α` is one of inclination `α`. The arc cut on a meridian by two parallels is the
  difference of latitudes; the arc of the equator between two meridians is the angle of the horizontal parts.
  Drawn arcs run from a point down to their node without passing the summit (`0 ≤ s ≤ π/2`).
* I.18-I.19, I.30-I.35: the enunciations' "greater" fixes which sides; the unequal sides are named `ab < bg`.
* I.22: the enunciation (garbled) is read by the proof: the angle at `a` is not less than right and the arcs
  `ab`, `bg` containing the other angle `b` are less than a quadrant.
* I.29 (only the end survives): the surviving words treat the arc bisecting the angle.
* I.33 corollary: the clause on the arcs is cut off after "arcusque"; completed as in I.34 corollary.
* I.34 corollary: the text says the piece next to the greater side is the greater (R7; the true colunar
  statement has it the smaller).
* II.1: the point is on `bg` (the side opposite the obtuse angle) and the sides `ab, bg` together are less than a
  semicircle, as the proof assumes.
* III.1 parallel case: read as the case `nm` a semicircle (`m = -n`), where `ne + em` is a semicircle.
  III.1 further form: `sin aΔ : sin an = (sin ΔΘ : sin Θm)(sin me : sin en)`, the inversion the proof gives
  (the OCR's `A` read as `Δ`).
-/

namespace OldestOpen.Listed.r4u07.Blind

open Real

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of the (unit) sphere. -/
def OnS (x : E3) : Prop := ‖x‖ = 1

/-- Great-circle arc between two points of the sphere, as a central angle. -/
noncomputable def arc (x y : E3) : ℝ := InnerProductGeometry.angle x y

/-- Tangent direction at `a` of the great-circle arc towards `x`. -/
noncomputable def tang (a x : E3) : E3 := x - (@inner ℝ _ _ a x) • a

/-- Spherical angle at `a` between the arcs `ax`, `ay`. -/
noncomputable def sang (x a y : E3) : ℝ := InnerProductGeometry.angle (tang a x) (tang a y)

/-- A spherical triangle: three points of the sphere not on one great circle. -/
def STri (a b c : E3) : Prop := OnS a ∧ OnS b ∧ OnS c ∧ LinearIndependent ℝ ![a, b, c]

/-- `x` lies strictly inside the minor arc `pq`. -/
def SBtw (x p q : E3) : Prop := OnS x ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ x = α • p + β • q

/-- `d` is the midpoint of the arc `ag`. -/
def SMid (d a g : E3) : Prop := SBtw d a g ∧ arc a d = arc d g

/-- `p` is inside the spherical triangle `abc`. -/
def SInside (p a b c : E3) : Prop :=
  OnS p ∧ ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ p = α • a + β • b + γ • c

/-- `x` is a pole of the great circle through `a`, `g`. -/
def IsPole (x a g : E3) : Prop := OnS x ∧ @inner ℝ _ _ x a = 0 ∧ @inner ℝ _ _ x g = 0

/-- Book II figure: `d, e, z` on `bg` in order from `b`, feet `i, θ, k` on `ag` in order from `a`, each drawn arc
making with the base the angle `∠ b a g`. -/
def Cfg (a b g d e z i θ k : E3) : Prop :=
  STri a b g ∧ SBtw d b g ∧ SBtw e b g ∧ SBtw z b g ∧ arc b d ≤ arc b e ∧ arc b e < arc b z ∧
    SBtw i a g ∧ SBtw θ a g ∧ SBtw k a g ∧ arc a i ≤ arc a θ ∧ arc a θ < arc a k ∧
    sang d i g = sang b a g ∧ sang e θ g = sang b a g ∧ sang z k g = sang b a g

/-! ## Book I -/

/-- I.13: an angle equal, the sides `bg`, `ag` equal, the remaining angles both acute or both obtuse. -/
def c01 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → sang b a g = sang e d z →
    arc b g = arc e z → arc a g = arc d z →
    ((sang a b g < π / 2 ∧ sang d e z < π / 2) ∨ (sang a b g > π / 2 ∧ sang d e z > π / 2)) →
    arc a b = arc d e ∧ sang a g b = sang d z e ∧ sang a b g = sang d e z

/-- I.13, case of right angles at `a`, `d`. -/
def c02 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → sang b a g = π / 2 → sang e d z = π / 2 →
    arc b g = arc e z → arc a g = arc d z →
    ((sang a b g < π / 2 ∧ sang d e z < π / 2) ∨ (sang a b g > π / 2 ∧ sang d e z > π / 2)) →
    arc a b = arc d e ∧ sang a g b = sang d z e ∧ sang a b g = sang d e z

/-- I.14: angle-side-angle. -/
def c03 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → sang b a g = sang e d z → sang a g b = sang d z e →
    arc a g = arc d z → arc a b = arc d e ∧ arc b g = arc e z ∧ sang a b g = sang d e z

/-- I.15: angles at `a, g` equal, the sides about the remaining angle equal, `b`, `e` not poles of `ag`, `dz`. -/
def c04 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → sang b a g = sang e d z → sang a g b = sang d z e →
    arc a b = arc d e → arc b g = arc e z → ¬ IsPole b a g → ¬ IsPole e d z → arc a g = arc d z

/-- I.16: angles at `a, g` equal, `bg = ez`, and `ab + de` not a semicircle. -/
def c05 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → sang b a g = sang e d z → sang a g b = sang d z e →
    arc b g = arc e z → arc a b + arc d e ≠ π →
    arc a b = arc d e ∧ arc a g = arc d z ∧ sang a b g = sang d e z

/-- I.17: three angles equal give three sides equal. -/
def c06 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → sang b a g = sang e d z → sang a b g = sang d e z →
    sang a g b = sang d z e → arc a b = arc d e ∧ arc b g = arc e z ∧ arc a g = arc d z

/-- I.18: `b = d`, `g = z`, `e > a`. -/
def c07 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → sang a b g = sang e d z → sang a g b = sang d z e →
    sang d e z > sang b a g →
    arc d z > arc b g ∧
    (arc a g + arc e z = π → arc a b = arc d e) ∧
    (arc a g + arc e z > π → arc a b > arc d e) ∧
    (arc a g + arc e z < π → arc a b < arc d e)

/-- I.19. -/
def c08 : Prop :=
  ∀ a b g d e z : E3, STri a b g → STri d e z → arc a g = arc d z →
    sang b a g > sang e d z → sang a g b < sang d z e →
    sang a b g ≥ π / 2 → sang d e z ≥ π / 2 → arc b g > arc e z ∧ arc d e > arc a b

/-- I.20. -/
def c09 : Prop :=
  ∀ a b g d : E3, STri a b g → SMid d a g →
    (sang a b g = sang b a g + sang a g b → arc b d = arc a d) ∧
    (sang a b g > sang b a g + sang a g b → arc b d < arc a d) ∧
    (sang a b g < sang b a g + sang a g b → arc b d > arc a d) ∧
    (sang a b g ≤ π / 2 → arc b d > arc a d)

/-- I.20 corollary: the angle in a semicircle exceeds a right angle and equals the other two angles together. -/
def c10 : Prop :=
  ∀ a b g d : E3, STri a b g → SMid d a g → arc d b = arc d a →
    sang a b g > π / 2 ∧ sang a b g = sang b a g + sang a g b

/-- I.21. -/
def c11 : Prop :=
  ∀ a b g : E3, STri a b g → sang a b g ≥ π / 2 → arc a b < π / 2 → arc b g < π / 2 →
    sang b a g < π / 2 ∧ sang b g a < π / 2

/-- I.22. -/
def c12 : Prop :=
  ∀ a b g : E3, STri a b g → sang b a g ≥ π / 2 → arc a b < π / 2 → arc b g < π / 2 →
    arc a g < π / 2 ∧ sang a b g < π / 2 ∧ sang a g b < π / 2

/-- I.23. -/
def c13 : Prop :=
  ∀ a b g d e : E3, STri a b g → SMid d a b → SMid e b g → arc d e > arc a g / 2

/-- I.24. -/
def c14 : Prop :=
  ∀ a b g d e : E3, STri a b g → sang a b g ≥ π / 2 → SMid d a b → SMid e b g →
    sang b d e < sang b a g ∧ sang b e d < sang b g a

/-- I.25. -/
def c15 : Prop :=
  ∀ a b g d e z : E3, STri a b g → sang b a g ≥ π / 2 → SMid e b g → SMid d a b → SMid z a g →
    sang b d e < sang b a g ∧ sang e z g < sang b a g

/-- I.26. -/
def c16 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b + arc b g = π → SBtw d a g →
    (sang a b d = sang d b g → arc a d = arc d g) ∧
    (arc a d = arc d g → sang a b d = sang d b g ∧ arc b d = π / 2)

/-- I.27. -/
def c17 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b + arc b g = π → SBtw d a g → SBtw e a g → d ≠ e →
    (sang a b d = sang e b g → arc a d = arc g e ∧ arc b d + arc b e = π) ∧
    (arc a d = arc g e → sang a b d = sang e b g ∧ arc b d + arc b e = π)

/-- I.29 (end): sides together less than a semicircle, the arc bisecting the angle is less than a quadrant. -/
def c18 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b + arc b g < π → SBtw d a g → sang a b d = sang d b g →
    arc b d < π / 2

/-- I.29 corollary. -/
def c19 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b + arc b g > π → SBtw d a g →
    (sang a b d = sang d b g → arc b d > π / 2) ∧ (arc a d = arc d g → arc b d > π / 2)

/-- I.30. -/
def c20 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b < arc b g → arc a b + arc b g < π → SBtw d a g →
    (sang a b d = sang d b g → arc a d < arc d g) ∧ (arc a d = arc d g → sang a b d > sang d b g)

/-- I.30 corollary 1. -/
def c21 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b < arc b g → arc a b + arc b g > π → SBtw d a g →
    sang a b d = sang d b g → arc a d > arc d g

/-- I.30 corollary 2. -/
def c22 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b < arc b g → arc a b + arc b g > π → SBtw d a g →
    arc a d = arc d g → sang d b g > sang a b d

/-- I.30 further part. -/
def c23 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b < arc b g → arc a b + arc b g < π → SBtw d a g →
    (sang a b d = sang d b g ∨ arc a d = arc d g) → arc a b + arc b g > 2 * arc b d

/-- I.30 further corollary. -/
def c24 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b < arc b g → arc a b + arc b g > π → SBtw d a g →
    (sang a b d = sang d b g ∨ arc a d = arc d g) → arc b d > (arc a b + arc b g) / 2

/-- I.31. -/
def c25 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b < arc b g → arc a b + arc b g < π → SBtw d a g →
    arc b d = (arc a b + arc b g) / 2 → arc a d > arc d g ∧ sang a b d > sang d b g

/-- I.31 corollary. -/
def c26 : Prop :=
  ∀ a b g d : E3, STri a b g → arc a b < arc b g → arc a b + arc b g > π → SBtw d a g →
    arc b d = (arc a b + arc b g) / 2 → arc d g > arc a d ∧ sang d b g > sang a b d

/-- I.32. -/
def c27 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b < arc b g → arc a b + arc b g < π → SMid d a g →
    SBtw e b d → sang b a e > sang b g e

/-- I.33. -/
def c28 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b < arc b g → arc a b + arc b g < π →
    SBtw d a g → SBtw e a g → arc a d = arc g e →
    sang a b d > sang e b g ∧ arc b d + arc b e < arc a b + arc b g

/-- I.33 corollary. -/
def c29 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b < arc b g → arc a b + arc b g > π →
    SBtw d a g → SBtw e a g → arc a d = arc g e →
    sang e b g > sang a b d ∧ arc b d + arc b e > arc a b + arc b g

/-- I.34. -/
def c30 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b < arc b g → arc a b + arc b g < π →
    SBtw d a g → SBtw e a g → sang a b d = sang e b g →
    arc a d < arc e g ∧ arc b d + arc b e < arc a b + arc b g

/-- I.34 corollary (as the text has it). -/
def c31 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b < arc b g → arc a b + arc b g > π →
    SBtw d a g → SBtw e a g → sang a b d = sang e b g →
    arc e g > arc a d ∧ arc b d + arc b e > arc a b + arc b g

/-- I.35. -/
def c32 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b < arc b g → arc a b + arc b g < π →
    SBtw d a g → SBtw e a g → arc a d < arc a e → arc b d + arc b e = arc a b + arc b g →
    arc a d > arc e g ∧ sang a b d > sang e b g

/-- I.35 corollary. -/
def c33 : Prop :=
  ∀ a b g d e : E3, STri a b g → arc a b < arc b g → arc a b + arc b g > π →
    SBtw d a g → SBtw e a g → arc a d < arc a e → arc b d + arc b e = arc a b + arc b g →
    arc e g > arc a d ∧ sang e b g > sang a b d

/-! ## Book II -/

/-- II.1: from a point `d` of `bg` (angle `a` obtuse) an arc to `ag` making with it the angle `a`. -/
def c34 : Prop :=
  ∀ a b g d : E3, STri a b g → sang b a g > π / 2 → arc a b + arc b g < π → SBtw d b g →
    ∃ θ, SBtw θ a g ∧ sang d θ g = sang b a g

/-- II.2. -/
def c35 : Prop :=
  ∀ a b g : E3, STri a b g → sang b a g < π / 2 → sang b g a < π / 2 →
    (∀ d, SBtw d b g → ∃ k, SBtw k a g ∧ sang d k g = sang b a g) ∧
    (∀ d, SBtw d a b → ∃ k, SBtw k a g ∧ sang d k a = sang b g a) ∧
    (∀ d, SInside d a b g → (∃ k, SBtw k a g ∧ sang d k g = sang b a g) ∧
      (∃ k, SBtw k a g ∧ sang d k a = sang b g a)) ∧
    (arc a b < π / 2 → ∀ d k, SInside d a b g → SBtw k a g → sang d k g = sang b a g →
      ∃ x, SBtw x b g ∧ SBtw d k x)

/-- II.3. -/
def c36 : Prop :=
  ∀ a b g d z e θ i : E3, STri a b g → sang a b g ≤ π / 2 → arc a b < π / 2 → arc b g < π / 2 →
    SInside d a b g → SBtw z a g → SBtw e a g → SBtw θ b g → SBtw i a b →
    SBtw d z θ → SBtw d e i → sang d z g = sang b a g → sang d e a = sang b g a →
    arc b θ < arc d i ∧ arc b i < arc θ d

/-- II.4. -/
def c37 : Prop :=
  ∀ a b g d e z i θ k : E3, Cfg a b g d e z i θ k → arc a b = arc b g → sang a b g ≤ π / 2 →
    sang b a g < π / 2 → sang b g a < π / 2 →
    (arc b d = arc e z → arc a i > arc θ k ∧ arc a b + arc z k = arc d i + arc e θ) ∧
    (arc a i = arc θ k → arc b d < arc e z ∧ arc a b + arc z k < arc d i + arc e θ)

/-- II.5: equal arcs `ad = ez` on the base, arcs to the greater side `bg` meeting it at `i, θ, k`. -/
def c38 : Prop :=
  ∀ a b g d e z i θ k : E3, Cfg a b g i θ k d e z → sang a b g ≤ π / 2 → arc a b < arc b g →
    arc b g ≤ π / 2 → arc a d = arc e z →
    arc b i < arc θ k ∧ arc a b + arc z k < arc d i + arc e θ

/-- II.6. -/
def c39 : Prop :=
  ∀ a b g d e z i θ k : E3, Cfg a b g d e z i θ k → sang a b g ≤ π / 2 → arc a b ≠ arc b g →
    arc a b ≤ π / 2 → arc b g ≤ π / 2 → arc b d = arc e z →
    arc a i > arc θ k ∧
    (arc b g > arc a b → arc a b + arc z k < arc d i + arc e θ) ∧
    (arc b g < arc a b → arc a b + arc z k > arc d i + arc e θ)

/-- II.7. -/
def c40 : Prop :=
  ∀ a b g d e z i θ k : E3, Cfg a b g d e z i θ k → sang a b g ≤ π / 2 → arc a b < arc b g →
    arc b g ≤ π / 2 → arc a b + arc z k = arc d i + arc e θ →
    arc a i > arc θ k ∧ arc b d > arc e z

/-- II.7 addition: the smaller side `ba` divided, arcs to the base `ga` at the angle `g`. -/
def c41 : Prop :=
  ∀ a b g d e z i θ k : E3, Cfg g b a d e z i θ k → sang a b g ≤ π / 2 → arc a b < arc b g →
    arc b g ≤ π / 2 →
    (arc b d = arc e z → arc g b + arc z k > arc d i + arc e θ) ∧
    (arc g b + arc z k = arc d i + arc e θ → arc b d < arc e z)

/-- II.8. -/
def c42 : Prop :=
  ∀ a b g d e z i θ k : E3, STri a b g → sang a b g ≤ π / 2 → arc a b < arc b g → arc b g ≤ π / 2 →
    SBtw d b g → SBtw e b g → SBtw z b g → arc b d ≤ arc b e → arc b e < arc b z →
    SBtw i a g → SBtw θ a g → SBtw k a g → arc a i ≤ arc a θ → arc a θ < arc a k →
    arc θ k = arc a i → arc e z = arc b d →
    (sang d i g = sang b a g → sang e θ g = sang b a g → sang z k g > sang b a g) ∧
    (sang d i g = sang b a g → sang z k g = sang b a g → sang e θ g < sang b a g)

/-- II.9. -/
def c43 : Prop :=
  ∀ a b g d e z i θ k : E3, Cfg a b g d e z i θ k → sang b a g < π / 2 → sang b g a < π / 2 →
    arc a b < π / 2 → arc b g < π / 2 → arc a b ≤ arc b g → arc b d = arc e z →
    arc a i > arc θ k

/-! ## Parallels (II.10 - II.13) -/

/-- Point of the equator at longitude `l`. -/
noncomputable def eqp (q r : E3) (l : ℝ) : E3 := Real.cos l • q + Real.sin l • r

/-- Point at arc `s` from the node `eqp l` on the great circle of inclination `α`, orientation `o`. -/
noncomputable def gcp (q r p : E3) (o l α s : ℝ) : E3 :=
  Real.cos s • eqp q r l +
    Real.sin s • (Real.cos α • (o • (-Real.sin l • q + Real.cos l • r)) + Real.sin α • p)

/-- Latitude (the meridian arc from the equator). -/
noncomputable def lat (p x : E3) : ℝ := Real.arcsin (@inner ℝ _ _ x p)

/-- Horizontal part. -/
noncomputable def hor (p x : E3) : E3 := x - (@inner ℝ _ _ p x) • p

/-- Arc of the equator between the meridians through `x` and `y`. -/
noncomputable def eqArc (p x y : E3) : ℝ := InnerProductGeometry.angle (hor p x) (hor p y)

/-- II.10: equal arcs `θk` (nearer the contact) and `λm` (nearer the equator) on the oblique circle. -/
def c44 : Prop :=
  ∀ (q r p : E3) (ε u v h : ℝ), Orthonormal ℝ ![q, r, p] → 0 < ε → ε < π / 2 →
    0 ≤ v → v < u → 0 < h → u + h ≤ π / 2 →
    lat p (gcp q r p 1 0 ε (v + h)) - lat p (gcp q r p 1 0 ε v) >
        lat p (gcp q r p 1 0 ε (u + h)) - lat p (gcp q r p 1 0 ε u) ∧
      eqArc p (gcp q r p 1 0 ε v) (gcp q r p 1 0 ε (v + h)) <
        eqArc p (gcp q r p 1 0 ε u) (gcp q r p 1 0 ε (u + h))

/-- II.11: arcs `ab`, `de` of one great circle symmetric about the crossing point `γ`; great circles through a
pole `z` of either circle and through `a, b, d, e` meet the other circle at `h, θ, k, l`: `hθ = kl`. -/
def c45 : Prop :=
  ∀ n₁ n₂ γ a b d e z h θ k l : E3, OnS n₁ → OnS n₂ → LinearIndependent ℝ ![n₁, n₂] →
    OnS γ → @inner ℝ _ _ γ n₁ = 0 → @inner ℝ _ _ γ n₂ = 0 →
    (∀ x ∈ ({a, b, d, e} : Set E3), OnS x ∧ @inner ℝ _ _ x n₁ = 0) → a ≠ b →
    SBtw γ a e → arc γ a = arc γ e → SBtw γ b d → arc γ b = arc γ d →
    (z = n₁ ∨ z = -n₁ ∨ z = n₂ ∨ z = -n₂) →
    (∀ x y, (x, y) ∈ ({(a, h), (b, θ), (d, k), (e, l)} : Set (E3 × E3)) →
      OnS y ∧ @inner ℝ _ _ y n₂ = 0 ∧ ∃ c t : ℝ, 0 < t ∧ y = c • z + t • x) →
    arc h θ = arc k l

/-- Shared figure for II.12-II.13: drawn great circles of inclination `α`, orientation `o`, through
`θ = x(u+h), k = x(u), λ = x(v+h), m = x(v)` with nodes at longitudes `l₁..l₄`; parallel-cut points on the drawn
circle through `θ` at parameters `t₂, t₃, t₄` (latitudes of `k, λ, m`); `C` constrains `ε`. Conclusion `P` about
(equator pieces `n₁n₂`, `n₃n₄`) and (arcs `θξ`, `οπ`). -/
def DrawnFig (o α : ℝ) (C : ℝ → Prop) (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (q r p : E3) (ε u v h : ℝ), Orthonormal ℝ ![q, r, p] → 0 < ε → ε < π / 2 → C ε →
    0 ≤ v → v < u → 0 < h → u + h ≤ π / 2 →
    ∀ l₁ s₁ l₂ s₂ l₃ s₃ l₄ s₄ : ℝ,
      0 ≤ s₁ → s₁ ≤ π / 2 → 0 ≤ s₂ → s₂ ≤ π / 2 → 0 ≤ s₃ → s₃ ≤ π / 2 → 0 ≤ s₄ → s₄ ≤ π / 2 →
      gcp q r p o l₁ α s₁ = gcp q r p 1 0 ε (u + h) → gcp q r p o l₂ α s₂ = gcp q r p 1 0 ε u →
      gcp q r p o l₃ α s₃ = gcp q r p 1 0 ε (v + h) → gcp q r p o l₄ α s₄ = gcp q r p 1 0 ε v →
      ∀ t₂ t₃ t₄ : ℝ, 0 ≤ t₂ → t₂ ≤ s₁ → 0 ≤ t₃ → t₃ ≤ s₁ → 0 ≤ t₄ → t₄ ≤ s₁ →
        lat p (gcp q r p o l₁ α t₂) = lat p (gcp q r p 1 0 ε u) →
        lat p (gcp q r p o l₁ α t₃) = lat p (gcp q r p 1 0 ε (v + h)) →
        lat p (gcp q r p o l₁ α t₄) = lat p (gcp q r p 1 0 ε v) →
        P (arc (eqp q r l₁) (eqp q r l₂)) (arc (eqp q r l₃) (eqp q r l₄))
          (arc (gcp q r p o l₁ α s₁) (gcp q r p o l₁ α t₂))
          (arc (gcp q r p o l₁ α t₃) (gcp q r p o l₁ α t₄))

/-- II.12: drawn circles through the poles (`α = π/2`) or touching a smaller parallel, inclined the same way. -/
def c46 : Prop :=
  ∀ α : ℝ, 0 < α → α ≤ π / 2 → DrawnFig 1 α (fun ε => ε < α) (fun e₁ e₂ c₁ c₂ => e₂ < e₁ ∧ c₂ > c₁)

/-- II.13: drawn circles touching a larger parallel, inclined either way. -/
def c47 : Prop :=
  ∀ o α : ℝ, (o = 1 ∨ o = -1) → 0 < α →
    DrawnFig o α (fun ε => α < ε) (fun e₁ e₂ c₁ c₂ => e₂ < e₁ ∧ c₂ < c₁)

/-! ## Book III -/

/-- III.1 (Menelaus's theorem). -/
def c48 : Prop :=
  ∀ n m a e d θ : E3, STri n m a → SBtw e n m → SBtw d n a → SBtw θ e a → SBtw θ d m →
    Real.sin (arc a n) / Real.sin (arc a d) =
      Real.sin (arc n e) / Real.sin (arc e m) * (Real.sin (arc m θ) / Real.sin (arc θ d))

/-- III.1, parallel case: `nm` a semicircle (`m = -n`); `sin ne = sin em`. -/
def c49 : Prop :=
  ∀ n a e d θ : E3, OnS n → OnS a → OnS e → LinearIndependent ℝ ![n, a, e] →
    SBtw d n a → SBtw θ e a → SBtw θ d (-n) →
    Real.sin (arc n e) = Real.sin (arc e (-n)) ∧
    Real.sin (arc a n) / Real.sin (arc a d) =
      Real.sin (arc n e) / Real.sin (arc e (-n)) * (Real.sin (arc (-n) θ) / Real.sin (arc θ d))

/-- III.1, further form. -/
def c50 : Prop :=
  ∀ n m a e d θ : E3, STri n m a → SBtw e n m → SBtw d n a → SBtw θ e a → SBtw θ d m →
    Real.sin (arc a d) / Real.sin (arc a n) =
      Real.sin (arc θ d) / Real.sin (arc m θ) * (Real.sin (arc m e) / Real.sin (arc e n))

end OldestOpen.Listed.r4u07.Blind
