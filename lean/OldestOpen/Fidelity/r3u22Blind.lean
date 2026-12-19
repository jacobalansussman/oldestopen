import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u22, blind statements (Apollonius, Conics IV.26–57, V.1–8, fragments)

Conventions (not fixed by the rules):
* Conic sections are given in the plane by Apollonius' own symptoms (Conics I.11–14) with respect to a
  diameter and its ordinates: a vertex `O`, unit vectors `u` (along the diameter) and `v` (ordinate direction),
  not parallel; parameter `p > 0`, transverse diameter `d > 0`. Coordinates `O + x • u + y • v`.
  parabola `y² = p x`; hyperbola (one section) `y² = p x + (p/d) x²`, `x ≥ 0`, its opposite section the
  branch `x ≤ -d`; ellipse `y² = p x - (p/d) x²` (not a circle); circle as usual. By I.52–60 these are exactly
  the sections of a cone. Each figure is a pair `(curve, concave-side region)`.
* A line touches a section at `P` when it passes through `P` and its other points fall neither on the section
  nor inside it (I def./I.17). Two sections touch at `P` when they have a common tangent there.
* Meeting / cutting points are the common points; their number is `Set.encard`.
* "Concavities the same way" at a contact point: the concave-side regions lie on the same side of the common
  tangent; "convexities reversed": on opposite sides. For two meeting points the "line between the meeting
  points" is a bounded component of the curve minus those points (an arc); two arcs have concavities the same
  way when they lie on the same side of the chord, convexities reversed when on opposite sides.
* "Falling outside / inside" (IV.31, 32) is read near the contact points (a parabola cannot lie wholly inside
  an ellipse).
* Problems with a diorismos (c43, c45, c46): whenever the problem has a solution, it has one constructible
  from the data.
-/

namespace OldestOpen.Listed.r3u22.Blind

open OldestOpen.Euclid EuclideanGeometry

noncomputable section

/-- A figure: the curve and the region on its concave side. -/
abbrev Sec := Set Pt × Set Pt

def coord (O u v : Pt) (x y : ℝ) : Pt := O + x • u + y • v

def UnitFrame (u v : Pt) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ LinearIndependent ℝ ![u, v]

/-- Frame of an axis: ordinates perpendicular to the diameter. -/
def AxisFrame (u v : Pt) : Prop := UnitFrame u v ∧ inner ℝ u v = 0

def parab (O u v : Pt) (p : ℝ) : Sec :=
  ({P | ∃ x y, P = coord O u v x y ∧ y ^ 2 = p * x}, {P | ∃ x y, P = coord O u v x y ∧ y ^ 2 < p * x})

def hyp (O u v : Pt) (p d : ℝ) : Sec :=
  ({P | ∃ x y, P = coord O u v x y ∧ 0 ≤ x ∧ y ^ 2 = p * x + p / d * x ^ 2},
   {P | ∃ x y, P = coord O u v x y ∧ 0 < x ∧ y ^ 2 < p * x + p / d * x ^ 2})

def hypOpp (O u v : Pt) (p d : ℝ) : Sec :=
  ({P | ∃ x y, P = coord O u v x y ∧ x ≤ -d ∧ y ^ 2 = p * x + p / d * x ^ 2},
   {P | ∃ x y, P = coord O u v x y ∧ x < -d ∧ y ^ 2 < p * x + p / d * x ^ 2})

def ell (O u v : Pt) (p d : ℝ) : Sec :=
  ({P | ∃ x y, P = coord O u v x y ∧ y ^ 2 = p * x - p / d * x ^ 2},
   {P | ∃ x y, P = coord O u v x y ∧ y ^ 2 < p * x - p / d * x ^ 2})

def circ (c : Pt) (r : ℝ) : Sec := (Metric.sphere c r, Metric.ball c r)

def IsParabola (K : Sec) : Prop := ∃ O u v p, UnitFrame u v ∧ 0 < p ∧ K = parab O u v p

/-- A hyperbola (one section) with centre `c`. -/
def IsHyperbolaC (K : Sec) (c : Pt) : Prop :=
  ∃ O u v p d, UnitFrame u v ∧ 0 < p ∧ 0 < d ∧ K = hyp O u v p d ∧ c = O - (d / 2) • u

def IsHyperbola (K : Sec) : Prop := ∃ c, IsHyperbolaC K c

def NotCircle (K : Sec) : Prop := ¬ ∃ c r, K.1 = Metric.sphere c r

def IsEllipseC (K : Sec) (c : Pt) : Prop :=
  ∃ O u v p d, UnitFrame u v ∧ 0 < p ∧ 0 < d ∧ K = ell O u v p d ∧ c = O + (d / 2) • u ∧ NotCircle K

def IsEllipse (K : Sec) : Prop := ∃ c, IsEllipseC K c

def IsCircleC (K : Sec) (c : Pt) : Prop := ∃ r, 0 < r ∧ K = circ c r

def IsCircle (K : Sec) : Prop := ∃ c, IsCircleC K c

/-- "A section of a cone or circumference of a circle". -/
def IsConicOrCircle (K : Sec) : Prop := IsParabola K ∨ IsHyperbola K ∨ IsEllipse K ∨ IsCircle K

/-- `A`, `B` are opposite sections (two branches of one hyperbola). -/
def IsOpposite (A B : Sec) : Prop :=
  ∃ O u v p d, UnitFrame u v ∧ 0 < p ∧ 0 < d ∧ A = hyp O u v p d ∧ B = hypOpp O u v p d

def TangentAt (K : Sec) (P w : Pt) : Prop :=
  P ∈ K.1 ∧ w ≠ 0 ∧ ∀ t : ℝ, t ≠ 0 → P + t • w ∉ K.1 ∪ K.2

def Touch (K L : Sec) (P : Pt) : Prop := ∃ w, TangentAt K P w ∧ TangentAt L P w

def ConcaveSame (K L : Sec) (A : Pt) : Prop :=
  ∃ w, TangentAt K A w ∧ TangentAt L A w ∧ ∃ X ∈ K.2, ∃ Y ∈ L.2, (line[ℝ, A, A + w]).SSameSide X Y

def ConvexReversed (K L : Sec) (A : Pt) : Prop :=
  ∃ w, TangentAt K A w ∧ TangentAt L A w ∧ ∃ X ∈ K.2, ∃ Y ∈ L.2, (line[ℝ, A, A + w]).SOppSide X Y

/-- `S` is an arc of `K` between `A` and `Z`. -/
def IsArc (K : Sec) (A Z : Pt) (S : Set Pt) : Prop :=
  ∃ P, P ∈ (K.1 ∩ {A, Z}ᶜ) ∧ S = connectedComponentIn ((K.1 ∩ {A, Z}ᶜ)) P ∧ Bornology.IsBounded S

def ArcsSameSide (K L : Sec) (A Z : Pt) (SK SL : Set Pt) : Prop :=
  IsArc K A Z SK ∧ IsArc L A Z SL ∧ ∃ X ∈ SK, ∃ Y ∈ SL, (line[ℝ, A, Z]).SSameSide X Y

def ArcsOppSide (K L : Sec) (A Z : Pt) : Prop :=
  ∃ SK SL, IsArc K A Z SK ∧ IsArc L A Z SL ∧ ∃ X ∈ SK, ∃ Y ∈ SL, (line[ℝ, A, Z]).SOppSide X Y

/-- `K` lies on the concave side of (or on) `L` near `A`. -/
def NearInside (K L : Sec) (A : Pt) : Prop :=
  ∃ ε > 0, ∀ Q ∈ K.1, dist Q A < ε → Q ∈ L.1 ∪ L.2

def TouchPairs (H H' B1 B2 : Sec) (P : Pt) : Prop :=
  Touch H B1 P ∨ Touch H B2 P ∨ Touch H' B1 P ∨ Touch H' B2 P

/-! ## Conics IV -/

/-- IV.26. -/
def c01 : Prop := ∀ (K L : Sec) (P : Pt), IsConicOrCircle K → IsConicOrCircle L → K.1 ≠ L.1 →
  Touch K L P → (K.1 ∩ L.1 ∩ {P}ᶜ).encard ≤ 2

/-- IV.27. -/
def c02 : Prop := ∀ (K L : Sec) (A B : Pt), IsConicOrCircle K → IsConicOrCircle L → K.1 ≠ L.1 →
  A ≠ B → Touch K L A → Touch K L B → K.1 ∩ L.1 ⊆ {A, B}

/-- IV.27, case of parallel tangents at the contacts. -/
def c03 : Prop := ∀ (K L : Sec) (A B w : Pt), IsConicOrCircle K → IsConicOrCircle L → K.1 ≠ L.1 →
  A ≠ B → TangentAt K A w → TangentAt L A w → TangentAt K B w → TangentAt L B w →
  K.1 ∩ L.1 ⊆ {A, B}

/-- IV.27, case of a further meeting point between the contacts. -/
def c04 : Prop := ∀ (K L : Sec) (A B : Pt) (S : Set Pt), IsConicOrCircle K → IsConicOrCircle L →
  K.1 ≠ L.1 → A ≠ B → Touch K L A → Touch K L B → IsArc K A B S → K.1 ∩ L.1 ∩ S = ∅

/-- IV.30. -/
def c05 : Prop := ∀ K L : Sec, IsParabola K → IsParabola L → K.1 ≠ L.1 →
  {P | Touch K L P}.encard ≤ 1

/-- IV.31. -/
def c06 : Prop := ∀ K H : Sec, IsParabola K → IsHyperbola H →
  ¬ ∃ A B, A ≠ B ∧ Touch K H A ∧ Touch K H B ∧
    ∃ ε > 0, ∀ Q ∈ K.1, (dist Q A < ε ∨ dist Q B < ε) → Q ∉ H.2

/-- IV.32. -/
def c07 : Prop := ∀ K E : Sec, IsParabola K → (IsEllipse E ∨ IsCircle E) →
  ¬ ∃ A B, A ≠ B ∧ Touch K E A ∧ Touch K E B ∧
    ∃ ε > 0, ∀ Q ∈ K.1, (dist Q A < ε ∨ dist Q B < ε) → Q ∈ E.1 ∪ E.2

/-- IV.33. -/
def c08 : Prop := ∀ (K L : Sec) (c : Pt), IsHyperbolaC K c → IsHyperbolaC L c → K.1 ≠ L.1 →
  ¬ ∃ A B, A ≠ B ∧ Touch K L A ∧ Touch K L B

/-- IV.34. -/
def c09 : Prop := ∀ (K L : Sec) (c A B : Pt), IsEllipseC K c → (IsEllipseC L c ∨ IsCircleC L c) →
  K.1 ≠ L.1 → A ≠ B → Touch K L A → Touch K L B → c ∈ line[ℝ, A, B]

/-- IV.36. -/
def c11 : Prop := ∀ (K B1 B2 : Sec) (A Z : Pt) (SK SB : Set Pt), IsConicOrCircle K → IsOpposite B1 B2 →
  A ≠ Z → K.1 ∩ B1.1 = {A, Z} → ArcsSameSide K B1 A Z SK SB →
  (K.1 \ (SK ∪ {A, Z})) ∩ B2.1 = ∅

/-- IV.37. -/
def c12 : Prop := ∀ K B1 B2 : Sec, IsConicOrCircle K → IsOpposite B1 B2 → K.1 ≠ B1.1 → K.1 ≠ B2.1 →
  (K.1 ∩ B1.1).Nonempty → (K.1 ∩ B2.1).encard ≤ 2

/-- IV.38. -/
def c13 : Prop := ∀ K B1 B2 : Sec, IsConicOrCircle K → IsOpposite B1 B2 → K.1 ≠ B1.1 → K.1 ≠ B2.1 →
  (K.1 ∩ (B1.1 ∪ B2.1)).encard ≤ 4

/-- IV.39. -/
def c14 : Prop := ∀ (K B1 B2 : Sec) (A : Pt), IsConicOrCircle K → IsOpposite B1 B2 → K.1 ≠ B1.1 →
  Touch K B1 A → NearInside K B1 A → K.1 ∩ B2.1 = ∅

/-- IV.40. -/
def c15 : Prop := ∀ (K B1 B2 : Sec) (A B : Pt), IsConicOrCircle K → IsOpposite B1 B2 →
  Touch K B1 A → Touch K B2 B → K.1 ∩ (B1.1 ∪ B2.1) ⊆ {A, B}

/-- IV.41. -/
def c16 : Prop := ∀ (H H' B1 B2 : Sec) (A Z : Pt), IsOpposite H H' → IsOpposite B1 B2 →
  A ≠ Z → H.1 ∩ B1.1 = {A, Z} → ArcsOppSide H B1 A Z → H'.1 ∩ B2.1 = ∅

/-- IV.42. -/
def c17 : Prop := ∀ H H' B1 B2 : Sec, IsOpposite H H' → IsOpposite B1 B2 →
  (H.1 ∩ B1.1).Nonempty → (H.1 ∩ B2.1).Nonempty →
  (H'.1 ∩ B1.1).encard ≤ 1 ∧ (H'.1 ∩ B2.1).encard ≤ 1

/-- IV.43. -/
def c18 : Prop := ∀ (H H' B1 B2 : Sec) (A Z C D : Pt), IsOpposite H H' → IsOpposite B1 B2 →
  A ≠ Z → C ≠ D → H.1 ∩ B1.1 = {A, Z} → H.1 ∩ B2.1 = {C, D} →
  ArcsOppSide H B1 A Z → ArcsOppSide H B2 C D → H'.1 ∩ (B1.1 ∪ B2.1) = ∅

/-- IV.44. -/
def c19 : Prop := ∀ H H' B1 B2 : Sec, IsOpposite H H' → IsOpposite B1 B2 →
  (H.1 ∩ B1.1).encard = 4 → H'.1 ∩ B2.1 = ∅

/-- IV.45. -/
def c20 : Prop := ∀ (H H' B1 B2 : Sec) (A Z C : Pt) (SH SB : Set Pt), IsOpposite H H' →
  IsOpposite B1 B2 → A ≠ Z → H.1 ∩ B1.1 = {A, Z} → ArcsSameSide H B1 A Z SH SB →
  H.1 ∩ B2.1 = {C} → H'.1 ∩ (B1.1 ∪ B2.1) = ∅

/-- IV.46. -/
def c21 : Prop := ∀ H H' B1 B2 : Sec, IsOpposite H H' → IsOpposite B1 B2 →
  (H.1 ∩ B1.1).encard = 3 → (H'.1 ∩ B2.1).encard ≤ 1

/-- IV.47. -/
def c22 : Prop := ∀ (H H' B1 B2 : Sec) (A : Pt), IsOpposite H H' → IsOpposite B1 B2 →
  Touch H B1 A → (H.1 ∩ B2.1).encard = 2 → H'.1 ∩ (B1.1 ∪ B2.1) = ∅

/-- IV.48. -/
def c23 : Prop := ∀ (H H' B1 B2 : Sec) (A : Pt), IsOpposite H H' → IsOpposite B1 B2 → H.1 ≠ B1.1 →
  Touch H B1 A → (H.1 ∩ B1.1 ∩ {A}ᶜ).encard = 2 → H'.1 ∩ B2.1 = ∅

/-- IV.49. -/
def c24 : Prop := ∀ (H H' B1 B2 : Sec) (A C : Pt), IsOpposite H H' → IsOpposite B1 B2 → H.1 ≠ B1.1 →
  Touch H B1 A → C ∈ H.1 ∩ B1.1 → C ≠ A → (H'.1 ∩ B2.1).encard ≤ 1

/-- IV.50. -/
def c25 : Prop := ∀ (H H' B1 B2 : Sec) (A : Pt), IsOpposite H H' → IsOpposite B1 B2 → H.1 ≠ B1.1 →
  Touch H B1 A → (H'.1 ∩ B2.1).encard ≤ 2

/-- IV.51. -/
def c26 : Prop := ∀ (H H' B1 B2 : Sec) (A B : Pt), IsOpposite H H' → IsOpposite B1 B2 →
  Touch H B1 A → Touch H B2 B → H'.1 ∩ (B1.1 ∪ B2.1) = ∅

/-- IV.52. -/
def c27 : Prop := ∀ (H H' B1 B2 : Sec) (A D : Pt), IsOpposite H H' → IsOpposite B1 B2 → H.1 ≠ B1.1 →
  Touch H B1 A → Touch H' B2 D → ConcaveSame H B1 A → ConcaveSame H' B2 D →
  (H.1 ∪ H'.1) ∩ (B1.1 ∪ B2.1) ⊆ {A, D}

/-- IV.53. -/
def c28 : Prop := ∀ (H H' B1 B2 : Sec) (A B : Pt), IsOpposite H H' → IsOpposite B1 B2 → H.1 ≠ B1.1 →
  A ≠ B → Touch H B1 A → Touch H B1 B → H'.1 ∩ B2.1 = ∅

/-- IV.54. -/
def c29 : Prop := ∀ (H H' B1 B2 : Sec) (A : Pt), IsOpposite H H' → IsOpposite B1 B2 →
  Touch H B1 A → ConvexReversed H B1 A → H'.1 ∩ B2.1 = ∅

/-- IV.55. -/
def c30 : Prop := ∀ H H' B1 B2 : Sec, IsOpposite H H' → IsOpposite B1 B2 →
  H.1 ∪ H'.1 ≠ B1.1 ∪ B2.1 → ((H.1 ∪ H'.1) ∩ (B1.1 ∪ B2.1)).encard ≤ 4

/-- IV.56. -/
def c31 : Prop := ∀ (H H' B1 B2 : Sec) (P : Pt), IsOpposite H H' → IsOpposite B1 B2 →
  H.1 ∪ H'.1 ≠ B1.1 ∪ B2.1 → TouchPairs H H' B1 B2 P →
  ((H.1 ∪ H'.1) ∩ (B1.1 ∪ B2.1) ∩ {P}ᶜ).encard ≤ 2

/-- IV.57. -/
def c32 : Prop := ∀ (H H' B1 B2 : Sec) (P Q : Pt), IsOpposite H H' → IsOpposite B1 B2 →
  H.1 ∪ H'.1 ≠ B1.1 ∪ B2.1 → P ≠ Q → TouchPairs H H' B1 B2 P → TouchPairs H H' B1 B2 Q →
  (H.1 ∪ H'.1) ∩ (B1.1 ∪ B2.1) ⊆ {P, Q}

/-! ## Fragment 59 (Ptolemy XII.1): stationary point, eccentric hypothesis.
Observer (centre of the zodiac) at `0 : ℂ`; the eccentric's centre `ρ e^{i ωs t}` moves forward with angular
speed `ωs`; the star moves on the eccentric (radius `R`) backward with angular speed `ωa` relative to the line
from the observer through the eccentric's centre (the motion that makes this hypothesis equivalent to the
epicycle one; read so per R8). The star at the time `t0` is at the nearer intersection `P t0` of a line through
the observer, which lies between `P t0` and the other intersection `Q`. Stationary: the apparent angular
velocity `Im (conj P · P') / |P|²` vanishes. -/
def c33 : Prop := ∀ (ρ R ωs ωa θ t0 : ℝ) (Q : ℂ), 0 < ρ → 0 < R → 0 < ωs → 0 < ωa →
  let P : ℝ → ℂ := fun t => (ρ : ℂ) * Complex.exp (((ωs * t : ℝ) : ℂ) * Complex.I) +
    (R : ℂ) * Complex.exp ((((ωs - ωa) * t + θ : ℝ) : ℂ) * Complex.I)
  let C0 : ℂ := (ρ : ℂ) * Complex.exp (((ωs * t0 : ℝ) : ℂ) * Complex.I)
  ‖Q - C0‖ = R → (∃ k : ℝ, k < 0 ∧ Q = (k : ℂ) * P t0) → ‖P t0‖ < ‖Q‖ →
  (‖P t0 - Q‖ / 2) / ‖P t0‖ = ωs / ωa →
  ((starRingEnd ℂ) (P t0) * deriv P t0).im = 0

/-! ## Conics V.1–8 -/

/-- V.1 (hyperbola, ellipse with the ordinate's foot between vertex and centre). -/
def c35 : Prop := ∀ (O u v n : Pt) (p d x y : ℝ) (t : Pt), UnitFrame u v → 0 < p → 0 < d →
  ‖n‖ = 1 → inner ℝ n u = 0 →
  ((0 ≤ x → y ^ 2 = p * x + p / d * x ^ 2 →
      t ∈ line[ℝ, O - (d / 2) • u, O + (p / 2) • n] → (∃ s : ℝ, t = O + x • u + s • n) →
      ‖coord O u v x y - (O + x • u)‖ ^ 2 = 2 * area (convexHull ℝ {O, O + (p / 2) • n, t, O + x • u})) ∧
   (NotCircle (ell O u v p d) → 0 ≤ x → x < d / 2 → y ^ 2 = p * x - p / d * x ^ 2 →
      t ∈ line[ℝ, O + (d / 2) • u, O + (p / 2) • n] → (∃ s : ℝ, t = O + x • u + s • n) →
      ‖coord O u v x y - (O + x • u)‖ ^ 2 = 2 * area (convexHull ℝ {O, O + (p / 2) • n, t, O + x • u})))

/-- V.2. -/
def c36 : Prop := ∀ (O u v n : Pt) (p d y : ℝ), UnitFrame u v → 0 < p → 0 < d → NotCircle (ell O u v p d) →
  ‖n‖ = 1 → inner ℝ n u = 0 → y ^ 2 = p * (d / 2) - p / d * (d / 2) ^ 2 →
  ‖coord O u v (d / 2) y - (O + (d / 2) • u)‖ ^ 2 =
    2 * area (convexHull ℝ {O, O + (p / 2) • n, O + (d / 2) • u})

/-- V.3. -/
def c37 : Prop := ∀ (O u v n : Pt) (p d x y : ℝ) (f : Pt), UnitFrame u v → 0 < p → 0 < d →
  NotCircle (ell O u v p d) → ‖n‖ = 1 → inner ℝ n u = 0 → d / 2 < x → y ^ 2 = p * x - p / d * x ^ 2 →
  f ∈ line[ℝ, O + (d / 2) • u, O + (p / 2) • n] → (∃ s : ℝ, f = O + x • u + s • n) →
  ‖coord O u v x y - (O + x • u)‖ ^ 2 =
    2 * (area (convexHull ℝ {O, O + (p / 2) • n, O + (d / 2) • u}) -
      area (convexHull ℝ {O + (d / 2) • u, O + x • u, f}))

/-- V.4. -/
def c38 : Prop := ∀ (O u v : Pt) (p : ℝ), AxisFrame u v → 0 < p →
  let E := O + (p / 2) • u
  (∀ P ∈ (parab O u v p).1, P ≠ O → dist E O < dist E P) ∧
  (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ^ 2 = p * x₁ → y₂ ^ 2 = p * x₂ → x₁ < x₂ →
    dist E (coord O u v x₁ y₁) < dist E (coord O u v x₂ y₂)) ∧
  (∀ x y : ℝ, y ^ 2 = p * x → dist E (coord O u v x y) ^ 2 = dist E O ^ 2 + x ^ 2)

/-- V.5. -/
def c39 : Prop := ∀ (O u v : Pt) (p d : ℝ), AxisFrame u v → 0 < p → 0 < d →
  let E := O + (p / 2) • u
  (∀ P ∈ (hyp O u v p d).1, P ≠ O → dist E O < dist E P) ∧
  (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → y₁ ^ 2 = p * x₁ + p / d * x₁ ^ 2 →
    y₂ ^ 2 = p * x₂ + p / d * x₂ ^ 2 → x₁ < x₂ →
    dist E (coord O u v x₁ y₁) < dist E (coord O u v x₂ y₂)) ∧
  (∀ x y : ℝ, 0 ≤ x → y ^ 2 = p * x + p / d * x ^ 2 →
    dist E (coord O u v x y) ^ 2 = dist E O ^ 2 + x * (x * (d + p) / d))

/-- V.6 (major axis: `p < d`, i.e. the other axis `√(p d)` is shorter than `d`). -/
def c40 : Prop := ∀ (O u v : Pt) (p d : ℝ), AxisFrame u v → 0 < p → p < d →
  let E := O + (p / 2) • u
  let G := O + d • u
  dist E O = p / 2 ∧
  (∀ P ∈ (ell O u v p d).1, P ≠ O → dist E O < dist E P) ∧
  (∀ P ∈ (ell O u v p d).1, P ≠ G → dist E P < dist E G) ∧
  (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ^ 2 = p * x₁ - p / d * x₁ ^ 2 → y₂ ^ 2 = p * x₂ - p / d * x₂ ^ 2 → x₁ < x₂ →
    dist E (coord O u v x₁ y₁) < dist E (coord O u v x₂ y₂)) ∧
  (∀ x y : ℝ, y ^ 2 = p * x - p / d * x ^ 2 →
    dist E (coord O u v x y) ^ 2 = dist E O ^ 2 + x * (x * (d - p) / d))

/-- V.7: a point `F` on the minimum line `O E` of V.4–6. -/
def c41 : Prop := ∀ (O u v F : Pt) (p d : ℝ), AxisFrame u v → 0 < p → 0 < d →
  Wbtw ℝ O F (O + (p / 2) • u) →
  ((∀ P ∈ (parab O u v p).1, P ≠ O → dist F O < dist F P) ∧
   (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ^ 2 = p * x₁ → y₂ ^ 2 = p * x₂ → 0 ≤ y₁ * y₂ → x₁ < x₂ →
     dist F (coord O u v x₁ y₁) < dist F (coord O u v x₂ y₂))) ∧
  ((∀ P ∈ (hyp O u v p d).1, P ≠ O → dist F O < dist F P) ∧
   (∀ x₁ y₁ x₂ y₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → y₁ ^ 2 = p * x₁ + p / d * x₁ ^ 2 →
     y₂ ^ 2 = p * x₂ + p / d * x₂ ^ 2 → 0 ≤ y₁ * y₂ → x₁ < x₂ →
     dist F (coord O u v x₁ y₁) < dist F (coord O u v x₂ y₂))) ∧
  (p < d →
   (∀ P ∈ (ell O u v p d).1, P ≠ O → dist F O < dist F P) ∧
   (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ^ 2 = p * x₁ - p / d * x₁ ^ 2 → y₂ ^ 2 = p * x₂ - p / d * x₂ ^ 2 →
     0 ≤ y₁ * y₂ → x₁ < x₂ → dist F (coord O u v x₁ y₁) < dist F (coord O u v x₂ y₂)))

/-- V.8. -/
def c42 : Prop := ∀ (O u v : Pt) (p g yM : ℝ), AxisFrame u v → 0 < p → p / 2 < g →
  yM ^ 2 = p * (g - p / 2) →
  let E := O + g • u
  let M := coord O u v (g - p / 2) yM
  (∀ P ∈ (parab O u v p).1, dist E M ≤ dist E P) ∧
  (∀ x₁ y₁ x₂ y₂ : ℝ, y₁ ^ 2 = p * x₁ → y₂ ^ 2 = p * x₂ → 0 ≤ y₁ * yM → 0 ≤ y₂ * yM →
    |x₁ - (g - p / 2)| < |x₂ - (g - p / 2)| →
    dist E (coord O u v x₁ y₁) < dist E (coord O u v x₂ y₂)) ∧
  (∀ x y : ℝ, y ^ 2 = p * x → dist E (coord O u v x y) ^ 2 = dist E M ^ 2 + (x - (g - p / 2)) ^ 2)

/-! ## Cutting off of an area; Determinate section -/

/-- Pappus VII.7: the problem of the Cutting off of an Area. -/
def c43 : Prop := ∀ E A₁ B₁ A₂ B₂ G₁ G₂ K₁ K₂ K₃ K₄ : Pt, A₁ ≠ B₁ → A₂ ≠ B₂ →
  line[ℝ, A₁, B₁] ≠ line[ℝ, A₂, B₂] → E ∉ line[ℝ, A₁, B₁] → E ∉ line[ℝ, A₂, B₂] →
  G₁ ∈ line[ℝ, A₁, B₁] → G₂ ∈ line[ℝ, A₂, B₂] → K₁ ≠ K₂ → K₃ ≠ K₄ →
  (∃ Z₁ Z₂, Z₁ ∈ line[ℝ, A₁, B₁] ∧ Z₂ ∈ line[ℝ, A₂, B₂] ∧ Collinear ℝ {E, Z₁, Z₂} ∧
    dist G₁ Z₁ * dist G₂ Z₂ = dist K₁ K₂ * dist K₃ K₄) →
  ∃ Z₁ Z₂, Constructible {E, A₁, B₁, A₂, B₂, G₁, G₂, K₁, K₂, K₃, K₄} Z₁ ∧
    Constructible {E, A₁, B₁, A₂, B₂, G₁, G₂, K₁, K₂, K₃, K₄} Z₂ ∧
    Z₁ ∈ line[ℝ, A₁, B₁] ∧ Z₂ ∈ line[ℝ, A₂, B₂] ∧ Collinear ℝ {E, Z₁, Z₂} ∧
    dist G₁ Z₁ * dist G₂ Z₂ = dist K₁ K₂ * dist K₃ K₄

/-- Pappus VII.67: the seventh locus (parallels through the given point fall on the end-points). -/
def c44 : Prop := ∀ O A B E G₁ G₂ Z₁ Z₂ : Pt, O ≠ A → O ≠ B → line[ℝ, O, A] ≠ line[ℝ, O, B] →
  E ∉ line[ℝ, O, A] → E ∉ line[ℝ, O, B] →
  G₁ ∈ line[ℝ, O, A] → (line[ℝ, E, G₁]).Parallel (line[ℝ, O, B]) →
  G₂ ∈ line[ℝ, O, B] → (line[ℝ, E, G₂]).Parallel (line[ℝ, O, A]) →
  Z₁ ∈ line[ℝ, O, A] → Z₂ ∈ line[ℝ, O, B] → Collinear ℝ {E, Z₁, Z₂} →
  dist G₁ Z₁ * dist G₂ Z₂ = dist O G₁ * dist O G₂

/-- Pappus VII.9: the problem of Determinate Section (`A = B` gives a square; `D` or the outside line `k`). -/
def c45 : Prop := ∀ (L₁ L₂ A B C D K₁ K₂ R₁ R₂ R₃ R₄ P₀ : Pt) (useK : Bool), L₁ ≠ L₂ →
  A ∈ line[ℝ, L₁, L₂] → B ∈ line[ℝ, L₁, L₂] → C ∈ line[ℝ, L₁, L₂] → D ∈ line[ℝ, L₁, L₂] →
  K₁ ≠ K₂ → R₁ ≠ R₂ → R₃ ≠ R₄ →
  let cond : Pt → Prop := fun P => dist A P * dist B P =
    dist R₁ R₂ / dist R₃ R₄ * (dist C P * (if useK then dist K₁ K₂ else dist D P))
  let region : Pt → Prop := fun P => P ∈ line[ℝ, L₁, L₂] ∧
    ∀ X ∈ ({A, B, C, D} : Set Pt), ¬ Wbtw ℝ P₀ X P
  region P₀ → cond P₀ →
  ∃ P, Constructible {L₁, L₂, A, B, C, D, K₁, K₂, R₁, R₂, R₃, R₄} P ∧ region P ∧ cond P

/-- Pappus VII.142. -/
def c46 : Prop := ∀ Θ Δ K L₁ L₂ R₁ R₂ R₃ R₄ : Pt, Sbtw ℝ Θ Δ K → L₁ ≠ L₂ → R₁ ≠ R₂ → R₃ ≠ R₄ →
  (∃ H₀, Sbtw ℝ Δ H₀ K ∧
    dist Θ H₀ * dist H₀ K = dist R₁ R₂ / dist R₃ R₄ * (dist L₁ L₂ * dist H₀ Δ)) →
  ∃ H, Constructible {Θ, Δ, K, L₁, L₂, R₁, R₂, R₃, R₄} H ∧ Sbtw ℝ Δ H K ∧
    dist Θ H * dist H K = dist R₁ R₂ / dist R₃ R₄ * (dist L₁ L₂ * dist H Δ)

/-! ## Proclus on Apollonius -/

/-- Common notion 1. -/
def c47 : Prop := ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a = b → b = c → a = c

/-- Bisecting a finite line. -/
def c48 : Prop := ∀ A B C D : Pt, A ≠ B → C ≠ D →
  dist C A = dist A B → dist C B = dist A B → dist D A = dist A B → dist D B = dist A B →
  midpoint ℝ A B ∈ line[ℝ, C, D]

/-- Perpendicular from a point on a line. -/
def c49 : Prop := ∀ C D E Z : Pt, D ≠ E → C = midpoint ℝ D E →
  dist Z D = dist D E → dist Z E = dist D E → ∠ Z C D = Real.pi / 2 ∧ ∠ Z C E = Real.pi / 2

/-- Angle equal to a given angle (equal arcs taken as equal chords in equal circles). -/
def c50 : Prop := ∀ A B C D E Z : Pt, AffineIndependent ℝ ![C, D, E] →
  dist D E = dist D C → dist A B = dist D C → dist A Z = dist A B → dist Z B = dist C E →
  ∠ Z A B = ∠ C D E

end

end OldestOpen.Listed.r3u22.Blind
