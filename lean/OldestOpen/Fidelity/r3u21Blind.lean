import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u21, independent statements (Apollonius, *Conics* III.32–56 and IV.1–25)

Conventions (beyond rules R1–R18).
* Plane `Pt`. A conic is given by a centre/vertex `O` and two linearly independent vectors `u v` (a diameter and
  its ordinate direction, Apollonius' symptoms I.11–13, I.49–51), as the points `At O u v s t = O + s•u + t•v` with
  - ellipse (circle included: `u ⟂ v`, `‖u‖ = ‖v‖`): `s² + t² = 1`;
  - parabola: `t = s²` (`O` the vertex of the diameter, `v` along the diameter, `u` the ordinate direction);
  - hyperbola (one section): `s² − t² = 1, s > 0`; opposite sections: `s² − t² = 1`; `brN` is the section `s < 0`.
  Every such conic, with every diameter, arises so. The diameter `2u` has upright side `2‖v‖²/‖u‖`
  (I.15, I.21 symptom), so the figure on it is `figure u v`. The asymptotes are the lines through `O` along
  `u + v` and `u − v`. When `u ⟂ v`, `2u` is the axis.
* The tangent at the point with coordinates `(s, t)` is the line through it along `tv k u v s t` (the gradient
  condition); `Tan k O u v P X` says `X` lies on the tangent at `P ∈` the conic.
* "Outside" the section (`outside`): not in the closed convex region it bounds; for opposite sections, the region
  between them (`s² − t² < 1`). "Within the angle of the asymptotes" containing the section `s > 0`: `|t| < s`;
  for opposite sections, either such angle: `|t| < |s|`; "the adjacent angle": `|s| < |t|`; "on an asymptote":
  `O + κ(u + σ v)`, `κ ≠ 0`, `σ = ±1`.
* Points of one hyperbola branch are ordered along it by `t`; "`E, C` enclose `B`" is `BtwBr E B C`.
* "As the whole to the outer part, so the inner parts" (division of a chord `EC` drawn from `D`): `Harm`.
* Points made by the application (foci), III.45: quarter of the figure applied to the axis `AB`
  (`A = O + u, B = O − u`) on each side, falling short (ellipse, `F` on `AO`, `F'` on `OB`) or exceeding
  (hyperbola, `F` beyond `A`, `F'` beyond `B`).
* IV.1 and IV.9 for the hyperbola: the proof draws the second tangent to the same section, which needs `D` within
  the angle of the asymptotes; that case is stated (R8, R17; the other cases are IV.2–5, IV.10–13).
  IV.6 likewise follows its proof's first case (within the angle); IV.15 and IV.18 likewise (the next
  propositions take the adjacent angle). IV.22 ("the point taken similarly"): the point is in the adjacent angle,
  the only position in which the line meets both sections as asserted.
* III.36: "neither cuts the section in two points" is read as: meets the section in one point and does not touch it.
-/

namespace OldestOpen.Listed.r3u21.Blind

noncomputable section

open OldestOpen.Euclid EuclideanGeometry

/-- Kinds of section. -/
inductive Kind | ell | par | hyp | opp
  deriving DecidableEq

/-- Coordinate equation of the section. -/
def Q : Kind → ℝ → ℝ → Prop
  | .ell, s, t => s ^ 2 + t ^ 2 = 1
  | .par, s, t => t = s ^ 2
  | .hyp, s, t => s ^ 2 - t ^ 2 = 1 ∧ 0 < s
  | .opp, s, t => s ^ 2 - t ^ 2 = 1

/-- Exterior of the section in coordinates. -/
def OutQ : Kind → ℝ → ℝ → Prop
  | .ell, s, t => 1 < s ^ 2 + t ^ 2
  | .par, s, t => t < s ^ 2
  | .hyp, s, t => ¬ (1 ≤ s ^ 2 - t ^ 2 ∧ 0 < s)
  | .opp, s, t => s ^ 2 - t ^ 2 < 1

/-- The point with coordinates `(s, t)`. -/
def At (O u v : Pt) (s t : ℝ) : Pt := O + s • u + t • v

/-- Tangent direction at `(s, t)`. -/
def tv : Kind → Pt → Pt → ℝ → ℝ → Pt
  | .ell, u, v, s, t => (-t) • u + s • v
  | .par, u, v, s, _ => u + (2 * s) • v
  | .hyp, u, v, s, t => t • u + s • v
  | .opp, u, v, s, t => t • u + s • v

/-- A frame. -/
def Fr (u v : Pt) : Prop := LinearIndependent ℝ ![u, v]

/-- The section as a set of points. -/
def cv (k : Kind) (O u v : Pt) : Set Pt := {X | ∃ s t : ℝ, Q k s t ∧ X = At O u v s t}

/-- The section `s < 0` of the opposite sections. -/
def brN (O u v : Pt) : Set Pt := {X | ∃ s t : ℝ, s ^ 2 - t ^ 2 = 1 ∧ s < 0 ∧ X = At O u v s t}

/-- `X` lies on the tangent at `P`. -/
def Tan (k : Kind) (O u v P X : Pt) : Prop :=
  ∃ s t r : ℝ, Q k s t ∧ P = At O u v s t ∧ X = P + r • tv k u v s t

/-- `X` is outside the section. -/
def outside (k : Kind) (O u v X : Pt) : Prop := ∃ s t : ℝ, X = At O u v s t ∧ OutQ k s t

/-- Within the angle of the asymptotes containing the section `s > 0`. -/
def InAng (O u v X : Pt) : Prop := ∃ s t : ℝ, X = At O u v s t ∧ |t| < s

/-- Within an angle of the asymptotes (either of the two containing the opposite sections). -/
def InAng2 (O u v X : Pt) : Prop := ∃ s t : ℝ, X = At O u v s t ∧ |t| < |s|

/-- In the angle adjacent to the angle of the asymptotes. -/
def AdjAng (O u v X : Pt) : Prop := ∃ s t : ℝ, X = At O u v s t ∧ |s| < |t|

/-- On the asymptote along `u + σ v`. -/
def OnAsym (O u v : Pt) (σ : ℝ) (X : Pt) : Prop :=
  (σ = 1 ∨ σ = -1) ∧ ∃ κ : ℝ, κ ≠ 0 ∧ X = O + κ • (u + σ • v)

/-- `X`, `Y` on the same one of the opposite sections. -/
def SameBr (O u v X Y : Pt) : Prop :=
  ∃ s t s' t' : ℝ, X = At O u v s t ∧ Y = At O u v s' t' ∧ 0 < s * s'

/-- On a hyperbola, `Y` lies between `X` and `Z`. -/
def BtwBr (O u v X Y Z : Pt) : Prop :=
  ∃ s₁ t₁ s₂ t₂ s₃ t₃ : ℝ, X = At O u v s₁ t₁ ∧ Y = At O u v s₂ t₂ ∧ Z = At O u v s₃ t₃ ∧
    ((t₁ < t₂ ∧ t₂ < t₃) ∨ (t₃ < t₂ ∧ t₂ < t₁))

/-- `X - Y` is parallel to `w`. -/
def Par (X Y w : Pt) : Prop := ∃ r : ℝ, X - Y = r • w

/-- `Z` divides the inner part `EC` of the line from `D` as the whole `DC` to the outer part `DE`. -/
def Harm (D E C Z : Pt) : Prop := Sbtw ℝ E Z C ∧ dist C Z * dist D E = dist Z E * dist C D

/-- Upright side of the diameter `2u`. -/
def upright (u v : Pt) : ℝ := 2 * ‖v‖ ^ 2 / ‖u‖

/-- The figure on the diameter `2u`. -/
def figure (u v : Pt) : ℝ := 2 * ‖u‖ * upright u v

/-- The points made by the application of a quarter of the figure to the axis, on each side. -/
def Foc (k : Kind) (O u v F F' : Pt) : Prop :=
  dist (O + u) F * dist F (O - u) = figure u v / 4 ∧ dist (O + u) F' * dist F' (O - u) = figure u v / 4 ∧
  ((k = .ell ∧ Wbtw ℝ (O + u) F O ∧ Wbtw ℝ O F' (O - u)) ∨
   (k = .opp ∧ Sbtw ℝ F (O + u) (O - u) ∧ Sbtw ℝ (O + u) (O - u) F'))

/-- Setup of III.45–50: axis `2u`, foci `F` (by `A = O + u`) and `F'`, tangent at `E` meeting the
perpendiculars at the ends of the axis in `Γ` (at `A`) and `Δ` (at `B = O − u`). -/
def AxSet (k : Kind) (O u v E Γ Δ F F' : Pt) : Prop :=
  (k = .ell ∨ k = .opp) ∧ Fr u v ∧ inner ℝ u v = 0 ∧ Foc k O u v F F' ∧ E ∈ cv k O u v ∧
    Tan k O u v E Γ ∧ Tan k O u v E Δ ∧ (∃ r : ℝ, Γ = O + u + r • v) ∧ (∃ r : ℝ, Δ = O - u + r • v)

/-! ## Book III -/

/-- `c01` (III.30 Heib. XXXII): hyperbola; tangents at `A`, `B` meet at `Z`; the line through the midpoint
`M` of `AB` parallel to an asymptote meets the section at `K` and the parallel to `AB` through `Z` at `R`:
`K` bisects `MR`. -/
def c01 : Prop :=
  ∀ (O u v A B Z K R : Pt) (σ : ℝ), Fr u v → (σ = 1 ∨ σ = -1) →
    A ∈ cv .hyp O u v → B ∈ cv .hyp O u v → A ≠ B → Tan .hyp O u v A Z → Tan .hyp O u v B Z →
    K ∈ cv .hyp O u v → Par K (midpoint ℝ A B) (u + σ • v) → Par R (midpoint ℝ A B) (u + σ • v) →
    Par R Z (B - A) → K = midpoint ℝ (midpoint ℝ A B) R

/-- `c02` (XXXIII): the same for tangents to the opposite sections (one at each). -/
def c02 : Prop :=
  ∀ (O u v A B Z K R : Pt) (σ : ℝ), Fr u v → (σ = 1 ∨ σ = -1) →
    A ∈ cv .opp O u v → B ∈ cv .opp O u v → ¬ SameBr O u v A B → Tan .opp O u v A Z →
    Tan .opp O u v B Z → K ∈ cv .opp O u v → Par K (midpoint ℝ A B) (u + σ • v) →
    Par R (midpoint ℝ A B) (u + σ • v) → Par R Z (B - A) → K = midpoint ℝ (midpoint ℝ A B) R

/-- `c03` (XXXIV): `Γ` on an asymptote, `ΓB` tangent at `B`, `ΘB` parallel to that asymptote; the line through
`Γ` parallel to the other asymptote meets the section at `K` and `ΘB` at `Θ`: `K` bisects `ΓΘ`. -/
def c03 : Prop :=
  ∀ (O u v Γ B K Θ : Pt) (σ : ℝ), Fr u v → OnAsym O u v σ Γ → B ∈ cv .hyp O u v → Tan .hyp O u v B Γ →
    K ∈ cv .hyp O u v → Par K Γ (u - σ • v) → Par Θ Γ (u - σ • v) → Par Θ B (u + σ • v) →
    K = midpoint ℝ Γ Θ

/-- `c04` (XXXV): same; a line from `Γ` cutting the section at `A`, `Z` and `ΘB` at `Δ`:
`ZΓ : ΓA = ZΔ : ΔA`. -/
def c04 : Prop :=
  ∀ (O u v Γ B A Z Δ : Pt) (σ : ℝ), Fr u v → OnAsym O u v σ Γ → B ∈ cv .hyp O u v → Tan .hyp O u v B Γ →
    A ∈ cv .hyp O u v → Z ∈ cv .hyp O u v → A ≠ Z → Z ∈ line[ℝ, Γ, A] → Δ ∈ line[ℝ, Γ, A] →
    Par Δ B (u + σ • v) → dist Z Γ * dist Δ A = dist Γ A * dist Z Δ

/-- `c05` (XXXVI): same; a line from `Γ` meeting the section at one point `A` without touching it and not
parallel to an asymptote meets the opposite section at `A'`, and `A'Δ : ΔA = A'Γ : ΓA`
(`Δ` its meeting point with the parallel through the contact). -/
def c05 : Prop :=
  ∀ (O u v Γ B A w : Pt) (σ : ℝ), Fr u v → OnAsym O u v σ Γ → B ∈ cv .hyp O u v → Tan .hyp O u v B Γ →
    w ≠ 0 → ¬ Par w 0 (u + v) → ¬ Par w 0 (u - v) → A ∈ cv .hyp O u v → Par A Γ w →
    (∀ Y ∈ cv .hyp O u v, Par Y Γ w → Y = A) → ¬ Tan .hyp O u v A Γ →
    ∃ A' ∈ brN O u v, Par A' Γ w ∧
      ∀ Δ : Pt, Par Δ Γ w → Par Δ B (u + σ • v) → dist A' Δ * dist Γ A = dist A Δ * dist A' Γ

/-- `c06` (XXXVII): tangents at `A`, `B` meet at `E`; a line from `E` cutting the section at `P₁`, `P₂` and
`AB` at `Q`: `EP₂ : EP₁ = QP₂ : QP₁`. Any section or circle; opposite sections touched one each, the line
cutting one of them twice. -/
def c06 : Prop :=
  ∀ (k : Kind) (O u v A B E P₁ P₂ Q₀ : Pt), Fr u v →
    ((k ≠ .opp) ∨ (k = .opp ∧ ¬ SameBr O u v A B ∧ SameBr O u v P₁ P₂)) →
    A ∈ cv k O u v → B ∈ cv k O u v → A ≠ B → Tan k O u v A E → Tan k O u v B E →
    P₁ ∈ cv k O u v → P₂ ∈ cv k O u v → P₁ ≠ P₂ → P₂ ∈ line[ℝ, E, P₁] →
    Q₀ ∈ line[ℝ, E, P₁] → Q₀ ∈ line[ℝ, A, B] → dist E P₂ * dist Q₀ P₁ = dist E P₁ * dist Q₀ P₂

/-- `c07` (XXXVIII): same, with `R` on the parallel to `AB` through `E`, and the line through the midpoint `M`
of `AB` cutting the section at `P₁`, `P₂`: `RP₂ : RP₁ = MP₂ : MP₁`. -/
def c07 : Prop :=
  ∀ (k : Kind) (O u v A B E P₁ P₂ R : Pt), Fr u v →
    ((k ≠ .opp) ∨ (k = .opp ∧ ¬ SameBr O u v A B ∧ SameBr O u v P₁ P₂)) →
    A ∈ cv k O u v → B ∈ cv k O u v → A ≠ B → Tan k O u v A E → Tan k O u v B E →
    P₁ ∈ cv k O u v → P₂ ∈ cv k O u v → P₁ ≠ P₂ → P₂ ∈ line[ℝ, midpoint ℝ A B, P₁] →
    R ∈ line[ℝ, midpoint ℝ A B, P₁] → Par R E (B - A) →
    dist R P₂ * dist (midpoint ℝ A B) P₁ = dist R P₁ * dist (midpoint ℝ A B) P₂

/-- `c08` (XXXIX): opposite sections, tangents at `A`, `B` (one on each) meet at `Δ`; a line from `Δ` cuts the
sections at `P₁`, `P₂` and `AB` at `Q`: `P₁Q : QP₂ = P₁Δ : ΔP₂`. -/
def c08 : Prop :=
  ∀ (O u v A B Δ P₁ P₂ Q₀ : Pt), Fr u v → A ∈ cv .opp O u v → B ∈ cv .opp O u v → ¬ SameBr O u v A B →
    Tan .opp O u v A Δ → Tan .opp O u v B Δ → P₁ ∈ cv .opp O u v → P₂ ∈ cv .opp O u v →
    ¬ SameBr O u v P₁ P₂ → P₂ ∈ line[ℝ, Δ, P₁] → Q₀ ∈ line[ℝ, Δ, P₁] → Q₀ ∈ line[ℝ, A, B] →
    dist P₁ Q₀ * dist Δ P₂ = dist Q₀ P₂ * dist P₁ Δ

/-- `c09` (XL): same, `R` on the parallel to `AB` through `Δ`; the line from the midpoint `M` of `AB` cuts both
sections at `P₁`, `P₂`: `RP₁ : RP₂ = MP₁ : MP₂`. -/
def c09 : Prop :=
  ∀ (O u v A B Δ P₁ P₂ R : Pt), Fr u v → A ∈ cv .opp O u v → B ∈ cv .opp O u v → ¬ SameBr O u v A B →
    Tan .opp O u v A Δ → Tan .opp O u v B Δ → P₁ ∈ cv .opp O u v → P₂ ∈ cv .opp O u v →
    ¬ SameBr O u v P₁ P₂ → P₂ ∈ line[ℝ, midpoint ℝ A B, P₁] → R ∈ line[ℝ, midpoint ℝ A B, P₁] →
    Par R Δ (B - A) → dist R P₁ * dist (midpoint ℝ A B) P₂ = dist R P₂ * dist (midpoint ℝ A B) P₁

/-- `c10` (XLI): three tangents to a parabola (at `P₁ P₂ P₃`), meeting at `Z` (1,2), `X` (1,3), `Y` (2,3), are
cut in the same ratio: `P₁X : XZ = ZY : YP₂ = XP₃ : P₃Y`. -/
def c10 : Prop :=
  ∀ (O u v P₁ P₂ P₃ X Y Z : Pt), Fr u v → P₁ ∈ cv .par O u v → P₂ ∈ cv .par O u v → P₃ ∈ cv .par O u v →
    P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ → Tan .par O u v P₁ Z → Tan .par O u v P₂ Z →
    Tan .par O u v P₁ X → Tan .par O u v P₃ X → Tan .par O u v P₂ Y → Tan .par O u v P₃ Y →
    dist P₁ X * dist Y P₂ = dist X Z * dist Z Y ∧ dist P₁ X * dist P₃ Y = dist X Z * dist X P₃

/-- `c11` (XLII): hyperbola, ellipse, circle, opposites: parallels to the ordinates at the ends of a diameter;
any tangent cuts off from them segments with rectangle a quarter of the figure on that diameter. -/
def c11 : Prop :=
  ∀ (k : Kind) (O u v P X Y : Pt), (k = .ell ∨ k = .opp) → Fr u v → P ∈ cv k O u v →
    Tan k O u v P X → (∃ r : ℝ, X = O + u + r • v) → Tan k O u v P Y → (∃ r : ℝ, Y = O - u + r • v) →
    dist (O + u) X * dist (O - u) Y = figure u v / 4

/-- `c12` (XLIII): a tangent to a hyperbola cuts off from the asymptotes (from the centre) segments with
rectangle equal to that cut off by the tangent at the vertex of the axis. -/
def c12 : Prop :=
  ∀ (O u v P X Y : Pt), Fr u v → inner ℝ u v = 0 → P ∈ cv .hyp O u v →
    Tan .hyp O u v P X → (∃ r : ℝ, X = O + r • (u + v)) → Tan .hyp O u v P Y → (∃ r : ℝ, Y = O + r • (u - v)) →
    dist O X * dist O Y = dist O (O + u + v) * dist O (O + u - v)

/-- `c13` (XLIV): tangents at `A`, `B` to a hyperbola or opposites meet the asymptotes (`X₁, Y₁` and `X₂, Y₂`);
the lines `X₁Y₂`, `Y₁X₂` are parallel to `AB`. -/
def c13 : Prop :=
  ∀ (O u v A B X₁ Y₁ X₂ Y₂ : Pt), Fr u v → A ∈ cv .opp O u v → B ∈ cv .opp O u v → A ≠ B →
    Tan .opp O u v A X₁ → Par X₁ O (u + v) → Tan .opp O u v A Y₁ → Par Y₁ O (u - v) →
    Tan .opp O u v B X₂ → Par X₂ O (u + v) → Tan .opp O u v B Y₂ → Par Y₂ O (u - v) →
    Par X₁ Y₂ (A - B) ∧ Par Y₁ X₂ (A - B)

/-- `c14` (XLV): the lines from `Γ`, `Δ` to the points of application make right angles there. -/
def c14 : Prop :=
  ∀ (k : Kind) (O u v E Γ Δ F F' : Pt), AxSet k O u v E Γ Δ F F' →
    ∠ Γ F Δ = Real.pi / 2 ∧ ∠ Γ F' Δ = Real.pi / 2

/-- `c15` (XLVI): they make equal angles with the tangents. -/
def c15 : Prop :=
  ∀ (k : Kind) (O u v E Γ Δ F F' : Pt), AxSet k O u v E Γ Δ F F' →
    ∠ (O + u) Γ F = ∠ Δ Γ F' ∧ ∠ (O - u) Δ F' = ∠ Γ Δ F

/-- `c16` (XLVII): the line from the meeting point of `ΓF`, `ΔF'` to the contact is perpendicular to the
tangent. -/
def c16 : Prop :=
  ∀ (k : Kind) (O u v E Γ Δ F F' K : Pt), AxSet k O u v E Γ Δ F F' →
    K ∈ line[ℝ, Γ, F] → K ∈ line[ℝ, Δ, F'] → inner ℝ (K - E) (Γ - Δ) = 0

/-- `c17` (XLVIII): the lines from the contact to the points of application make equal angles with the
tangent. -/
def c17 : Prop :=
  ∀ (k : Kind) (O u v E Γ Δ F F' : Pt), AxSet k O u v E Γ Δ F F' → ∠ Γ E F = ∠ Δ E F'

/-- `c18` (XLIX): the foot of the perpendicular from either point to the tangent sees the axis at a right
angle. -/
def c18 : Prop :=
  ∀ (k : Kind) (O u v E Γ Δ F F' G N : Pt), AxSet k O u v E Γ Δ F F' → (G = F ∨ G = F') →
    N ∈ line[ℝ, Γ, Δ] → inner ℝ (G - N) (Γ - Δ) = 0 → ∠ (O + u) N (O - u) = Real.pi / 2

/-- `c19` (L): the line from the centre to the tangent parallel to the line through the contact and either
point equals half the axis. -/
def c19 : Prop :=
  ∀ (k : Kind) (O u v E Γ Δ F F' G L : Pt), AxSet k O u v E Γ Δ F F' → (G = F ∨ G = F') →
    L ∈ line[ℝ, Γ, Δ] → Par L O (E - G) → dist O L = ‖u‖

/-- `c20` (LI): hyperbola or opposites: lines broken from the points of application to a section: the greater
exceeds the less by the axis. -/
def c20 : Prop :=
  ∀ (O u v F F' P : Pt), Fr u v → inner ℝ u v = 0 → Foc .opp O u v F F' → P ∈ cv .opp O u v →
    max (dist F P) (dist F' P) - min (dist F P) (dist F' P) = 2 * ‖u‖

/-- `c21` (LII): ellipse, major axis: the broken lines together equal the axis. -/
def c21 : Prop :=
  ∀ (O u v F F' P : Pt), Fr u v → inner ℝ u v = 0 → ‖v‖ < ‖u‖ → Foc .ell O u v F F' → P ∈ cv .ell O u v →
    dist F P + dist F' P = 2 * ‖u‖

/-- `c22` (LIII): lines from the ends `A`, `B` of a diameter to a point `P` cut the ordinate-parallels at the
other ends; the rectangle under the cut-off parts equals the figure on the diameter. -/
def c22 : Prop :=
  ∀ (k : Kind) (O u v P M N : Pt), (k = .ell ∨ k = .opp) → Fr u v → P ∈ cv k O u v →
    P ≠ O + u → P ≠ O - u → M ∈ line[ℝ, O + u, P] → (∃ r : ℝ, M = O - u + r • v) →
    N ∈ line[ℝ, O - u, P] → (∃ r : ℝ, N = O + u + r • v) →
    dist (O + u) N * dist (O - u) M = figure u v

/-- `c23` (LIV): section or circle; tangents at `A`, `B` meet at `E`; parallels through `A` to `EB` and through `B`
to `EA`; `Γ` on the section; `BΓ` meets the first at `N`, `AΓ` the second at `M`; `D` the midpoint of `AB`,
`Θ` where `DE` meets the section: `AN·BM : AB² = (DΘ² : ΘE²)·(EA·EB : ¼AB²)`. -/
def c23 : Prop :=
  ∀ (k : Kind) (O u v A B E Γ N M Θ : Pt), k ≠ .opp → Fr u v →
    A ∈ cv k O u v → B ∈ cv k O u v → A ≠ B → Tan k O u v A E → Tan k O u v B E →
    Γ ∈ cv k O u v → Γ ≠ A → Γ ≠ B → N ∈ line[ℝ, B, Γ] → Par N A (E - B) →
    M ∈ line[ℝ, A, Γ] → Par M B (E - A) → Θ ∈ cv k O u v → Sbtw ℝ (midpoint ℝ A B) Θ E →
    dist A N * dist B M / dist A B ^ 2 =
      dist (midpoint ℝ A B) Θ ^ 2 / dist Θ E ^ 2 * (dist E A * dist E B / (dist A B ^ 2 / 4))

/-- `c24` (LV): opposite sections touched at `A`, `B` (one each), tangents meeting at `E`; `Θ` where the
parallel to `AB` through `E` meets the section: `AN·BM : AB² = EA·EB : EΘ²`. -/
def c24 : Prop :=
  ∀ (O u v A B E Γ N M Θ : Pt), Fr u v → A ∈ cv .opp O u v → B ∈ cv .opp O u v → ¬ SameBr O u v A B →
    Tan .opp O u v A E → Tan .opp O u v B E → Γ ∈ cv .opp O u v → Γ ≠ A → Γ ≠ B →
    N ∈ line[ℝ, B, Γ] → Par N A (E - B) → M ∈ line[ℝ, A, Γ] → Par M B (E - A) →
    Θ ∈ cv .opp O u v → Par Θ E (B - A) →
    dist A N * dist B M / dist A B ^ 2 = dist E A * dist E B / dist E Θ ^ 2

/-- `c25` (LVI): two tangents to one of the opposites, `Γ` on the other; `Λ` where `ED` meets the other section:
`AN·BM : AB² = (DΛ² : ΛE²)·(EA·EB : ¼AB²)`. -/
def c25 : Prop :=
  ∀ (O u v A B E Γ N M Λ : Pt), Fr u v → A ∈ cv .opp O u v → B ∈ cv .opp O u v → A ≠ B →
    SameBr O u v A B → Tan .opp O u v A E → Tan .opp O u v B E → Γ ∈ cv .opp O u v → ¬ SameBr O u v Γ A →
    N ∈ line[ℝ, B, Γ] → Par N A (E - B) → M ∈ line[ℝ, A, Γ] → Par M B (E - A) →
    Λ ∈ cv .opp O u v → ¬ SameBr O u v Λ A → Λ ∈ line[ℝ, E, midpoint ℝ A B] →
    dist A N * dist B M / dist A B ^ 2 =
      dist (midpoint ℝ A B) Λ ^ 2 / dist Λ E ^ 2 * (dist E A * dist E B / (dist A B ^ 2 / 4))

/-! ## Book IV -/

/-- Common hypotheses of IV.1–5: `D` outside, `DB` tangent at `B`, `DEC` cutting at `E`, `C`, `Z` dividing `EC`. -/
def Set1 (k : Kind) (O u v D B E C Z : Pt) : Prop :=
  Fr u v ∧ outside k O u v D ∧ B ∈ cv k O u v ∧ Tan k O u v B D ∧ E ∈ cv k O u v ∧ C ∈ cv k O u v ∧
    Sbtw ℝ D E C ∧ Harm D E C Z

/-- `c26` (IV.1). -/
def c26 : Prop :=
  ∀ (k : Kind) (O u v D B E C Z : Pt), k ≠ .opp → (k = .hyp → InAng O u v D) → Set1 k O u v D B E C Z →
    ∃ X ∈ cv k O u v, X ≠ B ∧ X ∈ line[ℝ, B, Z] ∧ Tan k O u v X D

/-- `c27` (IV.2). -/
def c27 : Prop :=
  ∀ (O u v D B E C Z : Pt), InAng O u v D → Set1 .hyp O u v D B E C Z → BtwBr O u v E B C →
    ∃ X ∈ cv .hyp O u v, X ≠ B ∧ X ∈ line[ℝ, B, Z] ∧ Tan .hyp O u v X D

/-- `c28` (IV.3). -/
def c28 : Prop :=
  ∀ (O u v D B E C Z : Pt), InAng O u v D → Set1 .hyp O u v D B E C Z → ¬ BtwBr O u v E B C →
    ∃ X ∈ cv .hyp O u v, X ≠ B ∧ X ∈ line[ℝ, B, Z] ∧ Tan .hyp O u v X D

/-- `c29` (IV.4). -/
def c29 : Prop :=
  ∀ (O u v D B E C Z : Pt), AdjAng O u v D → Set1 .hyp O u v D B E C Z → BtwBr O u v E B C →
    ∃ X ∈ brN O u v, X ∈ line[ℝ, B, Z] ∧ Tan .opp O u v X D

/-- `c30` (IV.5). -/
def c30 : Prop :=
  ∀ (O u v D B E C Z : Pt) (σ : ℝ), OnAsym O u v σ D → Set1 .hyp O u v D B E C Z → Par Z B (u + σ • v)

/-- Hypotheses of IV.6–8: `DB` tangent, `DE` parallel to an asymptote meeting the section at `E`, `EZ = DE`. -/
def Set6 (O u v D B E Z : Pt) (σ' : ℝ) : Prop :=
  Fr u v ∧ outside .hyp O u v D ∧ B ∈ cv .hyp O u v ∧ Tan .hyp O u v B D ∧ (σ' = 1 ∨ σ' = -1) ∧
    E ∈ cv .hyp O u v ∧ Par E D (u + σ' • v) ∧ Sbtw ℝ D E Z ∧ dist E Z = dist D E

/-- `c31` (IV.6). -/
def c31 : Prop :=
  ∀ (O u v D B E Z : Pt) (σ' : ℝ), InAng O u v D → Set6 O u v D B E Z σ' →
    ∃ X ∈ cv .hyp O u v, X ≠ B ∧ X ∈ line[ℝ, B, Z] ∧ Tan .hyp O u v X D

/-- `c32` (IV.7): in the adjacent angle the line meets the opposite section, giving the tangent. -/
def c32 : Prop :=
  ∀ (O u v D B E Z : Pt) (σ' : ℝ), AdjAng O u v D → Set6 O u v D B E Z σ' →
    ∃ X ∈ brN O u v, X ∈ line[ℝ, B, Z] ∧ Tan .opp O u v X D

/-- `c33` (IV.8). -/
def c33 : Prop :=
  ∀ (O u v D B E Z : Pt) (σ σ' : ℝ), OnAsym O u v σ D → Set6 O u v D B E Z σ' → Par Z B (u + σ • v)

/-- Hypotheses of IV.9–13: two lines from `D` cutting at `Θ, E` and `H, Z`, divided at `Λ`, `K`. -/
def Set9 (k : Kind) (O u v D Θ E H Z Λ K : Pt) : Prop :=
  Fr u v ∧ outside k O u v D ∧ Θ ∈ cv k O u v ∧ E ∈ cv k O u v ∧ H ∈ cv k O u v ∧ Z ∈ cv k O u v ∧
    Sbtw ℝ D Θ E ∧ Sbtw ℝ D H Z ∧ Z ∉ line[ℝ, D, E] ∧ Harm D Θ E Λ ∧ Harm D H Z K

/-- Two meeting points on `ΛK`, tangents from `D`. -/
def Two (k : Kind) (O u v D Λ K : Pt) (S₁ S₂ : Set Pt) : Prop :=
  ∃ X₁ ∈ S₁, ∃ X₂ ∈ S₂, X₁ ≠ X₂ ∧ X₁ ∈ line[ℝ, Λ, K] ∧ X₂ ∈ line[ℝ, Λ, K] ∧
    Tan k O u v X₁ D ∧ Tan k O u v X₂ D

/-- One line's meeting points enclose the other's. -/
def Nest (O u v Θ E H Z : Pt) : Prop :=
  (BtwBr O u v Θ H E ∧ BtwBr O u v Θ Z E) ∨ (BtwBr O u v H Θ Z ∧ BtwBr O u v H E Z)

/-- `c34` (IV.9). -/
def c34 : Prop :=
  ∀ (k : Kind) (O u v D Θ E H Z Λ K : Pt), k ≠ .opp → (k = .hyp → InAng O u v D) →
    Set9 k O u v D Θ E H Z Λ K → Two k O u v D Λ K (cv k O u v) (cv k O u v)

/-- `c35` (IV.10). -/
def c35 : Prop :=
  ∀ (O u v D Θ E H Z Λ K : Pt), InAng O u v D → Set9 .hyp O u v D Θ E H Z Λ K → Nest O u v Θ E H Z →
    Two .hyp O u v D Λ K (cv .hyp O u v) (cv .hyp O u v)

/-- `c36` (IV.11): not enclosing: `D` is within the angle, and the same follows. -/
def c36 : Prop :=
  ∀ (O u v D Θ E H Z Λ K : Pt), Set9 .hyp O u v D Θ E H Z Λ K → ¬ Nest O u v Θ E H Z →
    InAng O u v D ∧ Two .hyp O u v D Λ K (cv .hyp O u v) (cv .hyp O u v)

/-- `c37` (IV.12). -/
def c37 : Prop :=
  ∀ (O u v D Θ E H Z Λ K : Pt), AdjAng O u v D → Set9 .hyp O u v D Θ E H Z Λ K → Nest O u v Θ E H Z →
    Two .opp O u v D Λ K (cv .hyp O u v) (brN O u v)

/-- `c38` (IV.13). -/
def c38 : Prop :=
  ∀ (O u v D Θ E H Z Λ K : Pt) (σ : ℝ), OnAsym O u v σ D → Set9 .hyp O u v D Θ E H Z Λ K →
    Par K Λ (u + σ • v) ∧ ∃ X ∈ cv .hyp O u v, X ∈ line[ℝ, Λ, K] ∧ Tan .hyp O u v X D

/-- `c39` (IV.14). -/
def c39 : Prop :=
  ∀ (O u v D Θ E H K Λ : Pt) (σ : ℝ), Fr u v → OnAsym O u v σ D → Θ ∈ cv .hyp O u v → E ∈ cv .hyp O u v →
    Sbtw ℝ D Θ E → Harm D Θ E K → H ∈ cv .hyp O u v → Par H D (u - σ • v) → Sbtw ℝ D H Λ →
    dist H Λ = dist D H →
    Par Λ K (u + σ • v) ∧ ∃ X ∈ cv .hyp O u v, X ∈ line[ℝ, K, Λ] ∧ Tan .hyp O u v X D

/-- Hypotheses of IV.15–17: `D` between the opposites, `DZ` touching at `Z`, `ADB` cutting both (`A` on the
section not touched), `Γ` with `AΓ : ΓB = AD : DB`. -/
def Set15 (O u v D Z A B Γ : Pt) : Prop :=
  Fr u v ∧ outside .opp O u v D ∧ Z ∈ cv .opp O u v ∧ Tan .opp O u v Z D ∧ A ∈ cv .opp O u v ∧
    B ∈ cv .opp O u v ∧ ¬ SameBr O u v A Z ∧ SameBr O u v B Z ∧ Sbtw ℝ A D B ∧ Sbtw ℝ A B Γ ∧
    dist A Γ * dist D B = dist Γ B * dist A D

/-- `c40` (IV.15). -/
def c40 : Prop :=
  ∀ (O u v D Z A B Γ : Pt), InAng2 O u v D → Set15 O u v D Z A B Γ →
    ∃ X ∈ cv .opp O u v, X ≠ Z ∧ SameBr O u v X Z ∧ X ∈ line[ℝ, Z, Γ] ∧ Tan .opp O u v X D

/-- `c41` (IV.16). -/
def c41 : Prop :=
  ∀ (O u v D Z A B Γ : Pt), AdjAng O u v D → Set15 O u v D Z A B Γ →
    ∃ X ∈ cv .opp O u v, ¬ SameBr O u v X Z ∧ X ∈ line[ℝ, Z, Γ] ∧ Tan .opp O u v X D

/-- `c42` (IV.17). -/
def c42 : Prop :=
  ∀ (O u v D Z A B Γ : Pt) (σ : ℝ), OnAsym O u v σ D → Set15 O u v D Z A B Γ → Par Γ Z (u + σ • v)

/-- Hypotheses of IV.18–20: `ADB`, `Γ'DΘ` cutting both opposites (`A`, `Γ'` on one), `K`, `H` beyond `B`, `Θ`
with `AK : KB = AD : DB`, `Γ'H : HΘ = Γ'D : DΘ`. -/
def Set18 (O u v D A B Γ' Θ K H : Pt) : Prop :=
  Fr u v ∧ outside .opp O u v D ∧ A ∈ cv .opp O u v ∧ B ∈ cv .opp O u v ∧ Γ' ∈ cv .opp O u v ∧
    Θ ∈ cv .opp O u v ∧ SameBr O u v A Γ' ∧ SameBr O u v B Θ ∧ ¬ SameBr O u v A B ∧
    Sbtw ℝ A D B ∧ Sbtw ℝ Γ' D Θ ∧ Θ ∉ line[ℝ, A, B] ∧
    Sbtw ℝ A B K ∧ dist A K * dist D B = dist K B * dist A D ∧
    Sbtw ℝ Γ' Θ H ∧ dist Γ' H * dist D Θ = dist H Θ * dist Γ' D

/-- `c43` (IV.18). -/
def c43 : Prop :=
  ∀ (O u v D A B Γ' Θ K H : Pt), InAng2 O u v D → Set18 O u v D A B Γ' Θ K H →
    Two .opp O u v D K H (cv .opp O u v) (cv .opp O u v)

/-- `c44` (IV.19). -/
def c44 : Prop :=
  ∀ (O u v D A B Γ' Θ K H : Pt), AdjAng O u v D → Set18 O u v D A B Γ' Θ K H →
    Two .opp O u v D K H (cv .hyp O u v) (brN O u v)

/-- `c45` (IV.20). -/
def c45 : Prop :=
  ∀ (O u v D A B Γ' Θ K H : Pt) (σ : ℝ), OnAsym O u v σ D → Set18 O u v D A B Γ' Θ K H →
    Par H K (u + σ • v) ∧ ∃ X ∈ cv .opp O u v, X ∈ line[ℝ, K, H] ∧ Tan .opp O u v X D

/-- `ΓDΘ` cutting both opposites, `H` with `ΓH : HΘ = ΓD : DΘ` (not between). -/
def HarmOut (O u v D Γ Θ H : Pt) : Prop :=
  Γ ∈ cv .opp O u v ∧ Θ ∈ cv .opp O u v ∧ ¬ SameBr O u v Γ Θ ∧ Sbtw ℝ Γ D Θ ∧ H ∈ line[ℝ, Γ, Θ] ∧
    ¬ Wbtw ℝ Γ H Θ ∧ dist Γ H * dist D Θ = dist H Θ * dist Γ D

/-- `c46` (IV.21). -/
def c46 : Prop :=
  ∀ (O u v D B K Γ Θ H : Pt) (σ : ℝ), Fr u v → OnAsym O u v σ D → B ∈ cv .opp O u v →
    Par B D (u - σ • v) → Sbtw ℝ D B K → dist B K = dist D B → HarmOut O u v D Γ Θ H →
    Par H K (u + σ • v) ∧ ∃ X ∈ cv .opp O u v, X ∈ line[ℝ, K, H] ∧ Tan .opp O u v X D

/-- `c47` (IV.22). -/
def c47 : Prop :=
  ∀ (O u v D B K Γ Θ H : Pt) (σ' : ℝ), Fr u v → AdjAng O u v D → (σ' = 1 ∨ σ' = -1) →
    B ∈ cv .opp O u v → Par B D (u + σ' • v) → Sbtw ℝ D B K → dist B K = dist D B →
    HarmOut O u v D Γ Θ H → Two .opp O u v D K H (cv .hyp O u v) (brN O u v)

/-- `c48` (IV.23). -/
def c48 : Prop :=
  ∀ (O u v D A B K H : Pt) (σ : ℝ), Fr u v → AdjAng O u v D → (σ = 1 ∨ σ = -1) →
    A ∈ cv .opp O u v → Par A D (u + σ • v) → B ∈ cv .opp O u v → Par B D (u - σ • v) →
    Sbtw ℝ D A K → dist A K = dist D A → Sbtw ℝ D B H → dist B H = dist D B →
    Two .opp O u v D K H (cv .hyp O u v) (brN O u v)

/-- A section of a cone (one hyperbola, parabola, ellipse) or a circle. -/
def IsSec (C : Set Pt) : Prop := ∃ (k : Kind) (O u v : Pt), k ≠ .opp ∧ Fr u v ∧ C = cv k O u v

/-- `c49` (IV.24): no section meets a section or circle so that part is the same and part not common. -/
def c49 : Prop :=
  ∀ C₁ C₂ : Set Pt, IsSec C₁ → IsSec C₂ →
    (∃ U : Set Pt, IsOpen U ∧ (C₁ ∩ U).Nonempty ∧ C₁ ∩ U = C₂ ∩ U) → C₁ = C₂

/-- `c50` (IV.25): a section does not cut a section or circle in more than four points. -/
def c50 : Prop :=
  ∀ C₁ C₂ : Set Pt, IsSec C₁ → IsSec C₂ → C₁ ≠ C₂ → (C₁ ∩ C₂).encard ≤ 4

end

end OldestOpen.Listed.r3u21.Blind
