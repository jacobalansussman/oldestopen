import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r4u08, blind statements (Menelaus, Sphaerica III; Hyginus IV; Nipsus; Diophantus I)

Conventions not fixed by the rules:
* Plane claims live in `Pt` (Euclid/Basic). Ratios of lengths are real quotients; "compounded" ratio = product.
* Sphere (Menelaus, Hyginus): the unit sphere in `ℝ³` (so "the radius of the sphere" is `1`). Arcs are great-circle
  arcs measured by the central angle `arc`; the "sine of an arc" is `Real.sin` of it (ratios of sines do not depend
  on the radius). The spherical angle at `a` between the arcs to `x`, `y` is the angle of their tangent vectors
  (`sang`). A spherical triangle has vertices not on one great circle; `Btw a x b` says `x` is on the arc `ab` strictly
  inside it (sides less than a semicircle).
* Sphaerica III.6 exterior bisector: `S` lies on the base `AΓ` produced (`S = αA + βΓ`, `αβ < 0`) and the arc `BS`
  bisects the exterior angle at `B`, i.e. its angles with `BA` and `BΓ` add to two right angles.
* Sphaerica III.8: `Δ` lies on the base produced beyond `A` (the "adjoined arc" `AΔ`), `E` inside the base `AΓ`.
* Sphaerica III.10: the feet of the two perpendiculars lie on the sides and they meet inside the triangle.
* Sphaerica III.15: the base circle has pole `n` (the `Z` of the text), the inclined great circle has pole `m`;
  "inclined" = distinct and not at right angles. The perpendicular arc from `x` meets the base circle at the foot on
  `x`'s side (`BFoot`). The radius of the parallel through `x` is `√(1 - ⟪x,n⟫²)`; the parallel "touching" the
  inclined circle is one meeting it in exactly one point. For the further parts III.15 c16, c18 the text's setting
  `BΔ` not over a quadrant is used, with `E` between the node `B` and `Δ` (the author's proof: `HB < BE`).
* Hyginus: the world-sphere is the unit sphere turning about the pole `n`; the horizon is the great circle with
  zenith `u`, with the north pole raised (`0 < ⟪n,u⟫ < 1`). A star's daily path is its parallel. "Part of the
  circuit above the earth" is the measure of the parameter angles (over one turn, `[0,2π)`) at which the parallel is
  above the horizon; times are in the same angle units of the uniform turning. In IV.11 "all the rest rise and set"
  is read for stars between the arctic and antarctic circles (the text has just said the other pole never rises).
* Nipsus: solids are regions of `ℝ³` in any position, volume = Lebesgue measure. A cask is any solid of revolution
  with a continuous positive radius profile; its "diameters at bottom, middle and top" are those at heights
  `0, h/2, h`. The kiln "built evenly" is a cylinder. Rules with `11/14` are stated as exact equalities, as written.
* Diophantus: numbers and species are positive rationals; a diorism "it must be that ..." is stated as a necessary
  condition for the problem to have a positive solution. "Exceeds by a square" allows the square of any rational.
-/

namespace OldestOpen.Listed.r4u08.Blind

open EuclideanGeometry OldestOpen.Euclid Real

/-! ## Spherical helpers -/

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Inner product in space. -/
noncomputable def ip (x y : E3) : ℝ := @inner ℝ _ _ x y

/-- A point of the (unit) sphere. -/
def OnS (x : E3) : Prop := ‖x‖ = 1

/-- Great-circle arc between two points of the sphere, as a central angle. -/
noncomputable def arc (x y : E3) : ℝ := InnerProductGeometry.angle x y

/-- Tangent direction at `a` of the great-circle arc towards `x`. -/
noncomputable def tang (a x : E3) : E3 := x - (ip a x) • a

/-- Spherical angle at `a` between the arcs `ax`, `ay`. -/
noncomputable def sang (x a y : E3) : ℝ := InnerProductGeometry.angle (tang a x) (tang a y)

/-- A spherical triangle: three points of the sphere not on one great circle. -/
def STri (a b c : E3) : Prop := OnS a ∧ OnS b ∧ OnS c ∧ LinearIndependent ℝ ![a, b, c]

/-- `x` lies on the arc `ab`, strictly between its ends. -/
def Btw (a x b : E3) : Prop := OnS x ∧ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ x = α • a + β • b

/-- `p` is inside the spherical triangle `abc`. -/
def SInside (p a b c : E3) : Prop :=
  OnS p ∧ ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ p = α • a + β • b + γ • c

/-- `h` is a pole of the great circle through `a`, `b`. -/
def Pole (h a b : E3) : Prop := OnS h ∧ ip h a = 0 ∧ ip h b = 0

/-- `h` is the foot on the great circle `ac` of the perpendicular arc from `b`. -/
def PerpFoot (b a c h : E3) : Prop :=
  OnS h ∧ (∃ α γ : ℝ, h = α • a + γ • c) ∧ ∀ α γ : ℝ, ip (b - ip b h • h) (α • a + γ • c) = 0

/-- Foot on the great circle with pole `n` of the perpendicular arc from `x`, on `x`'s side. -/
def BFoot (n x f : E3) : Prop := OnS f ∧ ip f n = 0 ∧ ∃ a b : ℝ, 0 < a ∧ x = a • f + b • n

/-- Radius of the circle through `x` parallel to the great circle with pole `n`. -/
noncomputable def parRad (n x : E3) : ℝ := Real.sqrt (1 - ip x n ^ 2)

/-- `ρ` is the radius of a circle parallel to the great circle with pole `n` that touches the great circle with
pole `m` (meets it in exactly one point). -/
def TouchRad (n m : E3) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∃ c : ℝ, ρ ^ 2 + c ^ 2 = 1 ∧ ∃! y : E3, OnS y ∧ ip y m = 0 ∧ ip y n = c

/-- The great circles with poles `n`, `m` are inclined: distinct and not at right angles. -/
def Inclined (n m : E3) : Prop := OnS n ∧ OnS m ∧ LinearIndependent ℝ ![n, m] ∧ ip n m ≠ 0

/-- `B` is a common point of the two great circles. -/
def Node (n m B : E3) : Prop := OnS B ∧ ip B n = 0 ∧ ip B m = 0

/-- `A` is the point of the great circle with pole `m` nearest the pole `n` (where the parallel touches it). -/
def Summit (n m A : E3) : Prop :=
  OnS A ∧ ip A m = 0 ∧ ∀ y : E3, OnS y → ip y m = 0 → ip y n ≤ ip A n

/-! ## Menelaus, Sphaerica III -/

/-- III, Lemma I: `Δ` on `AB`, `E` on `AΓ`, `ΓΔ` and `BE` crossing at `Z`: `AE : EΓ = (AB : BΔ)(ΔZ : ZΓ)`. -/
def c01 : Prop :=
  ∀ A B Γ Δ E Z : Pt, ¬ Collinear ℝ {A, B, Γ} → Sbtw ℝ A Δ B → Sbtw ℝ A E Γ → Sbtw ℝ Γ Z Δ → Sbtw ℝ B Z E →
    dist A E / dist E Γ = (dist A B / dist B Δ) * (dist Δ Z / dist Z Γ)

/-- III, Lemma I, second part (as in the text's proof): `ΓA : AE = (ΓΔ : ΔZ)(ZB : BE)`. -/
def c02 : Prop :=
  ∀ A B Γ Δ E Z : Pt, ¬ Collinear ℝ {A, B, Γ} → Sbtw ℝ A Δ B → Sbtw ℝ A E Γ → Sbtw ℝ Γ Z Δ → Sbtw ℝ B Z E →
    dist Γ A / dist A E = (dist Γ Δ / dist Δ Z) * (dist Z B / dist B E)

/-- III, Lemma II: a line from the centre `D` cutting the chord `AΓ` at `E` and the arc at `B`:
`AE : EΓ = sin AB : sin BΓ`; likewise when it meets the chord produced outside the circle. -/
def c03 : Prop :=
  ∀ (D A Γ B E : Pt) (r : ℝ), 0 < r → dist A D = r → dist Γ D = r → dist B D = r → A ≠ Γ →
    ((Sbtw ℝ A E Γ ∧ Sbtw ℝ D E B) ∨ ((Sbtw ℝ A Γ E ∨ Sbtw ℝ Γ A E) ∧ Sbtw ℝ D B E)) →
    dist A E / dist E Γ = Real.sin (∠ A D B) / Real.sin (∠ B D Γ)

/-- III.2: angles `A = Δ`, and `Γ, Z` equal or together two right angles: `sin AB : sin BΓ = sin ΔE : sin EZ`. -/
def c04 : Prop :=
  ∀ A B Γ Δ E Z : E3, STri A B Γ → STri Δ E Z → sang B A Γ = sang E Δ Z →
    (sang A Γ B = sang Δ Z E ∨ sang A Γ B + sang Δ Z E = π) →
    Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc Δ E) / Real.sin (arc E Z)

/-- III.2 converse. -/
def c05 : Prop :=
  ∀ A B Γ Δ E Z : E3, STri A B Γ → STri Δ E Z → sang B A Γ = sang E Δ Z →
    Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc Δ E) / Real.sin (arc E Z) →
    sang A Γ B = sang Δ Z E ∨ sang A Γ B + sang Δ Z E = π

/-- III.3: right angles at `A, Δ`, equal non-right angles at `Γ, Z`, `H, Θ` poles of the bases `ΓA, ZΔ`:
`sin AB : sin AΓ = (sin EΔ : sin ΔZ)(sin HB : sin ΘE)`. -/
def c06 : Prop :=
  ∀ A B Γ Δ E Z H Θ : E3, STri A B Γ → STri Δ E Z → sang B A Γ = π / 2 → sang E Δ Z = π / 2 →
    sang A Γ B = sang Δ Z E → sang A Γ B ≠ π / 2 → Pole H Γ A → Pole Θ Z Δ →
    Real.sin (arc A B) / Real.sin (arc A Γ) =
      (Real.sin (arc E Δ) / Real.sin (arc Δ Z)) * (Real.sin (arc H B) / Real.sin (arc Θ E))

/-- III.4: `A = Δ`, `Γ = Z`, none right; perpendiculars `BH`, `EΘ` to the bases:
`sin AH : sin HΓ = sin ΔΘ : sin ΘZ`. -/
def c07 : Prop :=
  ∀ A B Γ Δ E Z H Θ : E3, STri A B Γ → STri Δ E Z → sang B A Γ = sang E Δ Z → sang A Γ B = sang Δ Z E →
    sang B A Γ ≠ π / 2 → sang A Γ B ≠ π / 2 → PerpFoot B A Γ H → PerpFoot E Δ Z Θ →
    Real.sin (arc A H) / Real.sin (arc H Γ) = Real.sin (arc Δ Θ) / Real.sin (arc Θ Z)

/-- III.5: right angles at `A, Δ`, equal acute angles at `Γ, Z`, `ΓA, ZΔ` under a quadrant:
`sin(BΓ + ΓA) : sin(BΓ - ΓA) = sin(EZ + ZΔ) : sin(EZ - ZΔ)`. -/
def c08 : Prop :=
  ∀ A B Γ Δ E Z : E3, STri A B Γ → STri Δ E Z → sang B A Γ = π / 2 → sang E Δ Z = π / 2 →
    sang A Γ B = sang Δ Z E → sang A Γ B < π / 2 → arc Γ A < π / 2 → arc Z Δ < π / 2 →
    Real.sin (arc B Γ + arc Γ A) / Real.sin |arc B Γ - arc Γ A| =
      Real.sin (arc E Z + arc Z Δ) / Real.sin |arc E Z - arc Z Δ|

/-- III.6: the arc `BΔ` bisects the angle `B` iff `sin AB : sin BΓ = sin AΔ : sin ΔΓ`; likewise the arc `BS`
bisecting the exterior angle, `S` on the base produced. -/
def c09 : Prop :=
  ∀ A B Γ : E3, STri A B Γ →
    (∀ Δ : E3, Btw A Δ Γ →
      (sang A B Δ = sang Δ B Γ ↔
        Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc A Δ) / Real.sin (arc Δ Γ))) ∧
    (∀ (S : E3) (α β : ℝ), OnS S → S = α • A + β • Γ → α * β < 0 →
      (sang A B S + sang Γ B S = π ↔
        Real.sin (arc A B) / Real.sin (arc B Γ) = Real.sin (arc A S) / Real.sin (arc S Γ)))

/-- III.7: arcs `BΔ, BE` to the base with `∠ABΔ = ∠ΓBE` iff `sin²AB : sin²BΓ = (sin AE · sin AΔ) : (sin ΔΓ · sin ΓE)`. -/
def c10 : Prop :=
  ∀ A B Γ Δ E : E3, STri A B Γ → Btw A Δ Γ → Btw A E Γ →
    (sang A B Δ = sang Γ B E ↔
      Real.sin (arc A B) ^ 2 / Real.sin (arc B Γ) ^ 2 =
        (Real.sin (arc A E) * Real.sin (arc A Δ)) / (Real.sin (arc Δ Γ) * Real.sin (arc Γ E)))

/-- III.8: right angle at `B`, arcs `BΔ` (to the base produced beyond `A`) and `BE` making equal angles with `BA`:
`sin ΓE : sin EA = sin ΓΔ : sin ΔA`; and the two converses. -/
def c11 : Prop :=
  ∀ (A B Γ Δ E : E3) (α β : ℝ), STri A B Γ → Btw A E Γ → OnS Δ → Δ = α • A + β • Γ → 0 < α → β < 0 →
    (sang A B Γ = π / 2 → sang Δ B A = sang A B E →
      Real.sin (arc Γ E) / Real.sin (arc E A) = Real.sin (arc Γ Δ) / Real.sin (arc Δ A)) ∧
    (Real.sin (arc Γ E) / Real.sin (arc E A) = Real.sin (arc Γ Δ) / Real.sin (arc Δ A) →
      sang E B A = sang A B Δ → sang A B Γ = π / 2) ∧
    (Real.sin (arc Γ E) / Real.sin (arc E A) = Real.sin (arc Γ Δ) / Real.sin (arc Δ A) →
      sang A B Γ = π / 2 → sang E B A = sang A B Δ)

/-- III.9: the bisectors of `A` and `Γ` meeting at `Δ`: the arc `BΔ` bisects `B`. -/
def c12 : Prop :=
  ∀ A B Γ Δ : E3, STri A B Γ → SInside Δ A B Γ → sang B A Δ = sang Δ A Γ → sang A Γ Δ = sang Δ Γ B →
    sang A B Δ = sang Δ B Γ

/-- III.10: perpendiculars `AΔ` (to `BΓ`) and `ΓE` (to `AB`) meet at `Z`; `BZ` meets `AΓ` at `H`: `BH ⟂ AΓ`. -/
def c13 : Prop :=
  ∀ A B Γ Δ E Z H : E3, STri A B Γ → Btw B Δ Γ → sang A Δ B = π / 2 → Btw A E B → sang Γ E A = π / 2 →
    Btw A Z Δ → Btw Γ Z E → Btw A H Γ → Btw B Z H → sang B H A = π / 2

/-- III.15: `Δ, E` on the inclined circle, `Γ, H` the feet on the base circle:
`sin ΓH : sin ΔE = (1 · ρ) : (r_Δ · r_E)`. -/
def c14 : Prop :=
  ∀ (n m Δ E Γ H : E3) (ρ : ℝ), Inclined n m → OnS Δ → ip Δ m = 0 → OnS E → ip E m = 0 →
    LinearIndependent ℝ ![Δ, E] → BFoot n Δ Γ → BFoot n E H → TouchRad n m ρ →
    Real.sin (arc Γ H) / Real.sin (arc Δ E) = (1 * ρ) / (parRad n Δ * parRad n E)

/-- III.15 further: with `sin² ZK = 1 · sin ZA`, `BK` exceeds `BM`, by more than any other such excess. -/
def c15 : Prop :=
  ∀ n m A B K M : E3, Inclined n m → Summit n m A → Node n m B → Btw B K A → BFoot n K M →
    Real.sin (arc n K) ^ 2 = 1 * Real.sin (arc n A) →
    arc B M < arc B K ∧
    ∀ K' M' : E3, Btw B K' A → BFoot n K' M' → K' ≠ K → arc B K' - arc B M' < arc B K - arc B M

/-- III.15 further: `BΔ` not over a quadrant, `ΓH > ΔE`: `ΓH : ΔE` is less than the diameter of the sphere to the
diameter of the parallel through `Δ`. -/
def c16 : Prop :=
  ∀ n m B Δ E Γ H : E3, Inclined n m → Node n m B → OnS Δ → ip Δ m = 0 → Btw B E Δ → arc B Δ ≤ π / 2 →
    BFoot n Δ Γ → BFoot n E H → arc Δ E < arc Γ H →
    arc Γ H / arc Δ E < 2 / (2 * parRad n Δ)

/-- III.15 further: if `ΓH > ΔE` the arcs have a greater ratio than the rectangles of III.15; if less, less. -/
def c17 : Prop :=
  ∀ (n m Δ E Γ H : E3) (ρ : ℝ), Inclined n m → OnS Δ → ip Δ m = 0 → OnS E → ip E m = 0 →
    LinearIndependent ℝ ![Δ, E] → BFoot n Δ Γ → BFoot n E H → TouchRad n m ρ →
    (arc Δ E < arc Γ H → (1 * ρ) / (parRad n Δ * parRad n E) < arc Γ H / arc Δ E) ∧
    (arc Γ H < arc Δ E → arc Γ H / arc Δ E < (1 * ρ) / (parRad n Δ * parRad n E))

/-- III.15 further: `ΓH < ΔE`: `ΓH : ΔE` exceeds the diameter of the touching parallel to the diameter of the
parallel through `E`. -/
def c18 : Prop :=
  ∀ (n m B Δ E Γ H : E3) (ρ : ℝ), Inclined n m → Node n m B → OnS Δ → ip Δ m = 0 → Btw B E Δ →
    arc B Δ ≤ π / 2 → BFoot n Δ Γ → BFoot n E H → TouchRad n m ρ → arc Γ H < arc Δ E →
    (2 * ρ) / (2 * parRad n E) < arc Γ H / arc Δ E

/-! ## Hyginus, De astronomia IV -/

/-- IV.3 (the mathematics): the equator is the greatest of the parallels, so in one turn a point on it travels
farther (`2π · radius`) than any point off it. -/
def c19 : Prop :=
  ∀ n p q : E3, OnS n → OnS p → OnS q → ip q n = 0 →
    parRad n p ≤ parRad n q ∧ (ip p n ≠ 0 → 2 * π * parRad n p < 2 * π * parRad n q)

/-- The daily path of the star `p`: its parallel. -/
def Par (n p : E3) : Set E3 := {q | OnS q ∧ ip q n = ip p n}

/-- Pole `n` raised above the horizon with zenith `u`. -/
def Sky (n u : E3) : Prop := OnS n ∧ OnS u ∧ 0 < ip n u ∧ ip n u < 1

/-- `κ` is the level of the arctic circle: the northern parallel touching the horizon. -/
def ArcticLevel (n u : E3) (κ : ℝ) : Prop := 0 < κ ∧ ∃! y : E3, OnS y ∧ ip y n = κ ∧ ip y u = 0

/-- The star `p` rises and sets: its parallel is partly above and partly below the horizon. -/
def RS (n u p : E3) : Prop := (∃ q ∈ Par n p, 0 < ip q u) ∧ ∃ q ∈ Par n p, ip q u < 0

/-- IV.11: stars within the arctic circle never set; the rest (between the arctic and antarctic circles) rise
and set. -/
def c21 : Prop :=
  ∀ (n u : E3) (κ : ℝ), Sky n u → ArcticLevel n u κ →
    (∀ p : E3, OnS p → κ < ip p n → ∀ q ∈ Par n p, 0 < ip q u) ∧
    (∀ p : E3, OnS p → |ip p n| < κ → RS n u p)

/-- An orthonormal frame `n, e1, e2`. -/
def Frame (n e1 e2 : E3) : Prop :=
  OnS n ∧ OnS e1 ∧ OnS e2 ∧ ip n e1 = 0 ∧ ip n e2 = 0 ∧ ip e1 e2 = 0

/-- Angular measure (out of `2π`) of the part above the horizon of the parallel at level `h`. -/
noncomputable def above (n e1 e2 u : E3) (h : ℝ) : ℝ :=
  (MeasureTheory.volume {θ : ℝ | θ ∈ Set.Ico 0 (2 * π) ∧
    0 < ip (h • n + Real.sqrt (1 - h ^ 2) • (Real.cos θ • e1 + Real.sin θ • e2)) u}).toReal

/-- IV.11: every parallel between equator and north pole has the greater part above the earth, every southern one
the greater part below, and more so the nearer the pole. -/
def c22 : Prop :=
  ∀ n e1 e2 u : E3, Frame n e1 e2 → Sky n u →
    (∀ h : ℝ, 0 < h → h < 1 → π < above n e1 e2 u h) ∧
    (∀ h : ℝ, -1 < h → h < 0 → above n e1 e2 u h < π) ∧
    (∀ h₁ h₂ : ℝ, 0 < h₁ → h₁ < h₂ → h₂ < 1 →
      above n e1 e2 u h₁ ≤ above n e1 e2 u h₂ ∧
      (above n e1 e2 u h₁ < 2 * π → above n e1 e2 u h₁ < above n e1 e2 u h₂)) ∧
    (∀ h₁ h₂ : ℝ, -1 < h₁ → h₁ < h₂ → h₂ < 0 →
      above n e1 e2 u h₁ ≤ above n e1 e2 u h₂ ∧
      (0 < above n e1 e2 u h₂ → above n e1 e2 u h₁ < above n e1 e2 u h₂))

/-- IV.11: of two stars that rise and set, the northern `p` and the southern `q`: rising together, `q` sets first
(time above = `above`); setting together, `q` rises later (time below = `2π - above`); and `q` may rise earlier and
still set first. -/
def c23 : Prop :=
  ∀ n e1 e2 u p q : E3, Frame n e1 e2 → Sky n u → OnS p → OnS q → RS n u p → RS n u q → ip q n < ip p n →
    above n e1 e2 u (ip q n) < above n e1 e2 u (ip p n) ∧
    2 * π - above n e1 e2 u (ip p n) < 2 * π - above n e1 e2 u (ip q n) ∧
    ∃ tq tp : ℝ, tq < tp ∧ tq + above n e1 e2 u (ip q n) < tp + above n e1 e2 u (ip p n)

/-! ## Nipsus -/

/-- Fluminis varatio: `F` across the river, right angle at `T`, `TT₂` bisected at `M`, right angle at `T₂`, sight
`F M P`: `T₂P = TF`, and with `R` the near bank on `TF`, the width `RF = T₂P - TR`. -/
def c25 : Prop :=
  ∀ F T T₂ M P R : Pt, F ≠ T → T ≠ T₂ → ∠ F T T₂ = π / 2 → ∠ P T₂ T = π / 2 → M = midpoint ℝ T T₂ →
    Sbtw ℝ F M P → Sbtw ℝ T R F →
    dist T₂ P = dist T F ∧ dist R F = dist T₂ P - dist T R

/-- Podismus: a box of length `l`, breadth `b`, depth `d` has volume `l · b · d`. -/
def c26 : Prop :=
  ∀ (c u v w : E3) (l b d : ℝ), OnS u → OnS v → OnS w → ip u v = 0 → ip u w = 0 → ip v w = 0 →
    0 < l → 0 < b → 0 < d →
    (MeasureTheory.volume {x : E3 | ∃ s t r : ℝ, s ∈ Set.Icc 0 l ∧ t ∈ Set.Icc 0 b ∧ r ∈ Set.Icc 0 d ∧
      x = c + s • u + t • v + r • w}).toReal = l * b * d

/-- Solid of revolution about the axis from `c` in the unit direction `w`, height `h`, radius profile `r`. -/
def solidRev (c w : E3) (h : ℝ) (r : ℝ → ℝ) : Set E3 :=
  {x | 0 ≤ ip (x - c) w ∧ ip (x - c) w ≤ h ∧ ‖(x - c) - ip (x - c) w • w‖ ≤ r (ip (x - c) w)}

/-- Podismus: the cask, `((d₁ + d₂ + d₃)/3)² · 11/14 · h`. -/
def c27 : Prop :=
  ∀ (c w : E3) (h : ℝ) (r : ℝ → ℝ), OnS w → 0 < h → ContinuousOn r (Set.Icc 0 h) →
    (∀ t ∈ Set.Icc 0 h, 0 < r t) →
    (MeasureTheory.volume (solidRev c w h r)).toReal =
      ((2 * r 0 + 2 * r (h / 2) + 2 * r h) / 3) ^ 2 * 11 / 14 * h

/-- Podismus: the kiln; uneven, as the cask; even to the top (a cylinder), `d² · 11/14 · h`. -/
def c28 : Prop :=
  c27 ∧ ∀ (c w : E3) (h d : ℝ), OnS w → 0 < h → 0 < d →
    (MeasureTheory.volume (solidRev c w h (fun _ => d / 2))).toReal = d ^ 2 * 11 / 14 * h

/-! ## Diophantus, Arithmetica I -/

/-- Preface: `x^m · x^n = x^(m+n)` for the species up to the cube-cube. -/
def c29 : Prop :=
  ∀ (x : ℚ) (m n : ℕ), 0 < x → 1 ≤ m → 1 ≤ n → m + n ≤ 6 → x ^ m * x ^ n = x ^ (m + n)

/-- Preface: a number times its namesake part makes unity. -/
def c30 : Prop := ∀ x : ℚ, 0 < x → x * (1 / x) = 1

/-- Preface: a species times unity remains the same species. -/
def c31 : Prop := ∀ (x : ℚ) (k : ℤ), 0 < x → -6 ≤ k → k ≤ 6 → x ^ k * 1 = x ^ k

/-- Preface: `1/x^m · 1/x^n = 1/x^(m+n)`. -/
def c32 : Prop :=
  ∀ (x : ℚ) (m n : ℕ), 0 < x → 1 ≤ m → 1 ≤ n → m + n ≤ 6 → (1 / x ^ m) * (1 / x ^ n) = 1 / x ^ (m + n)

/-- Preface table: `1/x^m · x^n = x^(n-m)` for `m ≠ n` up to the sixth. -/
def c33 : Prop :=
  ∀ (x : ℚ) (m n : ℕ), 0 < x → 1 ≤ m → m ≤ 6 → 1 ≤ n → n ≤ 6 → m ≠ n →
    (1 / x ^ m) * x ^ n = x ^ ((n : ℤ) - m)

/-- Preface: a deficit times a deficit makes a forthcoming; a deficit times a forthcoming makes a deficit. -/
def c34 : Prop := ∀ a b : ℚ, 0 < a → 0 < b → (-a) * (-b) = a * b ∧ (-a) * b = -(a * b)

/-- Preface (the mathematics of the rule): taking like from like, or adding to both sides, keeps the equation. -/
def c35 : Prop := ∀ a b c : ℚ, (a = b ↔ a - c = b - c) ∧ (a = b ↔ a + c = b + c)

/-- I.5 diorism. -/
def c36 : Prop :=
  ∀ N p q G a b : ℚ, 0 < p → 0 < q → p ≠ q → 0 < a → 0 < b → a + b = N → p * a + q * b = G →
    min (p * N) (q * N) < G ∧ G < max (p * N) (q * N)

/-- I.6 diorism. -/
def c37 : Prop :=
  ∀ N p q D a b : ℚ, 0 < p → 0 < q → 0 < a → 0 < b → 0 < D → a + b = N → p * a - q * b = D → D < p * N

/-- I.8 diorism. -/
def c38 : Prop := ∀ A B k x : ℚ, 0 < B → B < A → 0 < x → A + x = k * (B + x) → k < A / B

/-- I.9 diorism. -/
def c39 : Prop := ∀ A B k x : ℚ, 0 < B → B < A → 0 < x → x < B → A - x = k * (B - x) → A / B < k

/-- I.14 diorism. -/
def c40 : Prop := ∀ k x y : ℚ, 0 < k → 0 < x → 0 < y → x * y = k * (x + y) → k < y

/-- I.16 diorism. -/
def c41 : Prop :=
  ∀ x y z a b c : ℚ, 0 < x → 0 < y → 0 < z → x + y = a → y + z = b → z + x = c →
    a < (a + b + c) / 2 ∧ b < (a + b + c) / 2 ∧ c < (a + b + c) / 2

/-- I.17 diorism. -/
def c42 : Prop :=
  ∀ x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄ : ℚ, 0 < x₁ → 0 < x₂ → 0 < x₃ → 0 < x₄ →
    x₂ + x₃ + x₄ = a₁ → x₁ + x₃ + x₄ = a₂ → x₁ + x₂ + x₄ = a₃ → x₁ + x₂ + x₃ = a₄ →
    a₁ < (a₁ + a₂ + a₃ + a₄) / 3 ∧ a₂ < (a₁ + a₂ + a₃ + a₄) / 3 ∧
    a₃ < (a₁ + a₂ + a₃ + a₄) / 3 ∧ a₄ < (a₁ + a₂ + a₃ + a₄) / 3

/-- I.19 diorism. -/
def c43 : Prop :=
  ∀ x₁ x₂ x₃ x₄ e₁ e₂ e₃ e₄ : ℚ, 0 < x₁ → 0 < x₂ → 0 < x₃ → 0 < x₄ →
    x₂ + x₃ + x₄ - x₁ = e₁ → x₁ + x₃ + x₄ - x₂ = e₂ → x₁ + x₂ + x₄ - x₃ = e₃ → x₁ + x₂ + x₃ - x₄ = e₄ →
    e₁ < (e₁ + e₂ + e₃ + e₄) / 2 ∧ e₂ < (e₁ + e₂ + e₃ + e₄) / 2 ∧
    e₃ < (e₁ + e₂ + e₃ + e₄) / 2 ∧ e₄ < (e₁ + e₂ + e₃ + e₄) / 2

/-- I.27 diorism. -/
def c44 : Prop := ∀ x y s p : ℚ, 0 < x → 0 < y → x + y = s → x * y = p → ∃ r : ℚ, (s / 2) ^ 2 - p = r ^ 2

/-- I.28 diorism. -/
def c45 : Prop :=
  ∀ x y s q : ℚ, 0 < x → 0 < y → x + y = s → x ^ 2 + y ^ 2 = q → ∃ r : ℚ, 2 * q - s ^ 2 = r ^ 2

/-- I.30 diorism. -/
def c46 : Prop :=
  ∀ x y d p : ℚ, 0 < y → y < x → x - y = d → x * y = p → ∃ r : ℚ, 4 * p + d ^ 2 = r ^ 2

/-- I.34 corollary. -/
def c47 : Prop :=
  ∀ r k : ℚ, 1 < r → 0 < k →
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x * y = k * (x + y)) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x * y = k * (x - y))

/-- I.38 corollary (`x` the greater). -/
def c48 : Prop :=
  ∀ r k : ℚ, 1 < r → 0 < k →
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * y) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * x) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * (x + y)) ∧
    (∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x = r * y ∧ x ^ 2 = k * (x - y))

/-- I.39: `3x+15` never the greatest (`5x+15` is greater), `5x+15` greatest or middle, `8x` any of the three. -/
def c49 : Prop :=
  (∀ x : ℚ, 0 < x → 3 * x + 15 < 5 * x + 15) ∧
  (∀ x : ℚ, 0 < x → ¬ (5 * x + 15 < 3 * x + 15 ∧ 8 * x < 3 * x + 15)) ∧
  (∀ x : ℚ, 0 < x → ¬ (5 * x + 15 < 3 * x + 15 ∧ 5 * x + 15 < 8 * x)) ∧
  (∃ x : ℚ, 0 < x ∧ 3 * x + 15 < 8 * x ∧ 5 * x + 15 < 8 * x) ∧
  (∃ x : ℚ, 0 < x ∧ 3 * x + 15 < 8 * x ∧ 8 * x < 5 * x + 15) ∧
  (∃ x : ℚ, 0 < x ∧ 8 * x < 3 * x + 15 ∧ 8 * x < 5 * x + 15)

/-- I.39: three numbers in arithmetic progression (equal excess): greatest + least = twice the middle, and the
greatest exceeds the middle by what the middle exceeds the least. -/
def c50 : Prop :=
  ∀ a b c : ℚ, 0 < c → c < b → b < a → a - b = b - c → a + c = 2 * b ∧ a - b = b - c

end OldestOpen.Listed.r4u08.Blind
