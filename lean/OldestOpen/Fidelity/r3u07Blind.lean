import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u07: independent ("blind") statements

Statements only. Conventions not fixed by the rules:

* Space is `E3 := EuclideanSpace ℝ (Fin 3)`; the plane is `Pt` from `OldestOpen.Euclid.Basic`. Volumes are Lebesgue
  measure, surface areas and arc lengths Hausdorff measure `μH[2]`, `μH[1]` (R11).
* Cones (Aristarchus, Prop. 1 and after): a right circular cone with vertex `V`, unit axis `w` and half-angle `α`.
  A cone *comprehends* a ball when the ball lies inside it, its centre is on the axis, and its sphere touches the
  cone's surface (then it touches along a circle).
* The circle "dividing dark and bright" in the moon is the boundary, on the moon's sphere, of the part lit by the
  sun's body (a point is lit when some segment from a point of the sun reaches it without meeting the moon's ball
  elsewhere).
* Aristarchus' hypotheses (1-6) are posits; propositions resting on them are stated as implications from them.
  For Props. 13-15 and the preface we work, as Aristarchus does, in the plane through the centres (`Pt`), with
  the earth's centre as the eye (hypothesis 2), and with the moon's distance from the earth the same in every
  position (as the text assumes). "The breadth of the shadow is two moons" (hyp. 5) is read as Aristarchus uses
  it: the arc of the shadow on the circle described by the ends of the dividing diameter, seen from the earth's
  centre, is twice the moon's apparent diameter. "Subtends a fifteenth of a sign" (hyp. 6): the moon's apparent
  diameter is 2 degrees (`π/90`).
* Spiral (Conon / Pappus IV): generated as in the text; a point on `BA` moves uniformly from `B` to `A` while `BA`
  turns uniformly once round, in either sense `σ = ±1`. Plane spiral lives in `ℂ`.
* Parabola = section of a right-angled cone; in the plane every such section is, up to placement, `y = a x²`.
* Mesolabe: the "verticals" are the plates' edges `P i F i` standing perpendicular on the base line through the
  feet `F i`; the diagonals `P i F (i+1)` are parallel; the scribe's own collinearity condition is kept (in e08 only
  `A, B, Γ` are said to be brought into line).
-/

namespace OldestOpen.Listed.r3u07.Blind

open EuclideanGeometry OldestOpen.Euclid MeasureTheory RealInnerProductSpace Real

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable section

/-- Volume of a solid. -/
def vol (s : Set E3) : ℝ := (volume s).toReal

/-- Surface area of a surface in space. -/
def surf (s : Set E3) : ℝ := (μH[2] s).toReal

/-! ## Definitions (R15) -/

/-- Solid right circular cone, vertex `V`, unit axis `w`, half-angle `α`. -/
def solidCone (V w : E3) (α : ℝ) : Set E3 := {x | ‖x - V‖ * Real.cos α ≤ ⟪x - V, w⟫}

/-- Its surface. -/
def coneSurf (V w : E3) (α : ℝ) : Set E3 := {x | ‖x - V‖ * Real.cos α = ⟪x - V, w⟫}

/-- The cone `(V, w, α)` comprehends the ball `(c, ρ)`. -/
def ComprehendsOne (V w : E3) (α : ℝ) (c : E3) (ρ : ℝ) : Prop :=
  Metric.closedBall c ρ ⊆ solidCone V w α ∧ ⟪c - V, w⟫ = ‖c - V‖ ∧
    (Metric.sphere c ρ ∩ coneSurf V w α).Nonempty

/-- The cone `(V, w, α)` comprehends both balls. -/
def Comprehends (V w : E3) (α : ℝ) (c₁ : E3) (ρ₁ : ℝ) (c₂ : E3) (ρ₂ : ℝ) : Prop :=
  ‖w‖ = 1 ∧ 0 < α ∧ α < π / 2 ∧ ComprehendsOne V w α c₁ ρ₁ ∧ ComprehendsOne V w α c₂ ρ₂

/-- `X` is a circle (positive radius) in a plane perpendicular to `n`. -/
def IsCirclePerp (X : Set E3) (n : E3) : Prop :=
  ∃ O : E3, ∃ ρ : ℝ, 0 < ρ ∧ X = {x | ⟪x - O, n⟫ = 0 ∧ dist x O = ρ}

/-- Points of the sphere `(M, r)` lit by the luminous ball `(S, R)`. -/
def lit (S : E3) (R : ℝ) (M : E3) (r : ℝ) : Set E3 :=
  {P | P ∈ Metric.sphere M r ∧
    ∃ Q ∈ Metric.closedBall S R, Disjoint (openSegment ℝ Q P) (Metric.closedBall M r)}

/-- The circle dividing dark and bright on the sphere `(M, r)`. -/
def dividing (S : E3) (R : ℝ) (M : E3) (r : ℝ) : Set E3 :=
  {P | P ∈ Metric.sphere M r ∧ P ∈ closure (lit S R M r) ∧ P ∈ closure (Metric.sphere M r \ lit S R M r)}

/-- `Y` is similar to `X`. -/
def Similar (X Y : Set E3) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∃ f : E3 → E3, (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' X = Y

/-- Cube of side `s`. -/
def cube (s : ℝ) : Set E3 := {x | ∀ i, x i ∈ Set.Icc 0 s}

/-- Parallelepiped (solid bounded by parallelograms) with corner `o` and independent edges `v`. -/
def parallelepiped (o : E3) (v : Fin 3 → E3) : Set E3 :=
  {x | ∃ t : Fin 3 → ℝ, (∀ i, t i ∈ Set.Icc 0 1) ∧ x = o + ∑ i, t i • v i}

/-- A right circular disk: centre `O`, radius `ρ`, perpendicular to `n`. -/
def disk (O n : E3) (ρ : ℝ) : Set E3 := {y | ⟪y - O, n⟫ = 0 ∧ dist y O ≤ ρ}

/-- Cone with vertex `V` over a base. -/
def coneOver (V : E3) (base : Set E3) : Set E3 :=
  {x | ∃ y ∈ base, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = V + t • (y - V)}

/-- Right cylinder with base disk at `O` and top centre `V`. -/
def cylinder (V O : E3) (ρ : ℝ) : Set E3 :=
  {x | ∃ y ∈ disk O (V - O) ρ, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = y + t • (V - O)}

/-- Segment of the sphere `(c, r)` cut off by the plane `⟪x - c, n⟫ = s` on the side of `n`. -/
def seg (c : E3) (r : ℝ) (n : E3) (s : ℝ) : Set E3 :=
  Metric.closedBall c r ∩ {x | s ≤ ⟪x - c, n⟫}

/-- Its spherical surface. -/
def segSurf (c : E3) (r : ℝ) (n : E3) (s : ℝ) : Set E3 :=
  Metric.sphere c r ∩ {x | s ≤ ⟪x - c, n⟫}

/-- A segment of a sphere: some genuine plane cut of some ball. -/
def IsSeg (X : Set E3) : Prop :=
  ∃ c : E3, ∃ r : ℝ, ∃ n : E3, ∃ s : ℝ, 0 < r ∧ ‖n‖ = 1 ∧ -r < s ∧ s < r ∧ X = seg c r n s

/-- The spiral: point at time `t ∈ [0,1]`. -/
def spiral (c : ℂ) (ρ φ₀ σ t : ℝ) : ℂ :=
  c + ((ρ * t : ℝ) : ℂ) * Complex.exp (((φ₀ + σ * (2 * π * t) : ℝ) : ℂ) * Complex.I)

/-- Point of the parabola `y = a x²` in the frame `(o; u, v)`. -/
def parab (o u v : Pt) (a x : ℝ) : Pt := o + x • u + (a * x ^ 2) • v

/-- Mesolabe base: `m` verticals `P i F i` on distinct feet of one line, perpendicular to it, all on one side, with
parallel diagonals `P i F (i+1)`. -/
def MesoBase (m : ℕ) (F P : ℕ → Pt) : Prop :=
  2 ≤ m ∧ (∀ i j, i < m → j < m → i ≠ j → F i ≠ F j) ∧ Collinear ℝ (F '' Set.Iio m) ∧
  (∀ i, i < m → P i ≠ F i ∧ ⟪P i - F i, F 1 - F 0⟫ = 0) ∧
  (∀ i j, i < m → j < m → (line[ℝ, F 0, F 1]).SSameSide (P i) (P j)) ∧
  (∀ i, i + 2 < m → (line[ℝ, P i, F (i + 1)]).Parallel (line[ℝ, P (i + 1), F (i + 2)]))

/-- The verticals are in continued proportion. -/
def ContProp (m : ℕ) (F P : ℕ → Pt) : Prop :=
  ∀ i, i + 2 < m → dist (P i) (F i) / dist (P (i + 1)) (F (i + 1)) =
    dist (P (i + 1)) (F (i + 1)) / dist (P (i + 2)) (F (i + 2))

/-- `x 0, …, x (n+1)` positive, in continued proportion: `n` means between `x 0` and `x (n+1)`. -/
def Means (n : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i, i ≤ n + 1 → 0 < x i) ∧ ∀ i, i < n → x i / x (i + 1) = x (i + 1) / x (i + 2)

/-! ## Aratus -/

/-- Phaenomena 553-558: as much of the zodiac circle (a great circle) is above the horizon (another great plane)
as below. -/
def c02 : Prop :=
  ∀ (O nh nz : E3) (r : ℝ), 0 < r → LinearIndependent ℝ ![nh, nz] →
    μH[1] ({x | x ∈ Metric.sphere O r ∧ ⟪x - O, nz⟫ = 0} ∩ {x | 0 < ⟪x - O, nh⟫}) =
      μH[1] ({x | x ∈ Metric.sphere O r ∧ ⟪x - O, nz⟫ = 0} ∩ {x | ⟪x - O, nh⟫ < 0})

/-! ## Aristarchus -/

/-- Prop. 1. -/
def c09 : Prop :=
  (∀ (A B : E3) (r : ℝ), A ≠ B → 0 < r →
    ∃ P₁ P₂ : E3, ∃ ρ : ℝ, P₁ ≠ P₂ ∧
      Metric.closedBall A r ⊆ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set E3) ≤ ρ} ∧
      Metric.closedBall B r ⊆ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set E3) ≤ ρ} ∧
      IsCirclePerp (Metric.sphere A r ∩ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set E3) = ρ}) (B - A) ∧
      IsCirclePerp (Metric.sphere B r ∩ {x | Metric.infDist x (line[ℝ, P₁, P₂] : Set E3) = ρ}) (B - A)) ∧
  (∀ (A B : E3) (R r : ℝ), 0 < r → r < R → R + r < dist A B →
    ∃ V w : E3, ∃ α : ℝ, Comprehends V w α A R B r ∧ dist V B < dist V A ∧
      IsCirclePerp (Metric.sphere A R ∩ coneSurf V w α) (B - A) ∧
      IsCirclePerp (Metric.sphere B r ∩ coneSurf V w α) (B - A))

/-- Prop. 2. -/
def c10 : Prop :=
  ∀ (A B : E3) (R r : ℝ), 0 < r → r < R → R + r < dist A B →
    surf (Metric.sphere B r) / 2 < surf (lit A R B r)

/-- Prop. 3: moon carried at a fixed distance from the eye `E`. -/
def c11 : Prop :=
  ∀ (E S M₀ M : E3) (R r : ℝ), 0 < r → r < R → R + r < dist S M₀ → R + r < dist S M →
    (∃ w α, Comprehends E w α S R M₀ r) → dist E M = dist E M₀ → M ≠ M₀ →
    Metric.diam (dividing S R M₀ r) < Metric.diam (dividing S R M r)

/-- Prop. 6 (mathematical content): when halved (the great circle perpendicular to the sun-moon line passes
through the eye), the moon is nearer than the sun and less than a quadrant from it. -/
def c14 : Prop :=
  ∀ E S M : E3, E ≠ M → S ≠ M → ⟪E - M, S - M⟫ = 0 →
    dist E M < dist E S ∧ ∠ M E S < π / 2

/-- Prop. 7 (from hyp. 4). -/
def c15 : Prop :=
  ∀ E S M : E3, ∠ E M S = π / 2 → ∠ M E S = π / 2 - π / 60 →
    18 * dist E M < dist E S ∧ dist E S < 20 * dist E M

/-- Prop. 8 (mathematical content): if the sun lies within the cone comprehending the moon with vertex at the eye
(totally eclipsed) and touches its surface (neither exceeding nor falling short), that cone comprehends both. -/
def c16 : Prop :=
  ∀ (E S M w : E3) (R r α : ℝ), 0 < r → 0 < R → ‖w‖ = 1 → 0 < α → α < π / 2 →
    ComprehendsOne E w α M r → Metric.closedBall S R ⊆ solidCone E w α →
    ⟪S - E, w⟫ = ‖S - E‖ → (Metric.sphere S R ∩ coneSurf E w α).Nonempty →
    Comprehends E w α S R M r

/-- Prop. 9 (from hyp. 4 and Prop. 8, moon's distance the same). -/
def c17 : Prop :=
  ∀ (E S M M' : E3) (R r : ℝ), 0 < r → 0 < R → (∃ w α, Comprehends E w α S R M r) →
    dist E M' = dist E M → ∠ E M' S = π / 2 → ∠ M' E S = π / 2 - π / 60 →
    18 * (2 * r) < 2 * R ∧ 2 * R < 20 * (2 * r)

/-- Prop. 10 (from Prop. 9). -/
def c18 : Prop :=
  ∀ (S M : E3) (R r : ℝ), 0 < r → 18 * (2 * r) < 2 * R → 2 * R < 20 * (2 * r) →
    5832 * vol (Metric.closedBall M r) < vol (Metric.closedBall S R) ∧
      vol (Metric.closedBall S R) < 8000 * vol (Metric.closedBall M r)

/-- Prop. 11 (cone at the eye, hyp. 6). -/
def c19 : Prop :=
  ∀ (E S M : E3) (R r : ℝ), 0 < r → 0 < R → (∃ w α, Comprehends E w α S R M r) →
    (∀ T, dist T M = r → ⟪T - E, T - M⟫ = 0 → 2 * ∠ T E M = π / 90) →
    2 * r < 2 / 45 * dist E M ∧ 1 / 30 * dist E M < 2 * r

/-- Prop. 12 (cone at the eye, hyp. 6). -/
def c20 : Prop :=
  ∀ (E S M : E3) (R r : ℝ), 0 < r → r < R → R + r < dist S M → (∃ w α, Comprehends E w α S R M r) →
    (∀ T, dist T M = r → ⟪T - E, T - M⟫ = 0 → 2 * ∠ T E M = π / 90) →
    Metric.diam (dividing S R M r) < 2 * r ∧ 89 / 90 * (2 * r) < Metric.diam (dividing S R M r)

/-- Aristarchus' configuration in the plane of the centres: sun `(A, R)`, earth `(B, e)` (centre = eye), moon of
radius `r` always at distance `dM` from `B`; shadow cone with vertex `V` and sides `VU₁`, `VU₂`; hyps. 4, 5, 6 and
Prop. 8 (eclipse cone vertex at the eye). -/
structure Config where
  A : Pt
  B : Pt
  V : Pt
  U₁ : Pt
  U₂ : Pt
  R : ℝ
  e : ℝ
  r : ℝ
  dM : ℝ
  he : 0 < e
  heR : e < R
  hr : 0 < r
  hrd : r < dM
  hsep : R + e < dist A B
  hV : Sbtw ℝ A B V
  hU : U₁ ≠ V ∧ U₂ ≠ V ∧ line[ℝ, V, U₁] ≠ line[ℝ, V, U₂]
  htan : Metric.infDist B (line[ℝ, V, U₁] : Set Pt) = e ∧ Metric.infDist A (line[ℝ, V, U₁] : Set Pt) = R ∧
    Metric.infDist B (line[ℝ, V, U₂] : Set Pt) = e ∧ Metric.infDist A (line[ℝ, V, U₂] : Set Pt) = R
  /-- hyp. 4: at the half moon the elongation is a quadrant less a thirtieth of a quadrant. -/
  h4 : ∃ M : Pt, dist B M = dM ∧ ∠ B M A = π / 2 ∧ ∠ M B A = π / 2 - π / 60
  /-- Prop. 8: at a total solar eclipse the cone comprehending sun and moon has its vertex at the eye. -/
  h8 : ∃ M T : Pt, Sbtw ℝ B M A ∧ dist B M = dM ∧ dist T M = r ∧ ⟪T - B, T - M⟫ = 0 ∧
    Metric.infDist A (line[ℝ, B, T] : Set Pt) = R
  /-- hyp. 6: the moon subtends a fifteenth of a sign. -/
  h6 : ∀ M T : Pt, dist B M = dM → dist T M = r → ⟪T - B, T - M⟫ = 0 → 2 * ∠ T B M = π / 90
  /-- hyp. 5: the shadow is two moons broad. -/
  h5 : ∀ Ξ N M T : Pt, Ξ ∈ line[ℝ, V, U₁] → N ∈ line[ℝ, V, U₂] →
    dist B Ξ ^ 2 = dM ^ 2 - r ^ 2 → dist B N ^ 2 = dM ^ 2 - r ^ 2 →
    0 < ⟪Ξ - B, V - B⟫ → 0 < ⟪N - B, V - B⟫ →
    dist B M = dM → dist T M = r → ⟪T - B, T - M⟫ = 0 → ∠ Ξ B N = 2 * (2 * ∠ T B M)

/-- Preface: the consequences drawn from the hypotheses. -/
def c08 : Prop :=
  ∀ C : Config, (18 * C.dM < dist C.A C.B ∧ dist C.A C.B < 20 * C.dM) ∧
    (2 * C.R) / (2 * C.r) = dist C.A C.B / C.dM ∧
    (19 / 3 < (2 * C.R) / (2 * C.e) ∧ (2 * C.R) / (2 * C.e) < 43 / 6)

/-- Prop. 13: moon first wholly in the shadow, touching the axis at `Λ`; `ΛN` the dividing diameter; `Ξ` the other
end of the shadow arc; `OΠ (`Pp` below)` through the sun's centre perpendicular to the axis. -/
def c21 : Prop :=
  ∀ (C : Config) (Γ Λ N Ξ O Pp : Pt), dist C.B Γ = C.dM →
    Sbtw ℝ C.A C.B Λ → dist Γ Λ = C.r → ⟪Λ - C.B, Λ - Γ⟫ = 0 →
    dist Γ N = C.r → ⟪N - C.B, N - Γ⟫ = 0 → N ≠ Λ → N ∈ line[ℝ, C.V, C.U₂] →
    Ξ ∈ line[ℝ, C.V, C.U₁] → dist C.B Ξ = dist C.B Λ → 0 < ⟪Ξ - C.B, C.V - C.B⟫ →
    O ∈ line[ℝ, C.V, C.U₁] → Pp ∈ line[ℝ, C.V, C.U₂] →
    ⟪O - C.A, C.B - C.A⟫ = 0 → ⟪Pp - C.A, C.B - C.A⟫ = 0 →
    (dist Ξ N < 2 * (2 * C.r) ∧ 88 / 45 < dist Ξ N / (2 * C.r)) ∧
    (dist Ξ N < (2 * C.R) / 9 ∧ 22 / 225 < dist Ξ N / (2 * C.R)) ∧
    979 / 10125 < dist Ξ N / dist O Pp

/-- Prop. 14: moon's centre `Γ` on the axis; `M, O` ends of the dividing diameter; `ΞN` the chord of the shadow
arc, meeting the axis at `X`. -/
def c22 : Prop :=
  ∀ (C : Config) (Γ M O Ξ N X : Pt), Sbtw ℝ C.A C.B Γ → dist C.B Γ = C.dM →
    dist Γ M = C.r → ⟪M - C.B, M - Γ⟫ = 0 → dist Γ O = C.r → ⟪O - C.B, O - Γ⟫ = 0 → M ≠ O →
    Ξ ∈ line[ℝ, C.V, C.U₁] → N ∈ line[ℝ, C.V, C.U₂] → dist C.B Ξ = dist C.B M → dist C.B N = dist C.B M →
    0 < ⟪Ξ - C.B, C.V - C.B⟫ → 0 < ⟪N - C.B, C.V - C.B⟫ →
    X ∈ line[ℝ, C.A, C.B] → Wbtw ℝ Ξ X N →
    675 * dist X Γ < dist C.B Γ

/-- Prop. 15. -/
def c23 : Prop :=
  ∀ C : Config, 19 / 3 < (2 * C.R) / (2 * C.e) ∧ (2 * C.R) / (2 * C.e) < 43 / 6

/-- Prop. 16 (from Prop. 15). -/
def c24 : Prop :=
  ∀ (S G : E3) (R e : ℝ), 0 < e → 19 / 3 < (2 * R) / (2 * e) → (2 * R) / (2 * e) < 43 / 6 →
    6859 / 27 < vol (Metric.closedBall S R) / vol (Metric.closedBall G e) ∧
      vol (Metric.closedBall S R) / vol (Metric.closedBall G e) < 79507 / 216

/-- Prop. 17 (from Props. 9 and 15). -/
def c25 : Prop :=
  ∀ R e r : ℝ, 0 < r → 0 < e → 18 < (2 * R) / (2 * r) → (2 * R) / (2 * r) < 20 →
    19 / 3 < (2 * R) / (2 * e) → (2 * R) / (2 * e) < 43 / 6 →
    108 / 43 < (2 * e) / (2 * r) ∧ (2 * e) / (2 * r) < 60 / 19

/-- Prop. 18 (from Prop. 17). -/
def c26 : Prop :=
  ∀ (G M : E3) (e r : ℝ), 0 < r → 108 / 43 < (2 * e) / (2 * r) → (2 * e) / (2 * r) < 60 / 19 →
    1259712 / 79507 < vol (Metric.closedBall G e) / vol (Metric.closedBall M r) ∧
      vol (Metric.closedBall G e) / vol (Metric.closedBall M r) < 216000 / 6859

/-! ## Eratosthenes' mesolabe -/

/-- `eratosthenes-mesolabe-proof-and-epigram-e02`, the independent statement. -/
def c28 : Prop :=
  ∀ d g x y : ℝ, 0 < d → g = 2 * d → 0 < x → 0 < y → d / x = x / y → x / y = y / g →
    vol (cube x) = 2 * vol (cube d)

/-- `eratosthenes-mesolabe-proof-and-epigram-e04`, the independent statement. -/
def c29 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ → ℝ, x 0 = a ∧ x (n + 1) = b ∧ Means n x

/-- `eratosthenes-mesolabe-proof-and-epigram-e05`, the independent statement. -/
def c30 : Prop :=
  (∀ o v, LinearIndependent ℝ v → ∃ s : ℝ, 0 < s ∧ vol (cube s) = vol (parallelepiped o v)) ∧
  (∀ o v o' v', LinearIndependent ℝ v → LinearIndependent ℝ v' →
    ∃ X, Similar (parallelepiped o' v') X ∧ vol X = vol (parallelepiped o v)) ∧
  (∀ o v k, LinearIndependent ℝ v → 1 < k →
    ∃ X, Similar (parallelepiped o v) X ∧ vol X = k * vol (parallelepiped o v)) ∧
  (∀ K : Set E3, MeasurableSet K → 0 < volume K → volume K < ⊤ → ∃ s : ℝ, 0 < s ∧ vol (cube s) = vol K)

/-- `eratosthenes-mesolabe-proof-and-epigram-e06`, the independent statement. -/
def c31 : Prop :=
  (∀ a d : ℝ, 0 < a → 0 < d → a ≠ d → ∃ F P : ℕ → Pt, MesoBase 4 F P ∧ Collinear ℝ (P '' Set.Iio 4) ∧
    dist (P 0) (F 0) = a ∧ dist (P 3) (F 3) = d) ∧
  (∀ F P : ℕ → Pt, MesoBase 4 F P → Collinear ℝ (P '' Set.Iio 4) →
    dist (P 0) (F 0) ≠ dist (P 3) (F 3) → ContProp 4 F P)

/-- `eratosthenes-mesolabe-proof-and-epigram-e08`, the independent statement. -/
def c33 : Prop :=
  (∀ a d : ℝ, 0 < a → 0 < d → ∃ F P : ℕ → Pt, MesoBase 4 F P ∧ Collinear ℝ (P '' Set.Iio 3) ∧
    dist (P 0) (F 0) = a ∧ dist (P 3) (F 3) = d ∧ ContProp 4 F P) ∧
  (∀ F P : ℕ → Pt, MesoBase 4 F P → Collinear ℝ (P '' Set.Iio 3) → ContProp 4 F P)

/-- `eratosthenes-mesolabe-proof-and-epigram-e09`, the independent statement. -/
def c34 : Prop :=
  (∀ a x y d a' d' : ℝ, 0 < a → 0 < x → 0 < y → 0 < d → 0 < a' → 0 < d' → a / x = x / y → x / y = y / d →
    a / d = a' / d' → a' / (x * (a' / a)) = (x * (a' / a)) / (y * (a' / a)) ∧
      (x * (a' / a)) / (y * (a' / a)) = (y * (a' / a)) / d') ∧
  (∀ n : ℕ, 1 ≤ n → ∀ a d : ℝ, 0 < a → 0 < d →
    ∃ F P : ℕ → Pt, MesoBase (n + 2) F P ∧ Collinear ℝ (P '' Set.Iio (n + 2)) ∧
      dist (P 0) (F 0) = a ∧ dist (P (n + 1)) (F (n + 1)) = d) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ F P : ℕ → Pt, MesoBase (n + 2) F P → Collinear ℝ (P '' Set.Iio (n + 2)) →
    ContProp (n + 2) F P)

/-- `eratosthenes-mesolabe-proof-and-epigram-e10`, the independent statement. -/
def c35 : Prop :=
  (∀ s : ℝ, 0 < s → ∃ t : ℝ, 0 < t ∧ vol (cube t) = 2 * vol (cube s)) ∧
  (∀ K L : Set E3, MeasurableSet K → 0 < volume K → volume K < ⊤ →
    MeasurableSet L → 0 < volume L → volume L < ⊤ → ∃ X, Similar L X ∧ vol X = vol K) ∧
  (∀ a b : ℝ, 0 < a → 0 < b → ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ → ℝ, x 0 = a ∧ x (n + 1) = b ∧ Means n x)

/-- Pappus III.23: the frame with three right triangles, `AΓ` double `ΛΞ`. Verticals `AΓ, ΠΘ, OK, ΞΛ`. -/
def c36 : Prop :=
  (∀ d : ℝ, 0 < d → ∃ F P : ℕ → Pt, MesoBase 4 F P ∧ Collinear ℝ (P '' Set.Iio 4) ∧
    dist (P 0) (F 0) = 2 * d ∧ dist (P 3) (F 3) = d) ∧
  (∀ F P : ℕ → Pt, MesoBase 4 F P → Collinear ℝ (P '' Set.Iio 4) →
    dist (P 0) (F 0) = 2 * dist (P 3) (F 3) → ContProp 4 F P)

/-- Pappus III.23: cube on `AΓ` double the cube on `ΠΘ`; for another ratio, take `AΓ : ΛΞ` in it. -/
def c37 : Prop :=
  (∀ a x y d : ℝ, 0 < a → 0 < x → 0 < y → 0 < d → a = 2 * d → a / x = x / y → x / y = y / d →
    vol (cube a) = 2 * vol (cube x)) ∧
  (∀ k a x y d : ℝ, 0 < k → 0 < a → 0 < x → 0 < y → 0 < d → a = k * d → a / x = x / y → x / y = y / d →
    vol (cube a) = k * vol (cube x))

/-! ## Conon -/

/-- Pappus IV.32: whole circumference : arc swept = `BA : BZ`. -/
def c39 : Prop :=
  ∀ (c : ℂ) (ρ φ₀ σ t θ s : ℝ), 0 < ρ → (σ = 1 ∨ σ = -1) → t ∈ Set.Ioo 0 1 → θ ∈ Set.Ioo 0 (2 * π) → 0 < s →
    spiral c ρ φ₀ σ t = c + (s : ℂ) * Complex.exp (((φ₀ + σ * θ : ℝ) : ℂ) * Complex.I) →
    (2 * π * ρ) / (ρ * θ) = ρ / ‖spiral c ρ φ₀ σ t - c‖

/-- Pappus IV.33: lines from the origin at successive equal angles (as swept) exceed one another equally. -/
def c40 : Prop :=
  ∀ (c : ℂ) (ρ φ₀ σ t₁ t₂ t₃ : ℝ), 0 < ρ → (σ = 1 ∨ σ = -1) → 0 ≤ t₁ → t₁ < t₂ → t₂ < t₃ → t₃ ≤ 1 →
    t₂ - t₁ = t₃ - t₂ →
    ‖spiral c ρ φ₀ σ t₂ - c‖ - ‖spiral c ρ φ₀ σ t₁ - c‖ = ‖spiral c ρ φ₀ σ t₃ - c‖ - ‖spiral c ρ φ₀ σ t₂ - c‖

/-- `conon-of-samos-mathematical-works-parabola-segment`, the independent statement. -/
def c41 : Prop :=
  ∀ (o u v : Pt) (a x₁ x₂ : ℝ) (Cp : Pt), ‖u‖ = 1 → ‖v‖ = 1 → ⟪u, v⟫ = 0 → 0 < a → x₁ < x₂ →
    let P := parab o u v a x₁
    let Q := parab o u v a x₂
    let K := convexHull ℝ (parab o u v a '' Set.Icc x₁ x₂)
    Metric.infDist Cp (line[ℝ, P, Q] : Set Pt) =
        sSup ((fun p => Metric.infDist p (line[ℝ, P, Q] : Set Pt)) '' K) →
      area K = 4 / 3 * area (convexHull ℝ {P, Q, Cp})

/-- `conon-of-samos-mathematical-works-p1-sphere-area`, the independent statement. -/
def c42 : Prop :=
  ∀ (c n : E3) (r : ℝ), 0 < r → ‖n‖ = 1 →
    surf (Metric.sphere c r) = 4 * surf (disk c n r) ∧ ∃ X : Set Pt, area X = surf (Metric.sphere c r)

/-- `conon-of-samos-mathematical-works-p2-sphere-equal-cone`, the independent statement. -/
def c43 : Prop :=
  ∀ (V O : E3) (ρ : ℝ), V ≠ O → 0 < ρ →
    (∃ c : E3, ∃ r : ℝ, 0 < r ∧ vol (Metric.closedBall c r) = vol (coneOver V (disk O (V - O) ρ))) ∧
    (∃ c : E3, ∃ r : ℝ, 0 < r ∧ vol (Metric.closedBall c r) = vol (cylinder V O ρ))

/-- `conon-of-samos-mathematical-works-p3-cut-volume`, the independent statement. -/
def c44 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 0 < k → ∃ n : E3, ∃ s : ℝ, ‖n‖ = 1 ∧ -r < s ∧ s < r ∧
    vol (seg c r n s) = k * vol (seg c r (-n) (-s))

/-- `conon-of-samos-mathematical-works-p4-cut-surface`, the independent statement. -/
def c45 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 0 < k → ∃ n : E3, ∃ s : ℝ, ‖n‖ = 1 ∧ -r < s ∧ s < r ∧
    surf (segSurf c r n s) = k * surf (segSurf c r (-n) (-s))

/-- `conon-of-samos-mathematical-works-p5-similar-segment`, the independent statement. -/
def c46 : Prop :=
  ∀ X₁ X₂ : Set E3, IsSeg X₁ → IsSeg X₂ → ∃ X, IsSeg X ∧ Similar X₂ X ∧ vol X = vol X₁

/-- `conon-of-samos-mathematical-works-p6-similar-equal-surface`, the independent statement. -/
def c47 : Prop :=
  ∀ (c₁ n₁ c₂ n₂ : E3) (r₁ s₁ r₂ s₂ : ℝ), 0 < r₁ → ‖n₁‖ = 1 → -r₁ < s₁ → s₁ < r₁ →
    0 < r₂ → ‖n₂‖ = 1 → -r₂ < s₂ → s₂ < r₂ →
    ∃ (c n : E3) (r s : ℝ), 0 < r ∧ ‖n‖ = 1 ∧ -r < s ∧ s < r ∧
      Similar (seg c₁ r₁ n₁ s₁) (seg c r n s) ∧ surf (segSurf c r n s) = surf (segSurf c₂ r₂ n₂ s₂)

/-- `conon-of-samos-mathematical-works-p7-segment-cone-ratio`, the independent statement. -/
def c48 : Prop :=
  ∀ (c : E3) (r k : ℝ), 0 < r → 3 / 2 < k → ∃ n : E3, ∃ s : ℝ, ‖n‖ = 1 ∧ -r < s ∧ s < r ∧
    vol (seg c r n s) = k * vol (coneOver (c + r • n) (disk (c + s • n) n (Real.sqrt (r ^ 2 - s ^ 2))))

end

end OldestOpen.Listed.r3u07.Blind
