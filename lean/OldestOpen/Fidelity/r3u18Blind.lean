import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u18, independent statements (Apollonius, *Conics* I.3 – I.49)

Conventions (beyond rules R1–R18).

* Space `E3 := EuclideanSpace ℝ (Fin 3)`. A cone (I defs. 1–3) is `IsCone A O e₁ e₂ r`: apex `A`, base circle
  `circ` of centre `O`, radius `r > 0`, in the plane through `O` spanned by the orthonormal `e₁ e₂`, with `A` off
  that plane. The conic surface (def. 1, both vertical surfaces, unbounded) is `surf`: the points `A + t (Q - A)`,
  `Q` on the circle, `t` real; the surface on the base side is `nappe … 1` (`t ≥ 0`), the vertical one
  `nappe … (-1)` (`t ≤ 0`). The cone itself (def. 2) is `coneSolid` (`Q` in the base disk, `0 ≤ t ≤ 1`), its
  conic surface `lateral`. "Inside the surface" (I.2 and its corollary) is `insideSurf … s`: points `A + t (Y - A)`
  with `Y` in the open base disk and `s t > 0`. Right cone (def. 3): axis perpendicular to the base plane.
* An axial triangle is fixed by a unit direction `u` of the base plane: `B = O + r u`, `C = O - r u`; its plane is
  `axialPl A O u`. `w` is the base direction perpendicular to `u` (the direction "perpendicular to the base of the
  axial triangle" in I.6–I.13). A cutting plane is `plane P m` (`m ≠ 0` its normal); it cuts the base plane in a
  line perpendicular to `BC` exactly when `⟪m, w⟫ = 0` and `⟪m, u⟫ ≠ 0` (not parallel to the base).
  "The diameter of the section" is the common section `plane ∩ axialPl`. "Meets the side `AC` beyond the vertex or
  is parallel to it" (I.8) is: the ray from `A` through `C` does not meet the plane. "Meets both sides" (I.9, I.13):
  meets `AB` strictly between `A` and `B` and the ray `AC` beyond `A`. Subcontrary (I.5, I.9, I.13): the triangle
  `AKH` cut off has `∠AKH = ∠ABC`.
* From I.15 on, the sections are taken in the plane `Pt` by their symptoms, which I.11–I.14 give as their
  defining property (and which hold with respect to every diameter, I.49–I.51): an oblique frame `V d e` (`V` the
  vertex, `d` the unit direction of the diameter into the section, `e` the unit ordinate direction, `d, e`
  independent), a point `V + x d + y e` (`pt`) has abscissa `x` and ordinate `|y|`; latus rectum `p > 0`,
  transverse side `a > 0`. `conic V d e p a σ` is `y² = p x + σ (p/a) x²`, `x ≥ 0`: `σ = 0` parabola, `σ = 1`
  hyperbola, `σ = -1` ellipse (the circle is the case `p = a`, `d ⊥ e`, so "ellipse or circle" is `σ = -1`). The
  other end of the diameter is `endB = V - σ a d`, the centre `centre = V - σ (a/2) d`; the opposite section is
  `opp` (`x ≤ -a`, same symptom). The inside of a section is `insc` / `oppIns` (strict inequality).
  The second diameter (def. after I.16) is the line through the centre parallel to `e`, of half-length `√(pa)/2`.
* "Touches" (`Touches C I T v`): `T` on the section, and every other point of the line `T + t v` lies outside
  (neither on nor inside the section). "No other line falls between the tangent and the section"
  (`NoneBetween`): every other line through the point of contact enters the inside.
* Areas: `area` (Lebesgue measure) of the actual triangles `convexHull` and parallelograms `par`.
* I.38 addendum: the enunciation is garbled in the manuscript (Heiberg's Latin repeats "the other end"); following
  the proof (R17) the claim is `ΓZ : ZΔ = ΔΘ : ΘΓ` with, as the proof's subtractions fix them, each point measured
  to the farther and to the nearer end of the second diameter.
* I.38 corollary (converse): "`ZH·HΘ = HΓ²`" is read with signed positions on the second diameter, `Z` on the side
  of `Θ` for the ellipse and the opposite side for the hyperbola, the configuration of I.38 (R8); likewise the
  second criterion.
-/

namespace OldestOpen.Listed.r3u18.Blind

noncomputable section

open EuclideanGeometry OldestOpen.Euclid Real RealInnerProductSpace

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Cones in space (I defs. 1–3) -/

/-- A cone: apex `A`, base circle of centre `O` and radius `r` in the plane through `O` spanned by the orthonormal
`e₁, e₂`, the apex off that plane. -/
def IsCone (A O e₁ e₂ : E3) (r : ℝ) : Prop :=
  ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ 0 < r ∧ ∀ a b : ℝ, A ≠ O + a • e₁ + b • e₂

/-- The base plane. -/
def basePl (O e₁ e₂ : E3) : Set E3 := {X | ∃ a b : ℝ, X = O + a • e₁ + b • e₂}

/-- The base circle. -/
def circ (O e₁ e₂ : E3) (r : ℝ) : Set E3 := {X | X ∈ basePl O e₁ e₂ ∧ dist X O = r}

/-- The base disk. -/
def disk (O e₁ e₂ : E3) (r : ℝ) : Set E3 := {X | X ∈ basePl O e₁ e₂ ∧ dist X O ≤ r}

/-- The open base disk. -/
def openDisk (O e₁ e₂ : E3) (r : ℝ) : Set E3 := {X | X ∈ basePl O e₁ e₂ ∧ dist X O < r}

/-- The conic surface (def. 1): both vertical surfaces, produced without limit. -/
def surf (A O e₁ e₂ : E3) (r : ℝ) : Set E3 :=
  {X | ∃ Q ∈ circ O e₁ e₂ r, ∃ t : ℝ, X = A + t • (Q - A)}

/-- One of the two vertical surfaces: `s = 1` the one on the side of the base, `s = -1` the other. -/
def nappe (A O e₁ e₂ : E3) (r s : ℝ) : Set E3 :=
  {X | ∃ Q ∈ circ O e₁ e₂ r, ∃ t : ℝ, 0 ≤ s * t ∧ X = A + t • (Q - A)}

/-- The solid region within one vertical surface. -/
def solidNappe (A O e₁ e₂ : E3) (r s : ℝ) : Set E3 :=
  {X | ∃ Y ∈ disk O e₁ e₂ r, ∃ t : ℝ, 0 ≤ s * t ∧ X = A + t • (Y - A)}

/-- Points strictly inside one vertical surface (I.1 coroll., I.2). -/
def insideSurf (A O e₁ e₂ : E3) (r s : ℝ) : Set E3 :=
  {X | ∃ Y ∈ openDisk O e₁ e₂ r, ∃ t : ℝ, 0 < s * t ∧ X = A + t • (Y - A)}

/-- The cone (def. 2): the figure bounded by the circle and the conic surface between apex and circle. -/
def coneSolid (A O e₁ e₂ : E3) (r : ℝ) : Set E3 :=
  {X | ∃ Y ∈ disk O e₁ e₂ r, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = A + t • (Y - A)}

/-- The surface of the cone (between apex and base circle). -/
def lateral (A O e₁ e₂ : E3) (r : ℝ) : Set E3 :=
  {X | ∃ Q ∈ circ O e₁ e₂ r, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = A + t • (Q - A)}

/-- Right cone (def. 3): the axis is perpendicular to the base. -/
def IsRight (A O e₁ e₂ : E3) : Prop := ⟪A - O, e₁⟫ = 0 ∧ ⟪A - O, e₂⟫ = 0

/-- A unit direction of the base plane. -/
def IsBaseDir (e₁ e₂ u : E3) : Prop := ∃ a b : ℝ, u = a • e₁ + b • e₂ ∧ a ^ 2 + b ^ 2 = 1

/-- The plane through the axis containing the base direction `u` (the plane of the axial triangle). -/
def axialPl (A O u : E3) : Set E3 := {X | ∃ α β : ℝ, X = O + α • u + β • (A - O)}

/-- The plane through `P` with normal `n`. -/
def plane (P n : E3) : Set E3 := {X | ⟪X - P, n⟫ = 0}

/-- The standard data of I.7–I.13: a cone, an axial triangle (direction `u`), `w` the base direction
perpendicular to `u`, and a plane with normal `m` cutting the base plane in a line parallel to `w`. -/
def Setup (A O e₁ e₂ : E3) (r : ℝ) (u w m : E3) : Prop :=
  IsCone A O e₁ e₂ r ∧ IsBaseDir e₁ e₂ u ∧ IsBaseDir e₁ e₂ w ∧ ⟪u, w⟫ = 0 ∧ m ≠ 0 ∧ ⟪m, w⟫ = 0 ∧ ⟪m, u⟫ ≠ 0

/-! ## Sections in the plane (from I.15) -/

/-- The point with abscissa `x` and ordinate `y` in the frame `V d e`. -/
def pt (V d e : Pt) (x y : ℝ) : Pt := V + x • d + y • e

/-- An oblique frame: unit diameter and ordinate directions, not parallel. -/
def IsFrame (d e : Pt) : Prop :=
  ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ ∀ α β : ℝ, α • d + β • e = 0 → α = 0 ∧ β = 0

/-- The curve `y² = p x + k x²` with abscissa in `S`. -/
def sec (V d e : Pt) (p k : ℝ) (S : Set ℝ) : Set Pt :=
  {X | ∃ x y : ℝ, X = pt V d e x y ∧ x ∈ S ∧ y ^ 2 = p * x + k * x ^ 2}

/-- Its inside. -/
def ins (V d e : Pt) (p k : ℝ) (S : Set ℝ) : Set Pt :=
  {X | ∃ x y : ℝ, X = pt V d e x y ∧ x ∈ S ∧ y ^ 2 < p * x + k * x ^ 2}

/-- Parabola (`σ = 0`), hyperbola (`σ = 1`), ellipse or circle (`σ = -1`). -/
def conic (V d e : Pt) (p a σ : ℝ) : Set Pt := sec V d e p (σ * p / a) (Set.Ici 0)

/-- The inside of `conic`. -/
def insc (V d e : Pt) (p a σ : ℝ) : Set Pt := ins V d e p (σ * p / a) (Set.Ici 0)

/-- The parabola. -/
def parab (V d e : Pt) (p : ℝ) : Set Pt := sec V d e p 0 (Set.Ici 0)

/-- The inside of the parabola. -/
def parabIns (V d e : Pt) (p : ℝ) : Set Pt := ins V d e p 0 (Set.Ici 0)

/-- The section opposite to the hyperbola `conic V d e p a 1`. -/
def opp (V d e : Pt) (p a : ℝ) : Set Pt := sec V d e p (p / a) (Set.Iic (-a))

/-- Its inside. -/
def oppIns (V d e : Pt) (p a : ℝ) : Set Pt := ins V d e p (p / a) (Set.Iic (-a))

/-- The centre (`σ = ±1`). -/
def centre (V d : Pt) (a σ : ℝ) : Pt := V + (-(σ * a / 2)) • d

/-- The other end of the transverse side (`σ = ±1`). -/
def endB (V d : Pt) (a σ : ℝ) : Pt := V + (-(σ * a)) • d

/-- The line through `T` in direction `v` touches the section `C` (inside `I`) at `T`. -/
def Touches (C I : Set Pt) (T v : Pt) : Prop :=
  T ∈ C ∧ v ≠ 0 ∧ ∀ t : ℝ, t ≠ 0 → T + t • v ∉ C ∧ T + t • v ∉ I

/-- No other straight line falls between the line `T + t v` and the section: every other line through `T` enters
the inside. -/
def NoneBetween (I : Set Pt) (T v : Pt) : Prop :=
  ∀ w : Pt, w ≠ 0 → (∀ c : ℝ, w ≠ c • v) → ∃ t : ℝ, T + t • w ∈ I

/-- Standard data: frame, latus rectum, transverse side. -/
def Std (d e : Pt) (p a : ℝ) : Prop := IsFrame d e ∧ 0 < p ∧ 0 < a

/-- The parallelogram on `P` with sides `u`, `v`. -/
def par (P u v : Pt) : Set Pt :=
  {X | ∃ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧ X = P + s • u + t • v}

/-- A triangle (as a region). -/
def tri (P Q R : Pt) : Set Pt := convexHull ℝ {P, Q, R}

/-! ## The claims -/

/-- I.3: a cone cut by a plane through the vertex has a triangle as section. -/
def c01 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (P n : E3), IsCone A O e₁ e₂ r → n ≠ 0 → A ∈ plane P n →
    (∃ Y ∈ openDisk O e₁ e₂ r, Y ∈ plane P n) →
    ∃ B ∈ circ O e₁ e₂ r, ∃ C ∈ circ O e₁ e₂ r, B ≠ C ∧
      coneSolid A O e₁ e₂ r ∩ plane P n = convexHull ℝ {A, B, C}

/-- I.4: either vertical surface cut by a plane parallel to the base circle: the plane within the surface is a
circle with centre on the axis, and the figure cut off toward the vertex is the cone on it. -/
def c02 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r s : ℝ) (P n : E3), IsCone A O e₁ e₂ r → (s = 1 ∨ s = -1) → n ≠ 0 →
    ⟪n, e₁⟫ = 0 → ⟪n, e₂⟫ = 0 → A ∉ plane P n → (plane P n ∩ nappe A O e₁ e₂ r s).Nonempty →
    ∃ (M : E3) (ρ : ℝ), (∃ t : ℝ, M = A + t • (O - A)) ∧ 0 < ρ ∧
      plane P n ∩ solidNappe A O e₁ e₂ r s = {X | X ∈ plane P n ∧ dist X M ≤ ρ} ∧
      {X | X ∈ solidNappe A O e₁ e₂ r s ∧ 0 ≤ ⟪X - P, n⟫ * ⟪A - P, n⟫} =
        {X | ∃ Y : E3, Y ∈ plane P n ∧ dist Y M ≤ ρ ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = A + t • (Y - A)}

/-- I.5: an oblique cone, its axial plane perpendicular to the base, cut by a plane perpendicular to the axial
plane which cuts off toward the vertex a triangle similar and subcontrary to the axial one: the section is a
circle. -/
def c03 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w H K m : E3), IsCone A O e₁ e₂ r → ¬ IsRight A O e₁ e₂ →
    IsBaseDir e₁ e₂ u → IsBaseDir e₁ e₂ w → ⟪u, w⟫ = 0 → ⟪A - O, w⟫ = 0 →
    Sbtw ℝ A H (O + r • u) → Sbtw ℝ A K (O - r • u) → ∠ A K H = ∠ A (O + r • u) (O - r • u) →
    m ≠ 0 → ⟪m, w⟫ = 0 → ⟪K - H, m⟫ = 0 →
    ∃ (M : E3) (ρ : ℝ), 0 < ρ ∧ plane H m ∩ surf A O e₁ e₂ r = {X | X ∈ plane H m ∧ dist X M = ρ}

/-- I.6: from a point of the cone's surface not on a side of the axial triangle, the parallel to the base
direction perpendicular to the triangle's base meets the triangle and, produced to the other part of the surface,
is bisected by it. -/
def c04 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w X : E3), IsCone A O e₁ e₂ r → IsBaseDir e₁ e₂ u → IsBaseDir e₁ e₂ w →
    ⟪u, w⟫ = 0 → X ∈ lateral A O e₁ e₂ r → X ∉ segment ℝ A (O + r • u) → X ∉ segment ℝ A (O - r • u) →
    ∃ X' ∈ lateral A O e₁ e₂ r, X' ≠ X ∧ (∃ c : ℝ, X' - X = c • w) ∧
      midpoint ℝ X X' ∈ convexHull ℝ {A, O + r • u, O - r • u}

/-- I.7: chords of the section parallel to the base line are bisected by the common section with the axial
triangle; it is perpendicular to them in a right cone, and in an oblique cone exactly when the axial plane is
perpendicular to the base. -/
def c05 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w P m : E3), Setup A O e₁ e₂ r u w m →
    (∀ K, K ∈ plane P m ∩ surf A O e₁ e₂ r → K ∉ axialPl A O u →
      ∃ K', K' ∈ plane P m ∩ surf A O e₁ e₂ r ∧ K' ≠ K ∧ (∃ c : ℝ, K' - K = c • w) ∧
        midpoint ℝ K K' ∈ axialPl A O u) ∧
    (IsRight A O e₁ e₂ →
      ∀ z : E3, (∃ α β : ℝ, z = α • u + β • (A - O)) → ⟪z, m⟫ = 0 → ⟪z, w⟫ = 0) ∧
    (¬ IsRight A O e₁ e₂ →
      ((∀ z : E3, (∃ α β : ℝ, z = α • u + β • (A - O)) → ⟪z, m⟫ = 0 → ⟪z, w⟫ = 0) ↔ ⟪A - O, w⟫ = 0))

/-- I.7 coroll.: the common section is a diameter of the section (bisects all chords parallel to the base
line); and a diameter can bisect the parallels without meeting them at right angles. -/
def c06 : Prop :=
  (∀ (A O e₁ e₂ : E3) (r : ℝ) (u w P m : E3), Setup A O e₁ e₂ r u w m →
    ∀ K K', K ∈ plane P m ∩ surf A O e₁ e₂ r → K' ∈ plane P m ∩ surf A O e₁ e₂ r → K ≠ K' →
      (∃ c : ℝ, K' - K = c • w) → midpoint ℝ K K' ∈ axialPl A O u) ∧
  (∃ (A O e₁ e₂ : E3) (r : ℝ) (u w P m : E3), Setup A O e₁ e₂ r u w m ∧
    (plane P m ∩ lateral A O e₁ e₂ r).Nonempty ∧ A ∉ plane P m ∧
    ∃ z : E3, z ≠ 0 ∧ (∃ α β : ℝ, z = α • u + β • (A - O)) ∧ ⟪z, m⟫ = 0 ∧ ⟪z, w⟫ ≠ 0)

/-- I.8: if the diameter of the section is parallel to the side `AC` or meets it beyond the vertex, the section
grows without limit, and an ordinate cuts off from the diameter, toward the vertex, a line equal to any given
line. -/
def c07 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w m Z : E3), Setup A O e₁ e₂ r u w m →
    Sbtw ℝ A Z (O + r • u) → (∀ t : ℝ, 0 ≤ t → A + t • ((O - r • u) - A) ∉ plane Z m) →
    ¬ Bornology.IsBounded (plane Z m ∩ nappe A O e₁ e₂ r 1) ∧
    ∀ L : ℝ, 0 < L → ∃ X M : E3, X ∈ plane Z m ∩ nappe A O e₁ e₂ r 1 ∧
      M ∈ plane Z m ∩ axialPl A O u ∧ (∃ c : ℝ, X - M = c • w) ∧ dist Z M = L

/-- I.9: a plane meeting both sides of the axial triangle, neither parallel to the base nor subcontrary, does not
make a circle. -/
def c08 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w m Z : E3) (t : ℝ), Setup A O e₁ e₂ r u w m →
    Sbtw ℝ A Z (O + r • u) → 0 < t → A + t • ((O - r • u) - A) ∈ plane Z m →
    ∠ A (A + t • ((O - r • u) - A)) Z ≠ ∠ A (O + r • u) (O - r • u) →
    ¬ ∃ (M : E3) (ρ : ℝ), 0 < ρ ∧ plane Z m ∩ surf A O e₁ e₂ r = {X | X ∈ plane Z m ∧ dist X M = ρ}

/-- I.10: the line joining two points of a section falls inside it, and produced falls outside. -/
def c09 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r s : ℝ) (P m H Θ : E3), IsCone A O e₁ e₂ r → m ≠ 0 → A ∉ plane P m →
    (s = 1 ∨ s = -1) → H ∈ plane P m ∩ nappe A O e₁ e₂ r s → Θ ∈ plane P m ∩ nappe A O e₁ e₂ r s → H ≠ Θ →
    (∀ X ∈ openSegment ℝ H Θ, X ∈ insideSurf A O e₁ e₂ r s) ∧
    (∀ t : ℝ, (t < 0 ∨ 1 < t) → H + t • (Θ - H) ∉ surf A O e₁ e₂ r ∧
      H + t • (Θ - H) ∉ insideSurf A O e₁ e₂ r 1 ∧ H + t • (Θ - H) ∉ insideSurf A O e₁ e₂ r (-1))

/-- I.11 (parabola): diameter parallel to the side `AC`; the square on an ordinate equals the rectangle of its
abscissa and the line `p` with `p : ZA = BC² : BA·AC`. -/
def c10 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w m Z : E3), Setup A O e₁ e₂ r u w m →
    Sbtw ℝ A Z (O + r • u) → ⟪(O - r • u) - A, m⟫ = 0 →
    ∀ X L : E3, X ∈ plane Z m ∩ nappe A O e₁ e₂ r 1 → L ∈ plane Z m ∩ axialPl A O u →
      (∃ c : ℝ, X - L = c • w) →
      dist X L ^ 2 = dist Z A * dist (O + r • u) (O - r • u) ^ 2 /
        (dist (O + r • u) A * dist A (O - r • u)) * dist Z L

/-- I.12 (hyperbola): the diameter meets `CA` produced beyond the vertex at `E`; with `a = EZ` and
`a : p = AK² : BK·KC` (`AK` from the apex parallel to the diameter to `BC`), the square on an ordinate is
`p·x + (p/a)·x²`, `x` the abscissa. -/
def c11 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w m Z : E3) (t : ℝ), Setup A O e₁ e₂ r u w m →
    Sbtw ℝ A Z (O + r • u) → 0 < t → A + t • (A - (O - r • u)) ∈ plane Z m →
    ∀ K : E3, (∃ s : ℝ, K = (O + r • u) + s • ((O - r • u) - (O + r • u))) →
      (∃ c : ℝ, K - A = c • (Z - (A + t • (A - (O - r • u))))) →
    ∀ X L : E3, X ∈ plane Z m ∩ nappe A O e₁ e₂ r 1 → L ∈ plane Z m ∩ axialPl A O u →
      (∃ c : ℝ, X - L = c • w) →
      dist X L ^ 2 =
        dist (A + t • (A - (O - r • u))) Z * (dist (O + r • u) K * dist K (O - r • u)) / dist A K ^ 2 *
          dist Z L +
        (dist (O + r • u) K * dist K (O - r • u)) / dist A K ^ 2 * dist Z L ^ 2

/-- I.13 (ellipse): the plane meets both sides (at `Z` and `E`), neither parallel to the base nor subcontrary;
with `a = ZE` and `a : p = AK² : BK·KC`, the square on an ordinate is `p·x - (p/a)·x²`. -/
def c12 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (u w m Z : E3) (t : ℝ), Setup A O e₁ e₂ r u w m →
    Sbtw ℝ A Z (O + r • u) → 0 < t → A + t • ((O - r • u) - A) ∈ plane Z m →
    ∠ A (A + t • ((O - r • u) - A)) Z ≠ ∠ A (O + r • u) (O - r • u) →
    ∀ K : E3, (∃ s : ℝ, K = (O + r • u) + s • ((O - r • u) - (O + r • u))) →
      (∃ c : ℝ, K - A = c • (Z - (A + t • ((O - r • u) - A)))) →
    ∀ X L : E3, X ∈ plane Z m ∩ nappe A O e₁ e₂ r 1 → L ∈ plane Z m ∩ axialPl A O u →
      (∃ c : ℝ, X - L = c • w) →
      dist X L ^ 2 =
        dist Z (A + t • ((O - r • u) - A)) * (dist (O + r • u) K * dist K (O - r • u)) / dist A K ^ 2 *
          dist Z L -
        (dist (O + r • u) K * dist K (O - r • u)) / dist A K ^ 2 * dist Z L ^ 2

/-- I.14: a plane not through the vertex cutting both vertical surfaces makes a hyperbola in each, with the same
diameter, equal latera recta (ordinates parallel to the base) and the common transverse side between the
vertices. -/
def c13 : Prop :=
  ∀ (A O e₁ e₂ : E3) (r : ℝ) (P m : E3), IsCone A O e₁ e₂ r → m ≠ 0 → A ∉ plane P m →
    (plane P m ∩ nappe A O e₁ e₂ r 1).Nonempty → (plane P m ∩ nappe A O e₁ e₂ r (-1)).Nonempty →
    ∃ (V d e : E3) (p a : ℝ), ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ (∀ α β : ℝ, α • d + β • e = 0 → α = 0 ∧ β = 0) ∧
      (∃ α β : ℝ, e = α • e₁ + β • e₂) ∧ 0 < p ∧ 0 < a ∧
      plane P m ∩ nappe A O e₁ e₂ r 1 =
        {X | ∃ x y : ℝ, X = V + x • d + y • e ∧ 0 ≤ x ∧ y ^ 2 = p * x + p / a * x ^ 2} ∧
      plane P m ∩ nappe A O e₁ e₂ r (-1) =
        {X | ∃ x y : ℝ, X = (V - a • d) + x • (-d) + y • e ∧ 0 ≤ x ∧ y ^ 2 = p * x + p / a * x ^ 2}

/-- I.15: in an ellipse the ordinate `DE` through the centre is a diameter: with `b = DE` (`b² = p a`) and
`b : a = a : p'`, lines from the section parallel to the first diameter satisfy the ellipse symptom on `DE` with
latus rectum `p'`, and are bisected by `DE`. -/
def c14 : Prop :=
  ∀ (V d e : Pt) (p a b : ℝ), Std d e p a → 0 < b → b ^ 2 = p * a →
    ∀ x' y' : ℝ, pt (V + (a / 2) • d + (b / 2) • e) (-e) d x' y' ∈ conic V d e p a (-1) →
      y' ^ 2 = a ^ 2 / b * x' - a ^ 2 / b / b * x' ^ 2 ∧
      pt (V + (a / 2) • d + (b / 2) • e) (-e) d x' (-y') ∈ conic V d e p a (-1)

/-- I.16: for opposite sections the line through the midpoint of the transverse side parallel to an ordinate is
a diameter conjugate to the given one. -/
def c15 : Prop :=
  ∀ (V d e : Pt) (p a : ℝ), Std d e p a →
    (∀ X ∈ conic V d e p a 1, ∀ Y ∈ opp V d e p a, (∃ c : ℝ, Y - X = c • d) →
      ∃ t : ℝ, midpoint ℝ X Y = centre V d a 1 + t • e) ∧
    (∀ X Y, X ∈ conic V d e p a 1 ∪ opp V d e p a → Y ∈ conic V d e p a 1 ∪ opp V d e p a → X ≠ Y →
      (∃ c : ℝ, Y - X = c • e) → ∃ t : ℝ, midpoint ℝ X Y = V + t • d)

/-- I.17: the line through the vertex parallel to an ordinate falls outside the section. -/
def c16 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ), Std d e p a → (σ = 0 ∨ σ = 1 ∨ σ = -1) →
    ∀ t : ℝ, t ≠ 0 → V + t • e ∉ conic V d e p a σ ∧ V + t • e ∉ insc V d e p a σ

/-- I.18: if a line meeting a section falls outside it both ways, the parallel through an inside point meets the
section on both sides. -/
def c17 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ) (T v : Pt), Std d e p a → (σ = 0 ∨ σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) T v →
    ∀ P ∈ insc V d e p a σ, (∃ t : ℝ, 0 < t ∧ P + t • v ∈ conic V d e p a σ) ∧
      (∃ t : ℝ, t < 0 ∧ P + t • v ∈ conic V d e p a σ)

/-- I.19: a line drawn from (a point of) the diameter parallel to an ordinate meets the section. -/
def c18 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ), Std d e p a → (σ = 0 ∨ σ = 1 ∨ σ = -1) →
    ∀ x : ℝ, 0 < x → (σ = -1 → x < a) → ∃ y : ℝ, pt V d e x y ∈ conic V d e p a σ

/-- I.20: in a parabola the squares on ordinates are as the abscissas. -/
def c19 : Prop :=
  ∀ (V d e : Pt) (p : ℝ) (x₁ y₁ x₂ y₂ : ℝ), IsFrame d e → 0 < p →
    pt V d e x₁ y₁ ∈ parab V d e p → pt V d e x₂ y₂ ∈ parab V d e p →
    dist (pt V d e x₁ y₁) (V + x₁ • d) ^ 2 * dist V (V + x₂ • d) =
      dist (pt V d e x₂ y₂) (V + x₂ • d) ^ 2 * dist V (V + x₁ • d)

/-- I.21: hyperbola, ellipse, circle: (ordinate)² : (rectangle of the segments to the ends of the transverse side)
= latus rectum : transverse side; and the squares are as those rectangles. -/
def c20 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ), Std d e p a → (σ = 1 ∨ σ = -1) →
    (∀ x y : ℝ, pt V d e x y ∈ conic V d e p a σ →
      dist (pt V d e x y) (V + x • d) ^ 2 * a =
        p * (dist (V + x • d) V * dist (V + x • d) (endB V d a σ))) ∧
    (∀ x₁ y₁ x₂ y₂ : ℝ, pt V d e x₁ y₁ ∈ conic V d e p a σ → pt V d e x₂ y₂ ∈ conic V d e p a σ →
      dist (pt V d e x₁ y₁) (V + x₁ • d) ^ 2 *
          (dist (V + x₂ • d) V * dist (V + x₂ • d) (endB V d a σ)) =
        dist (pt V d e x₂ y₂) (V + x₂ • d) ^ 2 *
          (dist (V + x₁ • d) V * dist (V + x₁ • d) (endB V d a σ)))

/-- I.22: a line cutting a parabola or hyperbola in two points and not meeting the diameter within the section
meets it, produced, outside the section. -/
def c21 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ) (X₁ X₂ : Pt), Std d e p a → (σ = 0 ∨ σ = 1) →
    X₁ ∈ conic V d e p a σ → X₂ ∈ conic V d e p a σ → X₁ ≠ X₂ →
    (∀ x t : ℝ, 0 ≤ x → V + x • d ≠ X₁ + t • (X₂ - X₁)) →
    ∃ x t : ℝ, x < 0 ∧ V + x • d = X₁ + t • (X₂ - X₁)

/-- I.23: a line cutting an ellipse between the two (conjugate) diameters meets each, produced, outside the
section. -/
def c22 : Prop :=
  ∀ (V d e : Pt) (p a x₁ y₁ x₂ y₂ : ℝ), Std d e p a →
    pt V d e x₁ y₁ ∈ conic V d e p a (-1) → pt V d e x₂ y₂ ∈ conic V d e p a (-1) →
    pt V d e x₁ y₁ ≠ pt V d e x₂ y₂ → 0 < (x₁ - a / 2) * (x₂ - a / 2) → 0 < y₁ * y₂ →
    (∃ x t : ℝ, V + x • d = pt V d e x₁ y₁ + t • (pt V d e x₂ y₂ - pt V d e x₁ y₁) ∧
      V + x • d ∉ conic V d e p a (-1) ∧ V + x • d ∉ insc V d e p a (-1)) ∧
    (∃ y t : ℝ, centre V d a (-1) + y • e = pt V d e x₁ y₁ + t • (pt V d e x₂ y₂ - pt V d e x₁ y₁) ∧
      centre V d a (-1) + y • e ∉ conic V d e p a (-1) ∧ centre V d a (-1) + y • e ∉ insc V d e p a (-1))

/-- I.24: a line meeting a parabola or hyperbola in one point and falling outside both ways meets the
diameter. -/
def c23 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ) (T v : Pt), Std d e p a → (σ = 0 ∨ σ = 1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) T v → ∃ x t : ℝ, V + x • d = T + t • v

/-- I.25: a line meeting an ellipse between the two diameters and falling outside both ways meets both
diameters. -/
def c24 : Prop :=
  ∀ (V d e : Pt) (p a x₀ y₀ : ℝ) (v : Pt), Std d e p a → x₀ ≠ a / 2 → y₀ ≠ 0 →
    Touches (conic V d e p a (-1)) (insc V d e p a (-1)) (pt V d e x₀ y₀) v →
    (∃ x t : ℝ, V + x • d = pt V d e x₀ y₀ + t • v) ∧
    (∃ y t : ℝ, centre V d a (-1) + y • e = pt V d e x₀ y₀ + t • v)

/-- I.26: in a parabola or hyperbola a line parallel to the diameter meets the section in one point only. -/
def c25 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ) (P : Pt), Std d e p a → (σ = 0 ∨ σ = 1) →
    ∃! t : ℝ, P + t • d ∈ conic V d e p a σ

/-- I.27: a line cutting the diameter of a parabola meets the section, produced, on both sides. -/
def c26 : Prop :=
  ∀ (V d e : Pt) (p x₀ : ℝ) (v : Pt), IsFrame d e → 0 < p → 0 < x₀ → (∀ c : ℝ, v ≠ c • d) →
    (∃ t : ℝ, 0 < t ∧ V + x₀ • d + t • v ∈ parab V d e p) ∧
    (∃ t : ℝ, t < 0 ∧ V + x₀ • d + t • v ∈ parab V d e p)

/-- I.28: a line touching one of the opposite sections; the parallel through a point inside the other meets that
section on both sides. -/
def c27 : Prop :=
  ∀ (V d e : Pt) (p a : ℝ) (T v : Pt), Std d e p a →
    Touches (conic V d e p a 1) (insc V d e p a 1) T v →
    ∀ P ∈ oppIns V d e p a, (∃ t : ℝ, 0 < t ∧ P + t • v ∈ opp V d e p a) ∧
      (∃ t : ℝ, t < 0 ∧ P + t • v ∈ opp V d e p a)

/-- I.29: in opposite sections a line through the centre meeting one section, produced, cuts the other. -/
def c28 : Prop :=
  ∀ (V d e : Pt) (p a : ℝ), Std d e p a →
    ∀ X ∈ conic V d e p a 1, ∃ t : ℝ, centre V d a 1 + t • (X - centre V d a 1) ∈ opp V d e p a

/-- I.30: in an ellipse or opposite sections a line through the centre meeting the section on both sides is
bisected at the centre. -/
def c29 : Prop :=
  ∀ (V d e : Pt) (p a : ℝ), Std d e p a →
    (∀ X Y, X ∈ conic V d e p a (-1) → Y ∈ conic V d e p a (-1) →
      centre V d a (-1) ∈ openSegment ℝ X Y → dist (centre V d a (-1)) X = dist (centre V d a (-1)) Y) ∧
    (∀ X Y, X ∈ conic V d e p a 1 ∪ opp V d e p a → Y ∈ conic V d e p a 1 ∪ opp V d e p a →
      centre V d a 1 ∈ openSegment ℝ X Y → dist (centre V d a 1) X = dist (centre V d a 1) Y)

/-- I.31: in a hyperbola, from a point of the transverse side cutting off from the vertex not less than half the
transverse side, a line to the section falls, produced, inside the section beyond it. -/
def c30 : Prop :=
  ∀ (V d e : Pt) (p a g : ℝ), Std d e p a → a / 2 ≤ g → g ≤ a →
    ∀ X ∈ conic V d e p a 1, ∀ t : ℝ, 1 < t →
      (V + (-g) • d) + t • (X - (V + (-g) • d)) ∈ insc V d e p a 1

/-- I.32: the line through the vertex parallel to an ordinate touches the section, and no other line falls between
it and the section. -/
def c31 : Prop :=
  ∀ (V d e : Pt) (p a σ : ℝ), Std d e p a → (σ = 0 ∨ σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) V e ∧ NoneBetween (insc V d e p a σ) V e

/-- I.33: in a parabola, laying off beyond the vertex a line equal to the abscissa, the line from its end to the
point touches the section. -/
def c32 : Prop :=
  ∀ (V d e : Pt) (p x₀ y₀ : ℝ), IsFrame d e → 0 < p → pt V d e x₀ y₀ ∈ parab V d e p → 0 < x₀ →
    Touches (parab V d e p) (parabIns V d e p) (pt V d e x₀ y₀) (pt V d e x₀ y₀ - (V + (-x₀) • d))

/-- I.34: hyperbola, ellipse, circle: if `E` on the line of the transverse side `AB` makes `BE : EA = BΔ : ΔA`
(`Δ` the foot of the ordinate, `E ≠ Δ`), the line from `E` to the point touches. -/
def c33 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ s : ℝ), Std d e p a → (σ = 1 ∨ σ = -1) →
    pt V d e x₀ y₀ ∈ conic V d e p a σ → y₀ ≠ 0 → V + s • d ≠ V + x₀ • d →
    dist (endB V d a σ) (V + s • d) * dist (V + x₀ • d) V =
      dist (endB V d a σ) (V + x₀ • d) * dist (V + s • d) V →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) ((V + s • d) - pt V d e x₀ y₀)

/-- I.35: a tangent of a parabola meeting the diameter outside the section: the abscissa of the point of contact
equals the segment between the vertex and the tangent; no line falls between tangent and section. -/
def c34 : Prop :=
  ∀ (V d e : Pt) (p x₀ y₀ s t : ℝ) (v : Pt), IsFrame d e → 0 < p →
    Touches (parab V d e p) (parabIns V d e p) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v → V + s • d ∉ parab V d e p → V + s • d ∉ parabIns V d e p →
    dist V (V + x₀ • d) = dist V (V + s • d) ∧ NoneBetween (parabIns V d e p) (pt V d e x₀ y₀) v

/-- I.36: a tangent of a hyperbola, ellipse or circle meeting the transverse side at `Δ`, ordinate foot `E`:
`BΔ : ΔA = BE : EA`; no line falls between tangent and section. -/
def c35 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ s t : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v →
    dist (endB V d a σ) (V + s • d) * dist (V + x₀ • d) V =
        dist (endB V d a σ) (V + x₀ • d) * dist (V + s • d) V ∧
      NoneBetween (insc V d e p a σ) (pt V d e x₀ y₀) v

/-- I.37: tangent meeting the diameter at `Δ`, ordinate foot `E`, centre `Z`: `ZE·ZΔ = (a/2)²` and
`ΔE·EZ : ΓE² = a : p`. -/
def c36 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ s t : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v →
    dist (centre V d a σ) (V + x₀ • d) * dist (centre V d a σ) (V + s • d) = (a / 2) ^ 2 ∧
    dist (V + s • d) (V + x₀ • d) * dist (V + x₀ • d) (centre V d a σ) * p =
      a * dist (pt V d e x₀ y₀) (V + x₀ • d) ^ 2

/-- I.38: tangent meeting the second diameter at `Z`, `Θ` the foot of the parallel to the first diameter, `H` the
centre: `ZH·HΘ = (√(pa)/2)²` and `HΘ·ΘZ : ΘE² = p : a`. -/
def c37 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ z t : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    centre V d a σ + z • e = pt V d e x₀ y₀ + t • v →
    dist (centre V d a σ + z • e) (centre V d a σ) * dist (centre V d a σ) (centre V d a σ + y₀ • e) =
      p * a / 4 ∧
    dist (centre V d a σ) (centre V d a σ + y₀ • e) *
        dist (centre V d a σ + y₀ • e) (centre V d a σ + z • e) * a =
      p * dist (centre V d a σ + y₀ • e) (pt V d e x₀ y₀) ^ 2

/-- I.38 addendum: with the same data, `Z` and `Θ` divide the second diameter (half-length `b/2`, `b² = pa`)
in the same ratio, each measured to the farther and to the nearer end. -/
def c38 : Prop :=
  ∀ (V d e : Pt) (p a σ b x₀ y₀ z t : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) → 0 < b →
    b ^ 2 = p * a →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    centre V d a σ + z • e = pt V d e x₀ y₀ + t • v →
    (dist (centre V d a σ) (centre V d a σ + z • e) + b / 2) *
        |dist (centre V d a σ) (centre V d a σ + y₀ • e) - b / 2| =
      (dist (centre V d a σ) (centre V d a σ + y₀ • e) + b / 2) *
        |dist (centre V d a σ) (centre V d a σ + z • e) - b / 2|

/-- I.38 coroll. (converse): `EZ` touches if `ZH·HΘ = HΓ²`, or if `ZΘ·ΘH : ΘE² = p : a` (signed positions on the
second diameter, as in I.38). -/
def c39 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ z : ℝ), Std d e p a → (σ = 1 ∨ σ = -1) →
    pt V d e x₀ y₀ ∈ conic V d e p a σ → centre V d a σ + z • e ≠ pt V d e x₀ y₀ →
    (z * y₀ = -σ * (p * a / 4) →
      Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀)
        (centre V d a σ + z • e - pt V d e x₀ y₀)) ∧
    (σ * (y₀ * (y₀ - z)) * a = p * dist (centre V d a σ + y₀ • e) (pt V d e x₀ y₀) ^ 2 →
      Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀)
        (centre V d a σ + z • e - pt V d e x₀ y₀))

/-- I.39: with tangent meeting the diameter at `Δ`, ordinate `ΓE`, centre `Z`: `ΓE` has to either of `ZE`, `EΔ`
the ratio compounded of the other to `ΓE` and `p : a`. -/
def c40 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ s t : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v →
    dist (pt V d e x₀ y₀) (V + x₀ • d) / dist (centre V d a σ) (V + x₀ • d) =
        dist (V + x₀ • d) (V + s • d) / dist (pt V d e x₀ y₀) (V + x₀ • d) * (p / a) ∧
    dist (pt V d e x₀ y₀) (V + x₀ • d) / dist (V + x₀ • d) (V + s • d) =
        dist (centre V d a σ) (V + x₀ • d) / dist (pt V d e x₀ y₀) (V + x₀ • d) * (p / a)

/-- I.40: with tangent meeting the second diameter at `Z` and `EΘ` parallel to the first diameter: `EΘ` has to
either of `HΘ`, `ΘZ` the ratio compounded of `a : p` and the other to `EΘ`. -/
def c41 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ z t : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    centre V d a σ + z • e = pt V d e x₀ y₀ + t • v →
    dist (pt V d e x₀ y₀) (centre V d a σ + y₀ • e) / dist (centre V d a σ) (centre V d a σ + y₀ • e) =
        a / p * (dist (centre V d a σ + y₀ • e) (centre V d a σ + z • e) /
          dist (pt V d e x₀ y₀) (centre V d a σ + y₀ • e)) ∧
    dist (pt V d e x₀ y₀) (centre V d a σ + y₀ • e) /
        dist (centre V d a σ + y₀ • e) (centre V d a σ + z • e) =
      a / p * (dist (centre V d a σ) (centre V d a σ + y₀ • e) /
          dist (pt V d e x₀ y₀) (centre V d a σ + y₀ • e))

/-- I.41: equiangular parallelograms on the ordinate and on the radius, with
`ordinate : other side = (radius : its other side)·(p : a)`; the figure on the centre-to-foot line similar to the
radius figure exceeds the ordinate figure by the radius figure (hyperbola), or with it equals the radius figure
(ellipse, circle). -/
def c42 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ : ℝ) (P₁ u₁ v₁ P₂ u₂ v₂ P₃ u₃ v₃ : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    pt V d e x₀ y₀ ∈ conic V d e p a σ →
    ‖u₁‖ = dist (pt V d e x₀ y₀) (V + x₀ • d) → ‖u₂‖ = a / 2 →
    ‖u₃‖ = dist (centre V d a σ) (V + x₀ • d) → v₁ ≠ 0 → v₂ ≠ 0 → v₃ ≠ 0 →
    0 < InnerProductGeometry.angle u₂ v₂ → InnerProductGeometry.angle u₂ v₂ < π →
    InnerProductGeometry.angle u₁ v₁ = InnerProductGeometry.angle u₂ v₂ →
    InnerProductGeometry.angle u₃ v₃ = InnerProductGeometry.angle u₂ v₂ →
    ‖u₁‖ / ‖v₁‖ = ‖u₂‖ / ‖v₂‖ * (p / a) → ‖u₃‖ / ‖v₃‖ = ‖u₂‖ / ‖v₂‖ →
    (σ = 1 → area (par P₃ u₃ v₃) = area (par P₁ u₁ v₁) + area (par P₂ u₂ v₂)) ∧
    (σ = -1 → area (par P₃ u₃ v₃) + area (par P₁ u₁ v₁) = area (par P₂ u₂ v₂))

/-- I.42: parabola: the triangle cut off by lines from a point of the section parallel to the tangent and to the
ordinate of contact equals the parallelogram contained by that ordinate and the abscissa of the point. -/
def c43 : Prop :=
  ∀ (V d e : Pt) (p x₀ y₀ x₁ y₁ s t θ c : ℝ) (v : Pt), IsFrame d e → 0 < p →
    Touches (parab V d e p) (parabIns V d e p) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v → pt V d e x₁ y₁ ∈ parab V d e p →
    pt V d e x₁ y₁ - (V + θ • d) = c • v →
    area (tri (V + θ • d) (pt V d e x₁ y₁) (V + x₁ • d)) = area (par V (x₁ • d) (y₀ • e))

/-- I.43: hyperbola, ellipse, circle: the triangle formed by lines from a point of the section parallel to the
tangent and to the ordinate is less than the triangle cut off at the centre by the triangle on the radius similar
to it (hyperbola), or with it equals that triangle (ellipse, circle). -/
def c44 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ s t x₁ y₁ θ c ℓ μ m μ' : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v →
    V + ℓ • e = centre V d a σ + μ • (pt V d e x₀ y₀ - centre V d a σ) →
    pt V d e x₁ y₁ ∈ conic V d e p a σ →
    pt V d e x₁ y₁ - (V + θ • d) = c • v →
    (V + x₁ • d) + m • e = centre V d a σ + μ' • (pt V d e x₀ y₀ - centre V d a σ) →
    (σ = 1 → area (tri (pt V d e x₁ y₁) (V + x₁ • d) (V + θ • d)) +
        area (tri (centre V d a σ) V (V + ℓ • e)) =
      area (tri (V + x₁ • d) ((V + x₁ • d) + m • e) (centre V d a σ))) ∧
    (σ = -1 → area (tri (pt V d e x₁ y₁) (V + x₁ • d) (V + θ • d)) +
        area (tri (V + x₁ • d) ((V + x₁ • d) + m • e) (centre V d a σ)) =
      area (tri (centre V d a σ) V (V + ℓ • e)))

/-- I.44: opposite sections: tangent to one; the triangle formed in the other by lines from a point parallel to
the tangent and to the ordinate is less than the triangle cut off at the centre by the similar triangle on the
radius at the other vertex. -/
def c45 : Prop :=
  ∀ (V d e : Pt) (p a x₀ y₀ s t x₁ y₁ κ c ℓ μ m μ' : ℝ) (v : Pt), Std d e p a →
    Touches (conic V d e p a 1) (insc V d e p a 1) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v →
    endB V d a 1 + ℓ • e = centre V d a 1 + μ • (pt V d e x₀ y₀ - centre V d a 1) →
    pt V d e x₁ y₁ ∈ opp V d e p a →
    pt V d e x₁ y₁ - (V + κ • d) = c • v →
    (V + x₁ • d) + m • e = centre V d a 1 + μ' • (pt V d e x₀ y₀ - centre V d a 1) →
    area (tri (V + x₁ • d) (V + κ • d) (pt V d e x₁ y₁)) +
        area (tri (centre V d a 1) (endB V d a 1) (endB V d a 1 + ℓ • e)) =
      area (tri (centre V d a 1) ((V + x₁ • d) + m • e) (V + x₁ • d))

/-- I.45: tangent meeting the second diameter at `D`; from a point of the section lines to the second diameter
parallel to the tangent and to the first diameter: the triangle formed exceeds the triangle cut off at the centre
(by the line through centre and contact) by the triangle on the tangent with vertex the centre (hyperbola), or
with it equals that triangle (ellipse, circle). -/
def c46 : Prop :=
  ∀ (V d e : Pt) (p a σ x₀ y₀ z t x₁ y₁ ε c μ h : ℝ) (v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) (pt V d e x₀ y₀) v →
    centre V d a σ + z • e = pt V d e x₀ y₀ + t • v →
    pt V d e x₁ y₁ ∈ conic V d e p a σ →
    pt V d e x₁ y₁ - (centre V d a σ + ε • e) = c • v →
    centre V d a σ + μ • (pt V d e x₀ y₀ - centre V d a σ) = (centre V d a σ + y₁ • e) + h • d →
    (σ = 1 → area (tri (pt V d e x₁ y₁) (centre V d a σ + ε • e) (centre V d a σ + y₁ • e)) =
        area (tri ((centre V d a σ + y₁ • e) + h • d) (centre V d a σ + y₁ • e) (centre V d a σ)) +
        area (tri (pt V d e x₀ y₀) (centre V d a σ + z • e) (centre V d a σ))) ∧
    (σ = -1 → area (tri (pt V d e x₁ y₁) (centre V d a σ + ε • e) (centre V d a σ + y₁ • e)) +
        area (tri ((centre V d a σ + y₁ • e) + h • d) (centre V d a σ + y₁ • e) (centre V d a σ)) =
        area (tri (pt V d e x₀ y₀) (centre V d a σ + z • e) (centre V d a σ)))

/-- I.46: in a parabola the line through the point of contact parallel to the diameter bisects the chords
parallel to the tangent. -/
def c47 : Prop :=
  ∀ (V d e : Pt) (p s t : ℝ) (T v : Pt), IsFrame d e → 0 < p →
    Touches (parab V d e p) (parabIns V d e p) T v → V + s • d = T + t • v →
    ∀ X Y, X ∈ parab V d e p → Y ∈ parab V d e p → X ≠ Y → (∃ c : ℝ, Y - X = c • v) →
      ∃ u : ℝ, midpoint ℝ X Y = T + u • d

/-- I.47: hyperbola, ellipse, circle: the line through the point of contact and the centre bisects the chords
parallel to the tangent. -/
def c48 : Prop :=
  ∀ (V d e : Pt) (p a σ s t : ℝ) (T v : Pt), Std d e p a → (σ = 1 ∨ σ = -1) →
    Touches (conic V d e p a σ) (insc V d e p a σ) T v → V + s • d = T + t • v →
    ∀ X Y, X ∈ conic V d e p a σ → Y ∈ conic V d e p a σ → X ≠ Y → (∃ c : ℝ, Y - X = c • v) →
      ∃ u : ℝ, midpoint ℝ X Y = centre V d a σ + u • (T - centre V d a σ)

/-- I.48: opposite sections: the line through the point of contact (on one) and the centre bisects the chords of
the other parallel to the tangent. -/
def c49 : Prop :=
  ∀ (V d e : Pt) (p a s t : ℝ) (T v : Pt), Std d e p a →
    Touches (conic V d e p a 1) (insc V d e p a 1) T v → V + s • d = T + t • v →
    ∀ X Y, X ∈ opp V d e p a → Y ∈ opp V d e p a → X ≠ Y → (∃ c : ℝ, Y - X = c • v) →
      ∃ u : ℝ, midpoint ℝ X Y = centre V d a 1 + u • (T - centre V d a 1)

/-- I.49: parabola referred to the diameter through the point of contact `T`: with `E`, `H` where the line
through the vertex parallel to the ordinate meets the tangent and the new diameter, and
`ET : TH = p' : 2·TΔ` (`Δ` where the tangent meets the diameter), lines from the section parallel to the tangent
to the new diameter have square `p'·` (segment cut off to `T`). -/
def c50 : Prop :=
  ∀ (V d e : Pt) (p x₀ y₀ s t ε t' : ℝ) (v : Pt), IsFrame d e → 0 < p → y₀ ≠ 0 →
    Touches (parab V d e p) (parabIns V d e p) (pt V d e x₀ y₀) v →
    V + s • d = pt V d e x₀ y₀ + t • v → V + ε • e = pt V d e x₀ y₀ + t' • v →
    ∀ X L : Pt, X ∈ parab V d e p → (∃ u : ℝ, L = pt V d e x₀ y₀ + u • d) → (∃ c : ℝ, X - L = c • v) →
      dist X L ^ 2 =
        2 * dist (pt V d e x₀ y₀) (V + s • d) * dist (V + ε • e) (pt V d e x₀ y₀) /
            dist (pt V d e x₀ y₀) (V + y₀ • e) * dist (pt V d e x₀ y₀) L

end

end OldestOpen.Listed.r3u18.Blind
