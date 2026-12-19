import Mathlib
import OldestOpen.Euclid.Basic

/-!
Blind statements for unit r3u25 (statements only, no proofs).

Conventions:
* Celestial sphere: unit sphere in ℝ³, the pole on the third axis. The sphere turns about its
  axis from east to west: a point `x` of the sphere is at time `t` at
  `(x₀ cos t + x₁ sin t, -x₀ sin t + x₁ cos t, x₂)`. The observer's zenith is `(cos φ, 0, sin φ)`
  (latitude `φ`). A point is above the horizon when its height (inner product with the zenith)
  is positive; it rises (sets) at `t` when its height is `0` and increasing (decreasing).
  The ecliptic point of longitude `λ` (from the spring equinox, in the order of the signs) is
  `(cos λ, sin λ cos ε, sin λ sin ε)`, `ε` the obliquity. The `k`-th sign is longitudes
  `[kπ/6, (k+1)π/6]`. We assume `0 ≤ φ`, `0 < ε`, `φ + ε < π/2` (every ecliptic point rises and
  sets each turn). The sun's point is held fixed through one day or night (its own motion
  ignored, the natural reading, R8). The rising time of an arc is the time from the rising of
  its first point to the rising of its last, taken in `[0, 2π)`.
* c05: the tropics are the parallel circles 24° from the equator (Hipparchus's obliquity); a
  parallel circle at angular distance `ε` from the equator of a sphere of radius `R` has radius
  `R cos ε`.
* Regular solids (cube, icosahedron, dodecahedron) are the images under a similarity of ℝ³ of
  the standard coordinate models (Euclid XIII.15-17 constructions), not formalized from the
  Book XI definitions. Inscribed in a sphere: every vertex on it. A face is the set of vertices
  on a supporting plane, with at least three vertices. The side is the least distance between
  distinct vertices. Surface: 2-dimensional Hausdorff measure of the boundary of the convex
  hull; solid: Lebesgue measure of the convex hull.
* A regular `n`-gon inscribed in a circle (centre `O`, radius `r`): `n` distinct points on the
  circle with consecutive central angles `2π/n`.
* Extreme and mean ratio (Elements VI def. 3): `w = g + l`, `w : g = g : l`.
* c32, c34: the compound propositions (affirmative) formed from ten simple ones are read as the
  bracketings of ten symbols (Hough 1994, Stanley 1997, the little Schröder number), i.e. the
  laminar families of intervals of length ≥ 2 of `[0,10)` that contain `[0,10)`.
* c43: the cities are rectangles (an existential claim, witnessed by rectangles).
* c44: the plane is ℝ×ℝ, the ground of a hill a height function `f`; a house on footprint `F`
  with height `h` is the vertical solid `{(p,z) | p ∈ F, f p ≤ z ≤ f p + h}`.
-/

namespace OldestOpen.Listed.r3u25.Blind

open OldestOpen.Euclid EuclideanGeometry Real

/-! ### Celestial sphere model -/

/-- Height above the horizon (latitude `φ`) at time `t` of the sphere point `x`. -/
noncomputable def height (φ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  cos φ * (x 0 * cos t + x 1 * sin t) + sin φ * x 2

/-- Ecliptic point of longitude `λ`, obliquity `ε`. -/
noncomputable def ecl (ε l : ℝ) : Fin 3 → ℝ := ![cos l, sin l * cos ε, sin l * sin ε]

def Rises (φ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Prop :=
  height φ x t = 0 ∧ 0 < deriv (height φ x) t

def Sets (φ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Prop :=
  height φ x t = 0 ∧ deriv (height φ x) t < 0

def Sky (φ ε : ℝ) : Prop := 0 ≤ φ ∧ 0 < ε ∧ φ + ε < π / 2

/-- The ecliptic arc from longitude `a` to `b` rises in time `T`. -/
def RiseTime (φ ε a b T : ℝ) : Prop :=
  0 ≤ T ∧ T < 2 * π ∧ ∃ t, Rises φ (ecl ε a) t ∧ Rises φ (ecl ε b) (t + T)

/-- The ecliptic arc from longitude `a` to `b` sets in time `T`. -/
def SetTime (φ ε a b T : ℝ) : Prop :=
  0 ≤ T ∧ T < 2 * π ∧ ∃ t, Sets φ (ecl ε a) t ∧ Sets φ (ecl ε b) (t + T)

/-- A night: the sun (longitude `s`) sets at `t₁` and next rises at `t₂`. -/
def Night (φ ε s t₁ t₂ : ℝ) : Prop :=
  t₁ < t₂ ∧ Sets φ (ecl ε s) t₁ ∧ Rises φ (ecl ε s) t₂ ∧
    ∀ t ∈ Set.Ioo t₁ t₂, height φ (ecl ε s) t ≠ 0

/-- A day: the sun rises at `t₁` and next sets at `t₂`. -/
def Day (φ ε s t₁ t₂ : ℝ) : Prop :=
  t₁ < t₂ ∧ Rises φ (ecl ε s) t₁ ∧ Sets φ (ecl ε s) t₂ ∧
    ∀ t ∈ Set.Ioo t₁ t₂, height φ (ecl ε s) t ≠ 0

/-- Longitudes (in `[0, 2π)`) of ecliptic points rising during `(t₁, t₂]`. -/
def RisenIn (φ ε t₁ t₂ : ℝ) : Set ℝ :=
  {μ ∈ Set.Ico 0 (2 * π) | ∃ t ∈ Set.Ioc t₁ t₂, Rises φ (ecl ε μ) t}

def SetIn (φ ε t₁ t₂ : ℝ) : Set ℝ :=
  {μ ∈ Set.Ico 0 (2 * π) | ∃ t ∈ Set.Ioc t₁ t₂, Sets φ (ecl ε μ) t}

/-! ### Plane polygons -/

/-- A regular `n`-gon inscribed in the circle with centre `O` and radius `r`. -/
def RegIn (n : ℕ) (O : Pt) (r : ℝ) (P : Fin n → Pt) : Prop :=
  0 < r ∧ Function.Injective P ∧ (∀ i, dist (P i) O = r) ∧
    ∀ i, ∠ (P i) O (P (finRotate n i)) = 2 * π / n

/-! ### Solids -/

abbrev V3 := EuclideanSpace ℝ (Fin 3)

noncomputable def mk3 (a b c : ℝ) : V3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

noncomputable def gr : ℝ := (1 + √5) / 2

def cubeStd : Set V3 :=
  {v | ∃ a b c : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧ v = mk3 a b c}

def icosaStd : Set V3 :=
  {v | ∃ b c : ℝ, (b = 1 ∨ b = -1) ∧ (c = gr ∨ c = -gr) ∧
    (v = mk3 0 b c ∨ v = mk3 b c 0 ∨ v = mk3 c 0 b)}

def dodecaStd : Set V3 :=
  cubeStd ∪ {v | ∃ b c : ℝ, (b = 1 / gr ∨ b = -1 / gr) ∧ (c = gr ∨ c = -gr) ∧
    (v = mk3 0 b c ∨ v = mk3 b c 0 ∨ v = mk3 c 0 b)}

def IsSim (f : V3 → V3) : Prop := ∃ k : ℝ, 0 < k ∧ ∀ x y, dist (f x) (f y) = k * dist x y

/-- `V` is the vertex set of a solid similar to the standard model `S`. -/
def Copy (S V : Set V3) : Prop := ∃ f, IsSim f ∧ V = f '' S

/-- ... inscribed in the sphere with centre `c` and radius `R`. -/
def InSphere (S : Set V3) (c : V3) (R : ℝ) (V : Set V3) : Prop :=
  0 < R ∧ Copy S V ∧ ∀ v ∈ V, dist v c = R

def Face (V F : Set V3) : Prop :=
  F ⊆ V ∧ 3 ≤ F.ncard ∧ ∃ n : V3, n ≠ 0 ∧ ∃ b : ℝ,
    (∀ v ∈ V, ∑ i, n i * v i ≤ b) ∧ F = {v ∈ V | ∑ i, n i * v i = b}

/-- `(q, ρ)` is the circle about the face `F`. -/
def FaceCircle (F : Set V3) (q : V3) (ρ : ℝ) : Prop :=
  q ∈ affineSpan ℝ F ∧ ∀ v ∈ F, dist v q = ρ

def Side (V : Set V3) (s : ℝ) : Prop :=
  (∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ dist a b = s) ∧ ∀ a ∈ V, ∀ b ∈ V, a ≠ b → s ≤ dist a b

noncomputable def surface (V : Set V3) : ℝ :=
  (MeasureTheory.Measure.hausdorffMeasure 2 (frontier (convexHull ℝ V))).toReal

noncomputable def vol (V : Set V3) : ℝ := (MeasureTheory.volume (convexHull ℝ V)).toReal

def EMR (w g l : ℝ) : Prop := 0 < g ∧ 0 < l ∧ w = g + l ∧ w / g = g / l

/-! ### Records -/

/-- Hipparchus I.9.12: a straight line equal to the radius measures the greatest circle six
times (a chord equal to the radius cuts off a sixth). -/
def c03 : Prop :=
  ∀ (O A B : Pt) (r : ℝ), 0 < r → dist A O = r → dist B O = r → dist A B = r →
    ∠ A O B = 2 * π / 6

/-- Each day and each night a semicircle of the zodiac rises and one sets. -/
def c04 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ s t₁ t₂, (Night φ ε s t₁ t₂ ∨ Day φ ε s t₁ t₂) →
    MeasureTheory.volume (RisenIn φ ε t₁ t₂) = ENNReal.ofReal π ∧
    MeasureTheory.volume (SetIn φ ε t₁ t₂) = ENNReal.ofReal π

/-- The tropics fall short of the equator and zodiac by less than an eleventh. -/
def c05 : Prop :=
  ∀ R : ℝ, 0 < R →
    2 * π * R * cos (24 * π / 180) < 2 * π * R ∧
    2 * π * R - 2 * π * R * cos (24 * π / 180) < 2 * π * R / 11

/-- The twelve signs rise in unequal times. -/
def c06 : Prop :=
  ∀ φ ε, Sky φ ε → ∃ i j : Fin 12, ∃ T₁ T₂ : ℝ,
    RiseTime φ ε (i * π / 6) ((i + 1) * π / 6) T₁ ∧
    RiseTime φ ε (j * π / 6) ((j + 1) * π / 6) T₂ ∧ T₁ ≠ T₂

/-- Signs rise in unequal times (mathematical clause). -/
def c30 : Prop := c06

/-- Hypsicles I: `2k` terms `a, a-d, …` (from the greatest): first half exceeds the rest by
`k² d`. -/
def c07 : Prop :=
  ∀ (k : ℕ) (a d : ℝ), 1 ≤ k → 0 < d → 0 < a - (2 * k - 1) * d →
    (∑ i ∈ Finset.range k, (a - i * d)) - (∑ i ∈ Finset.Ico k (2 * k), (a - i * d)) =
      (k : ℝ) ^ 2 * d

/-- Hypsicles II: an odd number of terms: the sum is the middle term times their number. -/
def c08 : Prop :=
  ∀ (k : ℕ) (a d : ℝ), 1 ≤ k → 0 < d → 0 < a - 2 * k * d →
    ∑ i ∈ Finset.range (2 * k + 1), (a - i * d) = (2 * k + 1 : ℝ) * (a - k * d)

/-- Hypsicles III: an even number of terms: the sum is any conjugate pair times half their
number. -/
def c09 : Prop :=
  ∀ (k : ℕ) (a d : ℝ), 1 ≤ k → 0 < d → 0 < a - (2 * k - 1) * d → ∀ j : ℕ, j < 2 * k →
    ∑ i ∈ Finset.range (2 * k), (a - i * d) =
      (k : ℝ) * ((a - j * d) + (a - (2 * k - 1 - j : ℕ) * d))

/-- Quadrants equally distant from an equinoctial point rise in equal times. -/
def c10 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ e : ℝ, (e = 0 ∨ e = π) → ∀ T : ℝ,
    RiseTime φ ε (e - π / 2) e T ↔ RiseTime φ ε e (e + π / 2) T

/-- The rising time of each sign equals the setting time of the opposite sign. -/
def c12 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ (k : Fin 12) (T : ℝ),
    RiseTime φ ε (k * π / 6) ((k + 1) * π / 6) T ↔
      SetTime φ ε (k * π / 6 + π) ((k + 1) * π / 6 + π) T

/-- XIV.1: perpendicular to the pentagon side = half of hexagon side plus decagon side. -/
def c13 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt) (Q : Fin 6 → Pt) (D : Fin 10 → Pt),
    RegIn 5 O r P → RegIn 6 O r Q → RegIn 10 O r D →
    Metric.infDist O (line[ℝ, P 0, P 1] : Set Pt) = (dist (Q 0) (Q 1) + dist (D 0) (D 1)) / 2

/-- Perpendicular from the centre to the side of the inscribed equilateral triangle is half
the radius. -/
def c14 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 3 → Pt), RegIn 3 O r P →
    Metric.infDist O (line[ℝ, P 0, P 1] : Set Pt) = r / 2

/-- The same circle circumscribes the dodecahedron's pentagon and the icosahedron's triangle
(same sphere). -/
def c15 : Prop :=
  ∀ (c : V3) (R : ℝ) (D I : Set V3), InSphere dodecaStd c R D → InSphere icosaStd c R I →
    ∀ F G, Face D F → Face I G → ∀ q ρ q' ρ', FaceCircle F q ρ → FaceCircle G q' ρ' → ρ = ρ'

/-- Surface ratio = solid ratio (dodecahedron, icosahedron, same sphere), the perpendiculars
from the centre to the faces being equal. -/
def c16 : Prop :=
  ∀ (c : V3) (R : ℝ) (D I : Set V3), InSphere dodecaStd c R D → InSphere icosaStd c R I →
    surface D / surface I = vol D / vol I ∧
    ∀ F G, Face D F → Face I G →
      Metric.infDist c (affineSpan ℝ F : Set V3) = Metric.infDist c (affineSpan ℝ G : Set V3)

/-- Pentagon lemma: diagonal² + side² = 5 radius². -/
def c17 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt), RegIn 5 O r P →
    dist (P 0) (P 2) ^ 2 + dist (P 0) (P 1) ^ 2 = 5 * r ^ 2

def c18 : Prop := c15

/-- 30 × side × apothem of the pentagon = surface of the dodecahedron (with that side). -/
def c19 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt), RegIn 5 O r P → ∀ V, Copy dodecaStd V →
    Side V (dist (P 0) (P 1)) →
    surface V = 30 * (dist (P 0) (P 1) * Metric.infDist O (line[ℝ, P 0, P 1] : Set Pt))

/-- 30 × side × apothem of the triangle = surface of the icosahedron (with that side). -/
def c20 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 3 → Pt), RegIn 3 O r P → ∀ V, Copy icosaStd V →
    Side V (dist (P 0) (P 1)) →
    surface V = 30 * (dist (P 0) (P 1) * Metric.infDist O (line[ℝ, P 0, P 1] : Set Pt))

/-- Surface ratio = ratio of the rectangles side × apothem of the faces. -/
def c21 : Prop :=
  ∀ (c : V3) (R : ℝ) (D I : Set V3), InSphere dodecaStd c R D → InSphere icosaStd c R I →
    ∀ sD sI, Side D sD → Side I sI → ∀ F G, Face D F → Face I G →
    ∀ qF ρF qG ρG, FaceCircle F qF ρF → FaceCircle G qG ρG →
    ∀ a ∈ F, ∀ b ∈ F, dist a b = sD → ∀ a' ∈ G, ∀ b' ∈ G, dist a' b' = sI →
      surface D / surface I =
        (sD * Metric.infDist qF (line[ℝ, a, b] : Set V3)) /
          (sI * Metric.infDist qG (line[ℝ, a', b'] : Set V3))

/-- Dodecahedron surface : icosahedron surface = cube side : icosahedron side. -/
def c22 : Prop :=
  ∀ (c : V3) (R : ℝ) (C D I : Set V3), InSphere cubeStd c R C → InSphere dodecaStd c R D →
    InSphere icosaStd c R I → ∀ sC sI, Side C sC → Side I sI →
      surface D / surface I = sC / sI

/-- With pentagon sides AB, AΓ, centre Δ, AΔ produced, ΔZ = AΔ/2, H on BΓ and AΔ,
HΓ = 3ΓΘ: rectangle AZ, BΘ equals the pentagon. -/
def c23 : Prop :=
  ∀ (O : Pt) (r : ℝ) (P : Fin 5 → Pt), RegIn 5 O r P → ∀ Z H Θ : Pt,
    Wbtw ℝ (P 0) O Z → dist O Z = dist (P 0) O / 2 →
    H ∈ line[ℝ, P 1, P 4] → H ∈ line[ℝ, P 0, O] →
    Wbtw ℝ H Θ (P 4) → dist H (P 4) = 3 * dist (P 4) Θ →
    dist (P 0) Z * dist (P 1) Θ = area (convexHull ℝ (Set.range P))

/-- Cube side : icosahedron side = √(whole² + greater²) : √(whole² + lesser²). -/
def c24 : Prop :=
  ∀ (c : V3) (R : ℝ) (C I : Set V3), InSphere cubeStd c R C → InSphere icosaStd c R I →
    ∀ sC sI, Side C sC → Side I sI → ∀ w g l, EMR w g l →
      sC / sI = √(w ^ 2 + g ^ 2) / √(w ^ 2 + l ^ 2)

/-- Cube side : icosahedron side = dodecahedron : icosahedron. -/
def c25 : Prop :=
  ∀ (c : V3) (R : ℝ) (C D I : Set V3), InSphere cubeStd c R C → InSphere dodecaStd c R D →
    InSphere icosaStd c R I → ∀ sC sI, Side C sC → Side I sI →
      sC / sI = vol D / vol I

/-- Two lines cut in extreme and mean ratio: whole : greater the same. -/
def c26 : Prop :=
  ∀ w g l w' g' l', EMR w g l → EMR w' g' l' → w / g = w' / g'

/-- Dodecahedron : icosahedron = √(whole² + greater²) : √(whole² + lesser²). -/
def c27 : Prop :=
  ∀ (c : V3) (R : ℝ) (D I : Set V3), InSphere dodecaStd c R D → InSphere icosaStd c R I →
    ∀ w g l, EMR w g l → vol D / vol I = √(w ^ 2 + g ^ 2) / √(w ^ 2 + l ^ 2)

/-- Strabo 2.1.34: right angle at the Carmanian border C, Babylon B, Caspian Gates A:
BA = 6700, BC > 9000 makes the hypotenuse less than a leg. -/
def c29 : Prop :=
  ∀ A B C : Pt, A ≠ C → B ≠ C → ∠ A C B = π / 2 → dist A B = 6700 → 9000 < dist B C →
    dist A B < dist B C

/-- Half-open intervals `[i, j)` of `[0, n)` with `j - i ≥ 2`. -/
def Laminar (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.2 ≤ q.1 ∨ q.2 ≤ p.1 ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∨ (p.1 ≤ q.1 ∧ q.2 ≤ p.2)

/-- Number of bracketings of `n` symbols. -/
noncomputable def bracketings (n : ℕ) : ℕ :=
  Set.ncard {S : Finset (ℕ × ℕ) |
    (∀ p ∈ S, p.1 + 2 ≤ p.2 ∧ p.2 ≤ n) ∧ (0, n) ∈ S ∧ Laminar S}

def c32 : Prop := bracketings 10 = 101049

def c34 : Prop := bracketings 10 = 103049

/-- In every night six of the twelve signs rise. -/
def c38 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ s t₁ t₂, Night φ ε s t₁ t₂ →
    MeasureTheory.volume (RisenIn φ ε t₁ t₂) = ENNReal.ofReal π

/-- In the same parts of every night equal parts of the signs rise. -/
def c39 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ s t₁ t₂ s' u₁ u₂, Night φ ε s t₁ t₂ → Night φ ε s' u₁ u₂ →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      MeasureTheory.volume (RisenIn φ ε (t₁ + a * (t₂ - t₁)) (t₁ + b * (t₂ - t₁))) =
        MeasureTheory.volume (RisenIn φ ε (u₁ + a * (u₂ - u₁)) (u₁ + b * (u₂ - u₁)))

/-- As the sun sets, the diametrically opposite degree rises. -/
def c40 : Prop :=
  ∀ φ ε, Sky φ ε → ∀ s t, Sets φ (ecl ε s) t → Rises φ (ecl ε (s + π)) t

/-- A city of perimeter 40 stades can have twice the area of one of perimeter 100. -/
def c43 : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 2 * (a + b) = 40 ∧ 2 * (c + d) = 100 ∧
    a * b = 2 * (c * d)

/-- Hilly cities hold no more houses than flat ones of the same plan; roofs raised to one
height make a plane equal and parallel to the base. -/
def c44 : Prop :=
  ∀ (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (n : ℕ) (F : Fin n → Set (ℝ × ℝ)) (h : Fin n → ℝ),
    MeasurableSet D → (∀ i, MeasurableSet (F i) ∧ F i ⊆ D ∧ 0 < h i) →
    Pairwise (fun i j => Disjoint
      {q : (ℝ × ℝ) × ℝ | q.1 ∈ F i ∧ f q.1 ≤ q.2 ∧ q.2 ≤ f q.1 + h i}
      {q : (ℝ × ℝ) × ℝ | q.1 ∈ F j ∧ f q.1 ≤ q.2 ∧ q.2 ≤ f q.1 + h j}) →
    (∑ i, MeasureTheory.volume (F i) ≤ MeasureTheory.volume D) ∧
    ∀ H : ℝ, {q : (ℝ × ℝ) × ℝ | q.1 ∈ D ∧ q.2 = H} =
      (fun q => (q.1, q.2 + H)) '' {q : (ℝ × ℝ) × ℝ | q.1 ∈ D ∧ q.2 = 0}

/-- `maitrayaniya-sulbasutra-1-13p-14`, the independent statement. -/
def c46 : Prop :=
  ∀ W E S : Pt, dist W E = 6 → dist W S = 5 / 2 → dist E S = 13 / 2 → ∠ E W S = π / 2

/-- `maitrayaniya-sulbasutra-2-13`, the independent statement. -/
def c47 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → dist A B = 3 → dist B C = 1 → dist A C ^ 2 = 10

end OldestOpen.Listed.r3u25.Blind
