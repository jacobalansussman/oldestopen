import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u36, blind statements

Conventions not fixed by the rules:
* `Pt` is the plane of `OldestOpen.Euclid.Basic`; `E3` is Euclidean space with coordinate `2` vertical.
* A given ratio (Hero, *Metrica* III) is the ratio `dist P₁ P₂ / dist Q₁ Q₂` of two given lengths; a given length
  is `dist U V`. The given points are all put into the data set of `Constructible`.
* A line `PQ` divides a figure `K` in ratio `ρ` when the parts of `K` on its two sides (closed half-planes) have
  areas in ratio `ρ`, both positive. Hero's polygon (III.14-15) is taken convex (the convex hull of finitely many
  points with nonempty interior); his quadrilateral (III.13) is convex (its diagonals cross).
* III.13, III.15, III.16 are reduced by Hero's analysis to a line that exists ("let it be done"): they are stated
  as "if such a line exists, one exists through constructible points".
* III.16: the segments `AB`, `CD` on the two parallels are signed, measured in one common direction of the
  parallels (R8), which makes Hero's construction (point reflection in the midpoint `H` of `AZ`) exact.
* Sphere surfaces are measured by the 2-dimensional Hausdorff measure (only ratios occur); solids by Lebesgue
  measure on `E3`. Cuts of solids (III.19 end) are by planes parallel to the base.
* Frontinus 1.24.6: the square digit is the square of side one digit, the round digit the disc of diameter one
  digit (stated for any side `d`).
* Balbus: a mixed angle between a straight line and an arc, or between two arcs, at a point is measured by the
  angle between the straight line (or tangent) directions along which its sides leave that point.
* P. Tebt. suppl. 1719 (c49): the minutes column is taken as 4 (no tens), the degrees as 0, as the edition does
  ("let us suppose"); day 1 is 0;4,30,37 (line 16), each day adds 0;0,0,43.
-/

namespace OldestOpen.Listed.r3u36.Blind

open EuclideanGeometry OldestOpen.Euclid Real MeasureTheory RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Signed area test: which side of the line `AB` the point `X` lies on. -/
def cr (A B X : Pt) : ℝ := (B 0 - A 0) * (X 1 - A 1) - (B 1 - A 1) * (X 0 - A 0)

/-- The line `PQ` divides the figure `K` in ratio `ρ`. -/
def Divides (K : Set Pt) (P Q : Pt) (ρ : ℝ) : Prop :=
  P ≠ Q ∧ 0 < area (K ∩ {X | cr P Q X ≤ 0}) ∧
    area (K ∩ {X | 0 ≤ cr P Q X}) = ρ * area (K ∩ {X | cr P Q X ≤ 0})

/-- Closed segment. -/
def seg (A B : Pt) : Set Pt := segment ℝ A B

/-- Metrica III.13: a convex quadrilateral `ABCD` and a point `E` on none of its sides; a line through `E`
dividing it in a given ratio is drawn (by constructible points). -/
def c01 : Prop :=
  ∀ (A B C D E P₁ P₂ Q₁ Q₂ : Pt), AffineIndependent ℝ ![A, B, C] →
    (∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D) → P₁ ≠ P₂ → Q₁ ≠ Q₂ →
    E ∉ seg A B ∪ seg B C ∪ seg C D ∪ seg D A →
    let K := convexHull ℝ {A, B, C, D}
    let ρ := dist P₁ P₂ / dist Q₁ Q₂
    (∃ Z, Divides K E Z ρ) →
    ∃ Z, Constructible {A, B, C, D, E, P₁, P₂, Q₁, Q₂} Z ∧ Divides K E Z ρ

/-- Metrica III.14: a (convex) polygon and a point `H` on one of its sides; a line from `H` dividing it in a
given ratio is drawn. -/
def c02 : Prop :=
  ∀ (V : Finset Pt) (H P₁ P₂ Q₁ Q₂ : Pt), (interior (convexHull ℝ (V : Set Pt))).Nonempty →
    P₁ ≠ P₂ → Q₁ ≠ Q₂ → H ∈ frontier (convexHull ℝ (V : Set Pt)) →
    ∃ Θ, Constructible ((V : Set Pt) ∪ {H, P₁, P₂, Q₁, Q₂}) Θ ∧
      Divides (convexHull ℝ (V : Set Pt)) H Θ (dist P₁ P₂ / dist Q₁ Q₂)

/-- Metrica III.15: the same with the point on no side. -/
def c03 : Prop :=
  ∀ (V : Finset Pt) (H P₁ P₂ Q₁ Q₂ : Pt), (interior (convexHull ℝ (V : Set Pt))).Nonempty →
    P₁ ≠ P₂ → Q₁ ≠ Q₂ → H ∉ frontier (convexHull ℝ (V : Set Pt)) →
    (∃ Θ, Divides (convexHull ℝ (V : Set Pt)) H Θ (dist P₁ P₂ / dist Q₁ Q₂)) →
    ∃ Θ, Constructible ((V : Set Pt) ∪ {H, P₁, P₂, Q₁, Q₂}) Θ ∧
      Divides (convexHull ℝ (V : Set Pt)) H Θ (dist P₁ P₂ / dist Q₁ Q₂)

/-- Signed length of `AB` along the direction `w`. -/
noncomputable def sl (w A B : Pt) : ℝ := ⟪B - A, w⟫ / ‖w‖

/-- Metrica III.16: two parallels (through `A` with direction `A' - A`, and through `C`) and a point `E`; a line
`KBD` through `E` with `AB + CD` equal to a given length is drawn. -/
def c04 : Prop :=
  ∀ (A A' C E U V : Pt), A ≠ A' → C ∉ line[ℝ, A, A'] → U ≠ V →
    let w := A' - A
    let ok := fun B D : Pt => B ≠ D ∧ (∃ t : ℝ, B = A + t • w) ∧ (∃ t : ℝ, D = C + t • w) ∧
      E ∈ line[ℝ, B, D] ∧ sl w A B + sl w C D = dist U V
    (∃ B D, ok B D) →
    ∃ B D, Constructible {A, A', C, E, U, V} B ∧ Constructible {A, A', C, E, U, V} D ∧ ok B D

/-- Metrica III.17: a sphere's surface can be cut by a plane into two parts in any given ratio. -/
def c05 : Prop :=
  ∀ (O : E3) (r a b : ℝ), 0 < r → 0 < a → 0 < b →
    ∃ (n : E3) (c : ℝ), n ≠ 0 ∧
      (μH[2] (Metric.sphere O r ∩ {x | ⟪x, n⟫ ≤ c})).toReal /
        (μH[2] (Metric.sphere O r ∩ {x | c ≤ ⟪x, n⟫})).toReal = a / b

/-- Metrica III.19: in a triangle a constructible point `D` with `ABD`, `DBC`, `CAD` equal. -/
def c06 : Prop :=
  ∀ (A B C : Pt), AffineIndependent ℝ ![A, B, C] →
    ∃ D, Constructible {A, B, C} D ∧ area (convexHull ℝ {A, B, D}) = area (convexHull ℝ {D, B, C}) ∧
      area (convexHull ℝ {D, B, C}) = area (convexHull ℝ {C, A, D})

/-- Prism over `base` along `v`. -/
def prism (base : Set E3) (v : E3) : Set E3 := {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, x - t • v ∈ base}

/-- Cone or pyramid over `base` with apex `a`. -/
def cone (base : Set E3) (a : E3) : Set E3 :=
  {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ base, x = (1 - t) • b + t • a}

/-- Metrica III.19 end: a solid of uniform thickness (prism, cylinder), cut parallel to its base, is divided in
the ratio of the lengths; a tapering solid (pyramid, cone) is not. -/
def c07 : Prop :=
  ∀ (base : Set E3), MeasurableSet base → base ⊆ {x | x 2 = 0} → 0 < μH[2] base → μH[2] base < ⊤ →
    (∀ (v : E3) (s : ℝ), 0 < v 2 → 0 < s → s < 1 →
      (volume (prism base v ∩ {x | x 2 ≤ s * v 2})).toReal /
        (volume (prism base v ∩ {x | s * v 2 ≤ x 2})).toReal = s / (1 - s)) ∧
    (∀ (a : E3) (s : ℝ), 0 < a 2 → 0 < s → s < 1 →
      (volume (cone base a ∩ {x | x 2 ≤ s * a 2})).toReal /
        (volume (cone base a ∩ {x | s * a 2 ≤ x 2})).toReal ≠ s / (1 - s))

/-- Metrica III.23: a ball can be cut by a plane into two segments in any given ratio. -/
def c08 : Prop :=
  ∀ (O : E3) (r a b : ℝ), 0 < r → 0 < a → 0 < b →
    ∃ (n : E3) (c : ℝ), n ≠ 0 ∧
      (volume (Metric.closedBall O r ∩ {x | ⟪x, n⟫ ≤ c})).toReal /
        (volume (Metric.closedBall O r ∩ {x | c ≤ ⟪x, n⟫})).toReal = a / b

/-- Square with corner `a` and orthogonal sides `u`, `v` (a rectangle when the sides differ). -/
def rect (a u v : Pt) : Set Pt :=
  {x | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = a + s • u + t • v}

/-- Frontinus 1.24.6: the square digit exceeds the round by 3/14 of itself, the round falls short of the square
by 3/11 of itself. -/
def c21 : Prop :=
  ∀ (a u v c : Pt) (d : ℝ), 0 < d → ‖u‖ = d → ‖v‖ = d → ⟪u, v⟫ = 0 →
    let Q := area (rect a u v)
    let R := area (Metric.closedBall c (d / 2))
    Q - R = 3 / 14 * Q ∧ Q - R = 3 / 11 * R

/-- `balbus-expositio-et-ratio-omnium-formarum-ii-6`, the independent statement. -/
def c22 : Prop :=
  ∀ (a u v : Pt), u ≠ 0 → v ≠ 0 → ⟪u, v⟫ = 0 → area (rect a u v) = ‖u‖ * ‖v‖

/-- `balbus-expositio-et-ratio-omnium-formarum-ii-7`, the independent statement. -/
def c23 : Prop :=
  ∀ (a u v w : E3), u ≠ 0 → v ≠ 0 → w ≠ 0 → ⟪u, v⟫ = 0 → ⟪u, w⟫ = 0 → ⟪v, w⟫ = 0 →
    (volume {x : E3 | ∃ r ∈ Set.Icc (0 : ℝ) 1, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      x = a + r • u + s • v + t • w}).toReal = ‖u‖ * ‖v‖ * ‖w‖

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-3`, the independent statement. -/
def c24 : Prop :=
  ∀ (A B C D : Pt), Sbtw ℝ A B C → D ∉ line[ℝ, A, C] → ∠ A B D = ∠ D B C →
    ∠ A B D = π / 2 ∧ ∠ D B C = π / 2 ∧ ∀ E ∈ line[ℝ, A, C], E ≠ B → ∠ E B D = π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-4`, the independent statement. -/
def c25 : Prop :=
  ∀ (A B C F : Pt), AffineIndependent ℝ ![A, B, C] → π / 2 < ∠ A B C →
    F ∈ line[ℝ, B, C] → ⟪A - F, C - B⟫ = 0 → Sbtw ℝ F B C

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-5`, the independent statement. -/
def c26 : Prop :=
  ∀ (A B C F : Pt), AffineIndependent ℝ ![A, B, C] → ∠ B A C = ∠ B C A → ∠ B A C < π / 2 →
    F ∈ line[ℝ, A, C] → ⟪B - F, C - A⟫ = 0 → Sbtw ℝ A F C

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-8`, the independent statement. -/
def c27 : Prop :=
  ∀ (O P t : Pt), P ≠ O → t ≠ 0 → ⟪t, P - O⟫ = 0 →
    InnerProductGeometry.angle (O - P) t = InnerProductGeometry.angle (O - P) (-t) ∧
      InnerProductGeometry.angle (O - P) t = π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-9`, the independent statement. -/
def c28 : Prop :=
  ∀ (O e n P Q t : Pt), e ≠ 0 → n ≠ 0 → ⟪n, e⟫ = 0 → dist P O = ‖e‖ → dist Q O = ‖e‖ → P ≠ Q →
    (∃ k : ℝ, Q - P = k • e) → ⟪P - O, n⟫ ≠ 0 → t ≠ 0 → ⟪t, P - O⟫ = 0 → ⟪t, n⟫ * ⟪P - O, n⟫ < 0 →
    π / 2 < InnerProductGeometry.angle (Q - P) t

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-10`, the independent statement. -/
def c29 : Prop :=
  ∀ (O e n P Q t : Pt), e ≠ 0 → n ≠ 0 → ⟪n, e⟫ = 0 → dist P O = ‖e‖ → dist Q O = ‖e‖ → P ≠ Q →
    (∃ k : ℝ, Q - P = k • e) → ⟪P - O, n⟫ ≠ 0 → t ≠ 0 → ⟪t, P - O⟫ = 0 → 0 < ⟪t, n⟫ * ⟪P - O, n⟫ →
    InnerProductGeometry.angle (Q - P) t < π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-12`, the independent statement. -/
def c30 : Prop :=
  ∀ (O O' C u v : Pt), O ≠ O' → dist C O = dist O O' → dist C O' = dist O O' →
    u ≠ 0 → ⟪u, C - O⟫ = 0 → 0 < ⟪u, O' - C⟫ → v ≠ 0 → ⟪v, C - O'⟫ = 0 → 0 < ⟪v, O - C⟫ →
    InnerProductGeometry.angle u v = π / 2 ∧ π / 2 < InnerProductGeometry.angle (-u) (-v) ∧
      InnerProductGeometry.angle (-u) v < π / 2 ∧ InnerProductGeometry.angle u (-v) < π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-2`, the independent statement. -/
def c32 : Prop :=
  ∀ (A B P C D : Pt), A ≠ B → P = midpoint ℝ A B → dist C A = dist A B → dist C B = dist A B →
    dist D A = dist A B → dist D B = dist A B → C ≠ D →
    P ∈ line[ℝ, C, D] ∧ ⟪D - C, B - A⟫ = 0

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-4`, the independent statement. -/
def c33 : Prop :=
  ∀ (A B O D : Pt), A ≠ B → O ∉ line[ℝ, A, B] → D ∈ line[ℝ, A, B] → D ≠ A → dist D O = dist A O →
    ∠ ((2 : ℝ) • O - D) A B = π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-6`, the independent statement. -/
def c34 : Prop :=
  ∀ (A B C : Pt), dist A B = 6 → dist A C = 8 → dist B C = 10 → ∠ B A C = π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-7`, the independent statement. -/
def c35 : Prop :=
  ∀ (A B C : Pt), A ≠ B → dist C (midpoint ℝ A B) = dist A (midpoint ℝ A B) → C ≠ A → C ≠ B →
    ∠ A C B = π / 2

/-- Aelian VIII.3: 16384 can be halved down to the unit. -/
def c36 : Prop := ∃ k : ℕ, 16384 = 2 ^ k

/-- Daily motion on day `n` (degrees). -/
def dm (n : ℕ) : ℚ := 4 / 60 + 30 / 3600 + 37 / 216000 + ((n : ℚ) - 1) * (43 / 216000)

/-- Running total after `n` days. -/
def tot (n : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 n, dm i

/-- `greek-astronomical-tables-papyri-to-120-tebt1719`, the independent statement. -/
def c49 : Prop := tot 13 < 1 ∧ 1 ≤ tot 14 ∧ tot 25 < 2 ∧ 2 ≤ tot 26

end OldestOpen.Listed.r3u36.Blind
