import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u11, independent statements (Archimedes, *On the Sphere and Cylinder* I.33 – II.9; Cattle Problem;
*Method*, preface, lemmas, prop. 1)

Conventions (beyond rules R1–R18).
* Space `E3 := EuclideanSpace ℝ (Fin 3)`; volume `vol` is Lebesgue measure, area `ar` of a surface or of a
  flat figure in space is 2-dimensional Hausdorff measure (so areas are compared only with areas, both in
  `ar`). A "circle" as an area is the flat disk `disk c m ρ` (centre `c`, unit normal `m`, radius `ρ`). Plane
  figures of the *Method* lemmas and props. live in the plane `Pt` with Lebesgue measure.
* Sphere = solid ball `closedBall O r`, its surface `Metric.sphere O r`; a great circle is `disk O m r`.
* Cone and cylinder (Euclid XI defs. 18, 21): right circular; `cone c m ρ h` has base `disk c m ρ` and apex
  `c + h • m`; `cyl c m ρ h` is the base swept along `h • m`. A cone with apex `V` on an arbitrary base `K` is
  `join V K` (union of the segments from `V`). "A cone whose base equals the area `A`": any right cone whose
  base disk has `ar = A`.
* Segment of a sphere: unit axis `a`, vertex `O + r • a`, cut by the plane `⟪X - O, a⟫ = r cos θ`,
  `0 < θ < π` (θ is the angle at the centre between the axis and a radius to the base circumference;
  `θ < π/2` is less than a hemisphere). `seg` is the solid, `cap` its spherical surface (without base), `base`
  its base disk. The other segment is `seg O (-a) r (π - θ)`. Similar segments (same form): equal `θ`.
  Solid sector (I def. 6): the cone from the centre on the base together with (or, beyond a hemisphere,
  taken from) the segment, i.e. the points of the ball within angle `θ` of the axis.
* Inscribed figure (I.35 ff.): in a great circle through the axis (unit `b ⊥ a`), the arc from the vertex to
  the base circumference on each side is divided into `n ≥ 1` equal arcs (an equilateral polygon with `2n`
  sides besides the base); vertices `vtx … k = O + r cos(kθ/n) a + r sin(kθ/n) b` and mirror `vtx'`. The
  figure is the solid swept by the polygon turning about the axis (`Rev`), its surface the surface swept by the
  sides (conical surfaces, base excluded). "Parallels to the base" / "lines joining the angles" are the chords
  `vtx k vtx' k`, `0 < k < n`.
* Circumscribed figure about a sector less than a semicircle (I.39 ff.): its polygon (similar to the inscribed
  one with parallel sides, I.41) has its angles on the concentric circle of radius `r / cos(θ/(2n))`; so it is
  the inscribed figure of that larger sphere with the same `θ`, `n` (as the text itself says, I.39 por.). The
  "cone" added to a figure is the cone from the centre on the figure's base.
* I.38, I.38 por., I.39–41: segment less than a hemisphere (`θ < π/2`), as in the proofs. I.36: plane not
  through the centre (`θ ≠ π/2`). II.4 and the case problem of its analysis are solved by conics, so their
  points are asserted only to exist (no `Constructible`); spatial constructions likewise.
* Given ratios are positive reals; II.7 takes the proof's condition that the ratio exceed 3 : 2.
  II.8: "sesquialterate" of a ratio `q` is `q ^ (3/2)`. II.9: segments not hemispheres are strictly less.
* Cattle Problem: the seven relations of the epigram, `W + B` a square number ("equal in depth and breadth"),
  `Y + D` a triangular number ("from one"); the claim is that such a herd exists.
* *Method*: a magnitude is a finite measure of positive mass with integrable position; its centre of gravity
  is the mean position `cg`. "Removing" `μ₁` from `μ₁ + μ₂` leaves `μ₂`. A line has its 1-dimensional measure,
  plane figures area, solids volume. The axis of a prism joins the centres of gravity of its two bases.
  Rectilineal figures (R18) are finite unions of nondegenerate triangles with null overlaps, here in a plane.
  Parabola (section of the right-angled cone): `y² = p x` in an orthonormal frame `O, u, v` of `Pt`
  (`u` the axis, diameters parallel to `u`); the segment cut off by the chord `AΓ` is the convex hull of the
  arc between `A` and `Γ`. Tangent direction at `P` is `2 y(P) u + p v`.
* Hoof and bicylinder: positioned by an arbitrary orthonormal frame `e₁ e₂ e₃` at `O` (coordinates
  `⟪X - O, eᵢ⟫`). I.33/II pref.: the hoof's prism has square base (the enunciation names the square).
-/

namespace OldestOpen.Listed.r3u11.Blind

open MeasureTheory EuclideanGeometry Real RealInnerProductSpace Set
open OldestOpen.Euclid (Pt area)

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

noncomputable def ar (s : Set E3) : ℝ := (μH[2] s).toReal

/-- Flat disk with centre `c`, normal `m`, radius `ρ`. -/
def disk (c m : E3) (ρ : ℝ) : Set E3 := {X | dist X c ≤ ρ ∧ ⟪X - c, m⟫ = 0}

/-- Cone (pyramid) with apex `V` on base `K`. -/
def join (V : E3) (K : Set E3) : Set E3 := ⋃ Y ∈ K, segment ℝ V Y

/-- Right circular cone. -/
def cone (c m : E3) (ρ h : ℝ) : Set E3 := join (c + h • m) (disk c m ρ)

/-- Right circular cylinder. -/
def cyl (c m : E3) (ρ h : ℝ) : Set E3 := {X | ∃ t ∈ Icc (0 : ℝ) h, X - t • m ∈ disk c m ρ}

/-- Segment of the sphere `(O, r)` with axis `a` and base half-angle `θ`. -/
def seg (O a : E3) (r θ : ℝ) : Set E3 := {X | dist X O ≤ r ∧ r * cos θ ≤ ⟪X - O, a⟫}

/-- Spherical surface of that segment. -/
def cap (O a : E3) (r θ : ℝ) : Set E3 := {X | dist X O = r ∧ r * cos θ ≤ ⟪X - O, a⟫}

/-- Base circle of the segment. -/
def base (O a : E3) (r θ : ℝ) : Set E3 := disk (O + (r * cos θ) • a) a (r * sin θ)

/-- Solid sector. -/
def sector (O a : E3) (r θ : ℝ) : Set E3 := {X | dist X O ≤ r ∧ ‖X - O‖ * cos θ ≤ ⟪X - O, a⟫}

/-- Solid swept by `S` turning about the axis through `O` along the unit vector `a`. -/
def Rev (O a : E3) (S : Set E3) : Set E3 :=
  {X | ∃ Y ∈ S, ⟪X - O, a⟫ = ⟪Y - O, a⟫ ∧ ‖X - O - ⟪X - O, a⟫ • a‖ = ‖Y - O - ⟪Y - O, a⟫ • a‖}

def Frame (a b : E3) : Prop := ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫ = 0

/-- Polygon vertices on one side of the axis. -/
noncomputable def vtx (O a b : E3) (r θ : ℝ) (n k : ℕ) : E3 :=
  O + (r * cos (k * θ / n)) • a + (r * sin (k * θ / n)) • b

/-- Mirror vertices. -/
noncomputable def vtx' (O a b : E3) (r θ : ℝ) (n k : ℕ) : E3 :=
  O + (r * cos (k * θ / n)) • a - (r * sin (k * θ / n)) • b

/-- Figure inscribed in the segment. -/
def figSolid (O a b : E3) (r θ : ℝ) (n : ℕ) : Set E3 :=
  Rev O a (convexHull ℝ (⋃ k ∈ Finset.range (n + 1), {vtx O a b r θ n k, vtx' O a b r θ n k}))

/-- Its surface (the conical surfaces). -/
def figSurf (O a b : E3) (r θ : ℝ) (n : ℕ) : Set E3 :=
  Rev O a (⋃ k ∈ Finset.range n, segment ℝ (vtx O a b r θ n k) (vtx O a b r θ n (k + 1)))

/-- One side of the polygon. -/
noncomputable def side (O a b : E3) (r θ : ℝ) (n : ℕ) : ℝ := dist (vtx O a b r θ n 0) (vtx O a b r θ n 1)

/-- Side × (all parallels + half the base). -/
noncomputable def rad2 (O a b : E3) (r θ : ℝ) (n : ℕ) : ℝ :=
  side O a b r θ n * (∑ k ∈ Finset.Ico 1 n, dist (vtx O a b r θ n k) (vtx' O a b r θ n k) +
    dist (vtx O a b r θ n n) (vtx' O a b r θ n n) / 2)

/-- Perpendicular from the centre to a side. -/
noncomputable def apo (O a b : E3) (r θ : ℝ) (n : ℕ) : ℝ :=
  Metric.infDist O (affineSpan ℝ {vtx O a b r θ n 0, vtx O a b r θ n 1} : Set E3)

/-- Radius of the circle about the circumscribed polygon. -/
noncomputable def outR (r θ : ℝ) (n : ℕ) : ℝ := r / cos (θ / (2 * n))

/-- Standing hypotheses on a segment with inscribed polygon. -/
def SegData (a b : E3) (r θ : ℝ) (n : ℕ) : Prop := Frame a b ∧ 0 < r ∧ 0 < θ ∧ θ < π ∧ 1 ≤ n

/-! ## *On the Sphere and Cylinder* I -/

/-- `archimedes-on-the-sphere-and-cylinder-i-33`, the independent statement. -/
def c01 : Prop := ∀ (O m : E3) (r : ℝ), ‖m‖ = 1 → 0 < r → ar (Metric.sphere O r) = 4 * ar (disk O m r)

/-- `archimedes-on-the-sphere-and-cylinder-i-34`, the independent statement. -/
def c02 : Prop := ∀ (O m c m' : E3) (r ρ : ℝ), ‖m‖ = 1 → ‖m'‖ = 1 → 0 < r → 0 < ρ →
  ar (disk c m' ρ) = ar (disk O m r) → vol (Metric.closedBall O r) = 4 * vol (cone c m' ρ r)

/-- `archimedes-on-the-sphere-and-cylinder-i-34-cor`, the independent statement. -/
def c03 : Prop := ∀ (O c m : E3) (r : ℝ), ‖m‖ = 1 → 0 < r →
  vol (cyl c m r (2 * r)) = 3 / 2 * vol (Metric.closedBall O r) ∧
    ar (frontier (cyl c m r (2 * r))) = 3 / 2 * ar (Metric.sphere O r)

/-- `archimedes-on-the-sphere-and-cylinder-i-35`, the independent statement. -/
def c04 : Prop := ∀ (O a b c m : E3) (r θ R : ℝ) (n : ℕ), SegData a b r θ n → ‖m‖ = 1 → 0 ≤ R →
  R ^ 2 = rad2 O a b r θ n → ar (figSurf O a b r θ n) = ar (disk c m R)

/-- `archimedes-on-the-sphere-and-cylinder-i-36`, the independent statement. -/
def c05 : Prop := ∀ (O a b : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → θ ≠ π / 2 →
  ar (figSurf O a b r θ n) < ar (cap O a r θ)

/-- `archimedes-on-the-sphere-and-cylinder-i-37`, the independent statement. -/
def c06 : Prop := ∀ (O a b c m : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → ‖m‖ = 1 →
  ar (figSurf O a b r θ n) < ar (disk c m (dist (vtx O a b r θ n 0) (vtx O a b r θ n n)))

/-- `archimedes-on-the-sphere-and-cylinder-i-38`, the independent statement. -/
def c07 : Prop := ∀ (O a b c m : E3) (r θ ρ : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 → ‖m‖ = 1 →
  0 < ρ → ar (disk c m ρ) = ar (figSurf O a b r θ n) →
  vol (figSolid O a b r θ n) + vol (join O (base O a r θ)) = vol (cone c m ρ (apo O a b r θ n))

/-- `archimedes-on-the-sphere-and-cylinder-i-38-cor`, the independent statement. -/
def c08 : Prop := ∀ (O a b c m : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 → ‖m‖ = 1 →
  vol (figSolid O a b r θ n) + vol (join O (base O a r θ)) <
    vol (cone c m (dist (vtx O a b r θ n 0) (vtx O a b r θ n n)) r)

/-- `archimedes-on-the-sphere-and-cylinder-i-39`, the independent statement. -/
def c09 : Prop := ∀ (O a b : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 →
  ar (cap O a r θ) < ar (figSurf O a b (outR r θ n) θ n)

/-- `archimedes-on-the-sphere-and-cylinder-i-39-cor`, the independent statement. -/
def c10 : Prop := ∀ (O a b c m : E3) (r θ R : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 → ‖m‖ = 1 →
  0 ≤ R → R ^ 2 = rad2 O a b (outR r θ n) θ n → ar (figSurf O a b (outR r θ n) θ n) = ar (disk c m R)

/-- `archimedes-on-the-sphere-and-cylinder-i-40`, the independent statement. -/
def c11 : Prop := ∀ (O a b c m : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 → ‖m‖ = 1 →
  ar (disk c m (dist (vtx O a b r θ n 0) (vtx O a b r θ n n))) < ar (figSurf O a b (outR r θ n) θ n)

/-- `archimedes-on-the-sphere-and-cylinder-i-40-cor1`, the independent statement. -/
def c12 : Prop := ∀ (O a b : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 →
  apo O a b (outR r θ n) θ n = r ∧
  ∀ (c m : E3) (ρ : ℝ), ‖m‖ = 1 → 0 < ρ → ar (disk c m ρ) = ar (figSurf O a b (outR r θ n) θ n) →
    vol (figSolid O a b (outR r θ n) θ n) + vol (join O (base O a (outR r θ n) θ)) = vol (cone c m ρ r)

/-- `archimedes-on-the-sphere-and-cylinder-i-40-cor2`, the independent statement. -/
def c13 : Prop := ∀ (O a b c m : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 → ‖m‖ = 1 →
  vol (cone c m (dist (vtx O a b r θ n 0) (vtx O a b r θ n n)) r) <
    vol (figSolid O a b (outR r θ n) θ n) + vol (join O (base O a (outR r θ n) θ))

/-- `archimedes-on-the-sphere-and-cylinder-i-41`, the independent statement. -/
def c14 : Prop := ∀ (O a b : E3) (r θ : ℝ) (n : ℕ), SegData a b r θ n → θ < π / 2 →
  ar (figSurf O a b (outR r θ n) θ n) / ar (figSurf O a b r θ n) =
      (side O a b (outR r θ n) θ n / side O a b r θ n) ^ 2 ∧
    (vol (figSolid O a b (outR r θ n) θ n) + vol (join O (base O a (outR r θ n) θ))) /
        (vol (figSolid O a b r θ n) + vol (join O (base O a r θ))) =
      (side O a b (outR r θ n) θ n / side O a b r θ n) ^ 3

/-- `archimedes-on-the-sphere-and-cylinder-i-42`, the independent statement. -/
def c15 : Prop := ∀ (O a c m P : E3) (r θ : ℝ), ‖a‖ = 1 → ‖m‖ = 1 → 0 < r → 0 < θ → θ < π / 2 →
  dist P O = r → ⟪P - O, a⟫ = r * cos θ → ar (cap O a r θ) = ar (disk c m (dist (O + r • a) P))

/-- `archimedes-on-the-sphere-and-cylinder-i-43`, the independent statement. -/
def c16 : Prop := ∀ (O a c m P : E3) (r θ : ℝ), ‖a‖ = 1 → ‖m‖ = 1 → 0 < r → π / 2 < θ → θ < π →
  dist P O = r → ⟪P - O, a⟫ = r * cos θ → ar (cap O a r θ) = ar (disk c m (dist (O + r • a) P))

/-- `archimedes-on-the-sphere-and-cylinder-i-44`, the independent statement. -/
def c17 : Prop := ∀ (O a c m : E3) (r θ ρ : ℝ), ‖a‖ = 1 → ‖m‖ = 1 → 0 < r → 0 < θ → θ < π → 0 < ρ →
  ar (disk c m ρ) = ar (cap O a r θ) → vol (sector O a r θ) = vol (cone c m ρ r)

/-! ## *On the Sphere and Cylinder* II -/

/-- `archimedes-on-the-sphere-and-cylinder-ii-pr`, the independent statement. -/
def c18 : Prop := ∀ (O m : E3) (r : ℝ), ‖m‖ = 1 → 0 < r → ar (Metric.sphere O r) = 4 * ar (disk O m r)

/-- `archimedes-on-the-sphere-and-cylinder-ii-1`, the independent statement. -/
def c19 : Prop := ∀ (c m : E3) (ρ h : ℝ), ‖m‖ = 1 → 0 < ρ → 0 < h →
  (∃ (O : E3) (r : ℝ), 0 < r ∧ vol (Metric.closedBall O r) = vol (cone c m ρ h)) ∧
    (∃ (O : E3) (r : ℝ), 0 < r ∧ vol (Metric.closedBall O r) = vol (cyl c m ρ h))

/-- `archimedes-on-the-sphere-and-cylinder-ii-2`, the independent statement. -/
def c20 : Prop := ∀ (O a : E3) (r θ h : ℝ), ‖a‖ = 1 → 0 < r → 0 < θ → θ < π → 0 < h →
  h / (r - r * cos θ) = (r + (r + r * cos θ)) / (r + r * cos θ) →
  vol (seg O a r θ) = vol (join (O + (r * cos θ + h) • a) (base O a r θ))

/-- `archimedes-on-the-sphere-and-cylinder-ii-2-cor`, the independent statement. -/
def c21 : Prop := ∀ (O a : E3) (r θ : ℝ), ‖a‖ = 1 → 0 < r → 0 < θ → θ < π →
  vol (seg O a r θ) / vol (join (O + r • a) (base O a r θ)) = (r + (r + r * cos θ)) / (r + r * cos θ)

/-- `archimedes-on-the-sphere-and-cylinder-ii-2-b`, the independent statement. -/
def c22 : Prop := ∀ (O a : E3) (r θ h' : ℝ), ‖a‖ = 1 → 0 < r → 0 < θ → θ < π → 0 < h' →
  h' / (r + r * cos θ) = (r + (r - r * cos θ)) / (r - r * cos θ) →
  vol (seg O (-a) r (π - θ)) = vol (join (O + (r * cos θ - h') • a) (base O a r θ))

/-- `archimedes-on-the-sphere-and-cylinder-ii-3`, the independent statement. -/
def c23 : Prop := ∀ (O : E3) (r k : ℝ), 0 < r → 0 < k →
  ∃ (a : E3) (θ : ℝ), ‖a‖ = 1 ∧ 0 < θ ∧ θ < π ∧ ar (cap O a r θ) / ar (cap O (-a) r (π - θ)) = k

/-- `archimedes-on-the-sphere-and-cylinder-ii-4`, the independent statement. -/
def c24 : Prop := ∀ (O : E3) (r k : ℝ), 0 < r → 0 < k →
  ∃ (a : E3) (θ : ℝ), ‖a‖ = 1 ∧ 0 < θ ∧ θ < π ∧ vol (seg O a r θ) / vol (seg O (-a) r (π - θ)) = k

/-- `archimedes-on-the-sphere-and-cylinder-ii-4-dior`, the independent statement. -/
def c25 : Prop :=
  (∃ (D Z : Pt) (c A : ℝ), D ≠ Z ∧ 0 < c ∧ 0 < A ∧
      ¬ ∃ X, Sbtw ℝ D X Z ∧ dist X Z / c = A / dist D X ^ 2) ∧
    ∀ D B Z Θ : Pt, Sbtw ℝ D B Z → dist D B = 2 * dist B Z → Wbtw ℝ B Θ Z → Θ ≠ Z →
      dist Z Θ < dist Z B → ∃ X, Sbtw ℝ D X B ∧ dist B D ^ 2 / dist D X ^ 2 = dist X Z / dist Z Θ

/-- `archimedes-on-the-sphere-and-cylinder-ii-4-lemma`, the independent statement. -/
def c26 : Prop := ∀ D B Z Θ : Pt, Sbtw ℝ D B Z → dist D B = 2 * dist B Z → Sbtw ℝ B Θ Z →
  ∃ X, Sbtw ℝ D X B ∧ dist B D ^ 2 / dist D X ^ 2 = dist X Z / dist Z Θ

/-- `archimedes-on-the-sphere-and-cylinder-ii-5`, the independent statement. -/
def c27 : Prop := ∀ (O₁ a₁ O₂ a₂ : E3) (r₁ θ₁ r₂ θ₂ : ℝ), ‖a₁‖ = 1 → ‖a₂‖ = 1 → 0 < r₁ → 0 < r₂ →
  0 < θ₁ → θ₁ < π → 0 < θ₂ → θ₂ < π →
  ∃ (O a : E3) (r : ℝ), ‖a‖ = 1 ∧ 0 < r ∧ vol (seg O a r θ₁) = vol (seg O₂ a₂ r₂ θ₂)

/-- `archimedes-on-the-sphere-and-cylinder-ii-6`, the independent statement. -/
def c28 : Prop := ∀ (O₁ a₁ O₂ a₂ : E3) (r₁ θ₁ r₂ θ₂ : ℝ), ‖a₁‖ = 1 → ‖a₂‖ = 1 → 0 < r₁ → 0 < r₂ →
  0 < θ₁ → θ₁ < π → 0 < θ₂ → θ₂ < π →
  ∃ (O a : E3) (r : ℝ), ‖a‖ = 1 ∧ 0 < r ∧ ar (cap O a r θ₁) = ar (cap O₂ a₂ r₂ θ₂)

/-- `archimedes-on-the-sphere-and-cylinder-ii-7`, the independent statement. -/
def c29 : Prop := ∀ (O a : E3) (r k : ℝ), ‖a‖ = 1 → 0 < r → 3 / 2 < k →
  ∃ θ, 0 < θ ∧ θ < π ∧ vol (seg O a r θ) / vol (join (O + r • a) (base O a r θ)) = k

/-- `archimedes-on-the-sphere-and-cylinder-ii-8`, the independent statement. -/
def c30 : Prop := ∀ (O a : E3) (r θ : ℝ), ‖a‖ = 1 → 0 < r → 0 < θ → θ < π / 2 →
  vol (seg O (-a) r (π - θ)) / vol (seg O a r θ) <
      (ar (cap O (-a) r (π - θ)) / ar (cap O a r θ)) ^ 2 ∧
    (ar (cap O (-a) r (π - θ)) / ar (cap O a r θ)) ^ (3 / 2 : ℝ) <
      vol (seg O (-a) r (π - θ)) / vol (seg O a r θ)

/-- `archimedes-on-the-sphere-and-cylinder-ii-9`, the independent statement. -/
def c31 : Prop := ∀ (O a O' a' : E3) (r θ r' : ℝ), ‖a‖ = 1 → ‖a'‖ = 1 → 0 < r → 0 < r' → 0 < θ → θ < π →
  θ ≠ π / 2 → ar (cap O a r θ) = ar (cap O' a' r' (π / 2)) →
  vol (seg O a r θ) < vol (seg O' a' r' (π / 2))

/-! ## Cattle Problem -/

/-- The seven relations (bulls `W B Y D`: white, dark, yellow, dappled; cows `w b y d`). -/
def Cattle (W B Y D w b y d : ℕ) : Prop :=
  0 < W ∧ 0 < B ∧ 0 < Y ∧ 0 < D ∧ 0 < w ∧ 0 < b ∧ 0 < y ∧ 0 < d ∧
  (W : ℚ) = (1 / 2 + 1 / 3) * B + Y ∧ (B : ℚ) = (1 / 4 + 1 / 5) * D + Y ∧
  (D : ℚ) = (1 / 6 + 1 / 7) * W + Y ∧
  (w : ℚ) = (1 / 3 + 1 / 4) * (B + b) ∧ (b : ℚ) = (1 / 4 + 1 / 5) * (D + d) ∧
  (d : ℚ) = (1 / 5 + 1 / 6) * (Y + y) ∧ (y : ℚ) = (1 / 6 + 1 / 7) * (W + w)

/-- `c32` (vv. 33–40): a herd meeting all conditions exists. -/
def c32 : Prop := ∃ W B Y D w b y d : ℕ, Cattle W B Y D w b y d ∧
  (∃ s : ℕ, W + B = s ^ 2) ∧ ∃ t : ℕ, 1 ≤ t ∧ Y + D = t * (t + 1) / 2

/-! ## *Method* -/

/-- Orthonormal frame. -/
def ONF (e₁ e₂ e₃ : E3) : Prop :=
  ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0

/-- `archimedes-method-pr1`, the independent statement. -/
def c33 : Prop := ∀ (O e₁ e₂ e₃ : E3) (s h : ℝ), ONF e₁ e₂ e₃ → 0 < s → 0 < h →
  vol {X | ⟪X - O, e₁⟫ ^ 2 + ⟪X - O, e₂⟫ ^ 2 ≤ s ^ 2 ∧ 0 ≤ ⟪X - O, e₃⟫ ∧
      s * ⟪X - O, e₃⟫ ≤ h * ⟪X - O, e₂⟫} =
    vol {X | |⟪X - O, e₁⟫| ≤ s ∧ |⟪X - O, e₂⟫| ≤ s ∧ 0 ≤ ⟪X - O, e₃⟫ ∧ ⟪X - O, e₃⟫ ≤ h} / 6

/-- `archimedes-method-pr2`, the independent statement. -/
def c34 : Prop := ∀ (O e₁ e₂ e₃ : E3) (s : ℝ), ONF e₁ e₂ e₃ → 0 < s →
  vol ({X | ⟪X - O, e₂⟫ ^ 2 + ⟪X - O, e₃⟫ ^ 2 ≤ s ^ 2 ∧ |⟪X - O, e₁⟫| ≤ s} ∩
      {X | ⟪X - O, e₁⟫ ^ 2 + ⟪X - O, e₃⟫ ^ 2 ≤ s ^ 2 ∧ |⟪X - O, e₂⟫| ≤ s}) =
    2 / 3 * vol {X | |⟪X - O, e₁⟫| ≤ s ∧ |⟪X - O, e₂⟫| ≤ s ∧ |⟪X - O, e₃⟫| ≤ s}

/-- Rectilineal figure in the plane through `c` normal to `m`. -/
def RectFig (c m : E3) (K : Set E3) : Prop :=
  ∃ (n : ℕ) (A B C : Fin n → E3), 0 < n ∧
    (∀ i, AffineIndependent ℝ ![A i, B i, C i] ∧ ⟪A i - c, m⟫ = 0 ∧ ⟪B i - c, m⟫ = 0 ∧ ⟪C i - c, m⟫ = 0) ∧
    (∀ i j, i ≠ j → μH[2] (convexHull ℝ {A i, B i, C i} ∩ convexHull ℝ {A j, B j, C j}) = 0) ∧
    K = ⋃ i, convexHull ℝ {A i, B i, C i}

/-- Prism on base `K` with side vector `w`. -/
def prism (K : Set E3) (w : E3) : Set E3 := {X | ∃ Y ∈ K, ∃ t ∈ Icc (0 : ℝ) 1, X = Y + t • w}

/-- `archimedes-method-pr4`, the independent statement. -/
def c36 : Prop :=
  (∀ (c m : E3) (ρ h : ℝ), ‖m‖ = 1 → 0 < ρ → 0 < h → vol (cone c m ρ h) = vol (cyl c m ρ h) / 3) ∧
  ∀ (c m V w : E3) (K : Set E3), ‖m‖ = 1 → RectFig c m K → ⟪V - c, m⟫ ≠ 0 →
    |⟪w, m⟫| = |⟪V - c, m⟫| → vol (join V K) = vol (prism K w) / 3

/-- Centre of gravity (mean position) of a mass distribution. -/
noncomputable def cg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    (μ : Measure V) : V :=
  (μ univ).toReal⁻¹ • ∫ x, x ∂μ

/-- A magnitude: finite, positive mass, integrable position. -/
def Mag (μ : Measure E3) : Prop := IsFiniteMeasure μ ∧ μ univ ≠ 0 ∧ Integrable id μ

/-- `archimedes-method-l1`, the independent statement. -/
def c37 : Prop := ∀ μ₁ μ₂ : Measure E3, Mag μ₁ → Mag μ₂ → cg (μ₁ + μ₂) = cg μ₁ → cg μ₂ = cg μ₁

/-- `archimedes-method-l2`, the independent statement. -/
def c38 : Prop := ∀ μ₁ μ₂ : Measure E3, Mag μ₁ → Mag μ₂ → cg (μ₁ + μ₂) ≠ cg μ₁ →
  cg μ₂ = cg (μ₁ + μ₂) + ((μ₁ univ).toReal / (μ₂ univ).toReal) • (cg (μ₁ + μ₂) - cg μ₁)

/-- `archimedes-method-l3`, the independent statement. -/
def c39 : Prop := ∀ (n : ℕ) (μ : Fin n → Measure E3) (P Q : E3), 0 < n → P ≠ Q → (∀ i, Mag (μ i)) →
  (∀ i, cg (μ i) ∈ affineSpan ℝ {P, Q}) → cg (∑ i, μ i) ∈ affineSpan ℝ {P, Q}

/-- `archimedes-method-l4`, the independent statement. -/
def c40 : Prop := ∀ A B : E3, A ≠ B → cg ((μH[1] : Measure E3).restrict (segment ℝ A B)) = midpoint ℝ A B

/-- `archimedes-method-l5`, the independent statement. -/
def c41 : Prop := ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
  cg (volume.restrict (convexHull ℝ {A, B, C})) ∈ segment ℝ A (midpoint ℝ B C) ∧
    cg (volume.restrict (convexHull ℝ {A, B, C})) ∈ segment ℝ B (midpoint ℝ C A) ∧
    cg (volume.restrict (convexHull ℝ {A, B, C})) ∈ segment ℝ C (midpoint ℝ A B)

/-- `archimedes-method-l6`, the independent statement. -/
def c42 : Prop := ∀ A B C D : Pt, AffineIndependent ℝ ![A, B, C] → D - A = C - B →
  cg (volume.restrict (convexHull ℝ {A, B, C, D})) ∈ segment ℝ A C ∧
    cg (volume.restrict (convexHull ℝ {A, B, C, D})) ∈ segment ℝ B D

/-- `archimedes-method-l7`, the independent statement. -/
def c43 : Prop := ∀ (c : Pt) (ρ : ℝ), 0 < ρ → cg (volume.restrict (Metric.closedBall c ρ)) = c

/-- `archimedes-method-l8`, the independent statement. -/
def c44 : Prop := ∀ (c m : E3) (ρ h : ℝ), ‖m‖ = 1 → 0 < ρ → 0 < h →
  cg (volume.restrict (cyl c m ρ h)) = c + (h / 2) • m

/-- `archimedes-method-l9`, the independent statement. -/
def c45 : Prop := ∀ (c m w : E3) (K : Set E3), ‖m‖ = 1 → RectFig c m K → ⟪w, m⟫ ≠ 0 →
  cg (volume.restrict (prism K w)) =
    midpoint ℝ (cg ((μH[2] : Measure E3).restrict K)) (cg ((μH[2] : Measure E3).restrict K) + w)

/-- `archimedes-method-l10`, the independent statement. -/
def c46 : Prop := ∀ (c m : E3) (ρ h : ℝ), ‖m‖ = 1 → 0 < ρ → 0 < h →
  cg (volume.restrict (cone c m ρ h)) = (c + h • m) + (3 / 4 : ℝ) • (c - (c + h • m))

/-- `archimedes-method-l11`, the independent statement. -/
def c47 : Prop := ∀ (n : ℕ) (a b c d : Fin n → ℝ) (I : Finset (Fin n)), 2 ≤ n → I.Nonempty →
  (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i ∧ 0 < d i) →
  (∀ i j : Fin n, j.val = i.val + 1 → a i / a j = b i / b j) →
  (∀ i ∈ I, a i / c i = b i / d i) →
  (∑ i, a i) / (∑ i ∈ I, c i) = (∑ i, b i) / (∑ i ∈ I, d i)

/-- Parabola `y² = p x` in the frame `O, u, v`. -/
def Parab (O u v : Pt) (p : ℝ) : Set Pt := {X | ⟪X - O, v⟫ ^ 2 = p * ⟪X - O, u⟫}

def PFrame (u v : Pt) (p : ℝ) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ 0 < p

/-- Tangent direction at `P`. -/
noncomputable def tdir (O u v : Pt) (p : ℝ) (P : Pt) : Pt := (2 * ⟪P - O, v⟫) • u + p • v

/-- `archimedes-method-p1`, the independent statement. -/
def c48 : Prop := ∀ (O u v A Γ B : Pt) (p : ℝ), PFrame u v p → A ∈ Parab O u v p → Γ ∈ Parab O u v p →
  A ≠ Γ → B ∈ Parab O u v p → ⟪B - midpoint ℝ A Γ, v⟫ = 0 →
  area (convexHull ℝ {X | X ∈ Parab O u v p ∧ ⟪X - O, v⟫ ∈ uIcc ⟪A - O, v⟫ ⟪Γ - O, v⟫}) =
    4 / 3 * area (convexHull ℝ {A, B, Γ})

/-- `archimedes-method-p1a`, the independent statement. -/
def c49 : Prop := ∀ (O u v B Γ E D : Pt) (p : ℝ), PFrame u v p → B ∈ Parab O u v p →
  Γ ∈ Parab O u v p → Γ ≠ B →
  (∃ s : ℝ, E = Γ + s • tdir O u v p Γ) → (∃ t : ℝ, E = B + t • u) →
  (∃ s : ℝ, D = Γ + s • tdir O u v p B) → (∃ t : ℝ, D = B + t • u) →
  dist E B = dist B D

/-- `archimedes-method-p1b`, the independent statement. -/
def c50 : Prop := ∀ (O u v A Γ Ξ M O' : Pt) (p : ℝ), PFrame u v p → A ∈ Parab O u v p →
  Γ ∈ Parab O u v p → A ≠ Γ → Sbtw ℝ A Ξ Γ →
  (∃ s : ℝ, M = Γ + s • tdir O u v p Γ) → ⟪M - Ξ, v⟫ = 0 →
  O' ∈ Parab O u v p → ⟪O' - Ξ, v⟫ = 0 →
  dist Γ A / dist A Ξ = dist M Ξ / dist Ξ O'

end

end OldestOpen.Listed.r3u11.Blind
