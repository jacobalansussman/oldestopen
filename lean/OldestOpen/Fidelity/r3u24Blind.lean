import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u24, independent statements (blind)

Diocles *On burning mirrors* (Eutocius), AO 6478, Zenodorus/Pappus V on isometric figures, Huainanzi.

Conventions not fixed by the rules:
- Plane geometry in `Pt`; solid geometry in `E3 := EuclideanSpace ℝ (Fin 3)`; volume = Lebesgue measure.
- Length of a curve (circumference, arc) = 1-dimensional Hausdorff measure `μH[1]` (Mathlib's unnormalised
  `μH[1]` is arc length). Surface area = `(π/4) · μH[2]` (Mathlib's `μH[2]` is unnormalised: `μH[2] = (4/π)·area`).
- A segment of a circle (centre `c`, radius `ρ`) is `{x | dist x c ≤ ρ, t ≤ ⟪x - c, u⟫}` with `‖u‖ = 1`,
  `-ρ < t < ρ`; its arc is the part of the circle in it. `t > 0`: less than a semicircle; `t = 0`: semicircle.
  Similar segments (equal angles in them, Elements III def. 11) are those with equal `t / ρ`.
- A regular (equilateral and equiangular) `n`-gon is the convex hull of `n` equally spaced points of a circle.
- A general rectilinear `n`-gon is a simple closed polygon `v : ℕ → Pt` of period `n`, no three consecutive
  vertices collinear; its region is the compact set with non-empty interior whose frontier is the polygon.
- A circle's "sector" between points `A, Γ` (centre `B`, angle less than two right angles) is the part of the disc
  in the angle `ABΓ`; a "trilinear" `AΓK` is the part of that sector beyond the perpendicular `AK` to `BΓ`.
- A regular solid is a similar image of the convex hull of one of the five standard Platonic vertex sets.
- Diocles' curve (cissoid): circle with centre `O`, diameter `ΓΔ`, `B` an end of the perpendicular diameter;
  for `Z` on the arc `BΔ`, `E` the point with arc `EB` = arc `BZ` on the other side of `B`, `H` the foot of `Z`
  on `ΓΔ`, the curve point is `P = ΔE ∩ ZH`. The text's ruler-traced curve is this set of points.
-/

namespace OldestOpen.Listed.r3u24.Blind

open EuclideanGeometry MeasureTheory OldestOpen.Euclid Real

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid. -/
noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- Length of a plane curve. -/
noncomputable def len (s : Set Pt) : ℝ := (Measure.hausdorffMeasure 1 s).toReal

/-- Surface area of a surface in space. -/
noncomputable def sArea (s : Set E3) : ℝ := π / 4 * (Measure.hausdorffMeasure 2 s).toReal

/-- Area of a triangle. -/
noncomputable def tri (a b c : Pt) : ℝ := area (convexHull ℝ {a, b, c})

/-- Non-degenerate triangle. -/
def Tri (a b c : Pt) : Prop := AffineIndependent ℝ ![a, b, c]

/-! ## Diocles (via Eutocius) -/

/-- Circle with centre `O`, diameter `ΓΔ`, `B` an end of the diameter perpendicular to `ΓΔ`. -/
def DConfig (O Γ Δ B : Pt) : Prop :=
  Γ ≠ Δ ∧ O = midpoint ℝ Γ Δ ∧ dist B O = dist Γ O ∧ inner ℝ (B - O) (Δ - Γ) = 0

/-- `P` is the point of Diocles' curve obtained from `Z` on the arc `BΔ`: `E` with arc `EB` = arc `BZ` on the
other side of `B`, `H` the foot of `Z` on `ΓΔ`, `P` on `ΔE` and on `ZH` (the parallel to the other diameter). -/
def DPoint (O Γ Δ B Z E H P : Pt) : Prop :=
  dist Z O = dist Γ O ∧ (line[ℝ, Γ, Δ]).SSameSide Z B ∧ dist Z Δ < dist B Δ ∧
  dist E O = dist Γ O ∧ E ≠ Z ∧ dist E B = dist Z B ∧
  H ∈ line[ℝ, Γ, Δ] ∧ inner ℝ (Z - H) (Δ - Γ) = 0 ∧ P ∈ line[ℝ, Δ, E] ∧ P ∈ line[ℝ, Z, H]

/-- `P` lies on Diocles' curve. -/
def OnCurve (O Γ Δ B P : Pt) : Prop := ∃ Z E H, DPoint O Γ Δ B Z E H P

/-- `diocles-on-burning-mirrors-cissoid-curve`, the independent statement. -/
def c01 : Prop :=
  ∀ O Γ Δ B Z E H P : Pt, DConfig O Γ Δ B → DPoint O Γ Δ B Z E H P →
    dist Γ H / dist H Z = dist H Z / dist H Δ ∧ dist H Z / dist H Δ = dist H Δ / dist H P

/-- `diocles-on-burning-mirrors-two-means`, the independent statement. -/
def c02 : Prop :=
  ∀ (O Γ Δ B : Pt) (a b : ℝ), DConfig O Γ Δ B → 0 < b → b < a →
    ∀ K : Pt, Sbtw ℝ O K B → dist Γ O / dist O K = a / b →
      (∃ Θ, OnCurve O Γ Δ B Θ ∧ Θ ∈ line[ℝ, Γ, K]) ∧
      ∀ Θ Λ M : Pt, OnCurve O Γ Δ B Θ → Θ ∈ line[ℝ, Γ, K] → Λ ∈ line[ℝ, Γ, Δ] →
        inner ℝ (Θ - Λ) (Δ - Γ) = 0 → dist M O = dist Γ O → M ∈ line[ℝ, Θ, Λ] →
        dist Γ Λ / dist Λ Θ = a / b ∧
        (dist Γ Λ / dist Λ M = dist Λ M / dist Λ Δ ∧ dist Λ M / dist Λ Δ = dist Λ Δ / dist Λ Θ) ∧
        (a / (a * dist Λ M / dist Γ Λ) = (a * dist Λ M / dist Γ Λ) / (a * dist Λ Δ / dist Γ Λ) ∧
          (a * dist Λ M / dist Γ Λ) / (a * dist Λ Δ / dist Γ Λ) = (a * dist Λ Δ / dist Γ Λ) / b)

/-- `diocles-on-burning-mirrors-same-as-pappus`, the independent statement. -/
def c03 : Prop :=
  ∀ Δ A Γ B E Θ H K : Pt, DConfig Δ Γ A B → Sbtw ℝ Δ E B → Sbtw ℝ Δ Θ B →
    dist K Δ = dist Γ Δ → (line[ℝ, A, Γ]).SSameSide K B → (line[ℝ, Δ, B]).SOppSide K A →
    H ∈ line[ℝ, Γ, E] → H ∈ line[ℝ, A, K] → Θ = midpoint ℝ H K →
    OnCurve Δ Γ A B H ∧
      ∃ x : ℝ, 0 < x ∧ dist Γ Δ / dist Δ Θ = dist Δ Θ / x ∧ dist Δ Θ / x = x / dist Δ E

/-- Segment (cap) of a sphere: the part of the ball on the far side of the plane `⟪x - c, u⟫ = t`. -/
def Cap (c : E3) (R : ℝ) (u : E3) (t : ℝ) : Set E3 := {x | dist x c ≤ R ∧ t ≤ inner ℝ (x - c) u}

/-- The circle cut from the ball by the plane `⟪x - c, u⟫ = t`. -/
def CapBase (c : E3) (R : ℝ) (u : E3) (t : ℝ) : Set E3 := {x | dist x c ≤ R ∧ inner ℝ (x - c) u = t}

/-- Right cone with base the disc of centre `p`, radius `ρ`, normal `u`, and height `h`. -/
def RCone (p u : E3) (ρ h : ℝ) : Set E3 :=
  convexHull ℝ (insert (p + h • u) {x | dist x p ≤ ρ ∧ inner ℝ (x - p) u = 0})

/-- `diocles-on-burning-mirrors-archimedes-segment`, the independent statement. -/
def c04 : Prop :=
  ∀ (c u : E3) (R t : ℝ), 0 < R → ‖u‖ = 1 → -R < t → t < R →
    vol (Cap c R u t) =
      vol (convexHull ℝ (insert (c + (t + (R - t) * (R + (R + t)) / (R + t)) • u) (CapBase c R u t)))

/-- `diocles-on-burning-mirrors-cones-heights`, the independent statement. -/
def c05 : Prop :=
  ∀ (p₁ u₁ p₂ u₂ : E3) (ρ h₁ h₂ : ℝ), ‖u₁‖ = 1 → ‖u₂‖ = 1 → 0 < ρ → 0 < h₁ → 0 < h₂ →
    vol (RCone p₁ u₁ ρ h₁) / vol (RCone p₂ u₂ ρ h₂) = h₁ / h₂

/-- `diocles-on-burning-mirrors-reduction`, the independent statement. -/
def c06 : Prop :=
  ∀ a b z θ h : ℝ, θ < a → a < z → z < b → b < h →
    (h - z) / (b - z) = (((a + b) / 2 - a) + (z - a)) / (z - a) →
    (z - θ) / (z - a) = ((b - (a + b) / 2) + (b - z)) / (b - z) →
    (a - θ) / (z - a) = (b - (a + b) / 2) / (b - z) ∧ (h - b) / (b - z) = (b - (a + b) / 2) / (z - a)

/-- `diocles-on-burning-mirrors-aux-problem`, the independent statement. -/
def c07 : Prop :=
  ∀ a b r d : ℝ, a < b → 0 < r → 0 < d →
    ∃ e z h : ℝ, a < e ∧ e < b ∧ z < a ∧ b < h ∧ (e - z) / (h - e) = r ∧
      (a - z) / (e - a) = d / (b - e) ∧ (h - b) / (b - e) = d / (e - a)

/-- `diocles-on-burning-mirrors-cut-sphere`, the independent statement. -/
def c08 : Prop :=
  ∀ (c u : E3) (R k : ℝ), 0 < R → ‖u‖ = 1 → 0 < k →
    ∃ t : ℝ, -R < t ∧ t < R ∧ vol (Cap c R u t) / vol (Cap c R (-u) (-t)) = k

/-- `diocles-on-burning-mirrors-hyperbola-asymptotes`, the independent statement. -/
def c09 : Prop :=
  ∀ (A Γ B Δ E : Pt) (Hp : ℝ), Tri A Γ B → Δ = midpoint ℝ Γ B → A = midpoint ℝ Δ E →
    Hp * dist Δ E = dist Γ B ^ 2 →
    {P : Pt | ∃ x y : ℝ, 0 ≤ x ∧ y ^ 2 = Hp * x + Hp / dist Δ E * x ^ 2 ∧
        P = Δ + x • ((dist Δ E)⁻¹ • (Δ - E)) + y • ((dist Γ B)⁻¹ • (B - Γ))} =
      {P : Pt | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s * t = 1 / 4 ∧ P = A + s • (Γ - A) + t • (B - A)}

/-! ## AO 6478 -/

/-- c11: heaven distances of the table as the scribe wrote them (o 11' "9 DANNA" and r 1 "27 DANNA" without
`lim`; with `lim` supplied the sum is 621,200). Claim: they total 654,200. The weight total depends on lost entries. -/
def c11 : Prop :=
  ([16200, 21600, 27000, 9, 18000, 18000, 36000, 18000, 36000, 36000, 18000, 27000, 27000, 18000,
    27, 18000, 54000, 9000, 36000, 36000, 18000, 2000, 18000, 18000, 45000, 14400] : List ℕ).sum = 654200

/-! ## Zenodorus (Pappus V) -/

/-- Vertex `k` of the regular `n`-gon with centre `c`, circumradius `ρ`, phase `θ`. -/
noncomputable def rv (n : ℕ) (c : Pt) (ρ θ : ℝ) (k : ℕ) : Pt :=
  c + ρ • WithLp.toLp 2 ![Real.cos (θ + 2 * π * k / n), Real.sin (θ + 2 * π * k / n)]

/-- The region of a regular `n`-gon. -/
noncomputable def RegPoly (n : ℕ) (c : Pt) (ρ θ : ℝ) : Set Pt := convexHull ℝ (Set.range fun k : Fin n => rv n c ρ θ k)

/-- Perimeter of a regular `n`-gon. -/
noncomputable def regPer (n : ℕ) (c : Pt) (ρ θ : ℝ) : ℝ := n * dist (rv n c ρ θ 0) (rv n c ρ θ 1)

/-- Circumference of a circle. -/
noncomputable def circ (c : Pt) (r : ℝ) : ℝ := len (Metric.sphere c r)

/-- Area of a circle. -/
noncomputable def disc (c : Pt) (r : ℝ) : ℝ := area (Metric.closedBall c r)

/-- Side `i` of a polygon. -/
def side (v : ℕ → Pt) (i : ℕ) : Set Pt := segment ℝ (v i) (v (i + 1))

/-- Simple closed `n`-gon. -/
def SimplePoly (n : ℕ) (v : ℕ → Pt) : Prop :=
  3 ≤ n ∧ (∀ i, v (i + n) = v i) ∧ (∀ i, Tri (v i) (v (i + 1)) (v (i + 2))) ∧
  ∀ i j, i < j → j < n →
    (j = i + 1 → side v i ∩ side v j = {v j}) ∧
    (i = 0 ∧ j = n - 1 → side v i ∩ side v j = {v 0}) ∧
    (j ≠ i + 1 → ¬ (i = 0 ∧ j = n - 1) → Disjoint (side v i) (side v j))

/-- `R` is the region bounded by the polygon. -/
def PolyRegion (n : ℕ) (v : ℕ → Pt) (R : Set Pt) : Prop :=
  IsCompact R ∧ frontier R = (⋃ i ∈ Finset.range n, side v i) ∧ (interior R).Nonempty

noncomputable def per (n : ℕ) (v : ℕ → Pt) : ℝ := ∑ i ∈ Finset.range n, dist (v i) (v (i + 1))

def Equilateral (v : ℕ → Pt) : Prop := ∀ i, dist (v i) (v (i + 1)) = dist (v 0) (v 1)

def Equiangular (v : ℕ → Pt) : Prop := ∀ i, ∠ (v i) (v (i + 1)) (v (i + 2)) = ∠ (v 0) (v 1) (v 2)

/-- Every side touches the circle (meets it and does not enter it). -/
def Circumscribed (n : ℕ) (v : ℕ → Pt) (c : Pt) (r : ℝ) : Prop :=
  ∀ i < n, (∃ p ∈ side v i, dist p c = r) ∧ ∀ q ∈ side v i, r ≤ dist q c

def Inscribed (n : ℕ) (v : ℕ → Pt) (c : Pt) (r : ℝ) : Prop := ∀ i < n, dist (v i) c = r

/-- c13: of two regular polygons with equal perimeters, the one with more angles is greater. -/
def c13 : Prop :=
  ∀ (m n : ℕ) (c c' : Pt) (ρ θ ρ' θ' : ℝ), 3 ≤ m → m < n → 0 < ρ → 0 < ρ' →
    regPer m c ρ θ = regPer n c' ρ' θ' → area (RegPoly m c ρ θ) < area (RegPoly n c' ρ' θ')

/-- c15: a circle is greater than a regular polygon whose perimeter equals its circumference. -/
def c15 : Prop :=
  ∀ (n : ℕ) (c c' : Pt) (ρ θ r : ℝ), 3 ≤ n → 0 < ρ → 0 < r →
    regPer n c ρ θ = circ c' r → area (RegPoly n c ρ θ) < disc c' r

/-- c12: c13 and c15 together. -/
def c12 : Prop := c13 ∧ c15

/-- c14: right angle at `K`, `AK > KM` (`M` between `K` and `A`): `AK : KM > ∠AHK : ∠MHK`. -/
def c14 : Prop :=
  ∀ A H K M : Pt, H ≠ K → A ≠ K → ∠ H K A = π / 2 → Sbtw ℝ K M A →
    ∠ A H K / ∠ M H K < dist A K / dist K M

/-- c16: the perimeter of a polygon circumscribed about a circle is greater than the circumference. -/
def c16 : Prop :=
  ∀ (n : ℕ) (v : ℕ → Pt) (c : Pt) (r : ℝ), 0 < r → SimplePoly n v → Circumscribed n v c r →
    circ c r < per n v

/-- c17: the rectangle of the circumference and the radius is double the circle. -/
def c17 : Prop := ∀ (c : Pt) (r : ℝ), 0 < r → circ c r * r = 2 * disc c r

/-- c26: the greatest of isoperimetric polygons with equally many sides is equilateral and equiangular. -/
def c26 : Prop :=
  ∀ (n : ℕ) (v : ℕ → Pt) (R : Set Pt), SimplePoly n v → PolyRegion n v R →
    (∀ (w : ℕ → Pt) (R' : Set Pt), SimplePoly n w → PolyRegion n w R' → per n w = per n v → area R' ≤ area R) →
    Equilateral v ∧ Equiangular v

/-- c25: the greatest is equilateral (the rider "the more nearly equilateral is always greater" is too vague to state). -/
def c25 : Prop :=
  ∀ (n : ℕ) (v : ℕ → Pt) (R : Set Pt), SimplePoly n v → PolyRegion n v R →
    (∀ (w : ℕ → Pt) (R' : Set Pt), SimplePoly n w → PolyRegion n w R' → per n w = per n v → area R' ≤ area R) →
    Equilateral v

/-- c18: the circle is greater than every polygon (any sides, any angles) of the same perimeter; and c26. -/
def c18 : Prop :=
  (∀ (n : ℕ) (v : ℕ → Pt) (R : Set Pt) (c : Pt) (r : ℝ), 0 < r → SimplePoly n v → PolyRegion n v R →
    per n v = circ c r → area R < disc c r) ∧ c26

/-- c19: triangle `ABΓ`, `AB > BΓ`, a line `E` (= `PQ`) between them: construct on `AΓ` a triangle `AΓΔ` with
`AΔ + ΔΓ = AB + BΓ`, one of them equal to `E`, the greater being `ΓΔ` (as in the proof). -/
def c19 : Prop :=
  ∀ A B Γ P Q : Pt, Tri A B Γ → dist B Γ < dist P Q → dist P Q < dist A B →
    ∃ Δ, Constructible {A, B, Γ, P, Q} Δ ∧ Tri A Γ Δ ∧ dist A Δ + dist Δ Γ = dist A B + dist B Γ ∧
      (dist A Δ = dist P Q ∨ dist Γ Δ = dist P Q) ∧ dist A Δ ≤ dist Γ Δ

/-- c20: of isoperimetric triangles on the same base the isosceles is greatest and the more nearly isosceles is
always greater (smaller difference of the two sides ⇒ greater area). -/
def c20 : Prop :=
  ∀ A D B Γ : Pt, Tri A B Γ → Tri D B Γ → dist A B + dist A Γ = dist D B + dist D Γ →
    |dist A B - dist A Γ| < |dist D B - dist D Γ| → tri D B Γ < tri A B Γ

/-- c21: similar right triangles (right angles at `B`, `E`; `∠Γ = ∠Z`): `(AΓ+ΔZ)² = (BΓ+EZ)² + (AB+ΔE)²`. -/
def c21 : Prop :=
  ∀ A B Γ Δ E Z : Pt, Tri A B Γ → Tri Δ E Z → ∠ A B Γ = π / 2 → ∠ Δ E Z = π / 2 → ∠ B Γ A = ∠ E Z Δ →
    (dist A Γ + dist Δ Z) ^ 2 = (dist B Γ + dist E Z) ^ 2 + (dist A B + dist Δ E) ^ 2

/-- Isosceles triangle on base `PQ` with apex `X`. -/
def Isos (X P Q : Pt) : Prop := Tri X P Q ∧ dist X P = dist X Q

/-- c22: two similar isosceles triangles together exceed two isosceles triangles on the same bases, dissimilar to
each other and to the similar ones, with the same total perimeter. -/
def c22 : Prop :=
  ∀ P Q P' Q' X X' Y Y' : Pt, Isos X P Q → Isos X' P' Q' → Isos Y P Q → Isos Y' P' Q' →
    dist X P / dist P Q = dist X' P' / dist P' Q' →
    dist Y P / dist P Q ≠ dist Y' P' / dist P' Q' →
    dist Y P / dist P Q ≠ dist X P / dist P Q → dist Y' P' / dist P' Q' ≠ dist X' P' / dist P' Q' →
    2 * dist X P + 2 * dist X' P' = 2 * dist Y P + 2 * dist Y' P' →
    tri Y P Q + tri Y' P' Q' < tri X P Q + tri X' P' Q'

/-- c23: isosceles `AEB`, `ΓZΔ` on unequal bases `AB > ΓΔ` with `AE = ΓZ`: construct similar isosceles triangles on
`AB`, `ΓΔ` whose four sides together equal the four given sides. -/
def c23 : Prop :=
  ∀ A B Γ Δ E Z : Pt, Isos E A B → Isos Z Γ Δ → dist A E = dist Γ Z → dist Γ Δ < dist A B →
    ∃ E' Z', Constructible {A, B, Γ, Δ, E, Z} E' ∧ Constructible {A, B, Γ, Δ, E, Z} Z' ∧
      Isos E' A B ∧ Isos Z' Γ Δ ∧ dist E' A / dist A B = dist Z' Γ / dist Γ Δ ∧
      dist E' A + dist E' B + dist Z' Γ + dist Z' Δ = dist E A + dist E B + dist Z Γ + dist Z Δ

/-- The configuration of c24: isosceles `AEB`, `ΓZΔ`, equal legs, `AB > ΓΔ`. -/
def C24 (A B E Γ Δ Z : Pt) : Prop := Isos E A B ∧ Isos Z Γ Δ ∧ dist A E = dist Γ Z ∧ dist Γ Δ < dist A B

/-- c24: `AEB` is sometimes greater than `ΓZΔ`, sometimes less, sometimes equal. -/
def c24 : Prop :=
  (∃ A B E Γ Δ Z : Pt, C24 A B E Γ Δ Z ∧ tri Γ Z Δ < tri A E B) ∧
  (∃ A B E Γ Δ Z : Pt, C24 A B E Γ Δ Z ∧ tri A E B < tri Γ Z Δ) ∧
  (∃ A B E Γ Δ Z : Pt, C24 A B E Γ Δ Z ∧ tri A E B = tri Γ Z Δ)

/-- c27: the circle is the greatest of all isoperimetric (plane) figures. -/
def c27 : Prop :=
  ∀ (K : Set Pt) (c : Pt) (r : ℝ), 0 < r → IsCompact K → len (frontier K) = circ c r → area K ≤ disc c r

/-- Segment of a circle and its arc. -/
def Seg (c : Pt) (ρ : ℝ) (u : Pt) (t : ℝ) : Set Pt := {x | dist x c ≤ ρ ∧ t ≤ inner ℝ (x - c) u}
def SegArc (c : Pt) (ρ : ℝ) (u : Pt) (t : ℝ) : Set Pt := {x | dist x c = ρ ∧ t ≤ inner ℝ (x - c) u}

def SegOK (ρ : ℝ) (u : Pt) (t : ℝ) : Prop := 0 < ρ ∧ ‖u‖ = 1 ∧ -ρ < t ∧ t < ρ

/-- c28: of circular segments with equal arcs the semicircle is greatest. -/
def c28 : Prop :=
  ∀ (c c' u u' : Pt) (ρ ρ' t : ℝ), SegOK ρ u t → SegOK ρ' u' 0 → t ≠ 0 →
    len (SegArc c ρ u t) = len (SegArc c' ρ' u' 0) → area (Seg c ρ u t) < area (Seg c' ρ' u' 0)

/-- c29: circumferences are as diameters. -/
def c29 : Prop :=
  ∀ (c c' : Pt) (r r' : ℝ), 0 < r → 0 < r' → circ c r / circ c' r' = (2 * r) / (2 * r')

/-- c30: a circle is a quarter of the rectangle of its diameter and circumference. -/
def c30 : Prop := ∀ (c : Pt) (r : ℝ), 0 < r → disc c r = (2 * r) * circ c r / 4

/-- c31: similar polygons inscribed in, or circumscribed about, circles have perimeters as the radii; so
circumferences are as diameters. -/
def c31 : Prop :=
  (∀ (n : ℕ) (v w : ℕ → Pt) (c c' : Pt) (r r' k : ℝ), 0 < r → 0 < r' → 0 < k →
    SimplePoly n v → SimplePoly n w → (∀ i j, dist (v i) (v j) = k * dist (w i) (w j)) →
    ((Inscribed n v c r ∧ Inscribed n w c' r') ∨ (Circumscribed n v c r ∧ Circumscribed n w c' r')) →
    per n v / per n w = r / r') ∧ c29

/-- Arc and sector of a circle between polar angles `θ` and `θ + φ`. -/
def ArcA (c : Pt) (r θ φ : ℝ) : Set Pt :=
  {x | ∃ s ∈ Set.Icc θ (θ + φ), x = c + r • WithLp.toLp 2 ![Real.cos s, Real.sin s]}
def SectorA (c : Pt) (r θ φ : ℝ) : Set Pt :=
  {x | ∃ ρ ∈ Set.Icc 0 r, ∃ s ∈ Set.Icc θ (θ + φ), x = c + ρ • WithLp.toLp 2 ![Real.cos s, Real.sin s]}

/-- c32: as the whole circumference is to an arc, so is the circle to the sector on it. -/
def c32 : Prop :=
  ∀ (c : Pt) (r θ φ : ℝ), 0 < r → 0 < φ → φ < 2 * π →
    circ c r / len (ArcA c r θ φ) = disc c r / area (SectorA c r θ φ)

/-- c33: between two unequal arcs there is an arc commensurable with the whole circumference. -/
def c33 : Prop :=
  ∀ C a b : ℝ, 0 < C → 0 < a → a < b → ∃ q : ℚ, 0 < q ∧ a < q * C ∧ (q : ℝ) * C < b

/-- c34: similar segments are as the squares on their bases, and their arcs as the bases. -/
def c34 : Prop :=
  ∀ (c c' u u' : Pt) (ρ ρ' t t' : ℝ), SegOK ρ u t → SegOK ρ' u' t' → t / ρ = t' / ρ' →
    area (Seg c ρ u t) / area (Seg c' ρ' u' t') = (2 * √(ρ ^ 2 - t ^ 2)) ^ 2 / (2 * √(ρ' ^ 2 - t' ^ 2)) ^ 2 ∧
    len (SegArc c ρ u t) / len (SegArc c' ρ' u' t') = (2 * √(ρ ^ 2 - t ^ 2)) / (2 * √(ρ' ^ 2 - t' ^ 2))

/-- Sector of the circle with centre `B` through `A`, in the angle `ABΓ`. -/
def SectorP (B A Γ : Pt) : Set Pt :=
  {x | dist x B ≤ dist A B ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x - B = a • (A - B) + b • (Γ - B)}

/-- Trilinear bounded by the arc from `A` to the line `BΓ`, that line from the arc to `K`, and `KA`. -/
def Trilinear (B A Γ K : Pt) : Set Pt := SectorP B A Γ ∩ {x | 0 ≤ inner ℝ (x - K) (Γ - B)}

/-- c35: two circles (centres `B`, `E`) with equal (acute) angles at the centres; tangents `AH`, `ΔΘ`,
perpendiculars `AK`, `ΔΛ`: triangle `AHK` : trilinear `AΓK` = triangle `ΔΘΛ` : trilinear `ΔZΛ`. -/
def c35 : Prop :=
  ∀ A B Γ H K Δ E Z Θ Λ : Pt, Tri A B Γ → Tri Δ E Z → dist Γ B = dist A B → dist Z E = dist Δ E →
    ∠ A B Γ = ∠ Δ E Z → ∠ A B Γ < π / 2 →
    H ∈ line[ℝ, B, Γ] → inner ℝ (H - A) (A - B) = 0 → K ∈ line[ℝ, B, Γ] → inner ℝ (A - K) (Γ - B) = 0 →
    Θ ∈ line[ℝ, E, Z] → inner ℝ (Θ - Δ) (Δ - E) = 0 → Λ ∈ line[ℝ, E, Z] → inner ℝ (Δ - Λ) (Z - E) = 0 →
    tri A H K / area (Trilinear B A Γ K) = tri Δ Θ Λ / area (Trilinear E Δ Z Λ)

/-- c37: right triangle `ABΓ` (right angle `B`), arc `AΔ` about `Γ` through `A` (`Δ` on `ΓB` produced): sector
`AΓΔ` : trilinear `ABΔ` > right angle : `∠AΓΔ`. -/
def c37 : Prop :=
  ∀ A B Γ Δ : Pt, Tri A B Γ → ∠ A B Γ = π / 2 → Sbtw ℝ Γ B Δ → dist Γ Δ = dist Γ A →
    (π / 2) / ∠ A Γ Δ < area (SectorP Γ A Δ) / area (Trilinear Γ A Δ B)

/-- c36: the same proposition (angle written `BΓA`). -/
def c36 : Prop :=
  ∀ A B Γ Δ : Pt, Tri A B Γ → ∠ A B Γ = π / 2 → Sbtw ℝ Γ B Δ → dist Γ Δ = dist Γ A →
    (π / 2) / ∠ B Γ A < area (SectorP Γ A Δ) / area (Trilinear Γ A Δ B)

/-- c38: a semicircle is greater than a segment less than a semicircle with an equal arc. -/
def c38 : Prop :=
  ∀ (c c' u u' : Pt) (ρ ρ' t : ℝ), SegOK ρ u t → SegOK ρ' u' 0 → 0 < t →
    len (SegArc c ρ u t) = len (SegArc c' ρ' u' 0) → area (Seg c ρ u t) < area (Seg c' ρ' u' 0)

/-- c39: a semicircle is greater than a segment greater than a semicircle with an equal arc. -/
def c39 : Prop :=
  ∀ (c c' u u' : Pt) (ρ ρ' t : ℝ), SegOK ρ u t → SegOK ρ' u' 0 → t < 0 →
    len (SegArc c ρ u t) = len (SegArc c' ρ' u' 0) → area (Seg c ρ u t) < area (Seg c' ρ' u' 0)

/-- c40: of all solid figures with equal surface the sphere is greatest. -/
def c40 : Prop :=
  ∀ (K : Set E3) (c : E3) (R : ℝ), 0 < R → IsCompact K →
    sArea (frontier K) = sArea (Metric.sphere c R) → vol K ≤ vol (Metric.closedBall c R)

/-- `x = a ∨ x = -a`. -/
def pm (a x : ℝ) : Prop := x = a ∨ x = -a

def tetraV : Set E3 := {x | (∀ i, pm 1 (x i)) ∧ x 0 * x 1 * x 2 = 1}
def cubeV : Set E3 := {x | ∀ i, pm 1 (x i)}
def octaV : Set E3 := {x | ∃ i, pm 1 (x i) ∧ ∀ j, j ≠ i → x j = 0}
noncomputable def icosaV : Set E3 :=
  {x | ∃ k : Fin 3, x k = 0 ∧ pm 1 (x (k + 1)) ∧ pm goldenRatio (x (k + 2))}
noncomputable def dodecaV : Set E3 :=
  cubeV ∪ {x | ∃ k : Fin 3, x k = 0 ∧ pm goldenRatio⁻¹ (x (k + 1)) ∧ pm goldenRatio (x (k + 2))}

/-- A regular solid: a similar image of one of the five Platonic solids. -/
def RegularSolid (P : Set E3) : Prop :=
  ∃ V ∈ ({tetraV, cubeV, octaV, icosaV, dodecaV} : Set (Set E3)), ∃ (f : E3 ≃ₗᵢ[ℝ] E3) (c : E3) (s : ℝ),
    0 < s ∧ P = (fun x => c + s • f x) '' convexHull ℝ V

/-- c42: the sphere equals the cone with base equal to its surface and height its radius, and is greater than any
regular solid with surface equal to it. -/
def c42 : Prop :=
  ∀ (c : E3) (R : ℝ), 0 < R →
    vol (Metric.closedBall c R) = 1 / 3 * sArea (Metric.sphere c R) * R ∧
    ∀ P : Set E3, RegularSolid P → sArea (frontier P) = sArea (Metric.sphere c R) →
      vol P < vol (Metric.closedBall c R)

/-! ## Huainanzi -/

/-- Positions (branch index mod 12, `zi = 0`, `wu = 6`) of the male and female Dipper spirits `k` months after
the eleventh month: male one branch leftward, female one branch rightward each month. -/
def male (k : ℕ) : ZMod 12 := k
def female (k : ℕ) : ZMod 12 := -(k : ZMod 12)

/-- c47: they meet at `wu` in the fifth month (k = 6) and at `zi` in the eleventh (k = 12). -/
def c47 : Prop := male 6 = 6 ∧ female 6 = 6 ∧ male 12 = 0 ∧ female 12 = 0

/-- c49: sun `X` above `S` on flat ground, gnomon `FG`, shadow tip `T` (with `X, G, T` in line): if the shadow
equals the gnomon, the height equals the distance (from the shadow's end to the point under the sun). -/
def c49 : Prop :=
  ∀ S X F G T : Pt, Sbtw ℝ S F T → X ≠ S → G ≠ F → ∠ X S T = π / 2 → ∠ G F T = π / 2 →
    (line[ℝ, S, T]).SSameSide X G → Collinear ℝ {X, G, T} → dist F T = dist F G → dist X S = dist S T

end OldestOpen.Listed.r3u24.Blind
