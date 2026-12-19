import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
# Unit r1u04, half a: Hippocrates' lunes, Pythagorean testimonia, Antiphon, Hippias' quadratrix

Conventions.
- Plane geometry is in `OldestOpen.Euclid.Pt`; areas of figures are `OldestOpen.Euclid.area` (Lebesgue measure).
- `segR ρ θ` is the area of the segment of a circle of radius `ρ` cut off by a chord that subtends the central
  angle `θ` (`0 < θ < 2π`): sector minus triangle, `ρ² (θ - sin θ) / 2`. Two segments are *similar* when they have
  the same central angle. The chord of such a segment is `2 ρ sin (θ / 2)`.
- A *lune* on a chord is the region between two arcs on that chord, the inner segment lying inside the outer one;
  its area is (outer segment) − (inner segment).
- The area of a polygon inscribed in a circle of radius `ρ` is the sum of the triangles from the centre,
  `ρ² sin φ / 2` for a side subtending `φ` (taken with sign `-` for a side on the far side of the centre).
  The regular inscribed `m`-gon has area `polyArea m ρ = m ρ² sin (2π/m) / 2`.
- Quadratrix (Hippias): centre at the origin, radius (= side of the square) `a`. At time `τ ∈ [0,1)` the rotating
  radius makes the angle `π/2 · (1 - τ)` with the base and the descending side is at height `a (1 - τ)`; the
  generated point is their intersection, with abscissa `quadX a τ`. The point Θ where the curve "meets the base" is
  the limit of the generated point as `τ → 1⁻`.
-/

namespace OldestOpen.Listed.r1u04

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry InnerProductGeometry Real Filter Topology

/-- Segment of a circle of radius `ρ` on a chord subtending the central angle `θ`. -/
noncomputable def segR (ρ θ : ℝ) : ℝ := ρ ^ 2 * (θ - Real.sin θ) / 2

/-- Area of the regular `m`-gon inscribed in a circle of radius `ρ`. -/
noncomputable def polyArea (m : ℕ) (ρ : ℝ) : ℝ := (m : ℝ) * ρ ^ 2 * Real.sin (2 * π / m) / 2

/-- `ABCD` is a square (vertices in order). -/
def IsSq (A B C D : Pt) : Prop :=
  A ≠ B ∧ dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A ∧
    ∠ D A B = π / 2 ∧ ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- Abscissa of the point of the quadratrix generated at time `τ` (side `a`). -/
noncomputable def quadX (a τ : ℝ) : ℝ :=
  a * (1 - τ) * Real.cos (π / 2 * (1 - τ)) / Real.sin (π / 2 * (1 - τ))

private lemma area_ball (O : Pt) {r : ℝ} (hr : 0 ≤ r) : area (Metric.ball O r) = π * r ^ 2 := by
  unfold area
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, Real.pi_nonneg]
  try ring

/-- `hippocrates-of-chios-quadrature-of-lunes-a3`. "Taking away from the trapezium the rectilinear figure equal to
the lunes, and doubling the rest and squaring it, one has a square equal to the circle on AB: so the circle is
squared." Stated as its conclusion: from a circle (centre `O`, through `P`) a square equal to it can be constructed
with straightedge and compass. -/
def c01 : Prop :=
  ∀ O P : Pt, O ≠ P → ∃ A B C D : Pt, Constructible {O, P} A ∧ Constructible {O, P} B ∧
    Constructible {O, P} C ∧ Constructible {O, P} D ∧ IsSq A B C D ∧
    dist A B ^ 2 = area (Metric.ball O (dist P O))

/-- `hippocrates-of-chios-quadrature-of-lunes-h1`. "Similar segments of circles have the same ratio to one another
as the squares on their bases; he showed this by showing that the squares on the diameters have the same ratio as
the circles." -/
def c02 : Prop :=
  (∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
      area (Metric.ball O₁ r₁) / area (Metric.ball O₂ r₂) = (2 * r₁) ^ 2 / (2 * r₂) ^ 2) ∧
  (∀ ρ₁ ρ₂ θ : ℝ, 0 < ρ₁ → 0 < ρ₂ → 0 < θ → θ < 2 * π →
      segR ρ₁ θ / segR ρ₂ θ = (2 * ρ₁ * Real.sin (θ / 2)) ^ 2 / (2 * ρ₂ * Real.sin (θ / 2)) ^ 2)

/-- The arc of the segment `ACB` (the part of the circle about `O` through `A`, `B`, `C` lying on `C`'s side of the
chord `AB`), as a central angle in `(0, 2π)`: `∠AOB` when the centre is not on `C`'s side, `2π - ∠AOB` when it is.
The segment is then the `segR r (arcAng O A B C) / (π r²)` part of its circle. -/
noncomputable def arcAng (O A B C : Pt) : ℝ :=
  if 0 < inner ℝ (O - midpoint ℝ A B) (C - midpoint ℝ A B) then 2 * π - ∠ A O B else ∠ A O B

/-- `A`, `B`, `C` are three distinct points of the circle of radius `r` about `O`. -/
def OnCirc (O A B C : Pt) (r : ℝ) : Prop :=
  dist A O = r ∧ dist B O = r ∧ dist C O = r ∧ A ≠ B ∧ C ≠ A ∧ C ≠ B

/-- `hippocrates-of-chios-quadrature-of-lunes-h2`. "Similar segments are those that are the same part of the circle,
as semicircle to semicircle and third to third; therefore similar segments admit equal angles. The angles of all
semicircles are right, those of greater segments less than right, and by as much as the segments are greater than
semicircles, and those of lesser segments greater, and by as much as the segments are less." The segment `ACB` is
the part of the circle on `C`'s side of the chord `AB` (`M` its midpoint); it is a semicircle when `O = M`, greater
than a semicircle when `O` is on `C`'s side (`⟪O - M, C - M⟫ > 0`), less when on the other side. "By as much" is
read as: the greater the part of the circle, the smaller the angle. -/
def c03 : Prop :=
  (∀ (O A B C O' A' B' C' : Pt) (r r' : ℝ), OnCirc O A B C r → OnCirc O' A' B' C' r' →
      segR r (arcAng O A B C) / (π * r ^ 2) = segR r' (arcAng O' A' B' C') / (π * r' ^ 2) →
      ∠ A C B = ∠ A' C' B') ∧
  (∀ (O A B C : Pt) (r : ℝ), OnCirc O A B C r →
    (O = midpoint ℝ A B → ∠ A C B = π / 2) ∧
    (0 < inner ℝ (O - midpoint ℝ A B) (C - midpoint ℝ A B) → ∠ A C B < π / 2) ∧
    (inner ℝ (O - midpoint ℝ A B) (C - midpoint ℝ A B) < 0 → π / 2 < ∠ A C B)) ∧
  (∀ (O A B C O' A' B' C' : Pt) (r r' : ℝ), OnCirc O A B C r → OnCirc O' A' B' C' r' →
      segR r (arcAng O A B C) / (π * r ^ 2) < segR r' (arcAng O' A' B' C') / (π * r' ^ 2) →
      ∠ A' C' B' < ∠ A C B)

/-- `hippocrates-of-chios-quadrature-of-lunes-h3`. "About an isosceles right triangle ABΓ a semicircle is drawn, and
on the base AB a segment similar to those cut off by the sides; the lune is equal to the triangle. The lune, being
shown equal to the triangle, could be squared (Elements II.14)." The triangle `ACB` has its right angle at `C`; the
sides cut off segments of central angle `θ` in the semicircle (radius `AB/2`); the segment on `AB` with the same
angle has radius `R'`. The lune equals the triangle, and a square equal to the lune is constructible from `A, B, C`. -/
def c04 : Prop :=
  ∀ (A B C : Pt) (θ R' : ℝ), A ≠ B → dist C A = dist C B → ∠ A C B = π / 2 →
    0 < θ → θ ≤ π → dist C A = 2 * (dist A B / 2) * Real.sin (θ / 2) →
    0 < R' → dist A B = 2 * R' * Real.sin (θ / 2) →
    segR (dist A B / 2) π - segR R' θ = area (convexHull ℝ {A, B, C}) ∧
    ∃ W X Y Z : Pt, Constructible {A, B, C} W ∧ Constructible {A, B, C} X ∧
      Constructible {A, B, C} Y ∧ Constructible {A, B, C} Z ∧ IsSq W X Y Z ∧
      dist W X ^ 2 = segR (dist A B / 2) π - segR R' θ

/-- `hippocrates-of-chios-quadrature-of-lunes-h4`. "Let a trapezium be inscribed in a circle with three equal sides
and the greater parallel side three times each of them in square; on the greater side a segment similar to those
cut off by the equal sides. The lune has its outer arc greater than a semicircle and is equal to the trapezium."
Circle radius `R`, equal sides `s` subtending `α`, greater side `b`; the similar segment on `b` has radius `R'`;
the trapezium's height is `h`. -/
def c05 : Prop :=
  ∀ R α s b R' h : ℝ, 0 < R → 0 < α → 3 * α < 2 * π →
    s = 2 * R * Real.sin (α / 2) → b = 2 * R * Real.sin (3 * α / 2) → b ^ 2 = 3 * s ^ 2 →
    0 < R' → b = 2 * R' * Real.sin (α / 2) → 0 < h → h ^ 2 + ((b - s) / 2) ^ 2 = s ^ 2 →
    π < 3 * α ∧ segR R (3 * α) - segR R' α = (s + b) / 2 * h

/-- `hippocrates-of-chios-quadrature-of-lunes-h5`. "Let EZ verge to B with its square one and a half times the square
on the radius; the trapezium EKBH is inscribed in a circle, and a segment similar is circumscribed about EZH. The
lune is equal to the rectilinear figure of the three triangles BZH, BZK, EKZ." Outer circle radius `R₀` with
`EK = KB = BH` each subtending `α`; inner circle radius `R₁` with `EZ = ZH` each subtending `α` (similar
segments); both arcs on the chord `EH`. The figure is the trapezium `EKBH` less the triangle `EZH`. -/
def c06 : Prop :=
  ∀ R₀ R₁ α : ℝ, 0 < R₀ → 0 < R₁ → 0 < α → 3 * α < π →
    (2 * R₁ * Real.sin (α / 2)) ^ 2 = 3 / 2 * (2 * R₀ * Real.sin (α / 2)) ^ 2 →
    2 * R₀ * Real.sin (3 * α / 2) = 2 * R₁ * Real.sin α →
    segR R₀ (3 * α) - segR R₁ (2 * α) =
      R₀ ^ 2 * (3 * Real.sin α - Real.sin (3 * α)) / 2 - R₁ ^ 2 * (2 * Real.sin α - Real.sin (2 * α)) / 2

/-- `hippocrates-of-chios-quadrature-of-lunes-h6`. "That this lune has its outer arc less than a semicircle he shows
by the angle EKH, which is in the outer segment, being obtuse: since EZ is one and a half times the radius in
square, and EK is more than double KZ in square, EZ is greater in square than EK and KZ together; so the angle at K
is obtuse, and the segment in which it is is less than a semicircle." `K` centre, `E`, `B` on the circle of radius
`r`, `Z` on the perpendicular bisector of `KB` with `EZB` a straight line, `H` on `KZ` produced with `EH ∥ KB`, and
`Λ` the centre of the circle through `E, K, B, H`. The outer segment `EKH` is less than a semicircle: `Λ` lies on the
far side of `EH` from `K` (`⟪Λ - M, K - M⟫ < 0`, `M` the midpoint of `EH`). -/
def c07 : Prop :=
  ∀ (K B E Z H Λ : Pt) (r : ℝ), 0 < r → dist B K = r → dist E K = r → dist Z K = dist Z B → Sbtw ℝ E Z B →
    dist E Z ^ 2 = 3 / 2 * r ^ 2 → Sbtw ℝ K Z H → (line[ℝ, E, H]).Parallel (line[ℝ, K, B]) →
    dist K Λ = dist E Λ → dist B Λ = dist E Λ → dist H Λ = dist E Λ →
    2 * dist K Z ^ 2 < dist E K ^ 2 ∧ dist E K ^ 2 + dist K Z ^ 2 < dist E Z ^ 2 ∧ π / 2 < ∠ E K H ∧
    inner ℝ (Λ - midpoint ℝ E H) (K - midpoint ℝ E H) < 0

/-- The segment of the circle about `O` through `A`, cut off by the chord `AB`, on the side of `Q` (chord included). -/
def segOf (O A B Q : Pt) : Set Pt := {x | dist x O ≤ dist A O ∧ (line[ℝ, A, B]).WSameSide x Q}

/-- `A`, `B`, `Q` are three distinct points of the circle about `O`. -/
def OnArc3 (O A B Q : Pt) : Prop :=
  dist B O = dist A O ∧ dist Q O = dist A O ∧ A ≠ B ∧ Q ≠ A ∧ Q ≠ B

/-- `hippocrates-of-chios-quadrature-of-lunes-h7`. "So Hippocrates squared every lune, since he squared the lune with
outer arc a semicircle, greater and less than a semicircle." Stated (its mathematical claim): every lune, the outer
segment on `AB` through `Q₁` less the inner one through `Q₂`, has a square equal to it constructible from
`A, B, Q₁, Q₂`. False (Chebotarev, Dorodnov: only five squarable lunes); no proof here. -/
def c08 : Prop :=
  ∀ O₁ O₂ A B Q₁ Q₂ : Pt, OnArc3 O₁ A B Q₁ → OnArc3 O₂ A B Q₂ → (line[ℝ, A, B]).SSameSide Q₁ Q₂ →
    segOf O₂ A B Q₂ ⊆ segOf O₁ A B Q₁ →
    ∃ P R : Pt, Constructible {A, B, Q₁, Q₂} P ∧ Constructible {A, B, Q₁, Q₂} R ∧
      dist P R ^ 2 = area (segOf O₁ A B Q₁ \ segOf O₂ A B Q₂)

/-- `hippocrates-of-chios-quadrature-of-lunes-h8`. "Let two circles about centre K, the diameter of the outer six
times that of the inner in square; a hexagon in the inner; the lune on GHI together with the inner circle is equal
to the triangle GHI and the hexagon." Inner radius `r`, outer `R`; `GH`, `HI` subtend `π/3` in the outer circle,
`GI` subtends `2π/3`; the segment on `GI` similar to those on `GH`, `HI` has radius `R'`. -/
def c09 : Prop :=
  ∀ (K : Pt) (r R R' : ℝ), 0 < r → 0 < R → (2 * R) ^ 2 = 6 * (2 * r) ^ 2 → 0 < R' →
    2 * R * Real.sin (π / 3) = 2 * R' * Real.sin (π / 6) →
    segR R (2 * π / 3) - segR R' (π / 3) + area (Metric.ball K r) =
      R ^ 2 * Real.sin (2 * π / 3) / 2 + 6 * (r ^ 2 * Real.sin (π / 3) / 2)

/-- `early-pythagorean-mathematics-testimonia-pr-tiling`. "Only three polygons fill the place about a point: the
equilateral triangle, the square and the regular hexagon." A regular `n`-gon has angle `(n - 2)π/n`; `k` of them
fill the place about a point when they make four right angles. -/
def c11 : Prop :=
  {n : ℕ | 3 ≤ n ∧ ∃ k : ℕ, (k : ℝ) * (((n : ℝ) - 2) * π / n) = 2 * π} = {3, 4, 6}

/-- `early-pythagorean-mathematics-testimonia-pr-angle-sum`. "Every triangle has its interior angles equal to two
right angles." -/
def c12 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ A C B = π

/-- `hippocrates-of-chios-elements-reduction`. "If two mean proportionals in continued proportion are found between
two straight lines, of which the greater is double the less, the cube will be doubled." -/
def c15 : Prop :=
  ∀ a x y : ℝ, 0 < a → 0 < x → 0 < y → a / x = x / y → x / y = y / (2 * a) → x ^ 3 = 2 * a ^ 3

/-- `antiphon-quadrature-of-the-circle-c1`. "Bisecting each side of the inscribed polygon, he drew from the point of
section perpendiculars to the circumference, which bisect each the segment on its side, and joined the points to the
ends of the sides, making a polygon of twice the sides." For a side `AB` of a polygon inscribed in the circle about
`O` (not a diameter): the midpoint `M` and the point `P` where the perpendicular at `M` meets the arc of the segment
on `AB` (beyond `AB` from `O`) are constructible, and `PA = PB`. -/
def c16 : Prop :=
  ∀ O A B : Pt, dist A O = dist B O → A ≠ B → O ∉ line[ℝ, A, B] →
    ∃ M P : Pt, Constructible {O, A, B} M ∧ Constructible {O, A, B} P ∧ M = midpoint ℝ A B ∧
      inner ℝ (P - M) (B - A) = 0 ∧ dist P O = dist A O ∧ dist P A = dist P B ∧ (line[ℝ, A, B]).SOppSide P O

/-- `antiphon-quadrature-of-the-circle-c2`. "Inscribing an equilateral triangle, on each side he set up an isosceles
triangle with its apex on the circumference, and kept doing this." For each side `AB` (not a diameter) of a polygon
inscribed in the circle about `O`, an isosceles triangle `APB` with apex `P` on the circumference, outside the polygon
(beyond `AB` from `O`), is constructible. -/
def c17 : Prop :=
  ∀ O A B : Pt, dist A O = dist B O → A ≠ B → O ∉ line[ℝ, A, B] →
    ∃ P : Pt, Constructible {O, A, B} P ∧ dist P O = dist A O ∧ dist P A = dist P B ∧ (line[ℝ, A, B]).SOppSide P O

/-- `antiphon-quadrature-of-the-circle-a1`. "Doing this continually, the area being used up, a polygon will at some
time be inscribed in the circle whose sides, through their smallness, will coincide with the circumference." The
polygons are the `4·2ⁿ`-gons; one of them equals the circle. -/
def c18 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ n : ℕ, polyArea (4 * 2 ^ n) r = π * r ^ 2

/-- `antiphon-quadrature-of-the-circle-a2`. "Proceeding thus, the side of the last triangle, being a straight line,
will at some time coincide with the circumference." The sides of the `3·2ⁿ`-gons; one of them equals its arc. -/
def c19 : Prop :=
  ∀ r : ℝ, 0 < r → ∃ n : ℕ, 2 * r * Real.sin (π / (3 * 2 ^ n)) = 2 * π * r / (3 * 2 ^ n)

/-- `antiphon-quadrature-of-the-circle-a3`. "We can construct a square equal to any polygon, as we learned in the
Elements." A polygon is a rectilinear figure made of finitely many (nondegenerate) triangles. -/
def c20 : Prop :=
  ∀ T : Finset (Fin 3 → Pt), T.Nonempty → (∀ t ∈ T, AffineIndependent ℝ t) →
    ∃ A B C D : Pt,
      Constructible {p | ∃ t ∈ T, ∃ i, t i = p} A ∧ Constructible {p | ∃ t ∈ T, ∃ i, t i = p} B ∧
      Constructible {p | ∃ t ∈ T, ∃ i, t i = p} C ∧ Constructible {p | ∃ t ∈ T, ∃ i, t i = p} D ∧
      IsSq A B C D ∧ dist A B ^ 2 = area (⋃ t ∈ T, convexHull ℝ (Set.range t))

/-- `antiphon-quadrature-of-the-circle-a4`. "Since the polygon fitting the circle is equal to the circle, we shall
construct a square equal to the circle." Both parts: some inscribed `4·2ⁿ`-gon equals the circle, and a square
equal to the circle is constructible. -/
def c21 : Prop :=
  (∀ r : ℝ, 0 < r → ∃ n : ℕ, polyArea (4 * 2 ^ n) r = π * r ^ 2) ∧
  ∀ O P : Pt, O ≠ P → ∃ A B C D : Pt, Constructible {O, P} A ∧ Constructible {O, P} B ∧
    Constructible {O, P} C ∧ Constructible {O, P} D ∧ IsSq A B C D ∧
    dist A B ^ 2 = area (Metric.ball O (dist P O))

/-- `antiphon-quadrature-of-the-circle-a5`. "Cutting the plane between the straight line and the arc, we shall never
use it up nor reach the circumference" (Eudemus against Antiphon). Every inscribed regular polygon, whatever the
number of its sides, is less than the circle. -/
def c22 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ m : ℕ, 3 ≤ m → polyArea m r < π * r ^ 2

/-- `hippias-of-elis-quadratrix-symptoma`. "Whatever line AZE is drawn to the circumference, as the whole arc is to
ED, so is the line BA to ZΘ; this is evident from the generation." `Z` is the point generated at time `τ`; the
arc `ED` is `a φ` with `φ` the angle of `AZE`; `ZΘ` is its ordinate. -/
def c23 : Prop :=
  ∀ a τ ρ : ℝ, ∀ Z : ℝ × ℝ, 0 < a → 0 ≤ τ → τ < 1 → 0 < ρ →
    Z = (ρ * Real.cos (π / 2 * (1 - τ)), ρ * Real.sin (π / 2 * (1 - τ))) → Z.2 = a * (1 - τ) →
    (a * (π / 2)) / (a * (π / 2 * (1 - τ))) = a / Z.2

/-- `hippias-of-elis-quadratrix-rectification`. "If the quadratrix meets the base at Θ, then as the arc DEB is to
BC, so is BC to CΘ." -/
def c24 : Prop :=
  ∀ a L : ℝ, 0 < a → Tendsto (quadX a) (𝓝[<] 1) (𝓝 L) → (a * (π / 2)) / a = a / L

/-- `hippias-of-elis-quadratrix-quadrature`. "The third proportional to ΘC and CB is equal to the arc; four times it
is the circumference; and since the rectangle of the perimeter and the radius is double the circle, a square equal
to the circle is found." The last part: given the circle (centre `O`, `R` on it) and a straight line `OP` equal to the
circumference, a square equal to the circle is constructible from `O, R, P`. -/
def c25 : Prop :=
  ∀ (O : Pt) (a L : ℝ), 0 < a → Tendsto (quadX a) (𝓝[<] 1) (𝓝 L) →
    a ^ 2 / L = a * (π / 2) ∧ 4 * (a ^ 2 / L) = 2 * π * a ∧
    4 * (a ^ 2 / L) * a = 2 * area (Metric.ball O a) ∧
    ∀ R P : Pt, dist R O = a → dist P O = 4 * (a ^ 2 / L) →
      ∃ A B C D : Pt, Constructible {O, R, P} A ∧ Constructible {O, R, P} B ∧
        Constructible {O, R, P} C ∧ Constructible {O, R, P} D ∧ IsSq A B C D ∧
        dist A B ^ 2 = area (Metric.ball O a)

/-! ## Proofs -/

theorem c02_true : c02 := by
  have hπ := Real.pi_pos
  refine ⟨fun O₁ O₂ r₁ r₂ h1 h2 => ?_, fun ρ₁ ρ₂ θ h1 h2 hθ hθ2 => ?_⟩
  · rw [area_ball O₁ h1.le, area_ball O₂ h2.le]
    field_simp
  · unfold segR
    have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hk : 0 < θ - Real.sin θ := by linarith [Real.sin_lt hθ]
    field_simp

/-- For `A`, `B`, `C` on a circle about `O`: `⟪A - C, B - C⟫ = 2 ⟪O - M, C - M⟫`, `M` the midpoint of `AB`. -/
private lemma inner_key (O A B C : Pt) (hA : dist A O = dist C O) (hB : dist B O = dist C O) :
    inner ℝ (A - C) (B - C) = 2 * inner ℝ (O - midpoint ℝ A B) (C - midpoint ℝ A B) := by
  have hA' : ‖A - O‖ = dist C O := by rw [← dist_eq_norm]; exact hA
  have hB' : ‖B - O‖ = dist C O := by rw [← dist_eq_norm]; exact hB
  have hC' : ‖C - O‖ = dist C O := by rw [← dist_eq_norm]
  generalize dist C O = r at *
  have e1 : A - C = (A - O) - (C - O) := by abel
  have e2 : B - C = (B - O) - (C - O) := by abel
  have e3 : O - midpoint ℝ A B = (-(1 / 2 : ℝ)) • ((A - O) + (B - O)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have e4 : C - midpoint ℝ A B = (C - O) - (1 / 2 : ℝ) • ((A - O) + (B - O)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [e1, e2, e3, e4]
  generalize A - O = a at *
  generalize B - O = b at *
  generalize C - O = c at *
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hA', hB', hC']
  linarith [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]

private lemma c03_sides (O A B C : Pt) (r : ℝ) (hA : dist A O = r) (hB : dist B O = r) (hC : dist C O = r) :
    (O = midpoint ℝ A B → ∠ A C B = π / 2) ∧
    (0 < inner ℝ (O - midpoint ℝ A B) (C - midpoint ℝ A B) → ∠ A C B < π / 2) ∧
    (inner ℝ (O - midpoint ℝ A B) (C - midpoint ℝ A B) < 0 → π / 2 < ∠ A C B) := by
  have key := inner_key O A B C (hA.trans hC.symm) (hB.trans hC.symm)
  have hang : ∠ A C B = InnerProductGeometry.angle (A - C) (B - C) := rfl
  refine ⟨fun hOM => ?_, fun hpos => ?_, fun hneg => ?_⟩
  · rw [hang, ← inner_eq_zero_iff_angle_eq_pi_div_two, key, hOM, sub_self, inner_zero_left, mul_zero]
  · rw [hang]
    by_contra h
    push Not at h
    have := inner_nonpos_iff_pi_div_two_le_angle.2 h
    rw [key] at this
    linarith
  · rw [hang]
    exact inner_neg_iff_pi_div_two_lt_angle.1 (by rw [key]; linarith)

private lemma rpos_of {O A C : Pt} {r : ℝ} (hA : dist A O = r) (hC : dist C O = r) (hCA : C ≠ A) : 0 < r := by
  rcases (dist_nonneg (x := A) (y := O)).lt_or_eq with h | h
  · rwa [hA] at h
  · exfalso
    apply hCA
    have h1 : A = O := dist_eq_zero.1 h.symm
    have h2 : C = O := dist_eq_zero.1 (hC.trans (hA.symm.trans h.symm))
    rw [h1, h2]

/-- The inscribed angle: the angle in the segment `ACB` is `π` less half its arc. -/
private lemma inscribed (O A B C : Pt) (r : ℝ) (h : OnCirc O A B C r) :
    ∠ A C B = π - arcAng O A B C / 2 := by
  obtain ⟨hA, hB, hC, -, hCA, hCB⟩ := h
  have hr := rpos_of hA hC hCA
  have key := inner_key O A B C (hA.trans hC.symm) (hB.trans hC.symm)
  have nu : ‖A - O‖ = r := by rw [← dist_eq_norm]; exact hA
  have nv : ‖B - O‖ = r := by rw [← dist_eq_norm]; exact hB
  have nw : ‖C - O‖ = r := by rw [← dist_eq_norm]; exact hC
  have eAC : A - C = (A - O) - (C - O) := by abel
  have eBC : B - C = (B - O) - (C - O) := by abel
  have hG : ‖A - O‖ ^ 2 * ‖B - O‖ ^ 2 * ‖C - O‖ ^ 2 +
      2 * inner ℝ (A - O) (C - O) * inner ℝ (B - O) (C - O) * inner ℝ (A - O) (B - O) -
      ‖A - O‖ ^ 2 * inner ℝ (B - O) (C - O) ^ 2 - ‖B - O‖ ^ 2 * inner ℝ (A - O) (C - O) ^ 2 -
      ‖C - O‖ ^ 2 * inner ℝ (A - O) (B - O) ^ 2 = 0 := by
    simp only [Prop43to46Aux.norm_sq2, Prop43to46Aux.inner2, PiLp.sub_apply]; ring
  rw [nu, nv, nw] at hG
  have hnum : inner ℝ (A - C) (B - C) =
      inner ℝ (A - O) (B - O) - inner ℝ (A - O) (C - O) - inner ℝ (B - O) (C - O) + r ^ 2 := by
    rw [eAC, eBC]
    generalize A - O = u at *
    generalize B - O = v at *
    generalize C - O = w at *
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, nw, real_inner_comm w v]
    ring
  have hn1 : ‖A - C‖ ^ 2 = 2 * r ^ 2 - 2 * inner ℝ (A - O) (C - O) := by
    rw [eAC, norm_sub_sq_real, nu, nw]; ring
  have hn2 : ‖B - C‖ ^ 2 = 2 * r ^ 2 - 2 * inner ℝ (B - O) (C - O) := by
    rw [eBC, norm_sub_sq_real, nv, nw]; ring
  have p1 : 0 < ‖A - C‖ := norm_pos_iff.2 (sub_ne_zero.2 hCA.symm)
  have p2 : 0 < ‖B - C‖ := norm_pos_iff.2 (sub_ne_zero.2 hCB.symm)
  have hX : Real.cos (∠ A C B) = inner ℝ (A - C) (B - C) / (‖A - C‖ * ‖B - C‖) :=
    InnerProductGeometry.cos_angle _ _
  have hY : Real.cos (∠ A O B) = inner ℝ (A - O) (B - O) / (r * r) := by
    show Real.cos (InnerProductGeometry.angle (A - O) (B - O)) = _
    rw [InnerProductGeometry.cos_angle, nu, nv]
  have hD : (2 * r ^ 2 - 2 * inner ℝ (A - O) (C - O)) * (2 * r ^ 2 - 2 * inner ℝ (B - O) (C - O)) ≠ 0 := by
    rw [← hn1, ← hn2]; positivity
  have hX2 : Real.cos (∠ A C B) ^ 2 = 1 / 2 + Real.cos (∠ A O B) / 2 := by
    rw [hX, div_pow, mul_pow, hn1, hn2, hnum, hY]
    have e : 1 / 2 + inner ℝ (A - O) (B - O) / (r * r) / 2 =
        (r ^ 2 + inner ℝ (A - O) (B - O)) / (2 * r ^ 2) := by
      field_simp
    rw [e, div_eq_div_iff hD (by positivity)]
    linear_combination (-2) * hG
  have hY2 : Real.cos (∠ A O B / 2) ^ 2 = 1 / 2 + Real.cos (∠ A O B) / 2 := by
    rw [Real.cos_sq, show 2 * (∠ A O B / 2) = ∠ A O B by ring]
  have hpi := Real.pi_pos
  have h0 := EuclideanGeometry.angle_nonneg A O B
  have h1 := EuclideanGeometry.angle_le_pi A O B
  have hY0 : 0 ≤ Real.cos (∠ A O B / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hXm : Real.cos (∠ A C B) * (‖A - C‖ * ‖B - C‖) = inner ℝ (A - C) (B - C) := by
    rw [hX]; field_simp
  have hp12 : 0 < ‖A - C‖ * ‖B - C‖ := mul_pos p1 p2
  have k0 := EuclideanGeometry.angle_nonneg A C B
  have k1 := EuclideanGeometry.angle_le_pi A C B
  unfold arcAng
  split_ifs with hpos
  · rw [show π - (2 * π - ∠ A O B) / 2 = ∠ A O B / 2 by ring]
    have hXp : 0 < Real.cos (∠ A C B) := by
      by_contra hc
      push Not at hc
      nlinarith
    have heq : Real.cos (∠ A C B) = Real.cos (∠ A O B / 2) :=
      (pow_left_inj₀ hXp.le hY0 two_ne_zero).1 (hX2.trans hY2.symm)
    exact Real.injOn_cos ⟨k0, k1⟩ ⟨by linarith, by linarith⟩ heq
  · push Not at hpos
    have hXn : Real.cos (∠ A C B) ≤ 0 := by nlinarith
    have hsq : (Real.cos (∠ A C B) + Real.cos (∠ A O B / 2)) *
        (Real.cos (∠ A C B) - Real.cos (∠ A O B / 2)) = 0 := by
      linear_combination hX2 - hY2
    have heq : Real.cos (∠ A C B) = Real.cos (π - ∠ A O B / 2) := by
      rw [Real.cos_pi_sub]
      rcases mul_eq_zero.1 hsq with h | h
      · linarith
      · linarith
    exact Real.injOn_cos ⟨k0, k1⟩ ⟨by linarith, by linarith⟩ heq

private lemma sub_sin_strictMono : StrictMono (fun θ : ℝ => θ - Real.sin θ) := by
  intro x y hxy
  show x - Real.sin x < y - Real.sin y
  have hd : 0 < (y - x) / 2 := by linarith
  have hs := Real.sin_sub_sin y x
  have h1 : Real.sin ((y - x) / 2) * Real.cos ((y + x) / 2) ≤ |Real.sin ((y - x) / 2)| := by
    calc _ ≤ |Real.sin ((y - x) / 2) * Real.cos ((y + x) / 2)| := le_abs_self _
      _ = |Real.sin ((y - x) / 2)| * |Real.cos ((y + x) / 2)| := abs_mul _ _
      _ ≤ |Real.sin ((y - x) / 2)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = _ := mul_one _
  have h2 : |Real.sin ((y - x) / 2)| < (y - x) / 2 := by
    rw [abs_lt]
    refine ⟨?_, Real.sin_lt hd⟩
    by_cases h : (y - x) / 2 ≤ 1
    · have := Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_gt_three])
      linarith
    · linarith [Real.neg_one_le_sin ((y - x) / 2)]
  linarith

theorem c03_true : c03 := by
  have hπ := Real.pi_pos
  have hfrac : ∀ r θ : ℝ, 0 < r → segR r θ / (π * r ^ 2) = (θ - Real.sin θ) / (2 * π) := by
    intro r θ hr
    unfold segR
    field_simp
  refine ⟨fun O A B C O' A' B' C' r r' h h' heq => ?_, fun O A B C r h => c03_sides O A B C r h.1 h.2.1 h.2.2.1,
    fun O A B C O' A' B' C' r r' h h' hlt => ?_⟩
  · have hr := rpos_of h.1 h.2.2.1 h.2.2.2.2.1
    have hr' := rpos_of h'.1 h'.2.2.1 h'.2.2.2.2.1
    rw [hfrac _ _ hr, hfrac _ _ hr', div_left_inj₀ (by positivity)] at heq
    have h3 := sub_sin_strictMono.injective heq
    rw [inscribed O A B C r h, inscribed O' A' B' C' r' h', h3]
  · have hr := rpos_of h.1 h.2.2.1 h.2.2.2.2.1
    have hr' := rpos_of h'.1 h'.2.2.1 h'.2.2.2.2.1
    rw [hfrac _ _ hr, hfrac _ _ hr', div_lt_div_iff_of_pos_right (by positivity)] at hlt
    have h3 := sub_sin_strictMono.lt_iff_lt.1 hlt
    rw [inscribed O A B C r h, inscribed O' A' B' C' r' h']
    linarith

private lemma c04_alg : ∀ a c θ R' : ℝ, 0 < a → c ^ 2 = 2 * a ^ 2 → 0 < θ → θ ≤ π →
    a = 2 * (c / 2) * Real.sin (θ / 2) → 0 < R' → c = 2 * R' * Real.sin (θ / 2) →
    segR (c / 2) π - segR R' θ = a ^ 2 / 2 := by
  intro a c θ R' ha hc2 hθ hθπ hac hR' hcR
  have hS : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcpos : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  have hS2 : Real.sin (θ / 2) ^ 2 = 1 / 2 := by
    have : a ^ 2 = c ^ 2 * Real.sin (θ / 2) ^ 2 := by rw [hac]; ring
    rw [hc2] at this
    have h0 : a ^ 2 * (2 * Real.sin (θ / 2) ^ 2 - 1) = 0 := by linear_combination (-1 : ℝ) * this
    rcases mul_eq_zero.1 h0 with h | h
    · nlinarith
    · linarith
  have hcos : Real.cos θ = Real.cos (π / 2) := by
    rw [Real.cos_pi_div_two, show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    linarith
  have hθ' : θ = π / 2 :=
    Real.injOn_cos ⟨hθ.le, hθπ⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
  have hR2 : R' ^ 2 = a ^ 2 := by
    linear_combination (-(1 / 2) * (c + 2 * R' * Real.sin (θ / 2))) * hcR + (1 / 2) * hc2 +
      (-2 * R' ^ 2) * hS2
  unfold segR
  rw [hR2, hθ', Real.sin_pi, Real.sin_pi_div_two]
  linear_combination (π / 8) * hc2

private lemma det2_sq (u v : Pt) :
    Prop43to46Aux.det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2 := by
  rw [Prop43to46Aux.norm_sq2, Prop43to46Aux.norm_sq2, Prop43to46Aux.inner2]
  unfold Prop43to46Aux.det2
  ring

/-- Elements II.14 for one triangle: a square equal to a triangle is constructible from its vertices. -/
private lemma sq_of_tri {X Y Z : Pt} (h : AffineIndependent ℝ ![X, Y, Z]) :
    ∃ A B C D : Pt, Constructible {X, Y, Z} A ∧ Constructible {X, Y, Z} B ∧ Constructible {X, Y, Z} C ∧
      Constructible {X, Y, Z} D ∧ IsSq A B C D ∧ dist A B ^ 2 = area (convexHull ℝ {X, Y, Z}) := by
  have hdet := Prop43to46Aux.affInd_iff.1 h
  have hpos : 0 < area (convexHull ℝ {X, Y, Z}) := by
    rw [Prop43to46Aux.area_tri h]
    exact div_pos (abs_pos.2 hdet) two_pos
  obtain ⟨W, X', Y', Z', hW, hX, hY, hZ, h1, h2, h3, a1, a2, a3, a4, harea⟩ :=
    OldestOpen.Euclid.BookII.Prop14_true 1 ![X] ![Y] ![Z] one_pos
      (fun i => by simpa [Matrix.cons_val_fin_one] using h)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hU : (⋃ i : Fin 1, convexHull ℝ {![X] i, ![Y] i, ![Z] i}) = convexHull ℝ {X, Y, Z} := by
    ext p
    simp
  have hS : Set.range ![X] ∪ Set.range ![Y] ∪ Set.range ![Z] ⊆ {X, Y, Z} := by
    intro p hp
    simp only [Set.mem_union, Set.mem_range] at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ := hp <;> fin_cases i <;> simp
  rw [hU] at harea
  have hsq := Prop47to48Aux.area_square_on ⟨h1, h2, h3, a1, a2, a3, a4⟩
  have hWZ : dist W Z' = dist W X' := by rw [dist_comm, ← h3, ← h2, ← h1]
  refine ⟨W, X', Y', Z', hW.mono hS, hX.mono hS, hY.mono hS, hZ.mono hS,
    ⟨?_, h1, h2, h3, a1, a2, a3, a4⟩, ?_⟩
  · intro hWX
    have h0 : dist W Z' = 0 := by rw [hWZ, hWX, dist_self]
    rw [h0, harea] at hsq
    rw [hsq] at hpos
    norm_num at hpos
  · rw [← hWZ, ← hsq, harea]

theorem c04_true : c04 := by
  intro A B C θ R' hAB hCAB hang hθ hθπ hac hR' hcR
  have hu : inner ℝ (A - C) (B - C) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hang
  have nA : ‖A - C‖ = dist C A := by rw [← dist_eq_norm, dist_comm]
  have nB : ‖B - C‖ = dist C A := by rw [← dist_eq_norm, dist_comm, ← hCAB]
  have hCA : C ≠ A := by
    intro h
    have h1 : dist C B = 0 := by rw [← hCAB, h, dist_self]
    exact hAB (h.symm.trans (dist_eq_zero.1 h1))
  have ha : 0 < dist C A := dist_pos.2 hCA
  have hc2 : dist A B ^ 2 = 2 * dist C A ^ 2 := by
    rw [dist_eq_norm, show A - B = (A - C) - (B - C) by abel, norm_sub_sq_real, hu, nA, nB]; ring
  have hL := c04_alg (dist C A) (dist A B) θ R' ha hc2 hθ hθπ hac hR' hcR
  have hdet : Prop43to46Aux.det2 (B - A) (C - A) = Prop43to46Aux.det2 (A - C) (B - C) := by
    unfold Prop43to46Aux.det2; simp only [PiLp.sub_apply]; ring
  have hdsq : Prop43to46Aux.det2 (B - A) (C - A) ^ 2 = (dist C A ^ 2) ^ 2 := by
    rw [hdet, det2_sq, hu, nA, nB]; ring
  have habs : |Prop43to46Aux.det2 (B - A) (C - A)| = dist C A ^ 2 := by
    rw [← Real.sqrt_sq_eq_abs, hdsq, Real.sqrt_sq (by positivity)]
  have hind : AffineIndependent ℝ ![A, B, C] := by
    refine Prop43to46Aux.affInd_iff.2 (fun h0 => ?_)
    rw [h0, abs_zero] at habs
    have : 0 < dist C A ^ 2 := by positivity
    linarith
  have harea : area (convexHull ℝ {A, B, C}) = dist C A ^ 2 / 2 := by
    rw [Prop43to46Aux.area_tri hind, habs]
  refine ⟨by rw [hL, harea], ?_⟩
  obtain ⟨W, X, Y, Z, hW, hX, hY, hZ, hsq, hd⟩ := sq_of_tri hind
  exact ⟨W, X, Y, Z, hW, hX, hY, hZ, hsq, by rw [hd, harea, hL]⟩

theorem c05_true : c05 := by
  intro R α s b R' h hR hα hα2 hs hb hbs hR' hR'b hh hh2
  set S := Real.sin (α / 2) with hSdef
  set C := Real.cos (α / 2) with hCdef
  have hSpos : 0 < S := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hCpos : 0 < C := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h3 : Real.sin (3 * α / 2) = 3 * S - 4 * S ^ 3 := by
    rw [show 3 * α / 2 = 3 * (α / 2) by ring, Real.sin_three_mul]
  set t := Real.sqrt 3 with htdef
  have ht2 : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htpos : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have hq : (3 - 4 * S ^ 2) ^ 2 = 3 := by
    rw [hs, hb, h3] at hbs
    have hRS : 0 < (2 * R * S) ^ 2 := by positivity
    nlinarith
  have hSt : 3 - 4 * S ^ 2 = t := by
    have hfac : (3 - 4 * S ^ 2 - t) * (3 - 4 * S ^ 2 + t) = 0 := by linear_combination hq - ht2
    rcases mul_eq_zero.1 hfac with h1 | h1
    · linarith
    · nlinarith
  have hS2 : S ^ 2 = (3 - t) / 4 := by linarith
  have hC2 : C ^ 2 = (1 + t) / 4 := by linarith
  have hbt : b = 2 * R * S * t := by rw [hb, h3]; linear_combination (2 * R * S) * hSt
  refine ⟨?_, ?_⟩
  · have hcos3 : Real.cos (3 * (α / 2)) = C * (t - 2) := by
      rw [Real.cos_three_mul]; linear_combination C * (4 : ℝ) * hC2
    have hneg : Real.cos (3 * (α / 2)) < 0 := by
      rw [hcos3]; apply mul_neg_of_pos_of_neg hCpos; nlinarith
    by_contra hle
    push Not at hle
    have := Real.cos_nonneg_of_mem_Icc (x := 3 * (α / 2)) ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith
  · have hR'eq : R' = R * t := by
      have : 2 * R' * S = 2 * R * S * t := by rw [← hR'b, hbt]
      have h2S : (0 : ℝ) < 2 * S := by positivity
      nlinarith
    have hR'2 : R' ^ 2 = 3 * R ^ 2 := by rw [hR'eq, mul_pow, ht2]; ring
    have hh2' : h ^ 2 = 2 * t * R ^ 2 * S ^ 2 := by
      rw [hs, hbt] at hh2
      linear_combination hh2 - R ^ 2 * S ^ 2 * ht2
    have key : ((1 + t) * h) ^ 2 = (16 * R * S ^ 2 * C ^ 3) ^ 2 := by
      have e : (16 * R * S ^ 2 * C ^ 3) ^ 2 = 256 * R ^ 2 * S ^ 2 * S ^ 2 * (C ^ 2) ^ 3 := by ring
      rw [e, hC2, hS2]
      rw [hS2] at hh2'
      linear_combination (1 + t) ^ 2 * hh2' + (R ^ 2 * (1 + t) ^ 2 * (3 - t) / 4) * ht2
    have heq : (1 + t) * h = 16 * R * S ^ 2 * C ^ 3 :=
      (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 key
    have h3a := Real.sin_three_mul α
    have h2x : Real.sin α = 2 * S * C := by
      rw [show α = 2 * (α / 2) by ring, Real.sin_two_mul]
    unfold segR
    rw [hR'2, h3a, h2x, hbt, hs]
    linear_combination (-(R * S)) * heq

theorem c06_true : c06 := by
  intro R₀ R₁ α h0 h1 hα hα3 hz _
  have hS : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hR : R₁ ^ 2 = 3 / 2 * R₀ ^ 2 := by
    have hS2 : 0 < (2 * Real.sin (α / 2)) ^ 2 := by positivity
    have : (2 * Real.sin (α / 2)) ^ 2 * (R₁ ^ 2 - 3 / 2 * R₀ ^ 2) = 0 := by linear_combination hz
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  unfold segR
  linear_combination (-(α - Real.sin α)) * hR

private lemma c07_core : ∀ (K B E Z : Pt) (r : ℝ), 0 < r → dist B K = r → dist E K = r → dist Z K = dist Z B →
    Sbtw ℝ E Z B → dist E Z ^ 2 = 3 / 2 * r ^ 2 →
    2 * dist K Z ^ 2 < dist E K ^ 2 ∧ dist E K ^ 2 + dist K Z ^ 2 < dist E Z ^ 2 ∧ π / 2 < ∠ E K Z := by
  intro K B E Z r hr hB hE hZ hsb hEZ
  have hin : Z ∈ line[ℝ, E, B] := hsb.wbtw.mem_affineSpan
  have hpow := mul_dist_eq_abs_sub_sq_dist hin (show dist E K = dist B K by rw [hE, hB])
  have hlt := hsb.dist_lt_max_dist K
  rw [hE, hB, max_self] at hlt
  set d := dist Z K with hd
  set e := dist E Z with he
  have hBZ : dist B Z = d := by rw [dist_comm, ← hZ]
  rw [hBZ, hB] at hpow
  have hd0 : 0 ≤ d := dist_nonneg
  have he0 : 0 ≤ e := dist_nonneg
  rw [abs_of_pos (by nlinarith)] at hpow
  have h2d : 2 * d ^ 2 < r ^ 2 := by
    by_contra hc
    push Not at hc
    have hdpos : 0 < d := by
      by_contra h0; push Not at h0
      have : d = 0 := le_antisymm h0 hd0
      rw [this] at hc; nlinarith
    have hed : e ≤ d := by nlinarith
    have : e ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ he0 hed 2
    nlinarith
  have hKZ : dist K Z = d := dist_comm K Z
  refine ⟨by rw [hKZ, hE]; exact h2d, by rw [hE, hKZ, hEZ]; nlinarith, ?_⟩
  have hcos := law_cos E K Z
  rw [hE, ← hd] at hcos
  have hneg : Real.cos (∠ E K Z) < 0 := by
    by_contra hc
    push Not at hc
    have : 0 ≤ 2 * r * d * Real.cos (∠ E K Z) := by positivity
    nlinarith
  by_contra hle
  push Not at hle
  have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, angle_nonneg E K Z], hle⟩
  linarith

theorem c07_true : c07 := by
  intro K B E Z H Λ r hr hB hE hZ hsb hEZ hKZH _ hKΛ _ hHΛ
  obtain ⟨h1, h2, h3⟩ := c07_core K B E Z r hr hB hE hZ hsb hEZ
  have hang : ∠ E K Z = ∠ E K H := hKZH.angle_eq_right E
  have hobt : π / 2 < ∠ E K H := hang ▸ h3
  refine ⟨h1, h2, hobt, ?_⟩
  have key := inner_key Λ E H K hKΛ.symm (hHΛ.trans hKΛ.symm)
  have hneg : inner ℝ (E - K) (H - K) < 0 := inner_neg_iff_pi_div_two_lt_angle.2 hobt
  rw [key] at hneg
  linarith

theorem c09_true : c09 := by
  intro K r R R' hr hR hdiam hR' hchord
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin3 : Real.sin (π / 3) = Real.sqrt 3 / 2 := by
    rw [show π / 3 = π / 2 - π / 6 by ring, Real.sin_pi_div_two_sub, Real.cos_pi_div_six]
  have hsin23 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, hsin3]
  rw [hsin3, Real.sin_pi_div_six] at hchord
  have hR'2 : R' ^ 2 = 3 * R ^ 2 := by
    linear_combination (-(R' + R * Real.sqrt 3)) * hchord + R ^ 2 * hs3
  have hR2 : R ^ 2 = 6 * r ^ 2 := by linear_combination (1 / 4) * hdiam
  unfold segR
  rw [area_ball K hr.le, hsin3, hsin23]
  linear_combination (-(π / 3 - Real.sqrt 3 / 2) / 2) * hR'2 +
    ((Real.sqrt 3 - π / 3) / 2 - Real.sqrt 3 / 4) * hR2

theorem c11_true : c11 := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, k, hk⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    push_cast at hk
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have e : ((k : ℝ) * ((m : ℝ) + 2 - 2) * π - 2 * π * ((m : ℝ) + 2)) / ((m : ℝ) + 2) =
        (k : ℝ) * (((m : ℝ) + 2 - 2) * π / ((m : ℝ) + 2)) - 2 * π := by
      field_simp
    rw [hk, sub_self, div_eq_zero_iff] at e
    have h2 : (k : ℝ) * m = 2 * (m + 2) := by
      rcases e with e | e
      · have : ((k : ℝ) * m - 2 * (m + 2)) * π = 0 := by linear_combination e
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact absurd h Real.pi_ne_zero
      · linarith
    have h3 : k * m = 2 * (m + 2) := by exact_mod_cast h2
    have hm : m ≤ 4 := by
      by_contra hc
      push Not at hc
      rcases le_or_gt k 2 with hk2 | hk2
      · nlinarith
      · nlinarith
    interval_cases m <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by norm_num, 6, by push_cast; ring⟩
    · exact ⟨by norm_num, 4, by push_cast; ring⟩
    · exact ⟨by norm_num, 3, by push_cast; ring⟩

theorem c12_true : c12 := by
  intro A B C hT
  have hBA : B ≠ A := by
    intro h
    have := hT.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
    simp [h] at this
  have := angle_add_angle_add_angle_eq_pi C hBA
  rw [angle_comm B C A, angle_comm C A B] at this
  linarith

theorem c15_true : c15 := by
  intro a x y ha hx hy h1 h2
  have e1 : a * y = x * x := (div_eq_div_iff hx.ne' hy.ne').1 h1
  have e2 : x * (2 * a) = y * y := (div_eq_div_iff hy.ne' (by positivity)).1 h2
  have : x * (x ^ 3 - 2 * a ^ 3) = 0 := by
    linear_combination (-(x ^ 2 + a * y)) * e1 + (-a ^ 2) * e2
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- For a chord `AB` (not a diameter) of the circle about `O`: the point `P` where the perpendicular from the
midpoint `M` of `AB` meets the arc beyond `AB` is constructible, with `PA = PB`. -/
private lemma arc_far (O A B : Pt) (hA : dist A O = dist B O) (hAB : A ≠ B) (hO : O ∉ line[ℝ, A, B]) :
    ∃ P : Pt, Constructible {O, A, B} P ∧ dist P O = dist A O ∧ dist P A = dist P B ∧
      (line[ℝ, A, B]).SOppSide P O ∧ inner ℝ (P - midpoint ℝ A B) (B - A) = 0 := by
  have hOS : Constructible {O, A, B} O := .base (by simp)
  have hAS : Constructible {O, A, B} A := .base (by simp)
  have hBS : Constructible {O, A, B} B := .base (by simp)
  have hMS := Prop09to12Aux.constructible_midpoint hAS hBS hAB
  have hM : midpoint ℝ A B ∈ line[ℝ, A, B] := AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hOM : O ≠ midpoint ℝ A B := fun h => hO (h ▸ hM)
  have hMA : dist A (midpoint ℝ A B) = dist B (midpoint ℝ A B) := by
    rw [dist_comm, dist_midpoint_left, dist_comm B, dist_midpoint_right]
  have hperp : inner ℝ (midpoint ℝ A B - O) (B - A) = 0 := by
    have := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq hA hMA
    simpa using this
  have hAM : 0 < dist A (midpoint ℝ A B) := by
    rw [dist_left_midpoint]
    have h2 : (0 : ℝ) < ‖(2 : ℝ)‖⁻¹ := by norm_num
    exact mul_pos h2 (dist_pos.2 hAB)
  have hsq : dist A O ^ 2 = dist A (midpoint ℝ A B) ^ 2 + dist (midpoint ℝ A B) O ^ 2 := by
    have e : A - O = (A - midpoint ℝ A B) + (midpoint ℝ A B - O) := by abel
    have e2 : A - midpoint ℝ A B = (-(1 / 2 : ℝ)) • (B - A) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [dist_eq_norm A O, dist_eq_norm A (midpoint ℝ A B), dist_eq_norm (midpoint ℝ A B) O, e,
      norm_add_sq_real, e2, real_inner_smul_left, real_inner_comm, hperp]
    ring
  have hlt : dist (midpoint ℝ A B) O < dist A O := by
    by_contra hc
    push Not at hc
    nlinarith [dist_nonneg (x := A) (y := O)]
  have hd : 0 < dist (midpoint ℝ A B) O := dist_pos.2 hOM.symm
  have hOperp : O ∈ AffineSubspace.perpBisector A B := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm, hA, dist_comm]
  have hMperp : midpoint ℝ A B ∈ AffineSubspace.perpBisector A B := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_comm, hMA, dist_comm]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = dist A O / dist (midpoint ℝ A B) O := ⟨_, rfl⟩
  have ht1 : 1 < t := by rw [ht]; exact (one_lt_div hd).2 hlt
  obtain ⟨P, hP⟩ : ∃ P : Pt, P = AffineMap.lineMap O (midpoint ℝ A B) t := ⟨_, rfl⟩
  have hPline : P ∈ line[ℝ, O, midpoint ℝ A B] := hP ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hPO : dist P O = dist A O := by
    rw [hP, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (by linarith), dist_comm O, ht]
    field_simp
  have hPS : Constructible {O, A, B} P := .lineCircle hOS hMS hOS hAS hOM hPline hPO
  have hPperp : P ∈ AffineSubspace.perpBisector A B := hP ▸ AffineMap.lineMap_mem _ hOperp hMperp
  have hPAB := AffineSubspace.mem_perpBisector_iff_dist_eq.1 hPperp
  have hsbt : Sbtw ℝ O (midpoint ℝ A B) P := by
    refine ⟨⟨1 / t, ⟨by positivity, ?_⟩, ?_⟩, hOM.symm, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · show AffineMap.lineMap O P (1 / t) = midpoint ℝ A B
      rw [hP, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, smul_smul]
      rw [one_div_mul_cancel (by linarith : t ≠ 0), one_smul, sub_add_cancel]
    · intro hMP
      have : dist (midpoint ℝ A B) O = dist A O := by rw [hMP]; exact hPO
      linarith
  have hopp : (line[ℝ, A, B]).SOppSide P O :=
    AffineSubspace.sOppSide_comm.1 (hsbt.sOppSide_of_notMem_of_mem hO hM)
  refine ⟨P, hPS, hPO, hPAB, hopp, ?_⟩
  have hPd : dist A P = dist B P := by rw [dist_comm, hPAB, dist_comm]
  have := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq hMA hPd
  simpa using this

theorem c16_true : c16 := by
  intro O A B hA hAB hO
  obtain ⟨P, hPS, hPO, hPAB, hopp, hperp⟩ := arc_far O A B hA hAB hO
  have hAS : Constructible {O, A, B} A := .base (by simp)
  have hBS : Constructible {O, A, B} B := .base (by simp)
  exact ⟨midpoint ℝ A B, P, Prop09to12Aux.constructible_midpoint hAS hBS hAB, hPS, rfl, hperp, hPO, hPAB, hopp⟩

theorem c17_true : c17 := by
  intro O A B hA hAB hO
  obtain ⟨P, hPS, hPO, hPAB, hopp, -⟩ := arc_far O A B hA hAB hO
  exact ⟨P, hPS, hPO, hPAB, hopp⟩

private lemma poly_lt (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) : polyArea m r < π * r ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Real.sin_lt (x := 2 * π / m) (by positivity)
  have h2 : (m : ℝ) * Real.sin (2 * π / m) < 2 * π := by
    calc (m : ℝ) * Real.sin (2 * π / m) < m * (2 * π / m) := mul_lt_mul_of_pos_left h1 hm'
      _ = 2 * π := by field_simp
  unfold polyArea
  have e : (m : ℝ) * r ^ 2 * Real.sin (2 * π / m) / 2 = r ^ 2 * ((m : ℝ) * Real.sin (2 * π / m)) / 2 := by
    ring
  rw [e]
  nlinarith [mul_lt_mul_of_pos_left h2 (pow_pos hr 2)]

theorem c18_false : ¬ c18 := by
  intro h
  obtain ⟨n, hn⟩ := h 1 one_pos
  have := poly_lt (4 * 2 ^ n) (by positivity) 1 one_pos
  linarith

theorem c19_false : ¬ c19 := by
  intro h
  obtain ⟨n, hn⟩ := h 1 one_pos
  have hm : (0 : ℝ) < 3 * 2 ^ n := by positivity
  have h1 := Real.sin_lt (x := π / (3 * 2 ^ n)) (by positivity)
  have : 2 * 1 * Real.sin (π / (3 * 2 ^ n)) < 2 * π * 1 / (3 * 2 ^ n) := by
    rw [show 2 * π * 1 / (3 * 2 ^ n) = 2 * (π / (3 * 2 ^ n)) by ring]
    linarith
  linarith

theorem c21_false : ¬ c21 := fun h => c18_false h.1

theorem c22_true : c22 := fun r hr m hm => poly_lt m (by omega) r hr

theorem c23_true : c23 := by
  intro a τ ρ Z ha hτ hτ1 hρ _ hZ2
  rw [hZ2]
  have h1 : 0 < 1 - τ := by linarith
  have hπ := Real.pi_pos
  field_simp

private lemma quad_lim (a : ℝ) : Tendsto (quadX a) (𝓝[<] 1) (𝓝 (2 * a / π)) := by
  have hπ := Real.pi_pos
  set g : ℝ → ℝ := fun τ => 2 * a / π * Real.cos (π / 2 * (1 - τ)) / Real.sinc (π / 2 * (1 - τ)) with hg
  have hu : Continuous fun τ : ℝ => π / 2 * (1 - τ) := by fun_prop
  have hgc : ContinuousAt g 1 := by
    apply ContinuousAt.div
    · exact (continuous_const.mul (Real.continuous_cos.comp hu)).continuousAt
    · exact (Real.continuous_sinc.comp hu).continuousAt
    · show Real.sinc (π / 2 * (1 - 1)) ≠ 0
      rw [show π / 2 * (1 - 1 : ℝ) = 0 by ring, Real.sinc_zero]
      norm_num
  have hg1 : g 1 = 2 * a / π := by simp [hg, Real.sinc_zero]
  have hlim : Tendsto g (𝓝[<] 1) (𝓝 (2 * a / π)) := hg1 ▸ hgc.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
  have hu0 : 0 < π / 2 * (1 - τ) := by nlinarith [hτ.2]
  have hsin : 0 < Real.sin (π / 2 * (1 - τ)) :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (by nlinarith [hτ.1])
  simp only [hg, quadX, Real.sinc_of_ne_zero hu0.ne']
  field_simp

theorem c24_true : c24 := by
  intro a L ha hL
  have := tendsto_nhds_unique hL (quad_lim a)
  subst this
  have hπ := Real.pi_pos
  field_simp

theorem c25_true : c25 := by
  intro O a L ha hL
  have hπ := Real.pi_pos
  have := tendsto_nhds_unique hL (quad_lim a)
  subst this
  have hq : a ^ 2 / (2 * a / π) = a * (π / 2) := by field_simp
  rw [area_ball O ha.le, hq]
  refine ⟨rfl, by ring, by ring, ?_⟩
  intro R P hR hP
  have hP' : dist P O = 2 * π * a := by rw [hP]; ring
  have hOS : Constructible {O, R, P} O := .base (by simp)
  have hRS : Constructible {O, R, P} R := .base (by simp)
  have hPS : Constructible {O, R, P} P := .base (by simp)
  have hPO : P ≠ O := by
    intro h
    rw [h, dist_self] at hP'
    nlinarith [mul_pos hπ ha]
  obtain ⟨D, hD⟩ : ∃ D : Pt, D = O - (P - O) := ⟨_, rfl⟩
  have hDline : D ∈ line[ℝ, O, P] := by
    have : D = AffineMap.lineMap O P (-1 : ℝ) := by
      rw [hD, AffineMap.lineMap_apply]; simp only [vsub_eq_sub, vadd_eq_add]; module
    rw [this]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hDO : dist D O = dist P O := by
    rw [hD, dist_eq_norm, dist_eq_norm, show O - (P - O) - O = -(P - O) by abel, norm_neg]
  have hDS : Constructible {O, R, P} D := .lineCircle hOS hPS hOS hPS (Ne.symm hPO) hDline hDO
  have hDP : D ≠ P := by
    intro h
    have h' : O - (P - O) = P := by rw [← hD]; exact h
    have e : (2 : ℝ) • (P - O) = 0 := by
      calc (2 : ℝ) • (P - O) = P - (O - (P - O)) := by module
        _ = 0 := by rw [h', sub_self]
    have : P - O = 0 := (smul_eq_zero.1 e).resolve_left two_ne_zero
    exact hPO (sub_eq_zero.1 this)
  obtain ⟨w, hw, hn⟩ := Prop09to12Aux.exists_apex_vector D P
  have hES := Prop09to12Aux.constructible_apex hDS hPS hDP hw hn
  have hmid : midpoint ℝ D P = O := by rw [midpoint_eq_smul_add, invOf_eq_inv, hD]; module
  rw [hmid] at hES
  have hPD : P - D = (2 : ℝ) • (P - O) := by rw [hD]; module
  have hwP : inner ℝ w (P - O) = 0 := by
    rw [hPD, inner_smul_right] at hw
    linarith
  have hnP : ‖P - O‖ = 2 * π * a := by rw [← dist_eq_norm]; exact hP'
  have hwn : ‖w‖ ^ 2 = 3 * (2 * π * a) ^ 2 := by
    rw [hn, hPD, norm_smul, hnP]; norm_num; ring
  have hw0 : 0 < ‖w‖ := by
    have : (0 : ℝ) < ‖w‖ ^ 2 := by rw [hwn]; positivity
    nlinarith [norm_nonneg w]
  have hOE : O ≠ O + w := by
    intro h
    have : w = 0 := by
      have := congrArg (fun x => x - O) h
      simpa using this.symm
    rw [this, norm_zero] at hw0
    exact lt_irrefl _ hw0
  obtain ⟨Q, hQ⟩ : ∃ Q : Pt, Q = AffineMap.lineMap O (O + w) (a / ‖w‖) := ⟨_, rfl⟩
  have hQline : Q ∈ line[ℝ, O, O + w] := hQ ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hQO : dist Q O = dist R O := by
    rw [hQ, dist_lineMap_left, dist_self_add_right, Real.norm_eq_abs, abs_of_pos (by positivity), hR]
    field_simp
  have hQS : Constructible {O, R, P} Q := .lineCircle hOS hES hOS hRS hOE hQline hQO
  have hQv : Q - O = (a / ‖w‖) • w := by
    rw [hQ, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, add_sub_cancel_right]
  have hnQ : ‖Q - O‖ = a := by rw [← dist_eq_norm, hQO, hR]
  have hinQ : inner ℝ (P - O) (Q - O) = 0 := by
    rw [hQv, inner_smul_right, real_inner_comm, hwP, mul_zero]
  have hdsq : Prop43to46Aux.det2 (P - O) (Q - O) ^ 2 = (2 * π * a * a) ^ 2 := by
    rw [det2_sq, hinQ, hnP, hnQ]; ring
  have habs : |Prop43to46Aux.det2 (P - O) (Q - O)| = 2 * π * a * a := by
    rw [← Real.sqrt_sq_eq_abs, hdsq, Real.sqrt_sq (by positivity)]
  have hind : AffineIndependent ℝ ![O, P, Q] := by
    refine Prop43to46Aux.affInd_iff.2 (fun h0 => ?_)
    rw [h0, abs_zero] at habs
    have : 0 < 2 * π * a * a := by positivity
    linarith
  have harea : area (convexHull ℝ {O, P, Q}) = π * a ^ 2 := by
    rw [Prop43to46Aux.area_tri hind, habs]; ring
  obtain ⟨A₁, B₁, C₁, D₁, hA₁, hB₁, hC₁, hD₁, hsq, hd⟩ := sq_of_tri hind
  have hT : ∀ t ∈ ({O, P, Q} : Set Pt), Constructible {O, R, P} t := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    exacts [hOS, hPS, hQS]
  exact ⟨A₁, B₁, C₁, D₁, BookII.constr_trans hT hA₁, BookII.constr_trans hT hB₁,
    BookII.constr_trans hT hC₁, BookII.constr_trans hT hD₁, hsq, hd.trans harea⟩

end OldestOpen.Listed.r1u04
