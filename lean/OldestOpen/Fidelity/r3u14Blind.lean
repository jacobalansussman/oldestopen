import Mathlib
import OldestOpen.Euclid.Basic

/-!
# r3u14 (blind): Archimedes, *On Spirals* (c01–c25) and *Quadrature of the Parabola* (c26–c50)

Statements only. Conventions not fixed by the rules:

* Spiral (On Spirals, def. 1–7). A spiral is given by its origin `O`, an orthonormal frame `u, v` (the initial
  line is the ray from `O` along `u`; the rotation goes from `u` towards `v`, so the forward side of a line from
  `O` is the side into which it turns) and the length `c > 0` of the first line. Its point at rotation angle
  `θ ≥ 0` is `sp θ = O + (cθ/2π)(cos θ u + sin θ v)`. The spiral of the `n`-th turn is `θ ∈ [2π(n-1), 2πn]`; the
  `n`-th line has length `n c`; the `n`-th circle has centre `O` and radius `n c`.
* "The area bounded by the spiral of the n-th turn and the n-th line" (def. 5) is the region swept by the radius
  vector during the n-th turn (this is the reading of Props. 24–25, as the proof of Prop. 27 shows: there `KΛ`
  is the area of Prop. 25). In Prop. 27 "the areas" are the successive additions `K, Λ, M, …` of that proof.
* A line touches the spiral at `p` (Archimedes' "meets and does not cut") when `p` is on the line and on the
  spiral and the spiral near `p` lies on one closed side of the line. The whole spiral (all turns) is used, so the
  end of a turn is an interior point of the curve, as in Props. 18–19.
* Arcs "taken forward" from angle `φ₀` to angle `φ₁` on a circle of radius `R` have length
  `R * toIcoMod two_pi_pos 0 (φ₁ - φ₀)`.
* "Lines making equal angles with one another" (Prop. 12): equal angles of rotation between successive lines (R8).
* Figures "of similar sectors" (Props. 21–23): finite unions of sectors centred at the origin with equal central
  angles, consecutive in angle; "circumscribed" / "inscribed" = containing / contained.
* Parabola ("section of a right-angled cone"): `par x = V + x e + (x²/ℓ) w` with `e, w` orthonormal, `ℓ > 0`;
  the diameter direction is `w`; the tangent at `par x` is the line through it with direction `e + (2x/ℓ) w`.
  The segment on chord `par a par c` is the convex hull of the arc; its height is the greatest distance of the arc
  from the base.
* Balance (Props. 6–13): the beam `AC` with midpoint `B` as fulcrum; a figure `T` hung "as it lies" balances a
  magnitude `F` hung at `A` when its moment about `B` along the beam equals `F · AB` (law of the lever), the
  moment being `∫_T ⟪x - B, (C - B)/|BC|⟫`. A point is "on the perpendicular at P" when `⟪X - P, C - B⟫ = 0`.
  Centre of gravity = centroid of the region. In Prop. 10, `E` "cuts" `BH` internally.
* Solids live in `E3 := EuclideanSpace ℝ (Fin 3)` with Lebesgue volume. Cone and cylinder are right (Euclid XI
  defs. 18, 21); a pyramid / prism has as base a finite union of triangles in a plane.
* Prop. 8/9: the point on the tangent is the meeting with the line from the centre; in Prop. 9 the chord is
  produced beyond the point of contact `C`.
-/

namespace OldestOpen.Listed.r3u14.Blind

open OldestOpen.Euclid EuclideanGeometry Real MeasureTheory

noncomputable section

/-! ## Spiral -/

def Frame (u v : Pt) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0

noncomputable def dir (u v : Pt) (φ : ℝ) : Pt := Real.cos φ • u + Real.sin φ • v

/-- Point of the spiral at rotation angle `θ`. -/
noncomputable def sp (O u v : Pt) (c θ : ℝ) : Pt := O + (c * θ / (2 * π)) • dir u v θ

/-- The whole spiral. -/
def spiral (O u v : Pt) (c : ℝ) : Set Pt := sp O u v c '' Set.Ici 0

/-- Region swept by the radius vector over the angles `[θ₁, θ₂]`. -/
def swept (O u v : Pt) (c θ₁ θ₂ : ℝ) : Set Pt :=
  {p | ∃ θ ∈ Set.Icc θ₁ θ₂, ∃ t ∈ Set.Icc (0 : ℝ) 1, p = O + t • (sp O u v c θ - O)}

/-- The area bounded by the spiral of the `n`-th turn and the `n`-th line. -/
def region (O u v : Pt) (c : ℝ) (n : ℕ) : Set Pt :=
  swept O u v c (2 * π * ((n : ℝ) - 1)) (2 * π * n)

/-- Sector with centre `O`, radius `R`, angles `[α, β]`. -/
def sector (O u v : Pt) (R α β : ℝ) : Set Pt :=
  {p | ∃ φ ∈ Set.Icc α β, ∃ t ∈ Set.Icc (0 : ℝ) R, p = O + t • dir u v φ}

/-- A figure made of similar sectors (equal central angle `δ`, consecutive in angle). -/
def SectorFig (O u v : Pt) (G : Set Pt) : Prop :=
  ∃ (α δ : ℝ) (R : ℕ → ℝ) (s : Finset ℕ), 0 < δ ∧ s.Nonempty ∧ (∀ k ∈ s, 0 < R k) ∧
    G = ⋃ k ∈ s, sector O u v (R k) (α + k * δ) (α + (k + 1) * δ)

/-- Line `xy` touches the spiral at `p`. -/
def Touches (O u v : Pt) (c : ℝ) (x y p : Pt) : Prop :=
  x ≠ y ∧ p ∈ line[ℝ, x, y] ∧ p ∈ spiral O u v c ∧
    ∃ ε > 0, ∀ q₁ ∈ spiral O u v c, ∀ q₂ ∈ spiral O u v c, dist q₁ p < ε → dist q₂ p < ε →
      ¬ (line[ℝ, x, y]).SOppSide q₁ q₂

/-- Arc of a circle of radius `R` taken forward from angle `φ₀` to angle `φ₁`. -/
noncomputable def arcFwd (R φ₀ φ₁ : ℝ) : ℝ := R * toIcoMod two_pi_pos 0 (φ₁ - φ₀)

/-- `archimedes-on-spirals-p8`, the independent statement. -/
def c01 : Prop :=
  ∀ (K A C : Pt) (r ζ η : ℝ), 0 < r → dist A K = r → dist C K = r → A ≠ C → dist C A < 2 * r →
    0 < ζ → 0 < η → ζ / η < (dist C A / 2) / dist K (midpoint ℝ C A) →
    ∃ E B I : Pt, Sbtw ℝ C E A ∧ dist B K = r ∧ Sbtw ℝ K E B ∧ I ∈ line[ℝ, K, E] ∧
      inner ℝ (I - C) (C - K) = 0 ∧ dist B E / dist C I = ζ / η

/-- `archimedes-on-spirals-p9`, the independent statement. -/
def c02 : Prop :=
  ∀ (K A C : Pt) (r ζ η : ℝ), 0 < r → dist A K = r → dist C K = r → A ≠ C → dist C A < 2 * r →
    0 < ζ → 0 < η → (dist C A / 2) / dist K (midpoint ℝ C A) < ζ / η →
    ∃ E B I : Pt, Sbtw ℝ A C E ∧ dist B K = r ∧ Sbtw ℝ K B E ∧ I ∈ line[ℝ, K, E] ∧
      inner ℝ (I - C) (C - K) = 0 ∧ dist B E / dist C I = ζ / η

/-- `archimedes-on-spirals-p10`, the independent statement. -/
def c03 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), 2 ≤ n → 0 < a 0 → (∀ k, k + 1 < n → a (k + 1) - a k = a 0) →
    (n : ℝ) * a (n - 1) ^ 2 + a (n - 1) ^ 2 + a 0 * ∑ k ∈ Finset.range n, a k =
      3 * ∑ k ∈ Finset.range n, a k ^ 2

/-- Figure `G` is similar to `F` with ratio `k` (`F` is the figure described on the unit line). -/
def SimFig (F G : Set Pt) (k : ℝ) : Prop :=
  ∃ f : Pt → Pt, (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' F = G

/-- `archimedes-on-spirals-p10c`, the independent statement. -/
def c04 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ), 2 ≤ n → 0 < a 0 → (∀ k, k + 1 < n → a (k + 1) - a k = a 0) →
    ((n : ℝ) * a (n - 1) ^ 2 < 3 * ∑ k ∈ Finset.range n, a k ^ 2 ∧
      3 * ∑ k ∈ Finset.range (n - 1), a k ^ 2 < (n : ℝ) * a (n - 1) ^ 2) ∧
    ∀ (F : Set Pt) (G H : ℕ → Set Pt), 0 < area F →
      (∀ k < n, SimFig F (G k) (a k)) → (∀ j < n, SimFig F (H j) (a (n - 1))) →
      (∑ j ∈ Finset.range n, area (H j) < 3 * ∑ k ∈ Finset.range n, area (G k) ∧
        3 * ∑ k ∈ Finset.range (n - 1), area (G k) < ∑ j ∈ Finset.range n, area (H j))

/-- `archimedes-on-spirals-p11`, the independent statement. -/
def c05 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℝ) (d : ℝ), 2 ≤ n → 0 < a 0 → 0 < d → (∀ k, k + 1 < n → a (k + 1) - a k = d) →
    ((n : ℝ) - 1) * a (n - 1) ^ 2 / ∑ k ∈ Finset.Ico 1 n, a k ^ 2 <
        a (n - 1) ^ 2 / (a (n - 1) * a 0 + (a (n - 1) - a 0) ^ 2 / 3) ∧
      a (n - 1) ^ 2 / (a (n - 1) * a 0 + (a (n - 1) - a 0) ^ 2 / 3) <
        ((n : ℝ) - 1) * a (n - 1) ^ 2 / ∑ k ∈ Finset.range (n - 1), a k ^ 2

/-- `archimedes-on-spirals-p12`, the independent statement. -/
def c06 : Prop :=
  ∀ (O u v : Pt) (c : ℝ) (n m : ℕ) (θ : ℕ → ℝ) (δ : ℝ), Frame u v → 0 < c → 1 ≤ n → 3 ≤ m → 0 < δ →
    (∀ i < m, θ i ∈ Set.Icc (2 * π * ((n : ℝ) - 1)) (2 * π * n)) → (∀ i, i + 1 < m → θ (i + 1) = θ i + δ) →
    ∀ i, i + 1 < m → dist O (sp O u v c (θ (i + 1))) - dist O (sp O u v c (θ i)) =
      dist O (sp O u v c (θ 1)) - dist O (sp O u v c (θ 0))

/-- `archimedes-on-spirals-p13`, the independent statement. -/
def c07 : Prop :=
  ∀ (O u v : Pt) (c : ℝ) (x y p q : Pt), Frame u v → 0 < c →
    Touches O u v c x y p → Touches O u v c x y q → p = q

/-- `archimedes-on-spirals-p14`, the independent statement. -/
def c08 : Prop :=
  ∀ (O u v : Pt) (c θ₁ θ₂ : ℝ), Frame u v → 0 < c → θ₁ ∈ Set.Ioo 0 (2 * π) → θ₂ ∈ Set.Ioo 0 (2 * π) →
    dist O (sp O u v c θ₁) / dist O (sp O u v c θ₂) = arcFwd c 0 θ₁ / arcFwd c 0 θ₂

/-- `archimedes-on-spirals-p15`, the independent statement. -/
def c09 : Prop :=
  ∀ (O u v : Pt) (c θ₁ θ₂ : ℝ), Frame u v → 0 < c →
    θ₁ ∈ Set.Ioo (2 * π) (4 * π) → θ₂ ∈ Set.Ioo (2 * π) (4 * π) →
    dist O (sp O u v c θ₁) / dist O (sp O u v c θ₂) =
      (arcFwd c 0 θ₁ + 2 * π * c) / (arcFwd c 0 θ₂ + 2 * π * c)

/-- Props. 16–17 body: at a contact point of angle `θ`, obtuse forward, acute following, unequal. -/
def AnglesAtContact (O u v : Pt) (c θ : ℝ) (x y : Pt) : Prop :=
  let P := sp O u v c θ
  let w := dir u v (θ + π / 2)
  (∀ X ∈ line[ℝ, x, y], 0 < inner ℝ (X - O) w → π / 2 < ∠ X P O) ∧
  (∀ X ∈ line[ℝ, x, y], inner ℝ (X - O) w < 0 → ∠ X P O < π / 2) ∧
  (∀ X ∈ line[ℝ, x, y], ∀ Y ∈ line[ℝ, x, y], 0 < inner ℝ (X - O) w → inner ℝ (Y - O) w < 0 →
    ∠ X P O ≠ ∠ Y P O)

/-- `archimedes-on-spirals-p16`, the independent statement. -/
def c10 : Prop :=
  ∀ (O u v x y : Pt) (c θ : ℝ), Frame u v → 0 < c → θ ∈ Set.Ioc 0 (2 * π) →
    Touches O u v c x y (sp O u v c θ) → AnglesAtContact O u v c θ x y

/-- `archimedes-on-spirals-p17`, the independent statement. -/
def c11 : Prop :=
  ∀ (O u v x y : Pt) (c θ : ℝ), Frame u v → 0 < c → θ ∈ Set.Icc (2 * π) (4 * π) →
    Touches O u v c x y (sp O u v c θ) → AnglesAtContact O u v c θ x y

/-- `archimedes-on-spirals-p18`, the independent statement. -/
def c12 : Prop :=
  ∀ (O u v x y : Pt) (c : ℝ), Frame u v → 0 < c → Touches O u v c x y (sp O u v c (2 * π)) →
    (∃ T ∈ line[ℝ, x, y], inner ℝ (T - O) u = 0) ∧
    ∀ T ∈ line[ℝ, x, y], inner ℝ (T - O) u = 0 → dist O T = 2 * π * c

/-- `archimedes-on-spirals-p19`, the independent statement. -/
def c13 : Prop :=
  ∀ (O u v x y : Pt) (c : ℝ), Frame u v → 0 < c → Touches O u v c x y (sp O u v c (4 * π)) →
    (∃ T ∈ line[ℝ, x, y], inner ℝ (T - O) u = 0) ∧
    ∀ T ∈ line[ℝ, x, y], inner ℝ (T - O) u = 0 → dist O T = 2 * (2 * π * (2 * c))

/-- `archimedes-on-spirals-p19c`, the independent statement. -/
def c14 : Prop :=
  ∀ (O u v x y : Pt) (c : ℝ) (n : ℕ), Frame u v → 0 < c → 1 ≤ n →
    Touches O u v c x y (sp O u v c (2 * π * n)) →
    ∀ T ∈ line[ℝ, x, y], inner ℝ (T - O) u = 0 → dist O T = n * (2 * π * (n * c))

/-- `archimedes-on-spirals-p20`, the independent statement. -/
def c15 : Prop :=
  ∀ (O u v x y : Pt) (c θ : ℝ), Frame u v → 0 < c → θ ∈ Set.Ioo 0 (2 * π) →
    Touches O u v c x y (sp O u v c θ) →
    let P := sp O u v c θ
    (∃ T ∈ line[ℝ, x, y], inner ℝ (T - O) (P - O) = 0) ∧
    ∀ T ∈ line[ℝ, x, y], inner ℝ (T - O) (P - O) = 0 → dist O T = arcFwd (dist O P) 0 θ

/-- `archimedes-on-spirals-p20c`, the independent statement. -/
def c16 : Prop :=
  ∀ (O u v x y : Pt) (c θ : ℝ) (n : ℕ), Frame u v → 0 < c → 2 ≤ n →
    θ ∈ Set.Ioo (2 * π * ((n : ℝ) - 1)) (2 * π * n) → Touches O u v c x y (sp O u v c θ) →
    let P := sp O u v c θ
    ∀ T ∈ line[ℝ, x, y], inner ℝ (T - O) (P - O) = 0 →
      dist O T = ((n : ℝ) - 1) * (2 * π * dist O P) + arcFwd (dist O P) 0 θ

/-- Props. 21–23 body. -/
def SqueezeBySectors (O u v : Pt) (Rg : Set Pt) : Prop :=
  ∀ ε > 0, ∃ Gout Gin : Set Pt, SectorFig O u v Gout ∧ SectorFig O u v Gin ∧
    Rg ⊆ Gout ∧ Gin ⊆ Rg ∧ area Gout - area Gin < ε

/-- `archimedes-on-spirals-p21`, the independent statement. -/
def c17 : Prop :=
  ∀ (O u v : Pt) (c : ℝ), Frame u v → 0 < c → SqueezeBySectors O u v (region O u v c 1)

/-- `archimedes-on-spirals-p22`, the independent statement. -/
def c18 : Prop :=
  ∀ (O u v : Pt) (c : ℝ), Frame u v → 0 < c → SqueezeBySectors O u v (region O u v c 2)

/-- `archimedes-on-spirals-p23`, the independent statement. -/
def c19 : Prop :=
  ∀ (O u v : Pt) (c θ₁ θ₂ : ℝ), Frame u v → 0 < c → 0 < θ₁ → θ₁ < θ₂ → θ₂ < θ₁ + 2 * π →
    SqueezeBySectors O u v (swept O u v c θ₁ θ₂)

/-- `archimedes-on-spirals-p24`, the independent statement. -/
def c20 : Prop :=
  ∀ (O u v : Pt) (c : ℝ), Frame u v → 0 < c →
    area (region O u v c 1) = area (Metric.closedBall O c) / 3

/-- `archimedes-on-spirals-p25`, the independent statement. -/
def c21 : Prop :=
  ∀ (O u v : Pt) (c : ℝ), Frame u v → 0 < c →
    area (region O u v c 2) / area (Metric.closedBall O (2 * c)) = 7 / 12 ∧
    (7 : ℝ) / 12 = ((2 * c) * c + (2 * c - c) ^ 2 / 3) / (2 * c) ^ 2

/-- `archimedes-on-spirals-p25c`, the independent statement. -/
def c22 : Prop :=
  ∀ (O u v : Pt) (c : ℝ) (n : ℕ), Frame u v → 0 < c → 2 ≤ n →
    area (region O u v c n) / area (Metric.closedBall O (n * c)) =
      ((n * c) * (((n : ℝ) - 1) * c) + (n * c - ((n : ℝ) - 1) * c) ^ 2 / 3) / (n * c) ^ 2

/-- `archimedes-on-spirals-p26`, the independent statement. -/
def c23 : Prop :=
  ∀ (O u v : Pt) (c θ₁ θ₂ : ℝ), Frame u v → 0 < c → 0 < θ₁ → θ₁ < θ₂ → θ₂ < θ₁ + 2 * π →
    let R₁ := dist O (sp O u v c θ₁)
    let R₂ := dist O (sp O u v c θ₂)
    area (swept O u v c θ₁ θ₂) / area (sector O u v R₂ θ₁ θ₂) =
      (R₂ * R₁ + (R₂ - R₁) ^ 2 / 3) / R₂ ^ 2

/-- The `k`-th area of Prop. 27 (`K, Λ, M, …`). -/
noncomputable def nthArea (O u v : Pt) (c : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then area (region O u v c 1) else area (region O u v c k \ region O u v c (k - 1))

/-- `archimedes-on-spirals-p27`, the independent statement. -/
def c24 : Prop :=
  ∀ (O u v : Pt) (c : ℝ), Frame u v → 0 < c →
    (∀ k : ℕ, 3 ≤ k → nthArea O u v c k = ((k : ℝ) - 1) * nthArea O u v c 2) ∧
    nthArea O u v c 1 = nthArea O u v c 2 / 6

/-- `archimedes-on-spirals-p28`, the independent statement. -/
def c25 : Prop :=
  ∀ (O u v : Pt) (c θ₁ θ₂ : ℝ) (n : ℕ), Frame u v → 0 < c → 1 ≤ n →
    θ₁ ∈ Set.Ioo (2 * π * ((n : ℝ) - 1)) (2 * π * n) → θ₂ ∈ Set.Ioo (2 * π * ((n : ℝ) - 1)) (2 * π * n) →
    θ₁ < θ₂ →
    let ρ : ℝ → ℝ := fun θ => c * θ / (2 * π)
    let R₁ := ρ θ₁
    let R₂ := ρ θ₂
    area {p | ∃ θ ∈ Set.Icc θ₁ θ₂, ∃ s ∈ Set.Icc (ρ θ) R₂, p = O + s • dir u v θ} /
      area {p | ∃ θ ∈ Set.Icc θ₁ θ₂, ∃ s ∈ Set.Icc R₁ (ρ θ), p = O + s • dir u v θ} =
      (R₁ + 2 / 3 * (R₂ - R₁)) / (R₁ + 1 / 3 * (R₂ - R₁))

/-! ## Quadrature of the Parabola -/

noncomputable def par (V e w : Pt) (ℓ x : ℝ) : Pt := V + x • e + (x ^ 2 / ℓ) • w

def parabola (V e w : Pt) (ℓ : ℝ) : Set Pt := Set.range (par V e w ℓ)

noncomputable def tanLine (V e w : Pt) (ℓ x : ℝ) : AffineSubspace ℝ Pt :=
  AffineSubspace.mk' (par V e w ℓ x) (Submodule.span ℝ {e + (2 * x / ℓ) • w})

/-- `archimedes-quadrature-of-the-parabola-pr-main`, the independent statement. -/
def c26 : Prop :=
  ∀ (V e w : Pt) (ℓ a c : ℝ), Frame e w → 0 < ℓ → a < c →
    let A := par V e w ℓ a
    let C := par V e w ℓ c
    let h := sSup ((fun x => Metric.infDist (par V e w ℓ x) (line[ℝ, A, C] : Set Pt)) '' Set.Icc a c)
    ∀ X : Pt, Metric.infDist X (line[ℝ, A, C] : Set Pt) = h →
      area (convexHull ℝ (par V e w ℓ '' Set.Icc a c)) = 4 / 3 * area (convexHull ℝ {A, C, X})

/-- `archimedes-quadrature-of-the-parabola-pr-lemma`, the independent statement. -/
def c27 : Prop :=
  ∀ a b K : ℝ, 0 < b → b < a → 0 < K → ∃ n : ℕ, K < n * (a - b)

/-- `archimedes-quadrature-of-the-parabola-pr-circles`, the independent statement. -/
def c28 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    area (Metric.closedBall O₁ r₁) / area (Metric.closedBall O₂ r₂) = ((2 * r₁) / (2 * r₂)) ^ 2

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def vol (s : Set E3) : ℝ := (volume s).toReal

/-- `archimedes-quadrature-of-the-parabola-pr-spheres`, the independent statement. -/
def c29 : Prop :=
  ∀ (O₁ O₂ : E3) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    vol (Metric.closedBall O₁ r₁) / vol (Metric.closedBall O₂ r₂) = ((2 * r₁) / (2 * r₂)) ^ 3

/-- `archimedes-quadrature-of-the-parabola-pr-pyramid`, the independent statement. -/
def c30 : Prop :=
  ∀ (Pl : AffineSubspace ℝ E3) (s : Finset ℕ) (t : ℕ → Fin 3 → E3) (X v : E3),
    Module.finrank ℝ Pl.direction = 2 → s.Nonempty →
    (∀ i ∈ s, AffineIndependent ℝ (t i) ∧ ∀ j, t i j ∈ Pl) → X ∉ Pl →
    (∀ p ∈ Pl, Metric.infDist (p + v) (Pl : Set E3) = Metric.infDist X (Pl : Set E3)) →
    let base := ⋃ i ∈ s, convexHull ℝ (Set.range (t i))
    vol {q | ∃ p ∈ base, ∃ τ ∈ Set.Icc (0 : ℝ) 1, q = X + τ • (p - X)} =
      vol {q | ∃ p ∈ base, ∃ τ ∈ Set.Icc (0 : ℝ) 1, q = p + τ • v} / 3

/-- `archimedes-quadrature-of-the-parabola-pr-cone`, the independent statement. -/
def c31 : Prop :=
  ∀ (Pl : AffineSubspace ℝ E3) (O X : E3) (r : ℝ), Module.finrank ℝ Pl.direction = 2 → O ∈ Pl → 0 < r →
    X ≠ O → (∀ y ∈ Pl.direction, inner ℝ (X - O) y = 0) →
    let base := {p | p ∈ Pl ∧ dist p O ≤ r}
    vol {q | ∃ p ∈ base, ∃ τ ∈ Set.Icc (0 : ℝ) 1, q = X + τ • (p - X)} =
      vol {q | ∃ p ∈ base, ∃ τ ∈ Set.Icc (0 : ℝ) 1, q = p + τ • (X - O)} / 3

/-- `archimedes-quadrature-of-the-parabola-1`, the independent statement. -/
def c32 : Prop :=
  ∀ (V e w : Pt) (ℓ a b c : ℝ) (D : Pt), Frame e w → 0 < ℓ → a ≠ c →
    let A := par V e w ℓ a
    let C := par V e w ℓ c
    D ∈ line[ℝ, A, C] → (∃ s : ℝ, D = par V e w ℓ b + s • w) →
    ((line[ℝ, A, C]).Parallel (tanLine V e w ℓ b) → dist A D = dist D C) ∧
    (dist A D = dist D C → (line[ℝ, A, C]).Parallel (tanLine V e w ℓ b))

/-- `archimedes-quadrature-of-the-parabola-2`, the independent statement. -/
def c33 : Prop :=
  ∀ (V e w : Pt) (ℓ a b c : ℝ) (D E : Pt), Frame e w → 0 < ℓ → a ≠ c →
    let A := par V e w ℓ a
    let B := par V e w ℓ b
    let C := par V e w ℓ c
    D ∈ line[ℝ, A, C] → (∃ s : ℝ, D = B + s • w) → (line[ℝ, A, C]).Parallel (tanLine V e w ℓ b) →
    E ∈ tanLine V e w ℓ c → (∃ s : ℝ, E = B + s • w) → dist B D = dist B E

/-- `archimedes-quadrature-of-the-parabola-3`, the independent statement. -/
def c34 : Prop :=
  ∀ (V e w : Pt) (ℓ a b e' : ℝ) (D F : Pt), Frame e w → 0 < ℓ →
    let A := par V e w ℓ a
    let B := par V e w ℓ b
    let E := par V e w ℓ e'
    (∃ s : ℝ, D = B + s • w) → (∃ s : ℝ, F = B + s • w) → A ≠ D → E ≠ F →
    (line[ℝ, A, D]).Parallel (tanLine V e w ℓ b) → (line[ℝ, E, F]).Parallel (tanLine V e w ℓ b) →
    dist B D / dist B F = dist A D ^ 2 / dist E F ^ 2

/-- `archimedes-quadrature-of-the-parabola-4`, the independent statement. -/
def c35 : Prop :=
  ∀ (V e w : Pt) (ℓ a b c : ℝ) (Z Θ H : Pt), Frame e w → 0 < ℓ → a ≠ c →
    let A := par V e w ℓ a
    let B := par V e w ℓ b
    let C := par V e w ℓ c
    let D := midpoint ℝ A C
    (∃ s : ℝ, D = B + s • w) → Sbtw ℝ A Z C → Z ≠ D →
    Θ ∈ line[ℝ, B, C] → (∃ s : ℝ, Θ = Z + s • w) → H ∈ parabola V e w ℓ → (∃ s : ℝ, H = Z + s • w) →
    dist Z Θ / dist Θ H = dist D A / dist D Z

/-- `archimedes-quadrature-of-the-parabola-5`, the independent statement. -/
def c36 : Prop :=
  ∀ (V e w : Pt) (ℓ a c : ℝ) (K Θ Λ : Pt), Frame e w → 0 < ℓ → a ≠ c →
    let A := par V e w ℓ a
    let C := par V e w ℓ c
    Sbtw ℝ A K C → Θ ∈ parabola V e w ℓ → (∃ s : ℝ, Θ = K + s • w) →
    Λ ∈ tanLine V e w ℓ c → (∃ s : ℝ, Λ = K + s • w) →
    dist A K / dist K C = dist K Θ / dist Θ Λ

/-! ### Balances -/

/-- Moment about the fulcrum `B` along the beam towards `C`. -/
noncomputable def moment (B C : Pt) (T : Set Pt) : ℝ :=
  ∫ x in T, inner ℝ (x - B) (C - B) / dist B C

def Beam (A B C : Pt) : Prop := A ≠ C ∧ B = midpoint ℝ A C

def Balances (A B C : Pt) (T : Set Pt) (F : ℝ) : Prop := moment B C T = F * dist A B

/-- `X` lies on the perpendicular to the beam `BC` at `P`. -/
def OnPerp (B C P X : Pt) : Prop := inner ℝ (X - P) (C - B) = 0

noncomputable def centroid (T : Set Pt) : Pt := (area T)⁻¹ • ∫ x in T, x

/-- `archimedes-quadrature-of-the-parabola-6`, the independent statement. -/
def c37 : Prop :=
  ∀ (A B C D : Pt) (F : ℝ), Beam A B C → D ≠ B → ∠ D B C = π / 2 → 0 < F →
    Balances A B C (convexHull ℝ {B, D, C}) F → F = area (convexHull ℝ {B, D, C}) / 3

/-- `archimedes-quadrature-of-the-parabola-6-conv`, the independent statement. -/
def c38 : Prop :=
  ∀ (A B C D : Pt) (F : ℝ), Beam A B C → D ≠ B → ∠ D B C = π / 2 → 0 < F →
    area (convexHull ℝ {B, D, C}) = 3 * F → Balances A B C (convexHull ℝ {B, D, C}) F

/-- `archimedes-quadrature-of-the-parabola-6-centroid`, the independent statement. -/
def c39 : Prop :=
  ∀ (B D C E K : Pt), D ≠ B → B ≠ C → ∠ D B C = π / 2 → Sbtw ℝ B E C → dist C E = 2 * dist E B →
    K ∈ line[ℝ, D, C] → (∃ s : ℝ, K = E + s • (D - B)) →
    centroid (convexHull ℝ {B, D, C}) = midpoint ℝ E K

/-- `archimedes-quadrature-of-the-parabola-7`, the independent statement. -/
def c41 : Prop :=
  ∀ (A B C D H : Pt) (F : ℝ), Beam A B C → OnPerp B C B D → OnPerp B C B H → Sbtw ℝ B H D → 0 < F →
    Balances A B C (convexHull ℝ {C, D, H}) F → F = area (convexHull ℝ {C, D, H}) / 3

/-- `archimedes-quadrature-of-the-parabola-8`, the independent statement. -/
def c42 : Prop :=
  ∀ (A B C D E : Pt) (F K : ℝ), Beam A B C → Sbtw ℝ B E C → D ≠ E → OnPerp B C E D → 0 < F → 0 < K →
    dist A B / dist B E = area (convexHull ℝ {C, D, E}) / K →
    Balances A B C (convexHull ℝ {C, D, E}) F → F < area (convexHull ℝ {C, D, E}) ∧ K < F

/-- `archimedes-quadrature-of-the-parabola-9`, the independent statement. -/
def c43 : Prop :=
  ∀ (A B C D E K : Pt) (F L : ℝ), Beam A B C → Sbtw ℝ B E C → OnPerp B C E D → OnPerp B C E K →
    Sbtw ℝ E K D → 0 < F → 0 < L →
    dist A B / dist B E = area (convexHull ℝ {C, D, K}) / L →
    Balances A B C (convexHull ℝ {C, D, K}) F → L < F ∧ F < area (convexHull ℝ {C, D, K})

/-- `archimedes-quadrature-of-the-parabola-10`, the independent statement. -/
def c44 : Prop :=
  ∀ (A B C D H K : Pt) (F L : ℝ), Beam A B C → Sbtw ℝ B H C → D ≠ B → OnPerp B C B D → OnPerp B C H K →
    C ∈ line[ℝ, K, D] → 0 < F → 0 < L →
    dist A B / dist B H = area (convexHull ℝ {B, D, K, H}) / L →
    Balances A B C (convexHull ℝ {B, D, K, H}) F → F < L

/-- `archimedes-quadrature-of-the-parabola-10-centroid`, the independent statement. -/
def c45 : Prop :=
  ∀ (B C D H K E N : Pt), B ≠ C → Sbtw ℝ B H C → D ≠ B → OnPerp B C B D → OnPerp B C H K →
    C ∈ line[ℝ, K, D] → Sbtw ℝ B E H →
    dist E H / dist B E = (2 * dist D B + dist K H) / (2 * dist K H + dist B D) →
    N ∈ line[ℝ, D, K] → (∃ s : ℝ, N = E + s • (D - B)) →
    centroid (convexHull ℝ {B, D, K, H}) = midpoint ℝ E N

/-- `archimedes-quadrature-of-the-parabola-11`, the independent statement. -/
def c46 : Prop :=
  ∀ (A B C D H K R T : Pt) (F L : ℝ), Beam A B C → Sbtw ℝ B H C → D ≠ R → OnPerp B C B D →
    OnPerp B C B R → OnPerp B C H K → OnPerp B C H T → K ∈ line[ℝ, D, C] → T ∈ line[ℝ, R, C] →
    0 < F → 0 < L →
    dist A B / dist B H = area (convexHull ℝ {D, K, T, R}) / L →
    Balances A B C (convexHull ℝ {D, K, T, R}) F → F < L

/-- `archimedes-quadrature-of-the-parabola-12`, the independent statement. -/
def c47 : Prop :=
  ∀ (A B C D E H K : Pt) (F L M : ℝ), Beam A B C → Sbtw ℝ B E H → Sbtw ℝ B H C → D ≠ E →
    OnPerp B C E D → OnPerp B C H K → C ∈ line[ℝ, K, D] → 0 < F → 0 < L → 0 < M →
    dist A B / dist B H = area (convexHull ℝ {D, E, H, K}) / M →
    dist A B / dist B E = area (convexHull ℝ {D, E, H, K}) / L →
    Balances A B C (convexHull ℝ {D, E, H, K}) F → L < F ∧ F < M

/-- `archimedes-quadrature-of-the-parabola-13`, the independent statement. -/
def c48 : Prop :=
  ∀ (A B C D E H K R T : Pt) (F L M : ℝ), Beam A B C → Sbtw ℝ B E H → Sbtw ℝ B H C → D ≠ T →
    OnPerp B C E D → OnPerp B C E T → OnPerp B C H K → OnPerp B C H R →
    K ∈ line[ℝ, D, C] → R ∈ line[ℝ, T, C] → 0 < F → 0 < L → 0 < M →
    dist A B / dist B E = area (convexHull ℝ {D, K, R, T}) / L →
    dist A B / dist B H = area (convexHull ℝ {D, K, R, T}) / M →
    Balances A B C (convexHull ℝ {D, K, R, T}) F → L < F ∧ F < M

/-- Configuration of Props. 14–15: segment on chord `BC = par b, par c`, `BΔ` parallel to the diameter, `ΓΔ`
tangent at `C`, `BC` cut into `n` equal parts at `X k`, `q k` on the parabola above `X k`, `R k` / `S k` the
corners of the circumscribed / inscribed trapezia on the lines `C q k` / `C q (k-1)`, `Ξ` on the tangent above
`X (n-1)`. -/
def QConfig (V e w : Pt) (ℓ b c : ℝ) (n : ℕ) (D Ξ : Pt) (X q R S : ℕ → Pt) : Prop :=
  let B := par V e w ℓ b
  let C := par V e w ℓ c
  (∃ s : ℝ, D = B + s • w) ∧ D ∈ tanLine V e w ℓ c ∧
  (∀ k, X k = B + ((k : ℝ) / n) • (C - B)) ∧
  (∀ k ≤ n, q k ∈ parabola V e w ℓ ∧ ∃ s : ℝ, q k = X k + s • w) ∧
  (∀ k, 1 ≤ k → k < n → R k ∈ line[ℝ, C, q k] ∧ ∃ s : ℝ, R k = X (k - 1) + s • w) ∧
  (∀ k, 2 ≤ k → k ≤ n → S k ∈ line[ℝ, C, q (k - 1)] ∧ ∃ s : ℝ, S k = X k + s • w) ∧
  Ξ ∈ tanLine V e w ℓ c ∧ ∃ s : ℝ, Ξ = X (n - 1) + s • w

/-- Conclusion of Props. 14–15. -/
def QSqueeze (V e w : Pt) (ℓ b c : ℝ) (n : ℕ) (D Ξ : Pt) (X q R S : ℕ → Pt) : Prop :=
  let B := par V e w ℓ b
  let C := par V e w ℓ c
  let tri := area (convexHull ℝ {B, D, C})
  let circ := ∑ k ∈ Finset.Ico 1 n, area (convexHull ℝ {X (k - 1), X k, q k, R k}) +
    area (convexHull ℝ {X (n - 1), C, Ξ})
  let insc := ∑ k ∈ Finset.Icc 2 n, area (convexHull ℝ {X (k - 1), X k, S k, q (k - 1)})
  tri < 3 * circ ∧ 3 * insc < tri

/-- `archimedes-quadrature-of-the-parabola-14`, the independent statement. -/
def c49 : Prop :=
  ∀ (V e w : Pt) (ℓ b c : ℝ) (n : ℕ) (D Ξ : Pt) (X q R S : ℕ → Pt), Frame e w → 0 < ℓ → b ≠ c → 2 ≤ n →
    inner ℝ (par V e w ℓ c - par V e w ℓ b) w = 0 →
    QConfig V e w ℓ b c n D Ξ X q R S → QSqueeze V e w ℓ b c n D Ξ X q R S

/-- `archimedes-quadrature-of-the-parabola-15`, the independent statement. -/
def c50 : Prop :=
  (∀ (V e w : Pt) (ℓ b c : ℝ), Frame e w → 0 < ℓ → b ≠ c →
    let B := par V e w ℓ b
    let C := par V e w ℓ c
    inner ℝ (C - B) w ≠ 0 → π / 2 < ∠ (B - w) B C ∨ π / 2 < ∠ (C - w) C B) ∧
  ∀ (V e w : Pt) (ℓ b c : ℝ) (n : ℕ) (D Ξ : Pt) (X q R S : ℕ → Pt), Frame e w → 0 < ℓ → b ≠ c → 2 ≤ n →
    inner ℝ (par V e w ℓ c - par V e w ℓ b) w ≠ 0 →
    π / 2 < ∠ (par V e w ℓ b - w) (par V e w ℓ b) (par V e w ℓ c) →
    QConfig V e w ℓ b c n D Ξ X q R S → QSqueeze V e w ℓ b c n D Ξ X q R S

end

end OldestOpen.Listed.r3u14.Blind
