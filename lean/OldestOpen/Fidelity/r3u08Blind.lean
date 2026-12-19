import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u08, blind statements (Archimedes: Sand-Reckoner, Measurement of a Circle, Plane Equilibria I,
# fragments; Heron, Mechanics)

Conventions not fixed by the rules:
- Plane geometry in `Pt` (Euclid/Basic). `circlePt O r t = O + r (cos t, sin t)`. The length of an arc is the
  variation (curve length) of this parametrisation, `arcLen`; the circumference is `arcLen O r 0 (2π)`.
- A polygon inscribed in a circle has vertices `circlePt O r (θ i)` with `θ` strictly increasing and spread over
  less than one turn (cyclic order); its perimeter is the sum of the sides `P i P (i+1)`, indices mod `n`.
- The apparent angle of a disc from an eye `E` is the angle `∠ T₁ E T₂` between the tangents from `E`
  (`T₁, T₂` the points of tangency). A point `P` of the sun shows beside the cylinder when `∠ P E O₁` exceeds
  the half angle `∠ T₁ E O₁` of the cylinder's cross-section; it is hidden otherwise.
- A magnitude (weight) is a finite nonzero measure on the plane with integrable position; its weight is its total
  mass, its centre of gravity `cg` is the mass-weighted mean position, and the magnitude composed of two is the
  sum of measures. A plane figure `F` is the measure `volume.restrict F`.
- On a balance with fulcrum `C`, magnitudes with centres `A`, `B` on either side (`Sbtw ℝ A C B`) balance when
  the composed magnitude has its centre of gravity at `C`; the balance inclines towards the side on which that
  centre lies.
- Suspended bodies and beams: the plane is vertical, coordinate `0` horizontal. A body hung from `S` is at rest
  when the moment of its weight about `S`, `∫ (x 0 - S 0) dμ`, is zero. A beam on columns: column reactions
  `≥ 0` balancing the load's weight and its moment (rigid-body statics).
-/

namespace OldestOpen.Listed.r3u08.Blind

open EuclideanGeometry Real MeasureTheory
open OldestOpen.Euclid

/-- Point of the circle of centre `O`, radius `r`, at angle `t`. -/
noncomputable def circlePt (O : Pt) (r t : ℝ) : Pt := O + r • !₂[Real.cos t, Real.sin t]

/-- Length of the arc of the circle `(O, r)` from angle `a` to angle `b`. -/
noncomputable def arcLen (O : Pt) (r a b : ℝ) : ℝ :=
  (eVariationOn (fun t => circlePt O r t) (Set.Icc a b)).toReal

/-- Circumference of the circle `(O, r)`. -/
noncomputable def circumference (O : Pt) (r : ℝ) : ℝ := arcLen O r 0 (2 * π)

/-- Perimeter of the polygon with vertices `circlePt O r (θ i)`. -/
noncomputable def inscPerimeter {n : ℕ} (O : Pt) (r : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ i, dist (circlePt O r (θ i)) (circlePt O r (θ (finRotate n i)))

/-- `θ` lists the vertices of an inscribed polygon in cyclic order. -/
def CyclicOrder {n : ℕ} (θ : Fin n → ℝ) : Prop := StrictMono θ ∧ ∀ i j, θ j - θ i < 2 * π

/-- `T₁, T₂` are the two points of tangency of the tangents from `E` to the circle `(O, r)`. -/
def TangentPts (E O : Pt) (r : ℝ) (T₁ T₂ : Pt) : Prop :=
  T₁ ≠ T₂ ∧ dist O T₁ = r ∧ dist O T₂ = r ∧ ∠ E T₁ O = π / 2 ∧ ∠ E T₂ O = π / 2

/-- `A B C D` is a square of side `s`. -/
def IsSquare (A B C D : Pt) (s : ℝ) : Prop :=
  0 < s ∧ dist A B = s ∧ dist B C = s ∧ dist C D = s ∧ dist D A = s ∧
    ∠ A B C = π / 2 ∧ ∠ B C D = π / 2 ∧ ∠ C D A = π / 2

/-- A magnitude: finite nonzero mass distribution with integrable position. -/
def IsMag (μ : Measure Pt) : Prop :=
  IsFiniteMeasure μ ∧ μ ≠ 0 ∧ Integrable (fun x : Pt => x) μ

/-- Weight of a magnitude. -/
noncomputable def mass (μ : Measure Pt) : ℝ := (μ Set.univ).toReal

/-- Centre of gravity of a magnitude. -/
noncomputable def cg (μ : Measure Pt) : Pt := (mass μ)⁻¹ • ∫ x, x ∂μ

/-- A plane figure: measurable, bounded, of positive area. -/
def IsFig (F : Set Pt) : Prop := MeasurableSet F ∧ Bornology.IsBounded F ∧ 0 < volume F

/-- Moment of the weight of `μ` about the suspension point `S` (vertical plane, coordinate 0 horizontal). -/
noncomputable def moment (μ : Measure Pt) (S : Pt) : ℝ := ∫ x, (x 0 - S 0) ∂μ

/-- Points `P`, `P'` are similarly situated in figures with angles `v`, `v'` (Plane Equilibria I, post. 5):
the lines from them to the equal angles make equal angles with the corresponding sides. -/
def SimSit {n : ℕ} (P : Pt) (v : Fin n → Pt) (P' : Pt) (v' : Fin n → Pt) : Prop :=
  ∀ i, ∠ P (v i) (v (finRotate n i)) = ∠ P' (v' i) (v' (finRotate n i)) ∧
    ∠ P (v (finRotate n i)) (v i) = ∠ P' (v' (finRotate n i)) (v' i)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Sand-Reckoner -/

/-- `archimedes-sand-reckoner-s03`, the independent statement. -/
def c02 : Prop :=
  ∀ (c : E3) (r : ℝ), 0 < r →
    μH[2] ({c} : Set E3) = 0 ∧ ∀ n : ℕ, ¬ (μH[2] (Metric.sphere c r) < n * μH[2] ({c} : Set E3))

/-- `archimedes-sand-reckoner-s15`, the independent statement. -/
def c08 : Prop :=
  ∀ (E O₁ O₂ T₁ T₂ U₁ U₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → r₁ < dist E O₁ → r₂ < dist E O₂ →
    TangentPts E O₁ r₁ T₁ T₂ → TangentPts E O₂ r₂ U₁ U₂ → ∠ O₂ E O₁ < π / 2 →
    (∃ P Q : Pt, dist P O₂ ≤ r₂ ∧ dist Q O₂ ≤ r₂ ∧ ∠ T₁ E O₁ < ∠ P E O₁ ∧ ∠ T₁ E O₁ < ∠ Q E O₁ ∧
      (line[ℝ, E, O₁]).SOppSide P Q) →
    ∠ T₁ E T₂ < ∠ U₁ E U₂

/-- `archimedes-sand-reckoner-s17`, the independent statement. -/
def c09 : Prop :=
  ∀ (E O₁ O₂ T₁ T₂ U₁ U₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ → r₁ < dist E O₁ → r₂ < dist E O₂ →
    TangentPts E O₁ r₁ T₁ T₂ → TangentPts E O₂ r₂ U₁ U₂ →
    (∀ P : Pt, dist P O₂ ≤ r₂ → ∠ P E O₁ ≤ ∠ T₁ E O₁) →
    ∠ U₁ E U₂ ≤ ∠ T₁ E T₂

/-- `archimedes-sand-reckoner-s20`, the independent statement. -/
def c11 : Prop :=
  ∀ (O : Pt) (r : ℝ) (n : ℕ) (θ : Fin n → ℝ), 0 < r → 3 ≤ n → CyclicOrder θ →
    inscPerimeter O r θ / r < 44 / 7

/-- `archimedes-sand-reckoner-s21`, the independent statement. -/
def c12 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    3 * (2 * r) < circumference O r ∧ circumference O r - 3 * (2 * r) < (2 * r) / 7

/-- `archimedes-sand-reckoner-s22`, the independent statement. -/
def c13 : Prop :=
  ∀ A B C A' B' C' : Pt, A ≠ B → C ≠ B → A' ≠ B' → C' ≠ B' →
    ∠ A B C = π / 2 → ∠ A' B' C' = π / 2 → dist A B = dist A' B' → dist B' C' < dist B C →
    dist A C / dist A' C' < ∠ A' C' B' / ∠ A C B ∧ ∠ A' C' B' / ∠ A C B < dist B C / dist B' C'

/-- `archimedes-sand-reckoner-s24`, the independent statement. -/
def c15 : Prop :=
  ∀ (O : Pt) (r : ℝ) (n : ℕ) (θ : Fin n → ℝ), 0 < r → 6 < n → CyclicOrder θ →
    (∀ i j, dist (circlePt O r (θ i)) (circlePt O r (θ (finRotate n i))) =
      dist (circlePt O r (θ j)) (circlePt O r (θ (finRotate n j)))) →
    2 * r < inscPerimeter O r θ / 3

/-- `archimedes-sand-reckoner-s25`, the independent statement. -/
def c16 : Prop := ∀ (O : Pt) (r : ℝ), 0 < r → 3 * (2 * r) < circumference O r

/-- The progression from the unit with ratio ten: `term k = 10^(k-1)` (the unit is the first term). -/
def term (k : ℕ) : ℕ := 10 ^ (k - 1)

/-- `archimedes-sand-reckoner-s29`, the independent statement. -/
def c17 : Prop :=
  term 8 = 1000 * 10 ^ 4 ∧ term 9 = 10 * term 8 ∧ term 9 = 10 ^ 4 * 10 ^ 4 ∧
    term 16 = 1000 * 10 ^ 4 * 10 ^ 8 ∧ term 17 = 10 * term 16 ∧ term 17 = 10 ^ 4 * 10 ^ 4 * 10 ^ 8 ∧
    ∀ j : ℕ, 1 ≤ j → term (8 * (j - 1) + 1) = (10 ^ 8) ^ (j - 1) ∧
      term (8 * j) = 1000 * 10 ^ 4 * (10 ^ 8) ^ (j - 1)

/-- `archimedes-sand-reckoner-s30`, the independent statement. -/
def c18 : Prop :=
  ∀ q m n : ℕ, 0 < q → 1 ≤ m → m ≤ n →
    ∃ k : ℕ, q ^ (k - 1) = q ^ (m - 1) * q ^ (n - 1) ∧ k - n = m - 1 ∧ k = m + n - 1

/-- `archimedes-sand-reckoner-s31`, the independent statement. -/
def c19 : Prop :=
  ∀ (x y : E3) (r s : ℝ), 0 < r → 0 < s →
    (volume (Metric.closedBall x r)).toReal / (volume (Metric.closedBall y s)).toReal = ((2 * r) / (2 * s)) ^ 3

/-! ## Fragments -/

/-- c23: the horn-like angle is less than every acute angle: a straight line from the point of contact `A`
making an acute angle with the tangent `AT`, on the side of the circle, falls at once inside the circle. The
consequence about the angles Θ, Λ depends on the lost figure and is not stated. -/
def c23 : Prop :=
  ∀ O A T P : Pt, O ≠ A → T ≠ A → P ≠ A → ∠ O A T = π / 2 → ∠ T A P < π / 2 → ∠ O A P < π / 2 →
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → dist O (A + t • (P - A)) < dist O A

/-- c24 (Hippolytus): a circle whose circumference is 4 second-numbers and 4731 myriads of stades
(447 310 000) has radius one sixth of that number, and the distance from the earth's surface (earth radius
40 000 stades) is a sixth less 40 000. -/
def c24 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → circumference O r = 447310000 →
    r = 447310000 / 6 ∧ r - 40000 = 447310000 / 6 - 40000

/-- c27: the centre of gravity of two equal magnitudes lies on the line joining their centres. -/
def c27 : Prop :=
  ∀ μ ν : Measure Pt, IsMag μ → IsMag ν → mass μ = mass ν → cg μ ≠ cg ν →
    cg (μ + ν) ∈ line[ℝ, cg μ, cg ν]

/-- c28: a suspended body at rest, from whatever point `S` it is hung, has `S` and its centre of gravity on the
same vertical. -/
def c28 : Prop :=
  ∀ (μ : Measure Pt) (S : Pt), IsMag μ → moment μ S = 0 → (cg μ) 0 = S 0

/-- c29 (Heron): all the lines of suspension of a body meet in one point, its centre of gravity: for every
suspension point `S` and every rest position `ρ` of the body hung from `S`, the vertical through `S`, carried
back to the body, passes through the centre of gravity. -/
def c29 : Prop :=
  ∀ μ : Measure Pt, IsMag μ →
    ∀ (S : Pt) (ρ : Pt ≃ᵃⁱ[ℝ] Pt), ρ S = S → moment (μ.map ρ) S = 0 → (ρ (cg μ)) 0 = S 0

/-- c30 (Heron): if one circle's diameter is double another's (same centre), the arc it describes in the same
turning is double the other's arc. -/
def c30 : Prop :=
  ∀ (O : Pt) (r₁ r₂ a θ : ℝ), 0 < r₂ → r₁ = 2 * r₂ → 0 < θ → θ ≤ 2 * π →
    arcLen O r₁ a (a + θ) = 2 * arcLen O r₂ a (a + θ)

/-- c31 (Heron): a uniform load (density `ρ`) on `[0, L]` resting on two columns at its ends puts half its
weight on each. -/
def c31 : Prop :=
  ∀ ρ L R₁ R₂ : ℝ, 0 < ρ → 0 < L → 0 ≤ R₁ → 0 ≤ R₂ →
    R₁ + R₂ = ∫ x in (0)..L, ρ → R₂ * L = ∫ x in (0)..L, ρ * x →
    R₁ = (∫ x in (0)..L, ρ) / 2 ∧ R₂ = (∫ x in (0)..L, ρ) / 2

/-- c32 (Heron): a uniform continuous beam on `[0, L]` on columns at `0`, `e`, `L`: each part between columns
puts half its weight on each of its columns, so the middle column carries half the whole. -/
def c32 : Prop :=
  ∀ ρ L e R₀ Rₑ R_L : ℝ, 0 < ρ → 0 < e → e < L → 0 ≤ R₀ → 0 ≤ Rₑ → 0 ≤ R_L →
    R₀ + Rₑ + R_L = ∫ x in (0)..L, ρ → Rₑ * e + R_L * L = ∫ x in (0)..L, ρ * x →
    R₀ = (∫ x in (0)..e, ρ) / 2 ∧ R_L = (∫ x in e..L, ρ) / 2 ∧
      Rₑ = (∫ x in (0)..e, ρ) / 2 + (∫ x in e..L, ρ) / 2 ∧ Rₑ = (∫ x in (0)..L, ρ) / 2

/-! ## Measurement of a Circle -/

/-- `archimedes-measurement-of-a-circle-p1`, the independent statement. -/
def c33 : Prop :=
  ∀ (O A B C : Pt) (r : ℝ), 0 < r → ∠ A B C = π / 2 → dist B A = r → dist B C = circumference O r →
    area (Metric.closedBall O r) = area (convexHull ℝ {A, B, C})

/-- `archimedes-measurement-of-a-circle-p2`, the independent statement. -/
def c34 : Prop :=
  ∀ (O A B C D : Pt) (r : ℝ), 0 < r → IsSquare A B C D (2 * r) →
    area (Metric.closedBall O r) / area (convexHull ℝ {A, B, C, D}) = 11 / 14

/-- `archimedes-measurement-of-a-circle-p3`, the independent statement. -/
def c35 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r →
    3 * (2 * r) < circumference O r ∧ circumference O r - 3 * (2 * r) < (2 * r) / 7 ∧
      10 / 71 * (2 * r) < circumference O r - 3 * (2 * r)

/-! ## Plane Equilibria I -/

/-- c39 (post. 4): when equal and similar plane figures are applied to one another, their centres of gravity
coincide. -/
def c39 : Prop :=
  ∀ (F : Set Pt) (g : Pt ≃ᵃⁱ[ℝ] Pt), IsFig F →
    cg (volume.restrict (g '' F)) = g (cg (volume.restrict F))

/-- c40 (post. 5): in unequal similar figures the centres of gravity are similarly situated (`v` the angles of
the figure, `g` the similarity of ratio `k ≠ 1`). -/
def c40 : Prop :=
  ∀ (F : Set Pt) (n : ℕ) (v : Fin n → Pt) (g : Pt → Pt) (k : ℝ), IsFig F → 3 ≤ n → 0 < k → k ≠ 1 →
    (∀ x y, dist (g x) (g y) = k * dist x y) →
    SimSit (cg (volume.restrict F)) v (cg (volume.restrict (g '' F))) (g ∘ v)

/-- c41 (post. 7): a figure whose perimeter is concave in the same direction (convex) has its centre of gravity
within it. -/
def c41 : Prop :=
  ∀ F : Set Pt, IsFig F → Convex ℝ F → cg (volume.restrict F) ∈ interior F

/-- The magnitudes `μ`, `ν` balance about `C`. -/
def Balance (μ ν : Measure Pt) (C : Pt) : Prop := cg (μ + ν) = C

/-- `archimedes-on-the-equilibrium-of-planes-i-1`, the independent statement. -/
def c42 : Prop :=
  ∀ (μ ν : Measure Pt) (C : Pt), IsMag μ → IsMag ν → Sbtw ℝ (cg μ) C (cg ν) →
    dist (cg μ) C = dist C (cg ν) → Balance μ ν C → mass μ = mass ν

/-- `archimedes-on-the-equilibrium-of-planes-i-2`, the independent statement. -/
def c43 : Prop :=
  ∀ (μ ν : Measure Pt) (C : Pt), IsMag μ → IsMag ν → Sbtw ℝ (cg μ) C (cg ν) →
    dist (cg μ) C = dist C (cg ν) → mass ν < mass μ →
    ¬ Balance μ ν C ∧ Sbtw ℝ C (cg (μ + ν)) (cg μ)

/-- `archimedes-on-the-equilibrium-of-planes-i-3`, the independent statement. -/
def c44 : Prop :=
  ∀ (μ ν : Measure Pt) (C : Pt), IsMag μ → IsMag ν → Sbtw ℝ (cg μ) C (cg ν) →
    mass ν < mass μ → Balance μ ν C → dist (cg μ) C < dist C (cg ν)

/-- `archimedes-on-the-equilibrium-of-planes-i-3-cor`, the independent statement. -/
def c45 : Prop :=
  ∀ (μ ν : Measure Pt) (C : Pt), IsMag μ → IsMag ν → Sbtw ℝ (cg μ) C (cg ν) →
    dist (cg μ) C ≠ dist C (cg ν) → Balance μ ν C →
    mass μ ≠ mass ν ∧ (dist (cg μ) C < dist C (cg ν) → mass ν < mass μ) ∧
      (dist C (cg ν) < dist (cg μ) C → mass μ < mass ν)

/-- `archimedes-on-the-equilibrium-of-planes-i-4`, the independent statement. -/
def c46 : Prop :=
  ∀ μ ν : Measure Pt, IsMag μ → IsMag ν → mass μ = mass ν → cg μ ≠ cg ν →
    cg (μ + ν) = midpoint ℝ (cg μ) (cg ν)

/-- `archimedes-on-the-equilibrium-of-planes-i-5`, the independent statement. -/
def c47 : Prop :=
  ∀ μ₁ μ₂ μ₃ : Measure Pt, IsMag μ₁ → IsMag μ₂ → IsMag μ₃ → mass μ₁ = mass μ₂ → mass μ₂ = mass μ₃ →
    Collinear ℝ {cg μ₁, cg μ₂, cg μ₃} → cg μ₁ ≠ cg μ₃ → dist (cg μ₁) (cg μ₂) = dist (cg μ₂) (cg μ₃) →
    cg (μ₁ + μ₂ + μ₃) = cg μ₂

/-- `archimedes-on-the-equilibrium-of-planes-i-5-cor1`, the independent statement. -/
def c48 : Prop :=
  ∀ (m : ℕ) (μ : Fin (2 * m + 1) → Measure Pt) (P v : Pt), 1 ≤ m → (∀ i, IsMag (μ i)) → v ≠ 0 →
    (∀ i, cg (μ i) = P + (i : ℝ) • v) → (∀ i, mass (μ i) = mass (μ (Fin.rev i))) →
    cg (∑ i, μ i) = cg (μ ⟨m, by omega⟩)

/-- `archimedes-on-the-equilibrium-of-planes-i-5-cor2`, the independent statement. -/
def c49 : Prop :=
  ∀ (m : ℕ) (μ : Fin (2 * m + 2) → Measure Pt) (P v : Pt), (∀ i, IsMag (μ i)) → v ≠ 0 →
    (∀ i, cg (μ i) = P + (i : ℝ) • v) → (∀ i, mass (μ i) = mass (μ (Fin.rev i))) →
    cg (∑ i, μ i) = midpoint ℝ (cg (μ 0)) (cg (μ (Fin.last _)))

/-- `archimedes-on-the-equilibrium-of-planes-i-6`, the independent statement. -/
def c50 : Prop :=
  ∀ (μ ν : Measure Pt) (C : Pt), IsMag μ → IsMag ν → (∃ q : ℚ, mass μ = q * mass ν) →
    Sbtw ℝ (cg μ) C (cg ν) → dist (cg μ) C / dist C (cg ν) = mass ν / mass μ → Balance μ ν C

end OldestOpen.Listed.r3u08.Blind
