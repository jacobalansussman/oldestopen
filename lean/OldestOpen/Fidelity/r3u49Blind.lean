import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u49, independent statements (blind)

Conventions not fixed by the rules:
* Space is `E3 := EuclideanSpace ℝ (Fin 3)`, plane is `Pt`. The cosmos (celestial sphere) is the sphere of radius
  `R > 0` about the origin; the celestial axis is a unit vector `e` (north pole `R • e`); the observer's zenith
  is a unit vector `u`, the horizon is the plane `⟪x, u⟫ = 0` (or `⟪x, u⟫ = h` when the earth is off the centre),
  "above the earth" means `⟪x, u⟫ > 0`. A parallel circle is `{x ∈ sphere | ⟪x, e⟫ = z}`; the daily motion keeps
  each star on its parallel. This placement is general up to a rotation.
* Lengths of arcs are one-dimensional Hausdorff measure `μH[1]` of the actual point set, surface area `μH[2]`.
* A star is "always visible" (inside the arctic circle) when its whole parallel is on or above the horizon.
* Jyotiṣkaraṇḍaka v.191–193: arrow (iṣu) `h`, chord (jīvā) `c`, bow/arc (dhanu) `a`, diameter `d = 2r`.
  The bow is the arc of the circle on one side of the chord (either side), and the arrow is the greatest
  distance of that arc from the chord.
* c01 (Satyāṣāḍha Śrauta 25.6.17–22): lengths in puruṣa; the "sixteenth" brick has area 1/16 of a square puruṣa;
  saviśeṣa of the quarter = diagonal of the square of side 1/4, i.e. `√2/4`. The four boards are taken as a
  quadrilateral with the 1/8 and 3/8 boards opposite (the only shape of area 1/16 the commentary has in mind is
  the right trapezium); the half and quarter bricks are halves and quarters of the sixteenth.
* c47: 30 muhūrtas to a day; per muhūrta the moon gains `1835 - 1768 = 67`, the sun `1835 - 1830 = 5` parts on
  the nakṣatras (v.159–160); the sun's conjunction is in days, the moon's in muhūrtas.
-/

namespace OldestOpen.Listed.r3u49.Blind

open Real EuclideanGeometry OldestOpen.Euclid MeasureTheory RealInnerProductSpace

noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cosmos: sphere of radius `R` about the origin. -/
def sph (R : ℝ) : Set E3 := Metric.sphere (0 : E3) R

/-- The parallel circle at height `z` along the axis `e`. -/
def par (R : ℝ) (e : E3) (z : ℝ) : Set E3 := {x ∈ sph R | ⟪x, e⟫ = z}

/-- The great circle whose plane has normal `n`. -/
def great (R : ℝ) (n : E3) : Set E3 := {x ∈ sph R | ⟪x, n⟫ = 0}

/-- Always-visible stars for zenith `u` (axis `e`). -/
def AV (R : ℝ) (e u : E3) : Set E3 :=
  {x ∈ sph R | ∀ y ∈ sph R, ⟪y, e⟫ = ⟪x, e⟫ → 0 ≤ ⟪y, u⟫}

noncomputable def len1 (s : Set E3) : ENNReal := Measure.hausdorffMeasure 1 s

/-- c01: sixteenth brick from boards 1/8, 3/8, 1/4 and the quarter's saviśeṣa (area 1/16); half brick from two
quarters and the saviśeṣa; quarter brick from a quarter and two halves of the saviśeṣa. -/
def c01 : Prop :=
  (∃ A B C D : Pt, AffineIndependent ℝ ![A, B, C] ∧ AffineIndependent ℝ ![B, C, D] ∧
      AffineIndependent ℝ ![C, D, A] ∧ AffineIndependent ℝ ![D, A, B] ∧
      (segment ℝ A C ∩ segment ℝ B D).Nonempty ∧
      dist A B = 1 / 8 ∧ dist B C = 1 / 4 ∧ dist C D = 3 / 8 ∧ dist D A = √2 / 4 ∧
      area (convexHull ℝ {A, B, C, D}) = 1 / 16) ∧
  (∀ A B C : Pt, dist A B = 1 / 4 → dist A C = 1 / 4 → dist B C = √2 / 4 →
      area (convexHull ℝ {A, B, C}) = 1 / 2 * (1 / 16)) ∧
  (∀ A B C : Pt, dist A B = 1 / 4 → dist A C = √2 / 4 / 2 → dist B C = √2 / 4 / 2 →
      area (convexHull ℝ {A, B, C}) = 1 / 4 * (1 / 16))

/-- c02: the equator bisects the heaven; the two tropics (the parallels touching an inclined ecliptic) are equal
to each other and smaller than the equator; the arctic region varies with latitude, vanishing at the equator. -/
def c02 : Prop :=
  ∀ (R : ℝ) (e : E3), 0 < R → ‖e‖ = 1 →
    Measure.hausdorffMeasure 2 {x ∈ sph R | 0 < ⟪x, e⟫} =
        Measure.hausdorffMeasure 2 {x ∈ sph R | ⟪x, e⟫ < 0} ∧
    (∀ n : E3, ‖n‖ = 1 → n ≠ e → n ≠ -e →
      let T := sSup ((fun x => ⟪x, e⟫) '' great R n)
      sInf ((fun x => ⟪x, e⟫) '' great R n) = -T ∧ 0 < T ∧ T < R) ∧
    (∀ u u' : E3, ‖u‖ = 1 → ‖u'‖ = 1 → 0 ≤ ⟪u, e⟫ → ⟪u, e⟫ < ⟪u', e⟫ → AV R e u ⊂ AV R e u') ∧
    (∀ u : E3, ‖u‖ = 1 → ⟪u, e⟫ = 0 → AV R e u ⊆ {R • e, -(R • e)})

/-- c03: antipodes (diametrically opposite), perioeci (same parallel, opposite side of the axis) and antoeci
(same meridian, mirrored in the equator): each relation is symmetric; our perioeci and our antoeci are antipodes
of each other; our antipodes are the antoeci of our perioeci. -/
def c03 : Prop :=
  ∀ (e : E3), ‖e‖ = 1 →
    let per : E3 → E3 := fun x => (2 * ⟪x, e⟫) • e - x
    let ant : E3 → E3 := fun x => x - (2 * ⟪x, e⟫) • e
    ∀ x : E3, per (per x) = x ∧ ant (ant x) = x ∧ -(-x) = x ∧ per x = -(ant x) ∧ -x = ant (per x)

/-- c05: at the equator (axis in the horizon) both poles lie on the horizon, there is no always-visible
region (no arctic circle), and every star rises and sets. -/
def c05 : Prop :=
  ∀ (R : ℝ) (e u : E3), 0 < R → ‖e‖ = 1 → ‖u‖ = 1 → ⟪u, e⟫ = 0 →
    ⟪R • e, u⟫ = 0 ∧ ⟪-(R • e), u⟫ = 0 ∧ AV R e u ⊆ {R • e, -(R • e)} ∧
    ∀ x ∈ sph R, x ≠ R • e → x ≠ -(R • e) →
      (∃ y ∈ par R e ⟪x, e⟫, 0 < ⟪y, u⟫) ∧ (∃ y ∈ par R e ⟪x, e⟫, ⟪y, u⟫ < 0)

/-- c06: every circle bisecting the cosmos (great circle) is either the horizon or is bisected by it. -/
def c06 : Prop :=
  ∀ (R : ℝ) (n m : E3), 0 < R → n ≠ 0 → m ≠ 0 →
    great R n = great R m ∨
      len1 {x ∈ great R n | 0 < ⟪x, m⟫} = len1 {x ∈ great R n | ⟪x, m⟫ < 0}

/-- c07: in the northern temperate zone, parallels north of the equator have the greater segment above the
earth, those south of it the greater segment below; the antarctic circle is wholly hidden and the arctic
wholly visible. -/
def c07 : Prop :=
  ∀ (R : ℝ) (e u : E3), 0 < R → ‖e‖ = 1 → ‖u‖ = 1 → 0 < ⟪u, e⟫ → ⟪u, e⟫ < 1 →
    (∀ z, 0 < z → z < R →
      len1 {y ∈ par R e z | ⟪y, u⟫ < 0} < len1 {y ∈ par R e z | 0 < ⟪y, u⟫}) ∧
    (∀ z, -R < z → z < 0 →
      len1 {y ∈ par R e z | 0 < ⟪y, u⟫} < len1 {y ∈ par R e z | ⟪y, u⟫ < 0}) ∧
    (∀ y ∈ par R e (-(R * √(1 - ⟪u, e⟫ ^ 2))), ⟪y, u⟫ ≤ 0) ∧
    (∀ y ∈ par R e (R * √(1 - ⟪u, e⟫ ^ 2)), 0 ≤ ⟪y, u⟫)

/-- c11: only concentric circles are cut into equal arcs by the same diameters. -/
def c11 : Prop :=
  ∀ (O₁ O₂ : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    ((∀ n : Pt, n ≠ 0 →
        Measure.hausdorffMeasure 1 {x ∈ Metric.sphere O₂ r₂ | 0 < ⟪x - O₁, n⟫} =
          Measure.hausdorffMeasure 1 {x ∈ Metric.sphere O₂ r₂ | ⟪x - O₁, n⟫ < 0}) ↔ O₁ = O₂)

/-- c17: at the pole the equator is horizon, arctic circle (nothing rises or sets) and equinoctial; for others
it stays equinoctial but is neither horizon nor arctic. -/
def c17 : Prop :=
  ∀ (R : ℝ) (e : E3), 0 < R → ‖e‖ = 1 →
    great R e = {x ∈ sph R | ⟪x, e⟫ = 0} ∧
    AV R e e = {x ∈ sph R | 0 ≤ ⟪x, e⟫} ∧
    (∀ x ∈ sph R, (∀ y ∈ par R e ⟪x, e⟫, 0 ≤ ⟪y, e⟫) ∨ (∀ y ∈ par R e ⟪x, e⟫, ⟪y, e⟫ ≤ 0)) ∧
    (∀ u : E3, ‖u‖ = 1 → len1 {x ∈ great R e | 0 < ⟪x, u⟫} = len1 {x ∈ great R e | ⟪x, u⟫ < 0}) ∧
    (∀ u : E3, ‖u‖ = 1 → |⟪u, e⟫| < 1 → great R u ≠ great R e ∧ AV R e u ≠ {x ∈ sph R | 0 ≤ ⟪x, e⟫})

/-- c19: the sphere contains every figure of the same diameter; no other figure contains the sphere of equal
diameter. -/
def c19 : Prop :=
  (∀ K : Set E3, K.Nonempty → IsCompact K →
      ∃ c : E3, K ⊆ Metric.closedBall c (Metric.diam K / 2)) ∧
  (∀ (F : Set E3) (c : E3) (r : ℝ), 0 < r → IsCompact F → Metric.diam F = 2 * r →
      Metric.closedBall c r ⊆ F → F = Metric.closedBall c r)

/-- c21: if the earth (observer) were above the centre, less than half of the cosmos and of every great circle
(zodiac, equator) would be above it; if below, more. -/
def c21 : Prop :=
  ∀ (R h : ℝ) (u : E3), 0 < R → ‖u‖ = 1 →
    (0 < h → h < R →
      Measure.hausdorffMeasure 2 {x ∈ sph R | h < ⟪x, u⟫} < Measure.hausdorffMeasure 2 (sph R) / 2 ∧
      ∀ n : E3, n ≠ 0 → len1 {x ∈ great R n | h < ⟪x, u⟫} < len1 (great R n) / 2) ∧
    (-R < h → h < 0 →
      Measure.hausdorffMeasure 2 (sph R) / 2 < Measure.hausdorffMeasure 2 {x ∈ sph R | h < ⟪x, u⟫} ∧
      ∀ n : E3, n ≠ 0 → len1 (great R n) / 2 < len1 {x ∈ great R n | h < ⟪x, u⟫})

/-- c22: a straight line falling on parallels makes the alternate angles equal. -/
def c22 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ A → D ≠ B → B ∉ line[ℝ, A, C] →
    (line[ℝ, A, C]).Parallel (line[ℝ, B, D]) → (line[ℝ, A, B]).SOppSide C D →
    ∠ C A B = ∠ A B D

/-- c23: arcs standing on equal (central) angles are similar: same ratio to their own circles. -/
def c23 : Prop :=
  ∀ (O₁ P₁ Q₁ O₂ P₂ Q₂ : Pt), dist P₁ O₁ = dist Q₁ O₁ → dist P₂ O₂ = dist Q₂ O₂ →
    0 < ∠ P₁ O₁ Q₁ → ∠ P₁ O₁ Q₁ < π → ∠ P₁ O₁ Q₁ = ∠ P₂ O₂ Q₂ → P₁ ≠ O₁ → P₂ ≠ O₂ →
    let arc := fun (O P Q : Pt) =>
      {X ∈ Metric.sphere O (dist P O) | ∠ P O X + ∠ X O Q = ∠ P O Q}
    (Measure.hausdorffMeasure 1 (arc O₁ P₁ Q₁)).toReal /
        (Measure.hausdorffMeasure 1 (Metric.sphere O₁ (dist P₁ O₁))).toReal =
      (Measure.hausdorffMeasure 1 (arc O₂ P₂ Q₂)).toReal /
        (Measure.hausdorffMeasure 1 (Metric.sphere O₂ (dist P₂ O₂))).toReal

/-- c29: two visual cones with one vertex: true size : apparent size = true distance : apparent distance. -/
def c29 : Prop :=
  ∀ (O P Q : Pt) (t : ℝ), AffineIndependent ℝ ![O, P, Q] → dist O P = dist O Q → 0 < t →
    let P' := AffineMap.homothety O t P
    let Q' := AffineMap.homothety O t Q
    dist P Q / dist P' Q' = dist O (midpoint ℝ P Q) / dist O (midpoint ℝ P' Q')

/-- c31: extending the equal sides of an isosceles triangle by their own length doubles the base, again by the
whole sides quadruples it, and so always. -/
def c31 : Prop :=
  ∀ (A B C : Pt), AffineIndependent ℝ ![A, B, C] → dist A B = dist A C → ∀ n : ℕ,
    dist (AffineMap.homothety A ((2 : ℝ) ^ n) B) (AffineMap.homothety A ((2 : ℝ) ^ n) C) =
      2 ^ n * dist B C

/-- c33: the diameter is a third of the circle (circumference), the radius a sixth. -/
def c33 : Prop := ∀ r : ℝ, 0 < r → 2 * r = 2 * π * r / 3 ∧ r = 2 * π * r / 6

/-- c36: a sphere lit by a sphere: equal → cylindrical shadow; lit larger → shadow widening without end;
light larger → conical (bounded) shadow. The shadow is the set of points outside the lit ball from which the
whole luminous ball is hidden. -/
def c36 : Prop :=
  ∀ (c₁ c₂ : E3) (b a : ℝ), 0 < a → 0 < b → a + b < dist c₁ c₂ →
    let U : Set E3 := {P | P ∉ Metric.closedBall c₂ a ∧
      ∀ Q ∈ Metric.closedBall c₁ b, (segment ℝ P Q ∩ Metric.closedBall c₂ a).Nonempty}
    let axis : Set E3 := line[ℝ, c₁, c₂]
    (a = b → ¬ Bornology.IsBounded U ∧ ∀ P ∈ U, Metric.infDist P axis ≤ a) ∧
    (b < a → ¬ Bornology.IsBounded U ∧ ∀ ρ : ℝ, ∃ P ∈ U, ρ < Metric.infDist P axis) ∧
    (a < b → Bornology.IsBounded U)

/-- `jyotiskarandaka-v88`, the independent statement. -/
def c43 : Prop := ∀ d : ℝ, 0 < d → 3 * d < π * d

/-- `jyotiskarandaka-v182-183`, the independent statement. -/
def c47 : Prop :=
  ∀ F : ℚ, 0 < F →
    F / (1835 - 1768) * 67 / 150 = F / (1835 - 1830) / 30 ∧
    F / (1835 - 1830) * 5 / 67 = F / (1835 - 1768)

/-- The bow on the side of chord `PQ` towards the unit normal `w`; its arrow is `h = r + ⟪O - M, w⟫`. -/
noncomputable def bowArc (O P Q w : Pt) (r : ℝ) : Set Pt :=
  {X ∈ Metric.sphere O r | 0 ≤ ⟪X - midpoint ℝ P Q, w⟫}

/-- `jyotiskarandaka-v191`, the independent statement. -/
def c48 : Prop :=
  ∀ (O P Q w : Pt) (r : ℝ), 0 < r → P ≠ Q → dist P O = r → dist Q O = r → ‖w‖ = 1 → ⟪w, Q - P⟫ = 0 →
    let h := r + ⟪O - midpoint ℝ P Q, w⟫
    dist P Q = √(4 * h * (2 * r - h))

/-- `jyotiskarandaka-v192`, the independent statement. -/
def c49 : Prop :=
  ∀ (O P Q w : Pt) (r : ℝ), 0 < r → P ≠ Q → dist P O = r → dist Q O = r → ‖w‖ = 1 → ⟪w, Q - P⟫ = 0 →
    let h := r + ⟪O - midpoint ℝ P Q, w⟫
    (Measure.hausdorffMeasure 1 (bowArc O P Q w r)).toReal = √(6 * h ^ 2 + dist P Q ^ 2)

/-- `jyotiskarandaka-v193`, the independent statement. -/
def c50 : Prop :=
  ∀ (O P Q w : Pt) (r : ℝ), 0 < r → P ≠ Q → dist P O = r → dist Q O = r → ‖w‖ = 1 → ⟪w, Q - P⟫ = 0 →
    let h := r + ⟪O - midpoint ℝ P Q, w⟫
    h = √(((Measure.hausdorffMeasure 1 (bowArc O P Q w r)).toReal ^ 2 - dist P Q ^ 2) / 6)

end

end OldestOpen.Listed.r3u49.Blind
