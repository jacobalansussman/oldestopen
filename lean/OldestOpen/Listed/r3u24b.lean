import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Unit r3u24, half b: Zenodorus/Pappus on isoperimetric figures, Theon, Huainanzi

Conventions.
- Plane geometry is in `OldestOpen.Euclid.Pt`; areas are `OldestOpen.Euclid.area` (Lebesgue measure of the region).
  Space is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; a surface's area is its 2-dimensional Hausdorff
  measure `μH[2]`.
- Lengths of curved lines: a circle of radius `r` has circumference `2πr`, and an arc subtending the central angle
  `θ` (radians, `0 < θ < 2π`) has length `rθ`.
- An arc is given by its centre `O`, its chord `AB` and a point `P` of the arc off the chord: it is the part of the
  circle on `P`'s side of the line `AB`. Its segment is the part of the disc on that side, its sector the union of
  the radii to its points. It is a semicircle when `O` is on `AB`, less than a semicircle when `O` and `P` are on
  opposite sides, greater when on the same side. Segments are *similar* when the angles in them (`∠APB`) are equal
  (Euclid III def. 11).
- For sectors of less than two right angles (V.28-30) the sector `OAB` is the part of the disc about `O` through `A`
  inside the angle `AOB`; a "trilinear" is a sector less or plus a triangle, as the proofs take it.
- A polygon is `P : Fin n → Pt`, sides `P i P (i+1)` cyclically; "similar" is Euclid VI def. 1 (equal angles at
  corresponding vertices, corresponding sides proportional). A polygon is circumscribed about a circle when it is
  convex and each side touches the circle (meets it and does not cut it, III def. 2). A simple polygon's region is
  its boundary together with the bounded components of the complement; it has no zero or straight angle.
- A solid figure is a compact set in space with interior points. A regular solid is a convex polyhedron (hull of
  finitely many points, with interior) whose symmetries act transitively on its flags (vertex, edge, face).
-/

namespace OldestOpen.Listed.r3u24

open OldestOpen.Euclid EuclideanGeometry MeasureTheory Real

namespace Hb

/-- Circumference of a circle of radius `r`. -/
noncomputable def circum (r : ℝ) : ℝ := 2 * π * r

/-- Data of an arc: chord `AB` of the circle about `O` through `A`, and `P` a point of the circle off `AB`. -/
def ArcData (O A B P : Pt) : Prop :=
  A ≠ B ∧ dist B O = dist A O ∧ dist P O = dist A O ∧ P ∉ line[ℝ, A, B]

/-- The arc of the circle about `O` through `A`, cut off by `AB`, on `P`'s side. -/
def arc (O A B P : Pt) : Set Pt := {X | dist X O = dist A O ∧ (line[ℝ, A, B]).WSameSide X P}

/-- The segment on that arc. -/
def seg (O A B P : Pt) : Set Pt := {X | dist X O ≤ dist A O ∧ (line[ℝ, A, B]).WSameSide X P}

/-- The sector on that arc. -/
def sector (O A B P : Pt) : Set Pt :=
  {X | ∃ Y ∈ arc O A B P, ∃ t ∈ Set.Icc (0 : ℝ) 1, X = AffineMap.lineMap O Y t}

open Classical in
/-- Length of that arc. -/
noncomputable def arcLen (O A B P : Pt) : ℝ :=
  dist A O * (if (line[ℝ, A, B]).SSameSide O P then 2 * π - ∠ A O B else ∠ A O B)

/-- Sector `OAB` of less than two right angles: the disc about `O` through `A` inside the angle `AOB`. -/
def sectorC (O A B : Pt) : Set Pt :=
  {X | dist X O ≤ dist A O ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ X - O = a • (A - O) + b • (B - O)}

/-- Triangle region. -/
def tri (A B C : Pt) : Set Pt := convexHull ℝ {A, B, C}

/-- Perimeter of a polygon. -/
noncomputable def perim {n : ℕ} (P : Fin n → Pt) : ℝ := ∑ i, dist (P i) (P (finRotate n i))

/-- Angle of a polygon at vertex `i`. -/
noncomputable def ang {n : ℕ} (P : Fin n → Pt) (i : Fin n) : ℝ :=
  ∠ (P ((finRotate n).symm i)) (P i) (P (finRotate n i))

/-- Similar polygons (Euclid VI def. 1), vertices corresponding in order. -/
def SimilarPoly {n : ℕ} (P Q : Fin n → Pt) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ i, dist (Q i) (Q (finRotate n i)) = k * dist (P i) (P (finRotate n i)) ∧
    ang Q i = ang P i

/-- Polygon inscribed in the circle about `O` of radius `r`. -/
def Inscribed {n : ℕ} (P : Fin n → Pt) (O : Pt) (r : ℝ) : Prop :=
  3 ≤ n ∧ Function.Injective P ∧ ∀ i, dist (P i) O = r

/-- Convex polygon without zero or straight angles. -/
def ConvexPoly {n : ℕ} (P : Fin n → Pt) : Prop :=
  3 ≤ n ∧ Function.Injective P ∧
    (∀ i, ¬ Collinear ℝ {P ((finRotate n).symm i), P i, P (finRotate n i)}) ∧
    ∀ i j k, (line[ℝ, P i, P (finRotate n i)]).WSameSide (P j) (P k)

/-- Polygon circumscribed about the circle about `O` of radius `r`: each side touches it. -/
def Circumscribed {n : ℕ} (P : Fin n → Pt) (O : Pt) (r : ℝ) : Prop :=
  ConvexPoly P ∧ ∀ i, (∃ X ∈ segment ℝ (P i) (P (finRotate n i)), dist X O = r) ∧
    ∀ Y ∈ segment ℝ (P i) (P (finRotate n i)), r ≤ dist Y O

/-- Simple polygon without zero or straight angles. -/
def SimplePoly {n : ℕ} (P : Fin n → Pt) : Prop :=
  3 ≤ n ∧ Function.Injective P ∧
    (∀ i, ¬ Collinear ℝ {P ((finRotate n).symm i), P i, P (finRotate n i)}) ∧
    ∀ i j, i ≠ j → segment ℝ (P i) (P (finRotate n i)) ∩ segment ℝ (P j) (P (finRotate n j)) ⊆
      ({P i, P (finRotate n i)} : Set Pt) ∩ {P j, P (finRotate n j)}

/-- Boundary of a polygon. -/
def bdry {n : ℕ} (P : Fin n → Pt) : Set Pt := ⋃ i, segment ℝ (P i) (P (finRotate n i))

/-- Region of a simple polygon. -/
def region {n : ℕ} (P : Fin n → Pt) : Set Pt :=
  bdry P ∪ {x | x ∉ bdry P ∧ Bornology.IsBounded (connectedComponentIn (bdry P)ᶜ x)}

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `F` is a face of `K` of dimension `d`. -/
def IsFace (K F : Set E3) (d : ℕ) : Prop :=
  F.Nonempty ∧ IsExposed ℝ K F ∧ Module.finrank ℝ (vectorSpan ℝ F) = d

/-- A flag of `K`: vertex `v` on edge `e` on face `f`. -/
def Flag (K : Set E3) (v : E3) (e f : Set E3) : Prop :=
  IsFace K {v} 0 ∧ IsFace K e 1 ∧ IsFace K f 2 ∧ v ∈ e ∧ e ⊆ f

/-- Regular solid. -/
def RegularSolid (K : Set E3) : Prop :=
  (∃ V : Finset E3, K = convexHull ℝ (V : Set E3)) ∧ (interior K).Nonempty ∧
    ∀ v e f v' e' f', Flag K v e f → Flag K v' e' f' →
      ∃ g : E3 ≃ᵢ E3, g '' K = K ∧ g v = v' ∧ g '' e = e' ∧ g '' f = f'

/-- Plane region `B` lying in a plane `Pl`, with apex `a` at height `h` above that plane: the cone/pyramid. -/
def OnBase (Pl : AffineSubspace ℝ E3) (B : Set E3) (a : E3) (h : ℝ) : Prop :=
  Module.finrank ℝ Pl.direction = 2 ∧ B ⊆ Pl ∧ Metric.infDist a (Pl : Set E3) = h

end Hb

open Hb

/-- `zenodorus-on-isometric-figures-v-19` (Pappus V.19, prop. 10). "I say that the polygon ABΓΔE is also
equiangular ... Therefore of isoperimetric rectilinear figures having an equal number of sides the greatest is both
equilateral and equiangular." -/
def c26 : Prop :=
  ∀ (n : ℕ) (P : Fin n → Pt), SimplePoly P →
    (∀ Q : Fin n → Pt, SimplePoly Q → perim Q = perim P → area (region Q) ≤ area (region P)) →
    (∀ i j, dist (P i) (P (finRotate n i)) = dist (P j) (P (finRotate n j))) ∧ ∀ i j, ang P i = ang P j

/-- `zenodorus-on-isometric-figures-v-19-c` (Pappus V.19). "And it is clear that the circle is the greatest of all
isoperimetric figures, since it was shown greater than the ordered figure of equal perimeter, which is equilateral and
equiangular." "All figures": every compact plane figure whose boundary (its frontier, length = 1-dimensional
Hausdorff measure) is as long as the circle's circumference `2πr` has area at most the circle's. -/
def c27 : Prop :=
  ∀ (K : Set Pt) (O : Pt) (r : ℝ), 0 < r → IsCompact K → (μH[1] (frontier K)).toReal = circum r →
    area K ≤ area (Metric.closedBall O r)

/-- `zenodorus-on-isometric-figures-v-20` (Pappus V.20, prop. 11). "Of circular segments having an equal arc the
semicircle is the greatest." Greatest: greater than every segment with an equal arc that is not a semicircle. -/
def c28 : Prop :=
  ∀ O A B P O' A' B' P' : Pt, ArcData O A B P → O ∈ line[ℝ, A, B] → ArcData O' A' B' P' →
    O' ∉ line[ℝ, A', B'] → arcLen O' A' B' P' = arcLen O A B P → area (seg O' A' B' P') < area (seg O A B P)

/-- `zenodorus-on-isometric-figures-v-21` (Pappus V.21). "The circumferences of circles are to one another as their
diameters." -/
def c29 : Prop :=
  ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ → circum r₁ / circum r₂ = (2 * r₁) / (2 * r₂)

/-- `zenodorus-on-isometric-figures-v-21-a` (Pappus V.21). "The rectangle contained by the straight line AB [the
diameter] and the circumference of the circle is four times the circle." -/
def c30 : Prop :=
  ∀ (O : Pt) (r : ℝ), 0 < r → 4 * area (Metric.closedBall O r) = (2 * r) * circum r

/-- `zenodorus-on-isometric-figures-v-22` (Pappus V.22, prop. 12). "For similar polygons inscribed in or
circumscribed about circles have their perimeters in the same ratio to one another as the radii; so that the
circumferences of the circles are to one another as the diameters." Polygons are simple (an inscribed one is then
convex, a circumscribed one is convex by definition), so Euclid's similarity by angles and sides is the usual one. -/
def c31 : Prop :=
  (∀ (n : ℕ) (P Q : Fin n → Pt) (O O' : Pt) (r r' : ℝ), 0 < r → 0 < r' →
    ((SimplePoly P ∧ SimplePoly Q ∧ Inscribed P O r ∧ Inscribed Q O' r') ∨
      (Circumscribed P O r ∧ Circumscribed Q O' r')) →
    SimilarPoly P Q → perim Q / perim P = r' / r) ∧
  ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ → circum r₁ / circum r₂ = (2 * r₁) / (2 * r₂)

/-- `zenodorus-on-isometric-figures-v-23` (Pappus V.23). "As the perimeter ABΓ of the circle is to the arc BZE, so
is the circle ABΓ to the sector BΔE." -/
def c32 : Prop :=
  ∀ O A B P : Pt, ArcData O A B P →
    circum (dist A O) / arcLen O A B P = area (Metric.closedBall O (dist A O)) / area (sector O A B P)

/-- `zenodorus-on-isometric-figures-v-24-a` (Pappus V.24). "Let another arc BH be taken, greater than BZ and less
than BZE, commensurable with the perimeter ABΓ, as is a lemma of the Sphaerica." Arcs as lengths in `(0, 2πr]`;
commensurable = rational ratio. -/
def c33 : Prop :=
  ∀ r a b : ℝ, 0 < r → 0 < a → a < b → b ≤ circum r →
    ∃ c : ℝ, a < c ∧ c < b ∧ ∃ q : ℚ, c / circum r = q

/-- `zenodorus-on-isometric-figures-v-26` (Pappus V.26, prop. 13). "Similar segments of circles are to one another as
the squares on their bases, and their arcs are to one another as the bases." -/
def c34 : Prop :=
  ∀ O A B P O' A' B' P' : Pt, ArcData O A B P → ArcData O' A' B' P' → ∠ A P B = ∠ A' P' B' →
    area (seg O A B P) / area (seg O' A' B' P') = dist A B ^ 2 / dist A' B' ^ 2 ∧
    arcLen O A B P / arcLen O' A' B' P' = dist A B / dist A' B'

/-- `zenodorus-on-isometric-figures-v-28` (Pappus V.28, prop. 14). "Let there be two circles and at their centres
equal angles ABΓ, ΔEZ, and tangents AH, ΔΘ, and perpendiculars AK, ΔΛ; to show that as triangle AHK is to the
trilinear AΓK, so is triangle ΔΘΛ to the trilinear ΔZΛ." `H, K` on `BΓ`; the trilinear `AΓK` is the part of the
sector `BAΓ` beyond `AK`. Angles acute, as the figure needs. -/
def c35 : Prop :=
  ∀ B A Γ H K E Δ Z Θ Λ : Pt, A ≠ B → dist Γ B = dist A B → Δ ≠ E → dist Z E = dist Δ E →
    ∠ A B Γ = ∠ Δ E Z → 0 < ∠ A B Γ → ∠ A B Γ < π / 2 →
    H ∈ line[ℝ, B, Γ] → inner ℝ (H - A) (A - B) = 0 → K ∈ line[ℝ, B, Γ] → inner ℝ (A - K) (Γ - B) = 0 →
    Θ ∈ line[ℝ, E, Z] → inner ℝ (Θ - Δ) (Δ - E) = 0 → Λ ∈ line[ℝ, E, Z] → inner ℝ (Δ - Λ) (Z - E) = 0 →
    area (tri A H K) / area {X | X ∈ sectorC B A Γ ∧ 0 ≤ inner ℝ (X - K) (Γ - B)} =
      area (tri Δ Θ Λ) / area {X | X ∈ sectorC E Δ Z ∧ 0 ≤ inner ℝ (X - Λ) (Z - E)}

/-- `zenodorus-on-isometric-figures-v-29` (Pappus V.29, prop. 15). "Let ABΓ be a right-angled triangle, and about
the centre Γ through A let the arc AΔ be drawn, and let the angle at B be right; to show that the sector AΔΓ has to
the trilinear [ΔAB] a greater ratio than a right angle to the angle contained by BΓA." `Δ` on `ΓB` produced; the
trilinear is the part of the sector beyond `AB` (sector less triangle, as in the proof). -/
def c36 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → Γ ≠ B → ∠ A B Γ = π / 2 →
    let Δ : Pt := Γ + (dist Γ A / dist Γ B) • (B - Γ)
    area (sectorC Γ A Δ) / area {X | X ∈ sectorC Γ A Δ ∧ 0 ≤ inner ℝ (X - B) (B - Γ)} >
      (π / 2) / ∠ B Γ A

/-- `zenodorus-on-isometric-figures-v-30` (Pappus V.30, prop. 16). "Again let ABΓ be a right-angled triangle with
the angle at B right, and about the centre Γ through A let the arc AΔ of a circle be drawn; I say that the sector
AΓΔ has to the trilinear ABΔ a greater ratio than a right angle to the angle AΓΔ." As the proof has it, `Δ` is on
`BΓ` produced beyond `Γ` (angle `AΓΔ` = right + `BAΓ`) and the trilinear is triangle `ABΓ` together with the
sector. -/
def c37 : Prop :=
  ∀ A B Γ : Pt, A ≠ B → Γ ≠ B → ∠ A B Γ = π / 2 →
    let Δ : Pt := Γ + (dist Γ A / dist Γ B) • (Γ - B)
    area (sectorC Γ A Δ) / area (tri A B Γ ∪ sectorC Γ A Δ) > (π / 2) / ∠ A Γ Δ

/-- `zenodorus-on-isometric-figures-v-31` (Pappus V.31, prop. 17). "Let there be two segments of circles ABΓ, ΔEZ
having equal arcs ABΓ, ΔEZ, and let ABΓ be a semicircle, and ΔEZ first less than a semicircle; I say that the
semicircle is greater than the segment." -/
def c38 : Prop :=
  ∀ O A B P O' A' B' P' : Pt, ArcData O A B P → O ∈ line[ℝ, A, B] → ArcData O' A' B' P' →
    (line[ℝ, A', B']).SOppSide O' P' → arcLen O' A' B' P' = arcLen O A B P →
    area (seg O' A' B' P') < area (seg O A B P)

/-- `zenodorus-on-isometric-figures-v-32` (Pappus V.32, prop. 18). "Now let the segment ΔEZ again be greater than a
semicircle; I say that so too the semicircle is greater." -/
def c39 : Prop :=
  ∀ O A B P O' A' B' P' : Pt, ArcData O A B P → O ∈ line[ℝ, A, B] → ArcData O' A' B' P' →
    (line[ℝ, A', B']).SSameSide O' P' → arcLen O' A' B' P' = arcLen O A B P →
    area (seg O' A' B' P') < area (seg O A B P)

/-- `zenodorus-on-isometric-figures-v-33` (Pappus V.33). "The philosophers ... add this too, that of all solid
figures having an equal surface the sphere is the greatest." -/
def c40 : Prop :=
  ∀ (K : Set E3) (c : E3) (R : ℝ), 0 < R → IsCompact K → (interior K).Nonempty →
    μH[2] (frontier K) = μH[2] (Metric.sphere c R) → volume K ≤ volume (Metric.closedBall c R)

/-- `zenodorus-on-isometric-figures-th-2` (Theon, In Ptol. Synt. I). "Let there be the sphere and one of the
regular solids having its surface equal to the sphere; I say that the sphere is greater than the polyhedron ... the
cone having as base a circle equal to the surface of the sphere and height equal to its radius is greater than the
pyramid having as base a rectilinear figure equal to the surface of the polyhedron and height equal to the radius of
the inscribed sphere ... but the cone is equal to the sphere ... and the pyramid is equal to the polyhedron." -/
def c42 : Prop :=
  ∀ (K : Set E3) (c : E3) (R : ℝ), RegularSolid K → 0 < R →
    μH[2] (frontier K) = μH[2] (Metric.sphere c R) →
    volume K < volume (Metric.closedBall c R) ∧
    ∃ (c₀ : E3) (ρ : ℝ), 0 < ρ ∧ Metric.closedBall c₀ ρ ⊆ K ∧
      (∀ f, IsFace K f 2 → ∃ x ∈ f, dist x c₀ = ρ) ∧ ρ < R ∧
      ∀ (Pl Pl' : AffineSubspace ℝ E3) (p a a' : E3) (s : ℝ) (V : Finset E3),
        OnBase Pl (Metric.closedBall p s ∩ Pl) a R → p ∈ Pl →
        μH[2] (Metric.closedBall p s ∩ Pl) = μH[2] (Metric.sphere c R) →
        OnBase Pl' (convexHull ℝ (V : Set E3)) a' ρ →
        μH[2] (convexHull ℝ (V : Set E3)) = μH[2] (frontier K) →
        volume (convexHull ℝ (insert a (Metric.closedBall p s ∩ Pl))) = volume (Metric.closedBall c R) ∧
        volume (convexHull ℝ (insert a' (convexHull ℝ (V : Set E3)))) = volume K ∧
        volume (convexHull ℝ (insert a' (convexHull ℝ (V : Set E3)))) <
          volume (convexHull ℝ (insert a (Metric.closedBall p s ∩ Pl)))

/-- `huainanzi-tianwen-xun-c35` (juan 3, f.22b). "The spirits of the Northern Dipper have a female and a male. In the
eleventh month they begin to be established at zi; each month they move one chronogram, the male moving leftward,
the female rightward. In the fifth month they meet at wu ...; in the eleventh month they meet at zi." Branches as
`ZMod 12` from zi = 0 (wu = 6); `k` months after the start is month `11 + k`. -/
def c47 : Prop :=
  ∀ male female : ℕ → ZMod 12, male 0 = 0 → female 0 = 0 →
    (∀ k, male (k + 1) = male k + 1) → (∀ k, female (k + 1) = female k - 1) →
    ((11 + 6 : ZMod 12) = 5 ∧ male 6 = 6 ∧ female 6 = 6) ∧
    ((11 + 12 : ZMod 12) = 11 ∧ male 12 = 0 ∧ female 12 = 0)

/-- `huainanzi-tianwen-xun-c46` (juan 3, f.27b). "If the shadow were equal to the gnomon, then the height would be
equal to the distance." Ground line through the shadow's end `T` and the gnomon's foot `B`; gnomon `BG` and the
height `FS` (over `F` on the ground) perpendicular to it; the ray from `S` past `G` ends at `T`. The distance is
taken from the shadow's end. -/
def c49 : Prop :=
  ∀ T B G F S : Pt, T ≠ B → (∃ s : ℝ, F - T = s • (B - T)) → inner ℝ (G - B) (B - T) = 0 →
    (∃ t : ℝ, S - T = t • (G - T)) → inner ℝ (S - F) (B - T) = 0 → dist T B = dist B G →
    dist F S = dist F T

theorem c29_true : c29 := by
  intro r₁ r₂ h₁ h₂
  unfold circum
  field_simp

theorem c30_true : c30 := by
  intro O r hr
  unfold area circum
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,
    InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp) O r]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, Real.pi_nonneg]
  ring

theorem c33_true : c33 := by
  intro r a b hr ha hab hb
  have hC : 0 < circum r := by unfold circum; positivity
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (div_lt_div_of_pos_right hab hC)
  refine ⟨q * circum r, ?_, ?_, q, by field_simp⟩
  · rwa [div_lt_iff₀ hC] at h1
  · rwa [lt_div_iff₀ hC] at h2

theorem c47_true : c47 := by
  intro m f hm0 hf0 hm hf
  have h1 : ∀ k : ℕ, m k = k := by
    intro k
    induction k with
    | zero => simp [hm0]
    | succ k ih => rw [hm, ih]; push_cast; ring
  have h2 : ∀ k : ℕ, f k = -k := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih => rw [hf, ih]; push_cast; ring
  simp only [h1, h2]
  decide

theorem c49_true : c49 := by
  rintro T B G F S hTB ⟨s, hs⟩ hG ⟨t, ht⟩ hS hd
  have hv : B - T ≠ 0 := sub_ne_zero.mpr (Ne.symm hTB)
  have hSF : S - F = (t - s) • (B - T) + t • (G - B) := by
    have e1 : S - F = (S - T) - (F - T) := by abel
    have e2 : G - T = (B - T) + (G - B) := by abel
    rw [e1, ht, hs, e2]
    module
  have hts : t = s := by
    rw [hSF, inner_add_left, inner_smul_left, inner_smul_left, hG, real_inner_self_eq_norm_sq] at hS
    have hn : ‖B - T‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp only [conj_trivial, mul_zero, add_zero, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, hn, or_false] at hS
    linarith
  subst hts
  have h1 : ‖G - B‖ = ‖B - T‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm G B, ← hd, dist_comm]
  rw [dist_comm F S, dist_eq_norm, dist_eq_norm, hSF, hs, sub_self, zero_smul, zero_add, norm_smul, norm_smul, h1]

end OldestOpen.Listed.r3u24
