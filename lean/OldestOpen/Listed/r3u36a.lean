import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# Listed claims, unit r3u36, half a (Hero, *Metrica* III; Hero, *Pneumatica* I; Frontinus, *De aquaeductu*;
Balbus, *Expositio et ratio omnium formarum*)

Conventions (definitions relied on, stated once here):
* The plane is `OldestOpen.Euclid.Pt`, plane area is `OldestOpen.Euclid.area` (Lebesgue measure), ruler-and-compass
  construction is `OldestOpen.Euclid.Constructible`. A "given ratio" is the ratio `dist K₁ K₂ / dist K₃ K₄` of two
  given lengths, the four points being part of the data.
* Space for upright solids (prisms, cylinders, vessels, pyramids, cones standing on a horizontal base) is
  `Pt × ℝ` (horizontal plane × height) with Lebesgue (product) measure `volume`; space in general position
  (c23, c08, spheres) is `Ha.E3 := EuclideanSpace ℝ (Fin 3)`; the surface measure of a sphere is `μH[2]`.
* A (convex) rectilinear figure (c02, c03) is the convex hull of a finite set of points with nonempty interior, a
  point on one of its sides is a point of its frontier; Hero's quadrilateral (c01) is `ABΓΔ` with crossing diagonals.
  A straight line `EZ` divides a figure in the ratio `ρ` (`Ha.Divides`) when the closed parts on its two sides have
  areas in ratio `ρ`, both positive. Hero's analyses of III.13, III.15 presuppose the dividing line ("let EZ be
  drawn"), so these are stated (R8, R17) as: if such a line exists, one exists through a constructible point.
* III.16 (c04): the lengths `AB`, `ΓΔ` on the two parallels are signed, measured in one common direction of the
  parallels (`Ha.sl`), which makes Hero's construction exact (R8); stated, like III.13, for the case a line exists.
* A sphere given by a diameter `ΓΔ` of one of its great circles (c05): radius `ρ = ΓΔ / 2`; in space the sphere
  is centred at the origin and `Γ` corresponds to `(-ρ, 0, 0)`, so the plane at right angles to the diameter
  through the point `X` of `ΓΔ` is `x₀ = -ρ + ΓX`. The segment (or surface) on `Γ`'s side is the first term.
* A rectangle `PQRS` (c21, c22): `P ≠ Q`, `P ≠ S`, a right angle at `P`, and `R = Q + (S - P)`; a square is a
  rectangle with `PQ = PS`.
* An oblique prism or cylinder (c07): base `K` in the plane of height `0`, each horizontal section at height `z`
  the base translated by `z • w`. A pyramid or cone (c07): base `K` (a measurable set of positive finite area), apex above the point `a` at height `h`, section at height `z` the image of the base under
  the homothety with centre `a` and ratio `1 - z / h`. "Tapering solids are not so": for every such solid and
  every cut parallel to the base, the parts are not in the ratio of the lengths.
-/

namespace OldestOpen.Listed.r3u36

open OldestOpen.Euclid OldestOpen.Euclid.BookI EuclideanGeometry MeasureTheory
open scoped Real RealInnerProductSpace

namespace Ha

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Twice the signed area of `P Q X` (positive when `X` is left of the directed line `PQ`). -/
def side (P Q X : Pt) : ℝ := (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0)

/-- The line `PQ` divides the figure `K` in ratio `ρ` (left part to right part, both positive). -/
def Divides (K : Set Pt) (P Q : Pt) (ρ : ℝ) : Prop :=
  P ≠ Q ∧ 0 < area (K ∩ {X | side P Q X ≤ 0}) ∧
    area (K ∩ {X | 0 ≤ side P Q X}) = ρ * area (K ∩ {X | side P Q X ≤ 0})

/-- Signed length of `AB` along the direction `w`. -/
noncomputable def sl (w A B : Pt) : ℝ := inner ℝ (B - A) w / ‖w‖

/-- Oblique prism (or cylinder) on base `K`, translation `w` per unit height, between heights `a` and `b`. -/
def oprism (K : Set Pt) (w : Pt) (a b : ℝ) : Set (Pt × ℝ) :=
  {x | x.2 ∈ Set.Icc a b ∧ x.1 - x.2 • w ∈ K}

/-- Pyramid or cone on base `K` with apex over `a` at height `h`. -/
def cone (K : Set Pt) (a : Pt) (h : ℝ) : Set (Pt × ℝ) :=
  {x | 0 ≤ x.2 ∧ x.2 ≤ h ∧ ∃ q ∈ K, x.1 = (1 - x.2 / h) • q + (x.2 / h) • a}

/-- Rectangle `PQRS`. -/
def IsRect (P Q R S : Pt) : Prop := P ≠ Q ∧ P ≠ S ∧ ∠ S P Q = π / 2 ∧ R = Q + (S - P)

/-- Rectangular block with corner `P` and mutually perpendicular edges `u, v, w`. -/
def block (P u v w : E3) : Set E3 :=
  {x | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ Set.Icc (0 : ℝ) 1,
    x = P + a • u + b • v + c • w}

lemma vol_oprism {K : Set Pt} (hK : MeasurableSet K) (w : Pt) (a b : ℝ) :
    volume (oprism K w a b) = volume K * volume (Set.Icc a b) := by
  have hm : MeasurableSet (oprism K w a b) := by
    have h1 : MeasurableSet {x : Pt × ℝ | x.2 ∈ Set.Icc a b} := measurable_snd measurableSet_Icc
    have h2 : MeasurableSet {x : Pt × ℝ | x.1 - x.2 • w ∈ K} :=
      (measurable_fst.sub (measurable_snd.smul_const w)) hK
    exact h1.inter h2
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have hs : ∀ y : ℝ, volume ((fun x : Pt => (x, y)) ⁻¹' oprism K w a b) =
      (Set.Icc a b).indicator (fun _ => volume K) y := by
    intro y
    by_cases hy : y ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hy]
      have : (fun x : Pt => (x, y)) ⁻¹' oprism K w a b = (fun x => x + -(y • w)) ⁻¹' K := by
        ext x; simp [oprism, hy.1, hy.2, sub_eq_add_neg]
      rw [this, measure_preimage_add_right]
    · have : (fun x : Pt => (x, y)) ⁻¹' oprism K w a b = ∅ := by
        ext x
        simp only [Set.mem_preimage, oprism, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hy
      rw [this, measure_empty]; simp [hy]
  simp_rw [hs]
  rw [lintegral_indicator_const measurableSet_Icc]

end Ha

/-! ## Hero, *Metrica* III -/

/-- hero-metrica-iii-13. "The same being supposed, let the given point be on no side of the quadrilateral ...
let EZ be drawn making the ratio of ABZH to ZHΓΔ given ... it is reduced to the cutting off of an area; EZ is
therefore given in position." (A quadrilateral, a point on none of its sides, a given ratio: a straight line through
the point divides the quadrilateral in the given ratio, and it can be constructed.) -/
def c01 : Prop :=
  ∀ (A B C D E K₁ K₂ K₃ K₄ : Pt), AffineIndependent ℝ ![A, B, C] →
    (∃ X, Sbtw ℝ A X C ∧ Sbtw ℝ B X D) → K₁ ≠ K₂ → K₃ ≠ K₄ →
    E ∉ segment ℝ A B ∪ segment ℝ B C ∪ segment ℝ C D ∪ segment ℝ D A →
    (∃ Z, Ha.Divides (convexHull ℝ {A, B, C, D}) E Z (dist K₁ K₂ / dist K₃ K₄)) →
    ∃ Z, Constructible {A, B, C, D, E, K₁, K₂, K₃, K₄} Z ∧
      Ha.Divides (convexHull ℝ {A, B, C, D}) E Z (dist K₁ K₂ / dist K₃ K₄)

/-- hero-metrica-iii-14. "Next we shall show how, given a polygonal rectilinear figure and a point on one of its
sides, to draw from the point a straight line dividing the area in the given ratio." -/
def c02 : Prop :=
  ∀ (V : Finset Pt) (H K₁ K₂ K₃ K₄ : Pt), (interior (convexHull ℝ (V : Set Pt))).Nonempty →
    K₁ ≠ K₂ → K₃ ≠ K₄ → H ∈ frontier (convexHull ℝ (V : Set Pt)) →
    ∃ Θ, Constructible ((V : Set Pt) ∪ {H, K₁, K₂, K₃, K₄}) Θ ∧
      Ha.Divides (convexHull ℝ (V : Set Pt)) H Θ (dist K₁ K₂ / dist K₃ K₄)

/-- hero-metrica-iii-15. "The same being supposed, let the given point be on no side, and let it be H; and let HΘ
be drawn so as to divide the area in a given ratio ... it is reduced to the cutting off of an area; HΘ is therefore
given in position." -/
def c03 : Prop :=
  ∀ (V : Finset Pt) (H K₁ K₂ K₃ K₄ : Pt), (interior (convexHull ℝ (V : Set Pt))).Nonempty →
    K₁ ≠ K₂ → K₃ ≠ K₄ → H ∉ frontier (convexHull ℝ (V : Set Pt)) →
    (∃ Θ, Ha.Divides (convexHull ℝ (V : Set Pt)) H Θ (dist K₁ K₂ / dist K₃ K₄)) →
    ∃ Θ, Constructible ((V : Set Pt) ∪ {H, K₁, K₂, K₃, K₄}) Θ ∧
      Ha.Divides (convexHull ℝ (V : Set Pt)) H Θ (dist K₁ K₂ / dist K₃ K₄)

/-- hero-metrica-iii-16. "Two parallels AB, ΓΔ being given in position, and E being given, to draw KBΔ making AB
and ΓΔ together given." (A, Γ fixed points of the two parallels, `A' - A` their common direction; the line
through E meets them at B and Δ; AB, ΓΔ signed along that direction.) -/
def c04 : Prop :=
  ∀ (A A' C E U V : Pt), A ≠ A' → C ∉ line[ℝ, A, A'] → U ≠ V →
    (∃ B D : Pt, B ≠ D ∧ (∃ t : ℝ, B = A + t • (A' - A)) ∧ (∃ t : ℝ, D = C + t • (A' - A)) ∧
      E ∈ line[ℝ, B, D] ∧ Ha.sl (A' - A) A B + Ha.sl (A' - A) C D = dist U V) →
    ∃ B D : Pt, Constructible {A, A', C, E, U, V} B ∧ Constructible {A, A', C, E, U, V} D ∧
      (B ≠ D ∧ (∃ t : ℝ, B = A + t • (A' - A)) ∧ (∃ t : ℝ, D = C + t • (A' - A)) ∧
        E ∈ line[ℝ, B, D] ∧ Ha.sl (A' - A) A B + Ha.sl (A' - A) C D = dist U V)

/-- hero-metrica-iii-17. "A sphere and a ratio being given, to cut the surface of the sphere by a plane so that
the surfaces of the segments have to one another the given ratio." (ΓΔ the diameter of a great circle, cut at E
with ΓE : EΔ = A : B, the plane at right angles to ΓΔ through E.) -/
def c05 : Prop :=
  ∀ Γ Δ K₁ K₂ K₃ K₄ : Pt, Γ ≠ Δ → K₁ ≠ K₂ → K₃ ≠ K₄ →
    ∃ X : Pt, Constructible {Γ, Δ, K₁, K₂, K₃, K₄} X ∧ X ∈ openSegment ℝ Γ Δ ∧
      μH[2] (Metric.sphere (0 : Ha.E3) (dist Γ Δ / 2) ∩ {x | x 0 ≤ -(dist Γ Δ / 2) + dist Γ X}) =
        ENNReal.ofReal (dist K₁ K₂ / dist K₃ K₄) *
          μH[2] (Metric.sphere (0 : Ha.E3) (dist Γ Δ / 2) ∩ {x | -(dist Γ Δ / 2) + dist Γ X ≤ x 0})

/-- hero-metrica-iii-19. "Given a triangle ABΓ, to take a point Δ such that, when ΔA, ΔB, ΔΓ are joined, the
triangles ABΔ, ΔBΓ, ΓAΔ are equal." -/
def c06 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    ∃ D : Pt, Constructible {A, B, C} D ∧
      area (convexHull ℝ {A, B, D}) = area (convexHull ℝ {D, B, C}) ∧
      area (convexHull ℝ {D, B, C}) = area (convexHull ℝ {C, A, D})

/-- hero-metrica-iii-19b. "Solids of equal thickness, such as cylinders and parallelepipeds and in general those
whose bases are the same as their tops, are easily divided in the given ratios: for whatever ratio the length has,
the solid has the same. But the divisions of tapering ones, such as pyramids and cones, are not so." -/
def c07 : Prop :=
  (∀ (K : Set Pt) (w : Pt) (h t : ℝ), MeasurableSet K → 0 < volume K → volume K < ⊤ → 0 < t → t < h →
    (volume {x ∈ Ha.oprism K w 0 h | x.2 ≤ t}).toReal /
      (volume {x ∈ Ha.oprism K w 0 h | t ≤ x.2}).toReal = t / (h - t)) ∧
  (∀ (K : Set Pt) (a : Pt) (h t : ℝ), MeasurableSet K → 0 < volume K → volume K < ⊤ → 0 < t → t < h →
    (volume {x ∈ Ha.cone K a h | x.2 ≤ t}).toReal /
      (volume {x ∈ Ha.cone K a h | t ≤ x.2}).toReal ≠ t / (h - t))

/-- hero-metrica-iii-23. "To cut the given sphere by a plane so that the segments of the sphere have to one another
the prescribed ratio." (Hero cuts the diameter by Archimedes' *Sphere and Cylinder* II.4, a cubic problem, not a
ruler-and-compass step, so only the existence of the cutting plane is asserted, R6.) -/
def c08 : Prop :=
  ∀ (O : Ha.E3) (r a b : ℝ), 0 < r → 0 < a → 0 < b →
    ∃ (n : Ha.E3) (c : ℝ), n ≠ 0 ∧
      (volume (Metric.closedBall O r ∩ {x | ⟪x, n⟫ ≤ c})).toReal /
        (volume (Metric.closedBall O r ∩ {x | c ≤ ⟪x, n⟫})).toReal = a / b

/-! ## Hero, *Pneumatica* I -/

/-- hero-pneumatica-i-24. "Make the vessel AB, cylindrical or a right parallelepiped solid, and beside it another,
CD, on the same base level ... let the base of AB be double the base of CD, since we wish the water to be double the
wine." (The water and the wine stand in layers of equal height; the volumes are as the bases, here in a chosen
ratio `k`.) -/
def c19 : Prop :=
  ∀ (K₁ K₂ : Set Pt) (k a b : ℝ), volume K₁ ≠ ⊤ → volume K₂ ≠ ⊤ → 0 < area K₂ → 0 < k →
    area K₁ = k * area K₂ → a < b →
    (volume (K₁ ×ˢ Set.Icc a b)).toReal = k * (volume (K₂ ×ˢ Set.Icc a b)).toReal

/-- hero-pneumatica-i-25. "As much water as we take off through the tap, so much wine will flow from the figure in
the given ratio to the water taken off ... let the base of the vessel AB have to the base of the vessel HΘ the
prescribed ratio." (Both levels fall by the same height; the water drawn and the wine delivered are as the bases.) -/
def c20 : Prop :=
  ∀ (Kw Kv : Set Pt) (a b : ℝ), volume Kw ≠ ⊤ → volume Kv ≠ ⊤ → 0 < area Kw → 0 < area Kv → a < b →
    (volume (Kw ×ˢ Set.Icc a b)).toReal / (volume (Kv ×ˢ Set.Icc a b)).toReal = area Kw / area Kv

/-! ## Frontinus and Balbus -/

/-- frontinus-de-aquaeductu-pipe-tables-1-24-6. "The square digit is greater than the round by three fourteenths of
itself, the round smaller than the square by three elevenths of itself, because its corners are rubbed off." -/
def c21 : Prop :=
  ∀ P Q R S c : Pt, Ha.IsRect P Q R S → dist P Q = dist P S →
    (area (convexHull ℝ {P, Q, R, S}) - area (Metric.closedBall c (dist P Q / 2)) =
        3 / 14 * area (convexHull ℝ {P, Q, R, S})) ∧
    (area (convexHull ℝ {P, Q, R, S}) - area (Metric.closedBall c (dist P Q / 2)) =
        3 / 11 * area (Metric.closedBall c (dist P Q / 2)))

/-- `balbus-expositio-et-ratio-omnium-formarum-ii-6`: Every rectangle PQRS (any position) has area PQ · PS. -/
def c22 : Prop :=
  ∀ P Q R S : Pt, Ha.IsRect P Q R S → area (convexHull ℝ {P, Q, R, S}) = dist P Q * dist P S

/-- `balbus-expositio-et-ratio-omnium-formarum-ii-7`: Every rectangular block in space (corner P, mutually perpendicular nonzero edges u, v, w, any orientation) has volume ‖u‖·‖v‖·‖w‖. -/
def c23 : Prop :=
  ∀ P u v w : Ha.E3, u ≠ 0 → v ≠ 0 → w ≠ 0 → inner ℝ u v = 0 → inner ℝ v w = 0 → inner ℝ u w = 0 →
    (volume (Ha.block P u v w)).toReal = ‖u‖ * ‖v‖ * ‖w‖

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-3`: If B lies strictly between A and Γ, Δ ≠ B and ∠ABΔ = ∠ΔBΓ, then both angles are right; and for every point E ≠ B on the line AΓ, the points E, B, Δ form a triangle with a right angle at B. -/
def c24 : Prop :=
  ∀ A B C D : Pt, Sbtw ℝ A B C → D ≠ B → ∠ A B D = ∠ D B C →
    (∠ A B D = π / 2 ∧ ∠ D B C = π / 2) ∧
    ∀ E : Pt, E ∈ line[ℝ, A, C] → E ≠ B → AffineIndependent ℝ ![E, B, D] ∧ ∠ E B D = π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-4`: In every triangle ABΓ with ∠ABΓ obtuse (greater than a right angle), the foot F of the perpendicular from A to the line BΓ lies outside the side, with B strictly between F and Γ. -/
def c25 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → π / 2 < ∠ A B C →
    ∀ F : Pt, F ∈ line[ℝ, B, C] → inner ℝ (A - F) (C - B) = 0 → Sbtw ℝ F B C

/-! ## Proofs -/

theorem c06_true : c06 := by
  intro A B C hT
  have hd := Prop43to46Aux.affInd_iff.1 hT
  have hA : Constructible {A, B, C} A := .base (by simp)
  have hB : Constructible {A, B, C} B := .base (by simp)
  have hC : Constructible {A, B, C} C := .base (by simp)
  refine ⟨(1 / 3 : ℝ) • (A + B + C), ?_, ?_, ?_⟩
  · refine Prop43to46Aux.C_inter hA (Prop43to46Aux.C_mid hB hC) hB (Prop43to46Aux.C_mid hA hC) ?_ ?_ ?_
    · have : Prop43to46Aux.det2 ((1 / 2 : ℝ) • (B + C) - A) ((1 / 2 : ℝ) • (A + C) - B) =
          3 / 4 * Prop43to46Aux.det2 (B - A) (C - A) := by
        simp [Prop43to46Aux.det2]; ring
      rw [this]; exact mul_ne_zero (by norm_num) hd
    · simp [Prop43to46Aux.det2]; ring
    · simp [Prop43to46Aux.det2]; ring
  · rw [Prop39to42Aux.area_tri, Prop39to42Aux.area_tri]
    congr 1; rw [abs_eq_abs]; left; simp [Prop39to42Aux.cross]; ring
  · rw [Prop39to42Aux.area_tri, Prop39to42Aux.area_tri]
    congr 1; rw [abs_eq_abs]; left; simp [Prop39to42Aux.cross]; ring

theorem c07_true : c07 := by
  refine ⟨?_, ?_⟩
  · intro K w h t hK hK0 hKt ht0 hth
    have e1 : {x ∈ Ha.oprism K w 0 h | x.2 ≤ t} = Ha.oprism K w 0 t := by
      ext x; simp only [Ha.oprism, Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h0, -⟩, hk⟩, ht⟩; exact ⟨⟨h0, ht⟩, hk⟩
      · rintro ⟨⟨h0, ht⟩, hk⟩; exact ⟨⟨⟨h0, by linarith⟩, hk⟩, ht⟩
    have e2 : {x ∈ Ha.oprism K w 0 h | t ≤ x.2} = Ha.oprism K w t h := by
      ext x; simp only [Ha.oprism, Set.mem_setOf_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨⟨-, h1⟩, hk⟩, ht⟩; exact ⟨⟨ht, h1⟩, hk⟩
      · rintro ⟨⟨ht, h1⟩, hk⟩; exact ⟨⟨⟨by linarith, h1⟩, hk⟩, ht⟩
    rw [e1, e2, Ha.vol_oprism hK, Ha.vol_oprism hK, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    have hk : 0 < (volume K).toReal := ENNReal.toReal_pos hK0.ne' hKt.ne
    rw [mul_div_mul_left _ _ hk.ne', sub_zero]
  · intro K a h t _ _ _ ht0 hth
    have hh : 0 < h := by linarith
    set l : ℝ := 1 - t / h with hl
    have hl0 : 0 < l := by rw [hl, sub_pos, div_lt_one hh]; exact hth
    have hl1 : l < 1 := by rw [hl]; have := div_pos ht0 hh; linarith
    have htl : t = h * (1 - l) := by rw [hl]; field_simp; ring
    have hh0 : h ≠ 0 := hh.ne'
    have hl0' : l ≠ 0 := hl0.ne'
    set S := Ha.cone K a h with hS
    have hU : {x ∈ S | t ≤ x.2} = AffineMap.homothety ((a, h) : Pt × ℝ) l '' S := by
      ext ⟨p, z⟩
      constructor
      · rintro ⟨⟨hz0, hzh, q, hq, hp⟩, htz⟩
        dsimp only at hz0 hzh hp htz
        subst hp
        set w := (z - h) / l with hwdef
        have hw : w * l = z - h := div_mul_cancel₀ _ hl0'
        refine ⟨((a + l⁻¹ • ((1 - z / h) • q + (z / h) • a - a)), h + w), ⟨?_, ?_, q, hq, ?_⟩, ?_⟩
        · dsimp only; nlinarith
        · dsimp only; nlinarith
        · dsimp only
          rw [hwdef]
          apply Prop43to46Aux.ext2 <;> simp <;> field_simp <;> ring
        · rw [AffineMap.homothety_apply]
          refine Prod.ext ?_ ?_
          · simp only [vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
            rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hl0', one_smul]; abel
          · simp only [vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            linarith
      · rintro ⟨⟨p0, z0⟩, ⟨hz0, hzh, q, hq, hp⟩, him⟩
        dsimp only at hz0 hzh hp
        rw [AffineMap.homothety_apply] at him
        have h1 := congrArg Prod.fst him
        have h2 := congrArg Prod.snd him
        simp only [vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Prod.snd_add,
          Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at h1 h2
        subst h1 h2 hp
        refine ⟨⟨?_, ?_, q, hq, ?_⟩, ?_⟩
        · dsimp only; nlinarith
        · dsimp only; nlinarith
        · dsimp only
          apply Prop43to46Aux.ext2 <;> simp <;> field_simp <;> ring
        · dsimp only; nlinarith
    have hfin : Module.finrank ℝ (Pt × ℝ) = 3 := by
      rw [Module.finrank_prod, finrank_euclideanSpace, Module.finrank_self]; simp
    have hUv : volume {x ∈ S | t ≤ x.2} = ENNReal.ofReal (l ^ 3) * volume S := by
      rw [hU, Measure.volume_eq_prod, Measure.addHaar_image_homothety, hfin, abs_of_pos (pow_pos hl0 3)]
    have hnull : volume ((Set.univ : Set Pt) ×ˢ ({t} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hT : MeasurableSet {x : Pt × ℝ | t ≤ x.2} := measurable_snd measurableSet_Ici
    have hsplit := measure_inter_add_sdiff (μ := volume) S hT
    have hL : volume {x ∈ S | x.2 ≤ t} = volume (S \ {x | t ≤ x.2}) := by
      apply le_antisymm
      · calc volume {x ∈ S | x.2 ≤ t}
            ≤ volume ((S \ {x | t ≤ x.2}) ∪ ((Set.univ : Set Pt) ×ˢ ({t} : Set ℝ))) := by
              apply measure_mono
              rintro ⟨p, z⟩ ⟨hm, hz⟩
              by_cases hzt : z = t
              · right; exact ⟨trivial, hzt⟩
              · left; exact ⟨hm, fun h' => hzt (le_antisymm hz h')⟩
          _ ≤ _ := measure_union_le _ _
          _ = _ := by rw [hnull, add_zero]
      · apply measure_mono
        rintro x ⟨hm, hx⟩
        exact ⟨hm, le_of_lt (not_le.1 hx)⟩
    have hUeq : S ∩ {x | t ≤ x.2} = {x ∈ S | t ≤ x.2} := rfl
    rw [hUeq, ← hL, hUv] at hsplit
    have hpos : 0 < t / (h - t) := div_pos ht0 (by linarith)
    have hr : t / (h - t) = (1 - l) / l := by
      rw [div_eq_div_iff (by linarith) hl0', htl]; ring
    intro heq
    rw [hUv, hr] at heq
    rw [hr] at hpos
    by_cases hV : volume S = ⊤
    · rw [hV, ENNReal.mul_top (by simp [hl0]), ENNReal.toReal_top, div_zero] at heq
      linarith
    · set Lr := (volume {x ∈ S | x.2 ≤ t}).toReal with hLr
      have hLfin : volume {x ∈ S | x.2 ≤ t} ≠ ⊤ :=
        ne_top_of_le_ne_top hV (measure_mono (fun x hx => hx.1))
      have hUfin : ENNReal.ofReal (l ^ 3) * volume S ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV
      have hsum := congrArg ENNReal.toReal hsplit
      rw [ENNReal.toReal_add hUfin hLfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hsum
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at heq
      by_cases hv : (volume S).toReal = 0
      · rw [hv, mul_zero, div_zero] at heq
        linarith
      · have hv' : 0 < (volume S).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hv)
        have hLr' : Lr = (1 - l ^ 3) * (volume S).toReal := by linarith
        rw [hLr', mul_div_mul_right _ _ hv, div_eq_div_iff (by positivity) hl0'] at heq
        have h3 : 0 < 1 - l ^ 2 := by nlinarith
        nlinarith [mul_pos hl0 h3]

theorem c04_true : c04 := by
  rintro A A' C E U V hAA' hC hUV ⟨B0, D0, hBD, ⟨t, hB0⟩, ⟨s, hD0⟩, hE, hsl⟩
  subst hB0 hD0
  have hw0 : A' - A ≠ 0 := sub_ne_zero.2 hAA'.symm
  have hn : 0 < ‖A' - A‖ := norm_pos_iff.2 hw0
  have hsl' : (t + s) * ‖A' - A‖ = dist U V := by
    rw [← hsl]
    simp only [Ha.sl, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hts : dist U V / ‖A' - A‖ = t + s := by rw [← hsl']; field_simp
  have cA : Constructible {A, A', C, E, U, V} A := .base (by simp)
  have cA' : Constructible {A, A', C, E, U, V} A' := .base (by simp)
  have cC : Constructible {A, A', C, E, U, V} C := .base (by simp)
  have cE : Constructible {A, A', C, E, U, V} E := .base (by simp)
  have cU : Constructible {A, A', C, E, U, V} U := .base (by simp)
  have cV : Constructible {A, A', C, E, U, V} V := .base (by simp)
  have cCw := Prop43to46Aux.C_trans cA cA' cC
  have cCr := Prop43to46Aux.C_trans cU cV cC
  have cZ : Constructible {A, A', C, E, U, V} (C + (dist U V / ‖A' - A‖) • (A' - A)) := by
    refine Constructible.lineCircle cC cCw cC cCr ?_ ?_ ?_
    · intro h; apply hw0
      calc A' - A = (C + (A' - A)) - C := by abel
        _ = 0 := by rw [← h, sub_self]
    · rw [Prop43to46Aux.mem_line_iff]; exact ⟨dist U V / ‖A' - A‖, by rw [add_sub_cancel_left]⟩
    · rw [dist_eq_norm (C + (dist U V / ‖A' - A‖) • (A' - A)) C, dist_eq_norm (C + (V - U)) C,
        add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg dist_nonneg hn.le), div_mul_cancel₀ _ hn.ne', ← dist_eq_norm]
      exact dist_comm U V
  have cH := Prop43to46Aux.C_mid cA cZ
  have hHm : (1 / 2 : ℝ) • (A + (C + (dist U V / ‖A' - A‖) • (A' - A))) =
      (1 / 2 : ℝ) • (A + t • (A' - A) + (C + s • (A' - A))) := by rw [hts]; module
  have hCd : Prop43to46Aux.det2 (A' - A) (C - A) ≠ 0 := fun h => hC ((Prop43to46Aux.mem_line_det hAA').2 h)
  by_cases hEH : E = (1 / 2 : ℝ) • (A + (C + (dist U V / ‖A' - A‖) • (A' - A)))
  · refine ⟨A, _, cA, cZ, ?_, ⟨0, by simp⟩, ⟨dist U V / ‖A' - A‖, rfl⟩, ?_, ?_⟩
    · intro h; apply hC
      rw [Prop43to46Aux.mem_line_iff]
      refine ⟨-(dist U V / ‖A' - A‖), ?_⟩
      have : C = (C + (dist U V / ‖A' - A‖) • (A' - A)) - (dist U V / ‖A' - A‖) • (A' - A) := by abel
      rw [this, ← h]; module
    · rw [hEH, Prop43to46Aux.mem_line_iff]; exact ⟨1 / 2, by module⟩
    · simp only [Ha.sl, sub_self, inner_zero_left, zero_div, zero_add, add_sub_cancel_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
  · obtain ⟨r, hr⟩ := Prop43to46Aux.mem_line_iff.1 hE
    rw [hHm] at hEH cH
    have hr2 : (1 / 2 : ℝ) - r ≠ 0 := by
      intro h0; apply hEH; rw [hr, show r = 1 / 2 by linarith]; module
    have cB : Constructible {A, A', C, E, U, V} (A + t • (A' - A)) := by
      refine Prop43to46Aux.C_inter cA cA' cE cH ?_ ?_ ?_
      · have : Prop43to46Aux.det2 (A' - A) ((1 / 2 : ℝ) • (A + t • (A' - A) + (C + s • (A' - A))) - E) =
            (1 / 2 - r) * Prop43to46Aux.det2 (A' - A) (C - A) := by
          rw [hr]; simp [Prop43to46Aux.det2]; ring
        rw [this]; exact mul_ne_zero hr2 hCd
      · simp [Prop43to46Aux.det2]; ring
      · rw [hr]; simp [Prop43to46Aux.det2]; ring
    have cD : Constructible {A, A', C, E, U, V} (C + s • (A' - A)) := by
      have := Prop43to46Aux.C_reflect cB cH
      convert this using 1; module
    exact ⟨_, _, cB, cD, hBD, ⟨t, rfl⟩, ⟨s, rfl⟩, hE, hsl⟩

theorem c19_true : c19 := by
  intro K₁ K₂ k a b _ _ _ _ h _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
  unfold area at h
  rw [h]; ring

theorem c20_true : c20 := by
  intro Kw Kv a b _ _ _ hv hab
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  rw [mul_div_mul_right _ _ (by linarith : b - a ≠ 0)]
  rfl

theorem c22_true : c22 := by
  rintro P Q R S ⟨_, _, hang, hR⟩
  have hR0 : R 0 = Q 0 + (S 0 - P 0) := by rw [hR]; simp
  have hR1 : R 1 = Q 1 + (S 1 - P 1) := by rw [hR]; simp
  have hP' := (Prop47to48Aux.angle_eq_pi_div_two_iff_coord S P Q).1 hang
  have hQ : ∠ P Q R = π / 2 := by
    rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord, hR0, hR1]; linear_combination -hP'
  have hd : dist P Q = dist R S := by
    rw [dist_eq_norm, dist_eq_norm, hR, show Q + (S - P) - S = -(P - Q) by abel, norm_neg]
  exact Prop47to48Aux.area_rectangle hd hang hQ

theorem c21_false : ¬ c21 := by
  intro h
  have hr : Ha.IsRect (!₂[0, 0]) (!₂[1, 0]) (!₂[1, 1]) (!₂[0, 1]) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e; have := congrArg (fun p : Pt => p 0) e; simp at this
    · intro e; have := congrArg (fun p : Pt => p 1) e; simp at this
    · rw [Prop47to48Aux.angle_eq_pi_div_two_iff_coord]; simp
    · ext i; fin_cases i <;> simp
  have hd1 : dist (!₂[0, 0] : Pt) (!₂[1, 0]) = 1 := by rw [Prop39to42Aux.dist_eq']; simp
  have hd2 : dist (!₂[0, 0] : Pt) (!₂[0, 1]) = 1 := by rw [Prop39to42Aux.dist_eq']; simp
  obtain ⟨h1, -⟩ := h _ _ _ _ 0 hr (by rw [hd1, hd2])
  rw [c22_true _ _ _ _ hr, hd1, hd2] at h1
  simp [area, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal, Real.pi_pos.le] at h1
  norm_num at h1
  linarith [Real.pi_lt_d6]

theorem c23_true : c23 := by
  intro P u v w _ _ _ huv hvw huw
  let f : Ha.E3 →ₗ[ℝ] Ha.E3 :=
    ((EuclideanSpace.proj (0 : Fin 3) : Ha.E3 →L[ℝ] ℝ) : Ha.E3 →ₗ[ℝ] ℝ).smulRight u +
    ((EuclideanSpace.proj (1 : Fin 3) : Ha.E3 →L[ℝ] ℝ) : Ha.E3 →ₗ[ℝ] ℝ).smulRight v +
    ((EuclideanSpace.proj (2 : Fin 3) : Ha.E3 →L[ℝ] ℝ) : Ha.E3 →ₗ[ℝ] ℝ).smulRight w
  have hf : ∀ x : Ha.E3, f x = x 0 • u + x 1 • v + x 2 • w := fun x => by simp [f]
  let cube : Set Ha.E3 := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have hset : Ha.block P u v w = (fun x => P + x) '' (f '' cube) := by
    ext y
    simp only [Ha.block, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
      refine ⟨f !₂[a, b, c], ⟨!₂[a, b, c], ?_, rfl⟩, ?_⟩
      · intro i; fin_cases i <;> simpa
      · rw [hf]; simp; abel
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := hx
      exact ⟨x 0, hx' 0, x 1, hx' 1, x 2, hx' 2, by rw [hf]; abel⟩
  have hcube : volume cube = 1 := by
    have : cube = WithLp.ofLp ⁻¹' (Set.Icc (0 : Fin 3 → ℝ) 1) := by
      ext x; simp [cube, Set.mem_Icc, Pi.le_def, forall_and]
    rw [this, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    simp
  have hdet : LinearMap.det f = u 0 * (v 1 * w 2 - v 2 * w 1) - v 0 * (u 1 * w 2 - u 2 * w 1) +
      w 0 * (u 1 * v 2 - u 2 * v 1) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, hf]
    ring
  have ha : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    have := huv; simp [PiLp.inner_apply, Fin.sum_univ_three] at this; linarith
  have hb : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0 := by
    have := hvw; simp [PiLp.inner_apply, Fin.sum_univ_three] at this; linarith
  have hc : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by
    have := huw; simp [PiLp.inner_apply, Fin.sum_univ_three] at this; linarith
  have nrm : ∀ x : Ha.E3, ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := fun x => by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  rw [hset, Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hcube, mul_one,
    ENNReal.toReal_ofReal (abs_nonneg _), hdet, nrm u, nrm v, nrm w,
    ← Real.sqrt_mul (show 0 ≤ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 by positivity),
    ← Real.sqrt_mul (show 0 ≤ (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) by positivity),
    ← Real.sqrt_sq_eq_abs]
  congr 1
  linear_combination (-(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) +
      2 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)) * ha +
    (-(u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)) * hb +
    (-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2)) * hc

theorem c24_true : c24 := by
  intro A B C D hS hDB heq
  have hsum := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi D hS.angle₁₂₃_eq_pi
  rw [EuclideanGeometry.angle_comm D B A] at hsum
  have h1 : ∠ A B D = π / 2 := by linarith
  have h2 : ∠ D B C = π / 2 := by linarith
  refine ⟨⟨h1, h2⟩, ?_⟩
  intro E hE hEB
  have hi1 : inner ℝ (A - B) (D - B) = 0 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h1
    simpa using h1
  have hi2 : inner ℝ (C - B) (D - B) = 0 := by
    rw [EuclideanGeometry.angle_comm, EuclideanGeometry.angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h2
    simpa using h2
  obtain ⟨r, hr⟩ := Prop43to46Aux.mem_line_iff.1 hE
  have hiE : inner ℝ (E - B) (D - B) = 0 := by
    have : E - B = (1 - r) • (A - B) + r • (C - B) := by rw [hr]; module
    rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left, hi1, hi2]; simp
  have h3 : ∠ E B D = π / 2 := by
    rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simpa using hiE
  refine ⟨?_, h3⟩
  rw [affineIndependent_iff_not_collinear_set,
    EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  rintro (h | h | h | h)
  · exact hEB h
  · exact hDB h
  · rw [h3] at h; linarith [Real.pi_pos]
  · rw [h3] at h; linarith [Real.pi_pos]

theorem c25_true : c25 := by
  intro A B C hT hob F hF hperp
  have hd := Prop43to46Aux.affInd_iff.1 hT
  have hAB : A ≠ B := by rintro rfl; apply hd; simp [Prop43to46Aux.det2]
  have hCB : C ≠ B := by rintro rfl; apply hd; simp [Prop43to46Aux.det2]; ring
  have hneg : inner ℝ (A - B) (C - B) < 0 := by
    have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - B) (C - B)
    have hob' : π / 2 < InnerProductGeometry.angle (A - B) (C - B) := by
      simpa [EuclideanGeometry.angle] using hob
    have hcos : Real.cos (InnerProductGeometry.angle (A - B) (C - B)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hob'
        (by linarith [InnerProductGeometry.angle_le_pi (A - B) (C - B), Real.pi_pos])
    have hn : 0 < ‖A - B‖ * ‖C - B‖ :=
      mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hAB)) (norm_pos_iff.2 (sub_ne_zero.2 hCB))
    rw [← hc]; exact mul_neg_of_neg_of_pos hcos hn
  obtain ⟨r, hr⟩ := Prop43to46Aux.mem_line_iff.1 hF
  have hn2 : 0 < ‖C - B‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hCB); positivity
  have hr0 : r < 0 := by
    have : inner ℝ (A - F) (C - B) = inner ℝ (A - B) (C - B) - r * ‖C - B‖ ^ 2 := by
      rw [hr, show A - (B + r • (C - B)) = (A - B) - r • (C - B) by abel, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [this] at hperp
    nlinarith
  have h1r : (0 : ℝ) < 1 - r := by linarith
  refine ⟨⟨-r / (1 - r), ⟨div_nonneg (by linarith) h1r.le, (div_le_one h1r).2 (by linarith)⟩, ?_⟩, ?_, ?_⟩
  · have hs : -r / (1 - r) * (1 - r) = -r := div_mul_cancel₀ _ h1r.ne'
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hr,
      show C - (B + r • (C - B)) = (1 - r) • (C - B) by module, smul_smul, hs]
    module
  · intro h
    rw [hr] at h
    have h2 : r • (C - B) = 0 := by
      calc r • (C - B) = (B + r • (C - B)) - B := by abel
        _ = 0 := by rw [← h]; abel
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact hCB (sub_eq_zero.1 h3)
  · exact fun h => hCB h.symm

end OldestOpen.Listed.r3u36
