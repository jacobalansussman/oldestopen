import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Listed claims, unit r3u02, half b (Euclid, Elements XII.2 lemma – XIII.3)

Conventions (definitions used, Elements XI defs., stated once here):
* Space is `Hb.E3 := EuclideanSpace ℝ (Fin 3)`; the volume of a solid is its Lebesgue measure `Hb.vol`.
  The area of a plane figure lying in space is its 2-dimensional Hausdorff measure `Hb.sarea`; in the plane
  (`OldestOpen.Euclid.Pt`) area is `OldestOpen.Euclid.area`.
* A pyramid with triangular base (XI def. 12) is the convex hull of four affinely independent points
  `v 0, v 1, v 2, v 3`; its base is the triangle `v 0 v 1 v 2`, its apex `v 3`, its height the distance of the
  apex from the plane of the base. A pyramid on a polygonal base is the union of the segments from an apex to
  the points of a rectilineal figure (a finite family of triangles with disjoint relative interiors) lying in a
  plane not containing the apex.
* A triangular prism (XI def. 13) is the convex hull of a triangle `a b c` and its translate by a vector `t` not
  parallel to the triangle's plane; its height is the distance between the two triangle planes. A prism on a
  polygonal base `B` is the set of points `q + s • t`, `q ∈ B`, `0 ≤ s ≤ 1`.
* Similar pyramids with triangular bases (XI def. 9: contained by similar planes equal in multitude) are
  those whose corresponding edges are all in one ratio. For pyramids on polygonal bases and for polyhedra,
  "similar" is read as: one is the image of the other under a similarity (a map multiplying all distances by
  one `k > 0`).
* A cone (XI def. 18) is the right cone: the convex hull of an apex `v` and the disc of radius `r` about `o`
  perpendicular to `v - o`; its height is `dist v o`, its base that disc. A cylinder (XI def. 21) is the right
  cylinder with axis from `o` to `o'` and radius `r`; its height is `dist o o'`. Similar cones and cylinders
  (XI def. 24) have axes in the ratio of the diameters of their bases. A sphere (XI def. 14) is a closed ball.
* "Triplicate ratio" of `x : y` is `(x / y) ^ 3`; "a is to b as c is to d" is `a / b = c / d`.
* Cutting a line `w` in extreme and mean ratio (VI def. 3) into greater part `g` and lesser `l`: `w = g + l`,
  `w / g = g / l`. Book XIII's lines are taken as their lengths.
* Constructions in space (XII.17) assert existence only: there is no compass-and-straightedge notion in space.
-/

namespace OldestOpen.Listed.r3u02

open EuclideanGeometry OldestOpen.Euclid
open scoped Pointwise

namespace Hb

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid (Lebesgue measure). -/
noncomputable def vol (s : Set E3) : ℝ := (MeasureTheory.volume s).toReal

/-- Area of a plane figure lying in space (2-dimensional Hausdorff measure). -/
noncomputable def sarea (s : Set E3) : ℝ := (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) s).toReal

/-- A pyramid with triangular base: four affinely independent points. -/
def IsTet (v : Fin 4 → E3) : Prop := AffineIndependent ℝ v

/-- The solid pyramid. -/
def tet (v : Fin 4 → E3) : Set E3 := convexHull ℝ (Set.range v)

/-- Its base, the triangle `v 0 v 1 v 2`. -/
def tbase (v : Fin 4 → E3) : Set E3 := convexHull ℝ {v 0, v 1, v 2}

/-- Its height: distance of the apex `v 3` from the plane of the base. -/
noncomputable def theight (v : Fin 4 → E3) : ℝ :=
  Metric.infDist (v 3) (affineSpan ℝ {v 0, v 1, v 2} : Set E3)

/-- Similar pyramids on triangular bases: corresponding edges all in one ratio. -/
def SimTet (v w : Fin 4 → E3) : Prop := ∃ k : ℝ, 0 < k ∧ ∀ i j, dist (w i) (w j) = k * dist (v i) (v j)

/-- A triangular prism: triangle `a b c` and its translate by `t`, with `t` off the triangle's plane. -/
def IsPrism (a b c t : E3) : Prop := AffineIndependent ℝ ![a, b, c, a + t]

/-- The solid prism. -/
def prism (a b c t : E3) : Set E3 := convexHull ℝ {a, b, c, a + t, b + t, c + t}

/-- Height of a prism: distance of the opposite triangle from the plane of the base. -/
noncomputable def pheight (a b c t : E3) : ℝ := Metric.infDist (a + t) (affineSpan ℝ {a, b, c} : Set E3)

/-- Pieces have pairwise disjoint interiors. -/
def NonOverlap (l : List (Set E3)) : Prop := l.Pairwise (fun A B => interior A ∩ interior B = ∅)

/-- Midpoint. -/
noncomputable def mid (p q : E3) : E3 := midpoint ℝ p q

/-- Euclid XII.3: the small pyramid at the base corner `v 0` (base `A E H`, apex `Θ`). -/
noncomputable def corner (v : Fin 4 → E3) : Fin 4 → E3 :=
  ![v 0, mid (v 0) (v 1), mid (v 2) (v 0), mid (v 0) (v 3)]

/-- Euclid XII.3: the small pyramid at the apex (base `Θ K Λ`, apex `Δ`). -/
noncomputable def top (v : Fin 4 → E3) : Fin 4 → E3 :=
  ![mid (v 0) (v 3), mid (v 3) (v 1), mid (v 3) (v 2), v 3]

/-- Euclid XII.3: the two prisms (base `B K Z` opposite `E Θ H`; base `Z Γ H` opposite `K Λ Θ`). -/
noncomputable def prismsOne (v : Fin 4 → E3) : Set E3 :=
  convexHull ℝ {v 1, mid (v 3) (v 1), mid (v 1) (v 2), mid (v 0) (v 1), mid (v 0) (v 3), mid (v 2) (v 0)} ∪
  convexHull ℝ {mid (v 1) (v 2), v 2, mid (v 2) (v 0), mid (v 3) (v 1), mid (v 3) (v 2), mid (v 0) (v 3)}

/-- All the prisms after dividing `n` times (each remaining pyramid divided again). -/
noncomputable def prisms : ℕ → (Fin 4 → E3) → Set E3
  | 0, _ => ∅
  | n + 1, v => prismsOne v ∪ prisms n (corner v) ∪ prisms n (top v)

/-- A pyramid on a polygonal base: triangles of the base, the base plane, the apex. -/
structure PolyPyr where
  tris : List (Fin 3 → E3)
  plane : AffineSubspace ℝ E3
  apex : E3

/-- Non-degeneracy: a rectilineal base in a plane, apex off the plane. -/
def PolyPyr.Valid (P : PolyPyr) : Prop :=
  P.tris ≠ [] ∧ Module.finrank ℝ P.plane.direction = 2 ∧ P.apex ∉ P.plane ∧
  (∀ τ ∈ P.tris, AffineIndependent ℝ τ ∧ ∀ i, τ i ∈ P.plane) ∧
  P.tris.Pairwise (fun τ σ => Disjoint (intrinsicInterior ℝ (convexHull ℝ (Set.range τ)))
    (intrinsicInterior ℝ (convexHull ℝ (Set.range σ))))

/-- The base figure. -/
def PolyPyr.base (P : PolyPyr) : Set E3 := ⋃ τ ∈ P.tris, convexHull ℝ (Set.range τ)

/-- The solid pyramid. -/
def PolyPyr.solid (P : PolyPyr) : Set E3 := ⋃ q ∈ P.base, segment ℝ P.apex q

/-- Its height. -/
noncomputable def PolyPyr.height (P : PolyPyr) : ℝ := Metric.infDist P.apex (P.plane : Set E3)

/-- The prism on base `B` with opposite face `B + t`. -/
def prismOver (B : Set E3) (t : E3) : Set E3 := {p | ∃ q ∈ B, ∃ s ∈ Set.Icc (0 : ℝ) 1, p = q + s • t}

/-- The disc of radius `r` about `o` perpendicular to `u`. -/
def disc (o u : E3) (r : ℝ) : Set E3 := {q | @inner ℝ _ _ (q - o) u = 0 ∧ dist q o ≤ r}

/-- The right cone with apex `v` on the disc of radius `r` about `o`. -/
def cone (v o : E3) (r : ℝ) : Set E3 := convexHull ℝ (insert v (disc o (v - o) r))

/-- The right cylinder with axis from `o` to `o'` and radius `r`. -/
def cyl (o o' : E3) (r : ℝ) : Set E3 :=
  {p | ∃ x : E3, ∃ s : ℝ, @inner ℝ _ _ x (o' - o) = 0 ∧ ‖x‖ ≤ r ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
    p = o + x + s • (o' - o)}

/-- A line `w` cut in extreme and mean ratio into greater part `g` and lesser part `l`. -/
def EMR (w g l : ℝ) : Prop := 0 < l ∧ l < g ∧ w = g + l ∧ w / g = g / l

/-- A similarity of ratio `k` is `k` times a linear isometry plus a translation. -/
lemma sim_decomp (f : E3 → E3) (k : ℝ) (hk : 0 < k) (hf : ∀ x y, dist (f x) (f y) = k * dist x y) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3, ∀ x, f x = k • e x + f 0 := by
  have hg : Isometry (fun x => k⁻¹ • (f x - f 0)) := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, ← smul_sub, norm_smul, sub_sub_sub_cancel_right, ← dist_eq_norm, hf,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk), ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hA : ∀ p, hg.affineIsometryOfStrictConvexSpace p = k⁻¹ • (f p - f 0) := fun p => rfl
  refine ⟨hg.affineIsometryOfStrictConvexSpace.linearIsometry.toLinearIsometryEquiv rfl, fun x => ?_⟩
  have h1 := hg.affineIsometryOfStrictConvexSpace.map_vsub x 0
  rw [hA, hA, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_self, smul_zero, sub_zero] at h1
  rw [LinearIsometry.coe_toLinearIsometryEquiv, h1, smul_smul, mul_inv_cancel₀ hk.ne', one_smul,
    sub_add_cancel]

/-- Volume scales by `k ^ 3` under a similarity of ratio `k`. -/
lemma measure_sim (f : E3 → E3) (k : ℝ) (hk : 0 < k) (hf : ∀ x y, dist (f x) (f y) = k * dist x y)
    (s : Set E3) : MeasureTheory.volume (f '' s) = ENNReal.ofReal (k ^ 3) * MeasureTheory.volume s := by
  obtain ⟨e, he⟩ := sim_decomp f k hk hf
  have h1 : f '' s = (fun y => y + f 0) '' (k • (e.symm ⁻¹' s)) := by
    have hes : e.symm ⁻¹' s = e '' s := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [hes, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr (fun x _ => he x)
  rw [h1, Set.image_add_right, MeasureTheory.measure_preimage_add_right, MeasureTheory.Measure.addHaar_smul,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hk 3)]
  congr 1
  exact (show MeasureTheory.MeasurePreserving e.symm.toMeasurableEquiv MeasureTheory.volume
    MeasureTheory.volume from e.symm.measurePreserving).measure_preimage_equiv s

/-- Two points each equidistant from a spanning set coincide. -/
lemma eq_of_equidist (Y : Set E3) (hY : affineSpan ℝ Y = ⊤) (p q : E3) (ρ σ : ℝ)
    (hp : ∀ y ∈ Y, dist y p = ρ) (hq : ∀ y ∈ Y, dist y q = σ) : p = q := by
  have h : ∀ v ∈ vectorSpan ℝ Y, @inner ℝ _ _ (q - p) v = 0 := by
    intro v hv
    rw [vectorSpan_def] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have := EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq (c₁ := p) (c₂ := q) (p₁ := y₂)
        (p₂ := y₁) (by rw [hp _ hy₂, hp _ hy₁]) (by rw [hq _ hy₂, hq _ hy₁])
      simpa [vsub_eq_sub] using this
    · simp
    · intro x y _ _ hx hy
      rw [inner_add_right, hx, hy, add_zero]
    · intro a x _ hx
      rw [inner_smul_right, hx, mul_zero]
  have htop : vectorSpan ℝ Y = ⊤ := by rw [← direction_affineSpan, hY, AffineSubspace.direction_top]
  have := h (q - p) (by rw [htop]; exact Submodule.mem_top)
  rw [inner_self_eq_zero, sub_eq_zero] at this
  exact this.symm

end Hb

open Hb

/-- **euclid-elements-xii-2-lemma** (Heiberg XII.2, lemma). "I say that, the area S being greater than the
circle EZHΘ, as the area S is to the circle ABΓΔ, so is the circle EZHΘ to some area less than the circle
ABΓΔ." -/
def c26 : Prop :=
  ∀ (S : Set Pt) (a e : Pt) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    area (Metric.closedBall e r₂) < area S →
    ∃ T : Set Pt, area T < area (Metric.closedBall a r₁) ∧
      area S / area (Metric.closedBall a r₁) = area (Metric.closedBall e r₂) / area T

/-- **euclid-elements-xii-3** (Heiberg XII.3). "Every pyramid having a triangular base is divided into two
pyramids equal and similar to one another and similar to the whole, having triangular bases, and into two
equal prisms; and the two prisms are greater than half of the whole pyramid." -/
def c27 : Prop :=
  ∀ v : Fin 4 → E3, AffineIndependent ℝ v →
    let p₁ : Fin 4 → E3 := ![v 0, mid (v 0) (v 1), mid (v 2) (v 0), mid (v 0) (v 3)]
    let p₂ : Fin 4 → E3 := ![mid (v 0) (v 3), mid (v 1) (v 3), mid (v 2) (v 3), v 3]
    let q₁ : Set E3 := convexHull ℝ {v 1, mid (v 1) (v 3), mid (v 1) (v 2), mid (v 0) (v 1),
      mid (v 0) (v 3), mid (v 2) (v 0)}
    let q₂ : Set E3 := convexHull ℝ {mid (v 2) (v 0), mid (v 1) (v 2), v 2, mid (v 0) (v 3),
      mid (v 1) (v 3), mid (v 2) (v 3)}
    tet v = tet p₁ ∪ tet p₂ ∪ q₁ ∪ q₂ ∧
    Disjoint (interior (tet p₁)) (interior (tet p₂)) ∧ Disjoint (interior (tet p₁)) (interior q₁) ∧
    Disjoint (interior (tet p₁)) (interior q₂) ∧ Disjoint (interior (tet p₂)) (interior q₁) ∧
    Disjoint (interior (tet p₂)) (interior q₂) ∧ Disjoint (interior q₁) (interior q₂) ∧
    vol (tet p₁) = vol (tet p₂) ∧
    (∃ (k : ℝ) (f : E3 → E3), 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' tet p₁ = tet p₂) ∧
    (∃ (k : ℝ) (f : E3 → E3), 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' tet p₁ = tet v) ∧
    (∃ (k : ℝ) (f : E3 → E3), 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧ f '' tet p₂ = tet v) ∧
    vol q₁ = vol q₂ ∧ vol q₁ + vol q₂ > vol (tet v) / 2

/-- **euclid-elements-xii-4** (Heiberg XII.4). "If there are two pyramids under the same height having
triangular bases, and each of them is divided into two pyramids equal to one another and similar to the whole
and into two equal prisms, then as the base of the one pyramid is to the base of the other, so will all the
prisms in the one pyramid be to all the prisms, equal in multitude, in the other." (The division is that of
XII.3, repeated on the remaining pyramids as the proof says.) -/
def c28 : Prop :=
  ∀ v w : Fin 4 → E3, IsTet v → IsTet w → theight v = theight w → ∀ n : ℕ, 1 ≤ n →
    sarea (tbase v) / sarea (tbase w) = vol (prisms n v) / vol (prisms n w)

/-- **euclid-elements-xii-4-lemma** (Heiberg XII.4, lemma). "That as the triangle ΛΞΓ is to the triangle
ΡΦΖ, so is the prism whose base is the triangle ΛΞΓ and opposite ΟΜΝ to the prism whose base is the triangle
ΡΦΖ and opposite ΣΤΥ, is to be shown thus." (The two prisms have the same height.) -/
def c29 : Prop :=
  ∀ a b c t a' b' c' t' : E3, IsPrism a b c t → IsPrism a' b' c' t' →
    pheight a b c t = pheight a' b' c' t' →
    sarea (convexHull ℝ {a, b, c}) / sarea (convexHull ℝ {a', b', c'}) =
      vol (prism a b c t) / vol (prism a' b' c' t')

/-- **euclid-elements-xii-5** (Heiberg XII.5). "Pyramids which are under the same height and have triangular
bases are to one another as their bases." -/
def c30 : Prop :=
  ∀ v w : Fin 4 → E3, IsTet v → IsTet w → theight v = theight w →
    vol (tet v) / vol (tet w) = sarea (tbase v) / sarea (tbase w)

/-- **euclid-elements-xii-6** (Heiberg XII.6). "Pyramids which are under the same height and have polygonal
bases are to one another as their bases." -/
def c31 : Prop :=
  ∀ P Q : PolyPyr, P.Valid → Q.Valid → P.height = Q.height →
    vol P.solid / vol Q.solid = sarea P.base / sarea Q.base

/-- **euclid-elements-xii-7** (Heiberg XII.7). "Every prism having a triangular base is divided into three
pyramids equal to one another having triangular bases." -/
def c32 : Prop :=
  ∀ a b c t : E3, AffineIndependent ℝ ![a, b, c] → t ∉ vectorSpan ℝ {a, b, c} →
    let T₁ : Fin 4 → E3 := ![a, b, c, a + t]
    let T₂ : Fin 4 → E3 := ![b, c, a + t, b + t]
    let T₃ : Fin 4 → E3 := ![c, a + t, b + t, c + t]
    prismOver (convexHull ℝ {a, b, c}) t = tet T₁ ∪ tet T₂ ∪ tet T₃ ∧
    Disjoint (interior (tet T₁)) (interior (tet T₂)) ∧
    Disjoint (interior (tet T₁)) (interior (tet T₃)) ∧
    Disjoint (interior (tet T₂)) (interior (tet T₃)) ∧
    vol (tet T₁) = vol (tet T₂) ∧ vol (tet T₂) = vol (tet T₃)

/-- **euclid-elements-xii-7-por** (Heiberg XII.7, porism). "From this it is manifest that every pyramid is a
third part of the prism having the same base with it and equal height; since even if the base of the prism
is some other rectilineal figure, the opposite face is such too, and it is divided into prisms having
triangular bases and opposite faces, and as the whole base to each." -/
def c33 : Prop :=
  ∀ (P : PolyPyr) (t : E3), P.Valid → t ∉ P.plane.direction →
    (∀ q ∈ P.plane, Metric.infDist (q + t) (P.plane : Set E3) = P.height) →
    vol P.solid = vol (prismOver P.base t) / 3

/-- **euclid-elements-xii-8** (Heiberg XII.8). "Similar pyramids which have triangular bases are in the
triplicate ratio of their corresponding sides." -/
def c34 : Prop :=
  ∀ v w : Fin 4 → E3, IsTet v → IsTet w → SimTet v w →
    vol (tet v) / vol (tet w) = (dist (v 0) (v 1) / dist (w 0) (w 1)) ^ 3

/-- **euclid-elements-xii-8-por** (Heiberg XII.8, porism). "From this it is manifest that similar pyramids
which have polygonal bases are also to one another in the triplicate ratio of their corresponding sides." -/
def c35 : Prop :=
  ∀ (P : PolyPyr) (f : E3 → E3) (k : ℝ), P.Valid → 0 < k → (∀ x y, dist (f x) (f y) = k * dist x y) →
    ∀ τ ∈ P.tris, vol P.solid / vol (f '' P.solid) = (dist (τ 0) (τ 1) / dist (f (τ 0)) (f (τ 1))) ^ 3

/-- **euclid-elements-xii-9** (Heiberg XII.9). "In equal pyramids which have triangular bases the bases are
reciprocally proportional to the heights; and those pyramids having triangular bases whose bases are
reciprocally proportional to their heights are equal." -/
def c36 : Prop :=
  ∀ v w : Fin 4 → E3, IsTet v → IsTet w →
    (vol (tet v) = vol (tet w) → sarea (tbase v) / sarea (tbase w) = theight w / theight v) ∧
    (sarea (tbase v) / sarea (tbase w) = theight w / theight v → vol (tet v) = vol (tet w))

/-- **euclid-elements-xii-10** (Heiberg XII.10). "Every cone is a third part of the cylinder which has the
same base with it and equal height." -/
def c37 : Prop :=
  ∀ (v o o' : E3) (r : ℝ), v ≠ o → o' ≠ o → 0 < r → (∃ μ : ℝ, o' - o = μ • (v - o)) →
    dist o o' = dist v o → vol (cone v o r) = vol (cyl o o' r) / 3

/-- **euclid-elements-xii-11** (Heiberg XII.11). "Cones and cylinders which are under the same height are to
one another as their bases." -/
def c38 : Prop :=
  (∀ (v o v' o' : E3) (r r' : ℝ), v ≠ o → v' ≠ o' → 0 < r → 0 < r' → dist v o = dist v' o' →
    vol (cone v o r) / vol (cone v' o' r') = sarea (disc o (v - o) r) / sarea (disc o' (v' - o') r')) ∧
  (∀ (o p o' p' : E3) (r r' : ℝ), o ≠ p → o' ≠ p' → 0 < r → 0 < r' → dist o p = dist o' p' →
    vol (cyl o p r) / vol (cyl o' p' r') = sarea (disc o (p - o) r) / sarea (disc o' (p' - o') r'))

/-- **euclid-elements-xii-12** (Heiberg XII.12). "Similar cones and cylinders are to one another in the
triplicate ratio of the diameters in their bases." -/
def c39 : Prop :=
  (∀ (v o v' o' : E3) (r r' : ℝ), v ≠ o → v' ≠ o' → 0 < r → 0 < r' →
    dist v o / dist v' o' = (2 * r) / (2 * r') →
    vol (cone v o r) / vol (cone v' o' r') = ((2 * r) / (2 * r')) ^ 3) ∧
  (∀ (o p o' p' : E3) (r r' : ℝ), o ≠ p → o' ≠ p' → 0 < r → 0 < r' →
    dist o p / dist o' p' = (2 * r) / (2 * r') →
    vol (cyl o p r) / vol (cyl o' p' r') = ((2 * r) / (2 * r')) ^ 3)

/-- **euclid-elements-xii-13** (Heiberg XII.13). "If a cylinder is cut by a plane which is parallel to the
opposite planes, then as the cylinder is to the cylinder, so will the axis be to the axis." (The cutting plane
meets the axis at `m`, strictly between its ends.) -/
def c40 : Prop :=
  ∀ (o o' m : E3) (r : ℝ), 0 < r → Sbtw ℝ o m o' →
    vol (cyl o m r) / vol (cyl m o' r) = dist o m / dist m o'

/-- **euclid-elements-xii-14** (Heiberg XII.14). "Cones and cylinders which are on equal bases are to one
another as their heights." -/
def c41 : Prop :=
  (∀ (v o v' o' : E3) (r r' : ℝ), v ≠ o → v' ≠ o' → 0 < r → 0 < r' →
    sarea (disc o (v - o) r) = sarea (disc o' (v' - o') r') →
    vol (cone v o r) / vol (cone v' o' r') = dist v o / dist v' o') ∧
  (∀ (o p o' p' : E3) (r r' : ℝ), o ≠ p → o' ≠ p' → 0 < r → 0 < r' →
    sarea (disc o (p - o) r) = sarea (disc o' (p' - o') r') →
    vol (cyl o p r) / vol (cyl o' p' r') = dist o p / dist o' p')

/-- **euclid-elements-xii-15** (Heiberg XII.15). "In equal cones and cylinders the bases are reciprocally
proportional to the heights; and those cones and cylinders whose bases are reciprocally proportional to their
heights are equal." -/
def c42 : Prop :=
  (∀ (v o v' o' : E3) (r r' : ℝ), v ≠ o → v' ≠ o' → 0 < r → 0 < r' →
    (vol (cone v o r) = vol (cone v' o' r') →
      sarea (disc o (v - o) r) / sarea (disc o' (v' - o') r') = dist v' o' / dist v o) ∧
    (sarea (disc o (v - o) r) / sarea (disc o' (v' - o') r') = dist v' o' / dist v o →
      vol (cone v o r) = vol (cone v' o' r'))) ∧
  (∀ (o p o' p' : E3) (r r' : ℝ), o ≠ p → o' ≠ p' → 0 < r → 0 < r' →
    (vol (cyl o p r) = vol (cyl o' p' r') →
      sarea (disc o (p - o) r) / sarea (disc o' (p' - o') r') = dist o' p' / dist o p) ∧
    (sarea (disc o (p - o) r) / sarea (disc o' (p' - o') r') = dist o' p' / dist o p →
      vol (cyl o p r) = vol (cyl o' p' r')))

/-- **euclid-elements-xii-16** (Heiberg XII.16). "Given two circles about the same centre, to inscribe in the
greater circle an equilateral polygon with an even number of sides which does not touch the lesser circle."
(Given: the centre `o`, a point `p` on the greater circle, a point `q` on the lesser.) -/
def c43 : Prop :=
  ∀ o p q : Pt, 0 < dist q o → dist q o < dist p o →
    ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ ∃ x : Fin n → Pt,
      (∀ i, Constructible {o, p, q} (x i)) ∧ (∀ i, dist (x i) o = dist p o) ∧ Function.Injective x ∧
      (∀ i j, dist (x i) (x (finRotate n i)) = dist (x j) (x (finRotate n j))) ∧
      (∀ i j k, j ≠ i → j ≠ finRotate n i → k ≠ i → k ≠ finRotate n i →
        (line[ℝ, x i, x (finRotate n i)]).SSameSide (x j) (x k)) ∧
      (∀ i, ∀ y ∈ segment ℝ (x i) (x (finRotate n i)), dist y o ≠ dist q o)

/-- **euclid-elements-xii-17** (Heiberg XII.17). "Given two spheres about the same centre, to inscribe in the
greater sphere a polyhedral solid which does not touch the lesser sphere at its surface." -/
def c44 : Prop :=
  ∀ (c : E3) (r R : ℝ), 0 < r → r < R →
    ∃ X : Finset E3, (∀ x ∈ X, dist x c = R) ∧
      Metric.closedBall c r ⊆ interior (convexHull ℝ (X : Set E3))

/-- **euclid-elements-xii-17-por** (Heiberg XII.17, porism). "And if in another sphere also a polyhedral
solid be inscribed similar to the polyhedral solid in the sphere ΒΓΔΕ, the polyhedral solid in the sphere
ΒΓΔΕ has to the polyhedral solid in the other sphere the triplicate ratio of that which the diameter of the
sphere ΒΓΔΕ has to the diameter of the other sphere." -/
def c45 : Prop :=
  ∀ (c₁ c₂ : E3) (r₁ r₂ k : ℝ) (X : Finset E3) (f : E3 → E3), 0 < r₁ → 0 < r₂ → 0 < k →
    (∀ x ∈ X, dist x c₁ = r₁) → affineSpan ℝ (X : Set E3) = ⊤ →
    (∀ x y, dist (f x) (f y) = k * dist x y) → (∀ x ∈ X, dist (f x) c₂ = r₂) →
    vol (convexHull ℝ (X : Set E3)) / vol (convexHull ℝ (f '' (X : Set E3))) = ((2 * r₁) / (2 * r₂)) ^ 3

/-- **euclid-elements-xii-18** (Heiberg XII.18). "Spheres are to one another in the triplicate ratio of their
respective diameters." -/
def c46 : Prop :=
  ∀ (c₁ c₂ : E3) (r₁ r₂ : ℝ), 0 < r₁ → 0 < r₂ →
    vol (Metric.closedBall c₁ r₁) / vol (Metric.closedBall c₂ r₂) = ((2 * r₁) / (2 * r₂)) ^ 3

/-- **euclid-elements-xiii-1** (Heiberg XIII.1). "If a straight line be cut in extreme and mean ratio, the
greater segment, taking in addition half of the whole, is five times in square the square on the half." -/
def c47 : Prop :=
  ∀ w g l : ℝ, EMR w g l → (g + w / 2) ^ 2 = 5 * (w / 2) ^ 2

/-- **euclid-elements-xiii-2** (Heiberg XIII.2). "If a straight line be five times in square a segment of
itself, then, when the double of the said segment is cut in extreme and mean ratio, the greater segment is the
remaining part of the original straight line." (AC = `a`, the remainder BC = `b`, AB = `a + b`.) -/
def c48 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → (a + b) ^ 2 = 5 * a ^ 2 → ∀ g l : ℝ, EMR (2 * a) g l → g = b

/-- **euclid-elements-xiii-2-lemma** (Heiberg XIII.2, lemma). "That the double of AΓ is greater than BΓ is to
be shown thus." (Setting of XIII.2: AB = AΓ + ΓB is five times in square AΓ.) -/
def c49 : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → (a + b) ^ 2 = 5 * a ^ 2 → b < 2 * a

/-- **euclid-elements-xiii-3** (Heiberg XIII.3). "If a straight line be cut in extreme and mean ratio, the
lesser segment, taking in addition half of the greater segment, is five times in square the square on the
half of the greater segment." -/
def c50 : Prop :=
  ∀ w g l : ℝ, EMR w g l → (l + g / 2) ^ 2 = 5 * (g / 2) ^ 2

theorem c26_true : c26 := by
  intro S a e r₁ r₂ h₁ h₂ hS
  have hB : ∀ (c : Pt) (r : ℝ), 0 ≤ r →
      area (Metric.closedBall c r) = r ^ 2 * area (Metric.ball (0 : Pt) 1) := by
    intro c r hr
    unfold area
    rw [MeasureTheory.Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hpos : 0 < area (Metric.ball (0 : Pt) 1) := by
    unfold area
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' MeasureTheory.measure_ball_lt_top.ne
  have he : 0 < area (Metric.closedBall e r₂) := by rw [hB e r₂ h₂.le]; positivity
  have hs : 0 < area S := he.trans hS
  have hq : area (Metric.closedBall e r₂) / area S < 1 := (div_lt_one hs).2 hS
  have hk : Real.sqrt (area (Metric.closedBall e r₂) / area S) ^ 2 = area (Metric.closedBall e r₂) / area S :=
    Real.sq_sqrt (by positivity)
  have hk0 := Real.sqrt_nonneg (area (Metric.closedBall e r₂) / area S)
  refine ⟨Metric.closedBall a (Real.sqrt (area (Metric.closedBall e r₂) / area S) * r₁), ?_, ?_⟩
  · rw [hB a (Real.sqrt (area (Metric.closedBall e r₂) / area S) * r₁) (by positivity), hB a r₁ h₁.le,
      mul_pow, hk]
    have := mul_pos (pow_pos h₁ 2) hpos
    nlinarith
  · rw [hB a (Real.sqrt (area (Metric.closedBall e r₂) / area S) * r₁) (by positivity), hB a r₁ h₁.le,
      mul_pow, hk]
    field_simp

theorem c45_true : c45 := by
  intro c₁ c₂ r₁ r₂ k X f h₁ h₂ hk hX hspan hf hfX
  obtain ⟨e, he⟩ := sim_decomp f k hk hf
  let F : E3 →ᵃ[ℝ] E3 := (k • e.toLinearEquiv.toLinearMap).toAffineMap + AffineMap.const ℝ E3 (f 0)
  have hFf : (F : E3 → E3) = f := funext fun x => by simp [F, he x]
  have himg : convexHull ℝ (f '' (X : Set E3)) = f '' convexHull ℝ (X : Set E3) := by
    rw [← hFf, F.image_convexHull]
  have hXne : (X : Set E3).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hspan
  set c' := e.symm (k⁻¹ • (c₂ - f 0)) with hc'
  have hc : f c' = c₂ := by
    rw [he c', hc', LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hk.ne', one_smul,
      sub_add_cancel]
  have hdist : ∀ x ∈ (X : Set E3), dist x c' = r₂ / k := fun x hx => by
    rw [eq_div_iff hk.ne', mul_comm, ← hf, hc, hfX x hx]
  have hcc := eq_of_equidist (X : Set E3) hspan c₁ c' r₁ (r₂ / k) (fun y hy => hX y hy) hdist
  obtain ⟨x0, hx0⟩ := hXne
  have hr : r₂ = k * r₁ := by rw [← hfX x0 hx0, ← hc, ← hcc, hf, hX x0 hx0]
  have hVpos : 0 < (MeasureTheory.volume (convexHull ℝ (X : Set E3))).toReal := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) (Set.Finite.isCompact_convexHull (𝕜 := ℝ) X.finite_toSet).measure_lt_top.ne
    refine MeasureTheory.Measure.measure_pos_of_nonempty_interior (μ := MeasureTheory.volume) ?_
    exact (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.2
      (by rw [affineSpan_convexHull]; exact hspan)
  unfold vol
  rw [himg, measure_sim f k hk hf, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hr]
  field_simp

theorem c46_true : c46 := by
  intro c₁ c₂ r₁ r₂ h₁ h₂
  have hB : ∀ (c : E3) (r : ℝ), 0 ≤ r →
      vol (Metric.closedBall c r) = r ^ 3 * vol (Metric.ball (0 : E3) 1) := by
    intro c r hr
    unfold vol
    rw [MeasureTheory.Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hpos : 0 < vol (Metric.ball (0 : E3) 1) := by
    unfold vol
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' MeasureTheory.measure_ball_lt_top.ne
  rw [hB c₁ r₁ h₁.le, hB c₂ r₂ h₂.le]
  field_simp

theorem c47_true : c47 := by
  rintro w g l ⟨hl, hlg, hw, hr⟩
  have hg : 0 < g := hl.trans hlg
  rw [div_eq_div_iff hg.ne' hl.ne'] at hr
  subst hw
  linear_combination (-1 : ℝ) * hr

theorem c48_true : c48 := by
  rintro a b ha hb hab g l ⟨hl, hlg, hw, hr⟩
  have hg : 0 < g := hl.trans hlg
  rw [div_eq_div_iff hg.ne' hl.ne'] at hr
  have h : (g - b) * (g + b + 2 * a) = 0 := by
    linear_combination (-1 : ℝ) * hr + (-2 * a) * hw + (-1 : ℝ) * hab
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

theorem c49_true : c49 := by
  intro a b ha hb h
  by_contra hc
  have hc := not_lt.1 hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ b + 4 * a)]

theorem c50_true : c50 := by
  rintro w g l ⟨hl, hlg, hw, hr⟩
  have hg : 0 < g := hl.trans hlg
  rw [div_eq_div_iff hg.ne' hl.ne'] at hr
  subst hw
  linear_combination hr

end OldestOpen.Listed.r3u02
