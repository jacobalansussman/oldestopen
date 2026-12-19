import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Listed claims, unit r3u10, half a (Archimedes, Floating Bodies II.10; Sphere and Cylinder I pref.–I.10)

Conventions (definitions relied on, stated once here):
* The plane is `OldestOpen.Euclid.Pt`, plane area is `OldestOpen.Euclid.area` (Lebesgue measure). Space is
  `Ha.E3 := EuclideanSpace ℝ (Fin 3)`; the volume of a solid is its Lebesgue measure `Ha.vol`; the area of a
  surface in space is its 2-dimensional Hausdorff measure `Ha.sarea`; the length of a line given as a set is its
  1-dimensional Hausdorff measure `μH[1]`; the length of a line given as a path `γ : [0,1] → E` is its variation
  `eVariationOn γ [0,1]`.
* Magnitudes are positive reals; a ratio `x : y` is `x / y`.
* Points of a circle with centre `O`, radius `r` in the plane are `O + r • u θ`, `u θ = (cos θ, sin θ)`. The arc of
  central angle `α` has length `r α` and the whole circumference is `2 π r` (radian measure).
* A polygon inscribed in a circle: vertices `O + r • u (θ k)`, `k = 0 … n`, with `θ` increasing and `θ n = θ 0 + 2π`
  (so vertex `n` is vertex `0`). A polygon circumscribed about a circle: vertices `W 0, …, W n = W 0`, side
  `W k W (k+1)` touching the circle at `T k = O + r • u (θ k)`, i.e. `T k` lies on the side and the side is
  perpendicular to the radius `O T k`, with the points of contact in order round the circle and consecutive ones
  less than a semicircle apart (so that adjacent tangents meet on the side of the arc between them).
* "Touching": a segment touches the circle when none of its points is inside the circle and one is on it.
* A regular `n`-gon with centre `C`, circumradius `R`: vertices `C + R • u (ψ + 2πk/n)`; its figure is the convex
  hull of its vertices. (Sphere and Cylinder I.3, I.5 take regular polygons, as Archimedes' proofs do.)
* A sector with centre `O`, radius `r`, from direction `φ` through angle `β` (`0 < β < 2π`); the polygon inscribed
  in it with `m` equal sides has vertices `O` and `O + r • u (φ + jβ/m)`, `j = 0 … m`; a polygon about the sector
  has vertices `O, W 0, …, W m`, `W j` on the ray from `O` through the `j`-th division point, every side
  `W j W (j+1)` touching the circle. The figure of such a polygon is the union of the triangles `O W j W (j+1)`.
* Pyramid with polygonal base, prism, right ("isosceles") cone and right cylinder: as in unit r3u02 (copied in
  `Ha`). The base circle of a right cone with apex `v`, centre `o`, radius `r` is
  `o + r • (cos θ • e₁ + sin θ • e₂)` for an orthonormal pair `e₁, e₂` perpendicular to `v - o`.
  The conical surface over the arc `[α, β]` is the union of the segments from `v` to the points of that arc.
* "A triangle with base `b` and height `h`" is any triangle `X Y Z` of the plane with `XY = b` and `Z` at distance
  `h` from the line `XY`.
* A parabola ("section of a right-angled cone") is the set of points equidistant from a focus `F` and a directrix
  line `L` with `F ∉ L`; its segment cut off by the chord `AB` is the part of the closed inside of the parabola
  lying on the side of `AB` that makes it bounded; its height is the greatest distance of its points from `AB`.
-/

namespace OldestOpen.Listed.r3u10

open EuclideanGeometry OldestOpen.Euclid Real

namespace Ha

/-- Unit vector at angle `θ`. -/
noncomputable def u (θ : ℝ) : Pt := !₂[Real.cos θ, Real.sin θ]

lemma inner_u (a b : ℝ) : @inner ℝ _ _ (u a) (u b) = Real.cos (a - b) := by
  simp [u, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  ring

lemma norm_u (a : ℝ) : ‖u a‖ = 1 := by
  have h := inner_u a a
  rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
  have : 0 ≤ ‖u a‖ := norm_nonneg _
  nlinarith

lemma dist_u_sq (a b : ℝ) : dist (u a) (u b) ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_u, norm_u, inner_u]
  ring

lemma dist_circ (O : Pt) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    dist (O + r • u a) (O + r • u b) = r * dist (u a) (u b) := by
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hr]

lemma chord_lt (O : Pt) {r : ℝ} (hr : 0 < r) {a b : ℝ} (hab : a < b) :
    dist (O + r • u a) (O + r • u b) < r * (b - a) := by
  rw [dist_circ O hr.le]
  apply mul_lt_mul_of_pos_left _ hr
  have h1 := dist_u_sq a b
  have h2 := Real.one_sub_sq_div_two_lt_cos (x := a - b) (by linarith)
  have h3 : 0 ≤ dist (u a) (u b) := dist_nonneg
  nlinarith

lemma real_key (r x c s W d : ℝ) (hr : 0 < r) (hx : 0 < x) (hc : 0 < c) (htan : x * c < s)
    (hsc : s ^ 2 + c ^ 2 = 1) (hwc : r ≤ W * c) (e1 : W ^ 2 = d ^ 2 + r ^ 2) (hd : 0 ≤ d) :
    r * x < d := by
  have A1 : r ^ 2 ≤ (W * c) ^ 2 := pow_le_pow_left₀ hr.le hwc 2
  rw [mul_pow] at A1
  have A2 : (x * c) ^ 2 < s ^ 2 := pow_lt_pow_left₀ htan (by positivity) two_ne_zero
  have M : r ^ 2 * (x * c) ^ 2 < r ^ 2 * s ^ 2 := mul_lt_mul_of_pos_left A2 (by positivity)
  have E1 : r ^ 2 * s ^ 2 = r ^ 2 - r ^ 2 * c ^ 2 := by linear_combination r ^ 2 * hsc
  have E2 : d ^ 2 * c ^ 2 = W ^ 2 * c ^ 2 - r ^ 2 * c ^ 2 := by linear_combination (-c ^ 2) * e1
  have E3 : (r * x) ^ 2 * c ^ 2 = r ^ 2 * (x * c) ^ 2 := by ring
  have A3 : (r * x) ^ 2 * c ^ 2 < d ^ 2 * c ^ 2 := by linarith
  have A4 : (r * x) ^ 2 < d ^ 2 := lt_of_mul_lt_mul_right A3 (sq_nonneg c)
  exact lt_of_pow_lt_pow_left₀ 2 hd A4

lemma core (p q D1 D2 : Pt) (r x : ℝ) (hr : 0 < r) (hx0 : 0 < x) (hx1 : x < π / 2)
    (hpn : ‖p‖ = r) (hqn : ‖q‖ = r) (hpq : @inner ℝ _ _ p q = r ^ 2 * Real.cos (2 * x))
    (hA : @inner ℝ _ _ D1 p = 0) (hB : @inner ℝ _ _ D2 q = 0) (hw : D1 + p = D2 + q) :
    r * x < ‖D1‖ ∧ r * x < ‖D2‖ := by
  have e1 : ‖D1 + p‖ ^ 2 = ‖D1‖ ^ 2 + r ^ 2 := by rw [norm_add_sq_real, hA, hpn]; ring
  have e2 : ‖D1 + p‖ ^ 2 = ‖D2‖ ^ 2 + r ^ 2 := by rw [hw, norm_add_sq_real, hB, hqn]; ring
  have hwp : @inner ℝ _ _ (D1 + p) p = r ^ 2 := by
    rw [inner_add_left, hA, real_inner_self_eq_norm_sq, hpn]; ring
  have hwq : @inner ℝ _ _ (D1 + p) q = r ^ 2 := by
    rw [hw, inner_add_left, hB, real_inner_self_eq_norm_sq, hqn]; ring
  have hcpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hpq2 : ‖p + q‖ ^ 2 = (2 * r * Real.cos x) ^ 2 := by
    rw [norm_add_sq_real, hpn, hqn, hpq, Real.cos_two_mul]; ring
  have hnpq : ‖p + q‖ = 2 * r * Real.cos x :=
    (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hpq2
  have hcs : @inner ℝ _ _ (D1 + p) (p + q) ≤ ‖D1 + p‖ * ‖p + q‖ := real_inner_le_norm _ _
  rw [inner_add_right, hwp, hwq, hnpq] at hcs
  have hwc : r ≤ ‖D1 + p‖ * Real.cos x :=
    le_of_mul_le_mul_left (by linarith [hcs] : (2 * r) * r ≤ (2 * r) * (‖D1 + p‖ * Real.cos x))
      (by positivity)
  have htan := Real.lt_tan hx0 hx1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcpos] at htan
  have hsc := Real.sin_sq_add_cos_sq x
  exact ⟨real_key r x _ _ _ _ hr hx0 hcpos htan hsc hwc e1 (norm_nonneg _),
    real_key r x _ _ _ _ hr hx0 hcpos htan hsc hwc e2 (norm_nonneg _)⟩

/-- Two tangents from `W` at the points at angles `α < β < α + π` exceed the arc between. -/
lemma tangents_gt (O W : Pt) (r α β : ℝ) (hr : 0 < r) (h1 : α < β) (h2 : β < α + π)
    (hA : @inner ℝ _ _ (W - (O + r • u α)) (r • u α) = 0)
    (hB : @inner ℝ _ _ (W - (O + r • u β)) (r • u β) = 0) :
    r * (β - α) < dist (O + r • u α) W + dist W (O + r • u β) := by
  have hpn : ‖r • u α‖ = r := by rw [norm_smul, norm_u, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hqn : ‖r • u β‖ = r := by rw [norm_smul, norm_u, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hpq : @inner ℝ _ _ (r • u α) (r • u β) = r ^ 2 * Real.cos (2 * ((β - α) / 2)) := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_u,
      show 2 * ((β - α) / 2) = -(α - β) by ring, Real.cos_neg]; ring
  have hw : (W - (O + r • u α)) + r • u α = (W - (O + r • u β)) + r • u β := by abel
  obtain ⟨k1, k2⟩ := core _ _ _ _ r ((β - α) / 2) hr (by linarith) (by linarith) hpn hqn hpq hA hB hw
  rw [dist_comm, dist_eq_norm, dist_eq_norm]
  linarith

/-- Regular `n`-gon: vertex `k`. -/
noncomputable def reg (C : Pt) (R ψ : ℝ) (n k : ℕ) : Pt := C + R • u (ψ + 2 * π * k / n)

/-- Its figure. -/
noncomputable def regFig (C : Pt) (R ψ : ℝ) (n : ℕ) : Set Pt := convexHull ℝ (reg C R ψ n '' Set.Iio n)

/-- The segment `PQ` touches the circle with centre `O`, radius `r`. -/
def Touch (O : Pt) (r : ℝ) (P Q : Pt) : Prop :=
  (∀ X ∈ segment ℝ P Q, r ≤ dist X O) ∧ ∃ X ∈ segment ℝ P Q, dist X O = r

/-- Division point `j` of the arc of a sector cut into `m` equal parts. -/
noncomputable def arcPt (O : Pt) (r φ β : ℝ) (m j : ℕ) : Pt := O + r • u (φ + j * β / m)

/-- The sector. -/
noncomputable def sector (O : Pt) (r φ β : ℝ) : Set Pt :=
  {P | ∃ ρ t : ℝ, 0 ≤ ρ ∧ ρ ≤ r ∧ 0 ≤ t ∧ t ≤ β ∧ P = O + ρ • u (φ + t)}

/-- The figure of a polygon with vertices `O, V 0, …, V m` (triangles from `O`). -/
noncomputable def fan (O : Pt) (V : ℕ → Pt) (m : ℕ) : Set Pt := ⋃ (j : ℕ) (_ : j < m), convexHull ℝ {O, V j, V (j + 1)}

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Volume of a solid. -/
noncomputable def vol (s : Set E3) : ℝ := (MeasureTheory.volume s).toReal

/-- Area of a surface in space. -/
noncomputable def sarea (s : Set E3) : ℝ := (MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) s).toReal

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

/-- The disc of radius `r` about `o` perpendicular to `w`. -/
def disc (o w : E3) (r : ℝ) : Set E3 := {q | @inner ℝ _ _ (q - o) w = 0 ∧ dist q o ≤ r}

/-- The right cone with apex `v` on the disc of radius `r` about `o`. -/
def cone (v o : E3) (r : ℝ) : Set E3 := convexHull ℝ (insert v (disc o (v - o) r))

/-- The right cylinder with axis from `o` to `o'` and radius `r`. -/
def cyl (o o' : E3) (r : ℝ) : Set E3 :=
  {p | ∃ x : E3, ∃ s : ℝ, @inner ℝ _ _ x (o' - o) = 0 ∧ ‖x‖ ≤ r ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
    p = o + x + s • (o' - o)}

/-- A right cone's frame: apex `v`, centre `o`, orthonormal `e₁, e₂` spanning the base plane's direction. -/
def Frame (v o e1 e2 : E3) : Prop :=
  v ≠ o ∧ Orthonormal ℝ ![e1, e2] ∧ @inner ℝ _ _ e1 (v - o) = 0 ∧ @inner ℝ _ _ e2 (v - o) = 0

/-- Point of the base circle at angle `θ`. -/
noncomputable def cpt (o e1 e2 : E3) (r θ : ℝ) : E3 := o + r • (Real.cos θ • e1 + Real.sin θ • e2)

/-- The conical surface over the arc from angle `α` to `β`. -/
noncomputable def coneSurf (v o e1 e2 : E3) (r α β : ℝ) : Set E3 := ⋃ θ ∈ Set.Icc α β, segment ℝ v (cpt o e1 e2 r θ)

/-- A convex plane figure bounded by the segment `AB` and a line concave towards it. -/
def Cap (A B : Pt) (K : Set Pt) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ K ∩ (line[ℝ, A, B] : Set Pt) = segment ℝ A B ∧
    ∀ P ∈ K, ∀ Q ∈ K, (line[ℝ, A, B]).WSameSide P Q

/-- A convex solid bounded by the plane figure `D` in `Pl` and a surface concave towards it. -/
def Dome (Pl : AffineSubspace ℝ E3) (D K : Set E3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ K ∩ (Pl : Set E3) = D ∧
    ∀ P ∈ K, ∀ Q ∈ K, Pl.WSameSide P Q

end Ha

open Ha

/-- `archimedes-on-the-sphere-and-cylinder-pref-1`: States, in its Lean encoding: "Every segment bounded by a straight line and a section of a right-angled cone is four-thirds of the triangle having the same base as the segment and equal height." -/
def c07 : Prop :=
  ∀ (F : Pt) (L : AffineSubspace ℝ Pt) (A B C Q : Pt),
    Module.finrank ℝ L.direction = 1 → F ∉ L →
    dist A F = Metric.infDist A (L : Set Pt) → dist B F = Metric.infDist B (L : Set Pt) → A ≠ B →
    Q ∉ line[ℝ, A, B] →
    Bornology.IsBounded
      {P : Pt | dist P F ≤ Metric.infDist P (L : Set Pt) ∧ (line[ℝ, A, B]).WSameSide P Q} →
    Metric.infDist C (line[ℝ, A, B] : Set Pt) =
      sSup ((fun P => Metric.infDist P (line[ℝ, A, B] : Set Pt)) ''
        {P : Pt | dist P F ≤ Metric.infDist P (L : Set Pt) ∧ (line[ℝ, A, B]).WSameSide P Q}) →
    area {P : Pt | dist P F ≤ Metric.infDist P (L : Set Pt) ∧ (line[ℝ, A, B]).WSameSide P Q} =
      4 / 3 * area (convexHull ℝ {A, B, C})

/-- `archimedes-on-the-sphere-and-cylinder-pref-2`: States, in its Lean encoding: "Every pyramid is a third part of the prism having the same base as the pyramid and equal height, and every cone is a third part of the cylinder having the same base as the cone and equal height." -/
def c08 : Prop :=
  (∀ (P : PolyPyr) (t : E3), P.Valid →
      (∀ x ∈ P.plane, Metric.infDist (x + t) (P.plane : Set E3) = P.height) →
      vol P.solid = vol (prismOver P.base t) / 3) ∧
  (∀ (v o o' : E3) (r : ℝ), 0 < r → v ≠ o → (∃ c : ℝ, o' - o = c • (v - o)) → dist o o' = dist v o →
      vol (cone v o r) = vol (cyl o o' r) / 3)

/-- `archimedes-on-the-sphere-and-cylinder-post-1`: For any continuous path from A to B in space, its length (variation) is at least the distance AB, and the straight segment from A to B has length exactly AB. -/
def c09 : Prop :=
  ∀ (A B : E3) (γ : ℝ → E3), ContinuousOn γ (Set.Icc 0 1) → γ 0 = A → γ 1 = B →
    edist A B ≤ eVariationOn γ (Set.Icc 0 1) ∧
    eVariationOn (fun t : ℝ => A + t • (B - A)) (Set.Icc 0 1) = edist A B

theorem c09_true : c09 := by
  intro A B γ _ hA hB
  refine ⟨?_, ?_⟩
  · rw [← hA, ← hB]
    exact eVariationOn.edist_le γ (by simp) (by simp)
  · apply le_antisymm
    · have hL : LipschitzOnWith ‖B - A‖₊ (fun t : ℝ => A + t • (B - A)) Set.univ := by
        apply LipschitzWith.lipschitzOnWith
        refine LipschitzWith.of_dist_le_mul fun s t => ?_
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, Real.norm_eq_abs,
          Real.dist_eq]
        exact le_of_eq (by ring)
      have h := hL.comp_eVariationOn_le (g := id) (s := Set.Icc (0 : ℝ) 1) (Set.mapsTo_univ _ _)
      have hid : eVariationOn (id : ℝ → ℝ) (Set.Icc 0 1) ≤ 1 := by
        have := (monotoneOn_id (s := Set.Icc (0 : ℝ) 1)).eVariationOn_eq (a := 0) (b := 1)
          (by simp) (by simp)
        rw [Set.inter_self] at this
        simp [this]
      calc eVariationOn (fun t : ℝ => A + t • (B - A)) (Set.Icc 0 1)
          = eVariationOn ((fun t : ℝ => A + t • (B - A)) ∘ id) (Set.Icc 0 1) := rfl
        _ ≤ ‖B - A‖₊ * eVariationOn id (Set.Icc 0 1) := h
        _ ≤ ‖B - A‖₊ * 1 := by gcongr
        _ = edist A B := by rw [mul_one, edist_comm, eDist_eq_eNorm_sub, eNorm_eq_nnNorm]
    · have := eVariationOn.edist_le (fun t : ℝ => A + t • (B - A)) (s := Set.Icc (0 : ℝ) 1)
        (x := 0) (y := 1) (by simp) (by simp)
      simpa using this

/-- `archimedes-on-the-sphere-and-cylinder-post-2`: States, in its Lean encoding: "Of other lines lying in a plane and having the same ends, such are unequal when both are concave in the same direction and either one is wholly enclosed by the other and the straight line having the same ends, or part is enclosed and part common; and the enclosed one is less." -/
def c10 : Prop :=
  ∀ (A B : Pt) (K₁ K₂ : Set Pt), A ≠ B → Cap A B K₁ → Cap A B K₂ → K₁ ⊆ K₂ →
    frontier K₁ \ openSegment ℝ A B ≠ frontier K₂ \ openSegment ℝ A B →
    MeasureTheory.Measure.hausdorffMeasure 1 (frontier K₁ \ openSegment ℝ A B) <
      MeasureTheory.Measure.hausdorffMeasure 1 (frontier K₂ \ openSegment ℝ A B)

/-- `archimedes-on-the-sphere-and-cylinder-post-3`: States, in its Lean encoding: "Likewise of surfaces having the same boundaries, if they have the boundaries in a plane, the plane surface is the less." -/
def c11 : Prop :=
  ∀ (Pl : AffineSubspace ℝ E3) (f : Pt → E3), Module.finrank ℝ Pl.direction = 2 →
    ContinuousOn f (Metric.closedBall 0 1) → Set.InjOn f (Metric.sphere 0 1) →
    f '' Metric.sphere 0 1 ⊆ (Pl : Set E3) →
    MeasureTheory.Measure.hausdorffMeasure 2
        {x : E3 | x ∈ Pl ∧ ¬ ∃ Z : Set E3, IsConnected Z ∧ Z ⊆ (Pl : Set E3) \ f '' Metric.sphere 0 1 ∧
          x ∈ Z ∧ ¬ Bornology.IsBounded Z} ≤
      MeasureTheory.Measure.hausdorffMeasure 2 (f '' Metric.closedBall 0 1)

/-- `archimedes-on-the-sphere-and-cylinder-post-4`: States, in its Lean encoding: "Of other surfaces having the same boundaries, if the boundaries are in a plane, such are unequal when both are concave in the same direction and either one is wholly enclosed by the other and the plane having the same boundaries, or part enclosed and part common; and the enclosed one is less." -/
def c12 : Prop :=
  ∀ (Pl : AffineSubspace ℝ E3) (D K₁ K₂ : Set E3), Module.finrank ℝ Pl.direction = 2 →
    affineSpan ℝ D = Pl → Dome Pl D K₁ → Dome Pl D K₂ → K₁ ⊆ K₂ →
    frontier K₁ \ intrinsicInterior ℝ D ≠ frontier K₂ \ intrinsicInterior ℝ D →
    MeasureTheory.Measure.hausdorffMeasure 2 (frontier K₁ \ intrinsicInterior ℝ D) <
      MeasureTheory.Measure.hausdorffMeasure 2 (frontier K₂ \ intrinsicInterior ℝ D)

/-- `archimedes-on-the-sphere-and-cylinder-post-5`: For positive reals b < a and any positive c there is a natural number n with n(a − b) > c. -/
def c13 : Prop :=
  ∀ a b c : ℝ, 0 < b → b < a → 0 < c → ∃ n : ℕ, c < n * (a - b)

theorem c13_true : c13 := by
  intro a b c _ hba _
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  exact ⟨n, by rwa [div_lt_iff₀ (sub_pos.mpr hba)] at hn⟩

/-- `archimedes-on-the-sphere-and-cylinder-post-cor`: States, in its Lean encoding: "These being assumed, if a polygon is inscribed in a circle, it is clear that the perimeter of the inscribed polygon is less than the circumference of the circle; for each of the sides of the polygon is less than the arc of the circle cut off by it." -/
def c14 : Prop :=
  ∀ (O : Pt) (r : ℝ) (n : ℕ) (θ : ℕ → ℝ), 0 < r → 3 ≤ n → (∀ k < n, θ k < θ (k + 1)) →
    θ n = θ 0 + 2 * π →
    (∀ k < n, dist (O + r • u (θ k)) (O + r • u (θ (k + 1))) < r * (θ (k + 1) - θ k)) ∧
    ∑ k ∈ Finset.range n, dist (O + r • u (θ k)) (O + r • u (θ (k + 1))) < 2 * π * r

theorem c14_true : c14 := by
  intro O r n θ hr hn hθ hθn
  have h1 : ∀ k < n, dist (O + r • u (θ k)) (O + r • u (θ (k + 1))) < r * (θ (k + 1) - θ k) :=
    fun k hk => chord_lt O hr (hθ k hk)
  refine ⟨h1, ?_⟩
  calc ∑ k ∈ Finset.range n, dist (O + r • u (θ k)) (O + r • u (θ (k + 1)))
      < ∑ k ∈ Finset.range n, r * (θ (k + 1) - θ k) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          (fun k hk => h1 k (Finset.mem_range.mp hk))
    _ = 2 * π * r := by rw [← Finset.mul_sum, Finset.sum_range_sub, hθn]; ring

/-- `archimedes-on-the-sphere-and-cylinder-i-1`: States, in its Lean encoding: "If a polygon is circumscribed about a circle, the perimeter of the circumscribed polygon is greater than the perimeter of the circle." -/
def c15 : Prop :=
  ∀ (O : Pt) (r : ℝ) (n : ℕ) (θ : ℕ → ℝ) (W : ℕ → Pt), 0 < r → 3 ≤ n →
    (∀ k < n, θ k < θ (k + 1) ∧ θ (k + 1) < θ k + π) → θ n = θ 0 + 2 * π → W n = W 0 →
    (∀ k < n, O + r • u (θ k) ∈ segment ℝ (W k) (W (k + 1)) ∧
      @inner ℝ _ _ (W k - (O + r • u (θ k))) (r • u (θ k)) = 0 ∧
      @inner ℝ _ _ (W (k + 1) - (O + r • u (θ k))) (r • u (θ k)) = 0) →
    2 * π * r < ∑ k ∈ Finset.range n, dist (W k) (W (k + 1))

theorem c15_true : c15 := by
  intro O r n θ W hr hn hθ hθn hWn hT
  have hun : u (θ n) = u (θ 0) := by simp only [u, hθn, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsplit : ∀ k ∈ Finset.range n, dist (W k) (W (k + 1)) =
      dist (W k) (O + r • u (θ k)) + dist (O + r • u (θ k)) (W (k + 1)) :=
    fun k hk => (dist_add_dist_of_mem_segment (hT k (Finset.mem_range.mp hk)).1).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hshift : ∑ k ∈ Finset.range n, dist (W k) (O + r • u (θ k)) =
      ∑ k ∈ Finset.range n, dist (W (k + 1)) (O + r • u (θ (k + 1))) := by
    have e1 := Finset.sum_range_succ (fun k => dist (W k) (O + r • u (θ k))) n
    have e2 := Finset.sum_range_succ' (fun k => dist (W k) (O + r • u (θ k))) n
    simp only [hWn, hun] at e1
    linarith
  rw [hshift, ← Finset.sum_add_distrib]
  have hlt : ∀ k ∈ Finset.range n, r * (θ (k + 1) - θ k) <
      dist (W (k + 1)) (O + r • u (θ (k + 1))) + dist (O + r • u (θ k)) (W (k + 1)) := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    have hB : @inner ℝ _ _ (W (k + 1) - (O + r • u (θ (k + 1)))) (r • u (θ (k + 1))) = 0 := by
      by_cases h : k + 1 < n
      · exact (hT (k + 1) h).2.1
      · have hkn : k + 1 = n := by omega
        rw [hkn, hWn, hun]
        exact (hT 0 (by omega)).2.1
    have := tangents_gt O (W (k + 1)) r (θ k) (θ (k + 1)) hr (hθ k hk).1 (hθ k hk).2
      (hT k hk).2.2 hB
    linarith
  calc 2 * π * r = ∑ k ∈ Finset.range n, r * (θ (k + 1) - θ k) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub, hθn]; ring
    _ < _ := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hlt

/-- `archimedes-on-the-sphere-and-cylinder-i-2`: For positive reals b < a there are positive reals y < x with x/y < a/b. -/
def c16 : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → ∃ x y : ℝ, 0 < y ∧ y < x ∧ x / y < a / b

theorem c16_true : c16 := by
  intro a b hb hba
  refine ⟨a + b, 2 * b, by positivity, by linarith, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) hb]
  nlinarith

/-! Helpers for I.3–I.9 (polygons given by angles, measured as the independent statements measure them). -/

/-- Point of the circle `(O, r)` at angle `t`. -/
private noncomputable def cPt (O : Pt) (r t : ℝ) : Pt := O + r • !₂[Real.cos t, Real.sin t]

/-- Meeting point of the tangents at angles `a`, `b` (`b - a < π`). -/
private noncomputable def tvP (O : Pt) (r a b : ℝ) : Pt := cPt O (r / Real.cos ((b - a) / 2)) ((a + b) / 2)

/-- Regular inscribed `n`-gon. -/
private noncomputable def polyIn (O : Pt) (r : ℝ) (n : ℕ) : Set Pt :=
  convexHull ℝ (Set.range fun k : Fin n => cPt O r (2 * π * (k : ℕ) / n))

/-- Regular circumscribed `n`-gon, touching at the vertices' angles. -/
private noncomputable def polyCi (O : Pt) (r : ℝ) (n : ℕ) : Set Pt :=
  convexHull ℝ (Set.range fun k : Fin n => tvP O r (2 * π * (k : ℕ) / n) (2 * π * ((k : ℕ) + 1) / n))

/-- The sector of angle `α` from direction `0`. -/
private noncomputable def secReg (O : Pt) (r α : ℝ) : Set Pt :=
  ⋃ t ∈ Set.Icc 0 α, segment ℝ O (cPt O r t)

/-- Polygon of triangles at `O` with vertices `V 0, …, V n`. -/
private noncomputable def fanS (O : Pt) (V : ℕ → Pt) (n : ℕ) : Set Pt :=
  ⋃ k ∈ Finset.range n, convexHull ℝ {O, V k, V (k + 1)}

/-- Vertex `k` of the polygon about the sector of angle `α` in `n` parts. -/
private noncomputable def secV (O : Pt) (r α : ℝ) (n k : ℕ) : Pt :=
  tvP O r ((2 * k - 1) * α / (2 * n)) ((2 * k + 1) * α / (2 * n))

/-- Point of the circle of radius `ρ` about `O` in the plane of `u, w`. -/
private noncomputable def bp3 (O u w : E3) (ρ t : ℝ) : E3 := O + ρ • (Real.cos t • u + Real.sin t • w)

/-- Coordinate unit vector. -/
private noncomputable def ex3 (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- A (right) triangle of base `L` and height `h`. -/
private noncomputable def triS (L h : ℝ) : Set E3 := convexHull ℝ {0, L • ex3 0, h • ex3 1}

/-- Distance from `X` to the line `AB`. -/
private noncomputable def dLn (X A B : E3) : ℝ := Metric.infDist X (line[ℝ, A, B] : Set E3)

/-- Meeting point of tangents in space. -/
private noncomputable def tv3P (O u w : E3) (r a b : ℝ) : E3 := bp3 O u w (r / Real.cos ((b - a) / 2)) ((a + b) / 2)

/-- Next angle in cyclic order. -/
private noncomputable def nxt {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) : ℝ :=
  φ (finRotate n i) + if (i : ℕ) + 1 = n then 2 * π else 0

private def CycI {n : ℕ} (θ : Fin n → ℝ) : Prop := StrictMono θ ∧ ∀ i j, θ j - θ i < 2 * π

private def CycT {n : ℕ} (φ : Fin n → ℝ) : Prop := CycI φ ∧ ∀ i, nxt φ i - φ i < π

/-- `archimedes-on-the-sphere-and-cylinder-i-3`: For every circle (O,r) and magnitudes 0<b<a there is n>=3 such that the vertices of the regular inscribed n-gon and of the regular circumscribed n-gon (tangent at those vertices' angles) are all constructible from O and a point of the circle, and side(circumscribed)/side(inscribed) < a/b. -/
def c17 : Prop :=
  ∀ (O : Pt) (r a b : ℝ), 0 < r → 0 < b → b < a →
    ∃ n : ℕ, 3 ≤ n ∧
      (∀ k : ℕ, Constructible {O, cPt O r 0} (cPt O r (2 * π * k / n)) ∧
        Constructible {O, cPt O r 0} (tvP O r (2 * π * k / n) (2 * π * (k + 1) / n))) ∧
      dist (tvP O r 0 (2 * π / n)) (tvP O r (2 * π / n) (2 * π * 2 / n)) /
        dist (cPt O r 0) (cPt O r (2 * π / n)) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-4`: For every sector (O,r, angle 0<alpha<2pi) and 0<b<a there is n>=2 with alpha/n<pi such that the n-part inscribed polygon's vertices and the circumscribed polygon's vertices (tangents at the half-division points) are constructible from O and the sector's two arc ends, and side(circumscribed)/side(inscribed) < a/b. -/
def c18 : Prop :=
  ∀ (O : Pt) (r α a b : ℝ), 0 < r → 0 < α → α < 2 * π → 0 < b → b < a →
    ∃ n : ℕ, 2 ≤ n ∧ α / n < π ∧
      (∀ k : ℕ, Constructible {O, cPt O r 0, cPt O r α} (cPt O r (k * α / n)) ∧
        Constructible {O, cPt O r 0, cPt O r α} (secV O r α n k)) ∧
      dist (secV O r α n 1) (secV O r α n 2) / dist (cPt O r 0) (cPt O r (α / n)) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-5`: For every circle and 0<b<a there is n>=3 such that the regular inscribed and circumscribed n-gons have constructible vertices from the given circle and area(circumscribed)/area(inscribed) < a/b. -/
def c19 : Prop :=
  ∀ (O : Pt) (r a b : ℝ), 0 < r → 0 < b → b < a →
    ∃ n : ℕ, 3 ≤ n ∧
      (∀ k : ℕ, Constructible {O, cPt O r 0} (cPt O r (2 * π * k / n)) ∧
        Constructible {O, cPt O r 0} (tvP O r (2 * π * k / n) (2 * π * (k + 1) / n))) ∧
      area (polyCi O r n) / area (polyIn O r n) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-6`: For every sector and 0<b<a there is n>=1 with alpha/n<pi such that the similar polygons about and in the sector have vertices constructible from O and the arc ends, and area(circumscribed fan)/area(inscribed fan) < a/b. -/
def c20 : Prop :=
  ∀ (O : Pt) (r α a b : ℝ), 0 < r → 0 < α → α < 2 * π → 0 < b → b < a →
    ∃ n : ℕ, 1 ≤ n ∧ α / n < π ∧
      (∀ k : ℕ, Constructible {O, cPt O r 0, cPt O r α} (cPt O r (k * α / n)) ∧
        Constructible {O, cPt O r 0, cPt O r α} (secV O r α n k)) ∧
      area (fanS O (secV O r α n) n) / area (fanS O (fun k => cPt O r (k * α / n)) n) < a / b

/-- `archimedes-on-the-sphere-and-cylinder-i-6-b`: For every circle (O,r) and area eps>0: starting from any regular inscribed n0-gon (n0>=3) and doubling the sides, some stage leaves disc minus polygon of area < eps; likewise for any sector of angle 0<alpha<2pi starting from any n0>=1 equal parts. -/
def c21 : Prop :=
  ∀ (O : Pt) (r ε : ℝ), 0 < r → 0 < ε →
    (∀ n₀ : ℕ, 3 ≤ n₀ → ∃ k : ℕ, area (Metric.closedBall O r \ polyIn O r (n₀ * 2 ^ k)) < ε) ∧
    (∀ α : ℝ, 0 < α → α < 2 * π → ∀ n₀ : ℕ, 1 ≤ n₀ → ∃ k : ℕ,
      area (secReg O r α \ fanS O (fun j => cPt O r (j * α / (n₀ * 2 ^ k))) (n₀ * 2 ^ k)) < ε)

/-- `archimedes-on-the-sphere-and-cylinder-i-7`: For a right cone (centre O, orthonormal u,w,n, radius r>0, height h>0) and the inscribed regular N-gon pyramid (N>=3), the 2-dim Hausdorff measure of its lateral surface equals that of a triangle with base N times a side and height the distance from apex to a base side. -/
def c22 : Prop :=
  ∀ (O u w n : E3) (r h θ₀ : ℝ) (N : ℕ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 3 ≤ N →
    let V := O + h • n
    let B := fun k : ℕ => bp3 O u w r (θ₀ + 2 * π * k / N)
    sarea (⋃ k ∈ Finset.range N, convexHull ℝ {V, B k, B (k + 1)}) =
      sarea (triS (N * dist (B 0) (B 1)) (dLn V (B 0) (B 1)))

/-- `archimedes-on-the-sphere-and-cylinder-i-8`: For a right cone and a circumscribed pyramid whose base polygon touches the base circle at cyclically ordered angles less than pi apart, the Hausdorff 2-measure of the lateral surface equals that of a triangle with base the base perimeter and height the cone's side. -/
def c23 : Prop :=
  ∀ (O u w n : E3) (r h : ℝ) (N : ℕ) (φ : Fin N → ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h → 3 ≤ N →
    CycT φ →
    let V := O + h • n
    let Q := fun i : Fin N => tv3P O u w r (φ i) (nxt φ i)
    sarea (⋃ i, convexHull ℝ {V, Q i, Q (finRotate N i)}) =
      sarea (triS (∑ i, dist (Q i) (Q (finRotate N i))) (dist V (bp3 O u w r 0)))

/-- `archimedes-on-the-sphere-and-cylinder-i-9`: For a right cone whose side equals its base diameter (equilateral cone), and any chord of the base circle between angles a<b<a+2pi, the area of the triangle formed by the chord and the apex is less than the area of the conical surface between the two generators. -/
def c24 : Prop :=
  ∀ (O u w n : E3) (r h a b : ℝ), Orthonormal ℝ ![u, w, n] → 0 < r → 0 < h →
    dist (O + h • n) (bp3 O u w r 0) = 2 * r → a < b → b < a + 2 * π →
    sarea (convexHull ℝ {O + h • n, bp3 O u w r a, bp3 O u w r b}) <
      sarea (⋃ t ∈ Set.Icc a b, segment ℝ (O + h • n) (bp3 O u w r t))

/-- `archimedes-on-the-sphere-and-cylinder-i-10`: States, in its Lean encoding: "If tangents are drawn to the circle which is the base of the cone, being in the same plane as the circle and meeting one another, and from the points of contact and the meeting point straight lines are drawn to the vertex of the cone, the triangles contained by the tangents and the lines joined to the vertex of the cone are greater than the surface of the cone cut off by them." -/
def c25 : Prop :=
  ∀ (v o e1 e2 W : E3) (r α β : ℝ), 0 < r → Frame v o e1 e2 → α < β → β < α + π →
    @inner ℝ _ _ (W - o) (v - o) = 0 →
    @inner ℝ _ _ (W - cpt o e1 e2 r α) (cpt o e1 e2 r α - o) = 0 →
    @inner ℝ _ _ (W - cpt o e1 e2 r β) (cpt o e1 e2 r β - o) = 0 →
    sarea (coneSurf v o e1 e2 r α β) <
      sarea (convexHull ℝ {v, cpt o e1 e2 r α, W}) + sarea (convexHull ℝ {v, W, cpt o e1 e2 r β})

end OldestOpen.Listed.r3u10
