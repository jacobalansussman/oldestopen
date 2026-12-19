import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Listed claims, unit r3u38, half a (Plutarch: De defectu oraculorum, Quaestiones convivales,
Platonicae quaestiones, Non posse; Marinus of Tyre in Ptolemy's Geography)

Conventions:
* Plane geometry uses `OldestOpen.Euclid.Pt`; "the square on `XY`" is taken by its size `dist X Y ^ 2`, as in
  `OldestOpen.Euclid.BookII`. A rectilineal figure is a finite family of triangles with pairwise disjoint
  interiors (R18), its area the Lebesgue measure of their union.
* Space is `Ha.E3 := EuclideanSpace ℝ (Fin 3)`. A solid is the convex hull of a finite set `V` of points, each an
  extreme point of the hull, with nonempty interior. A face (edge) is the intersection of the solid with a supporting
  plane, when that intersection spans a plane (a line): `Ha.IsFlat K F 2` (`1`). Plutarch's "equiangular,
  equilateral, and bounded by equal planes" (Euclid XI def. 25-28, XIII) is `Ha.Regular`: all edges are equal, all
  solid angles are equal (any vertex is carried to any other by an isometry carrying the solid's cone at the one to
  its cone at the other), and all faces are congruent. Two solids are similar when a similarity of space carries the
  one onto the other.
* Greek "numbers" (c06) start from 2: the unit is not a number. Triangular numbers are `n (n + 1) / 2`, `n ≥ 1`.
* Timaeus' "first triangles" (c03): each equilateral face of the pyramid and octahedron is divided into six of them;
  the pyramid has 4 faces, the octahedron 8 (and the icosahedron 20, the dodecahedron 12, by their names).
* The half-triangle (ἡμιτρίγωνον) is a right triangle whose hypotenuse is twice its least side; the isosceles
  element is the isosceles right triangle.
* The length of a line (curve) `γ : ℝ → Pt` on `[a, b]` is its variation `eVariationOn γ (Icc a b)`; the straight
  line between `A` and `B` has length `dist A B`.
* Sphere of the earth (c25): the observer at latitude `φ`, longitude `λ` is at the unit vector `Ha.obs φ λ`; the
  celestial poles lie in the directions `±e₃`; the altitude above the horizon of a direction `d` (unit vector) seen
  from `p` is `arcsin ⟪d, p⟫` (its sine is the component of `d` along the zenith `p`). The summer tropic is at
  latitude `ε`, `0 < ε < π/2`, the winter tropic at `-ε`.
-/

namespace OldestOpen.Listed.r3u38

open OldestOpen.Euclid
open EuclideanGeometry Real

namespace Ha

/-- Three-dimensional space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The solid spanned by the finite set of points `V`. -/
def body (V : Finset E3) : Set E3 := convexHull ℝ (V : Set E3)

/-- `V` is the set of vertices of a solid: the hull has interior and every point of `V` is a corner of it. -/
def Solid (V : Finset E3) : Prop :=
  (interior (body V)).Nonempty ∧ ∀ v ∈ V, v ∈ Set.extremePoints ℝ (body V)

/-- `F` is the intersection of `K` with a supporting plane, and spans a flat of dimension `k`
(`k = 2`: a face; `k = 1`: an edge). -/
def IsFlat (K F : Set E3) (k : ℕ) : Prop :=
  ∃ (u : E3) (c : ℝ), u ≠ 0 ∧ (∀ x ∈ K, inner ℝ u x ≤ c) ∧ F = {x | x ∈ K ∧ inner ℝ u x = c} ∧
    Module.finrank ℝ (vectorSpan ℝ F) = k

/-- The solid angle of `K` at `v`: the cone of rays from `v` through the points of `K`. -/
def cone (K : Set E3) (v : E3) : Set E3 :=
  {y | ∃ x ∈ K, ∃ t : ℝ, 0 ≤ t ∧ y = v + t • (x - v)}

/-- A solid equilateral, equiangular and bounded by equal planes. -/
def Regular (V : Finset E3) : Prop :=
  Solid V ∧
  (∀ v ∈ V, ∀ w ∈ V, ∀ v' ∈ V, ∀ w' ∈ V, IsFlat (body V) (segment ℝ v w) 1 →
      IsFlat (body V) (segment ℝ v' w') 1 → dist v w = dist v' w') ∧
  (∀ v ∈ V, ∀ w ∈ V, ∃ φ : E3 ≃ᵢ E3, φ v = w ∧ φ '' cone (body V) v = cone (body V) w) ∧
  (∀ F F', IsFlat (body V) F 2 → IsFlat (body V) F' 2 → ∃ φ : E3 ≃ᵢ E3, φ '' F = F')

/-- Two solids are similar. -/
def SimilarSolid (V W : Finset E3) : Prop :=
  ∃ (r : ℝ) (φ : E3 ≃ᵢ E3), 0 < r ∧ (fun x => r • φ x) '' body V = body W

/-- The half-triangle `ABC`: right-angled at `C`, hypotenuse `AB` twice the side `BC`. -/
def HalfTri (A B C : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∠ A C B = π / 2 ∧ dist A B = 2 * dist B C

/-- The isosceles right triangle `ABC`, right-angled at `C`. -/
def IsoRight (A B C : Pt) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ ∠ A C B = π / 2 ∧ dist A C = dist B C

/-- Two triangles are similar under some correspondence of their vertices. -/
def SimilarTri (T U : Fin 3 → Pt) : Prop :=
  ∃ (k : ℝ) (σ : Equiv.Perm (Fin 3)), 0 < k ∧ ∀ i j, dist (T (σ i)) (T (σ j)) = k * dist (U i) (U j)

/-- The north celestial pole's direction. -/
noncomputable def north : E3 := !₂[0, 0, 1]

/-- The south celestial pole's direction. -/
noncomputable def south : E3 := !₂[0, 0, -1]

/-- The place on the earth's sphere at latitude `φ`, longitude `l`. -/
noncomputable def obs (φ l : ℝ) : E3 := !₂[Real.cos φ * Real.cos l, Real.cos φ * Real.sin l, Real.sin φ]

/-- Altitude above the horizon of the direction `d` seen from the place `p`. -/
noncomputable def elev (d p : E3) : ℝ := Real.arcsin (inner ℝ d p)

theorem elev_north (φ l : ℝ) (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) : elev north (obs φ l) = φ := by
  have : inner ℝ north (obs φ l) = Real.sin φ := by
    simp [north, obs, PiLp.inner_apply, Fin.sum_univ_three]
  rw [elev, this, Real.arcsin_sin h1 h2]

theorem elev_south (φ l : ℝ) (h1 : -(π / 2) ≤ φ) (h2 : φ ≤ π / 2) : elev south (obs φ l) = -φ := by
  have : inner ℝ south (obs φ l) = Real.sin (-φ) := by
    simp [south, obs, PiLp.inner_apply, Fin.sum_univ_three]
  rw [elev, this, Real.arcsin_sin (by linarith) (by linarith)]

/-- Triangle region. -/
private def tri (a b c : Pt) : Set Pt := convexHull ℝ {a, b, c}

/-- Plato's first scalene triangle (the half-triangle) as a tile: right angle at `a`, angle `π/3` at `b`. -/
private def HalfEq (a b c : Pt) : Prop := ∠ b a c = π / 2 ∧ ∠ a b c = π / 3

/-- `R` is composed of `n` non-degenerate triangles of kind `P` with pairwise disjoint interiors. -/
private def TiledBy (R : Set Pt) (n : ℕ) (P : Pt → Pt → Pt → Prop) : Prop :=
  ∃ T : Fin n → Pt × Pt × Pt,
    (∀ i, P (T i).1 (T i).2.1 (T i).2.2) ∧
    (∀ i, AffineIndependent ℝ ![(T i).1, (T i).2.1, (T i).2.2]) ∧
    (∀ i j, i ≠ j → Disjoint (interior (tri (T i).1 (T i).2.1 (T i).2.2))
                              (interior (tri (T j).1 (T j).2.1 (T j).2.2))) ∧
    (⋃ i, tri (T i).1 (T i).2.1 (T i).2.2) = R

/-- An equilateral triangle with distinct vertices. -/
private def Equilateral (A B C : Pt) : Prop := A ≠ B ∧ dist A B = dist B C ∧ dist B C = dist C A

/-- Square `ABCD` (vertices in order) with positive side. -/
private def IsSq (A B C D : Pt) : Prop :=
  A ≠ B ∧ dist A B = dist A D ∧ ∠ B A D = π / 2 ∧ C -ᵥ B = D -ᵥ A

/-- Regular pentagon: five points equally spaced in order on the circle of centre `c`, radius `r`. -/
private noncomputable def pent (c : Pt) (r θ : ℝ) (i : Fin 5) : Pt :=
  c + r • !₂[Real.cos (θ + 2 * π * (i : ℝ) / 5), Real.sin (θ + 2 * π * (i : ℝ) / 5)]

private lemma mem_tri {X Y Z p : Pt} :
    p ∈ convexHull ℝ {X, Y, Z} ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ p = a • X + b • Y + c • Z := by
  constructor
  · rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, mem_convexJoin]
    rintro ⟨x, hx, y, ⟨b, c, hb, hc, hbc, rfl⟩, ⟨s, t, hs, ht, hst, rfl⟩⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨s, t * b, t * c, hs, mul_nonneg ht hb, mul_nonneg ht hc, ?_, ?_⟩
    · linear_combination hst + t * hbc
    · module
  · rintro ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    have := (convex_convexHull ℝ ({X, Y, Z} : Set Pt)).sum_mem (t := Finset.univ)
      (w := ![a, b, c]) (z := ![X, Y, Z]) ?_ ?_ ?_
    · simpa [Fin.sum_univ_three, add_assoc] using this
    · intro i _; fin_cases i <;> simp [ha, hb, hc]
    · simp [Fin.sum_univ_three, ← add_assoc, habc]
    · intro i _; fin_cases i <;> apply subset_convexHull <;> simp

private lemma int_lt {S : Set Pt} {w : Pt} {c : ℝ} (hw : w ≠ 0)
    (hS : ∀ p ∈ S, inner ℝ p w ≤ c) : ∀ q ∈ interior S, inner ℝ q w < c := by
  intro q hq
  have hn : S ∈ nhds q := mem_interior_iff_mem_nhds.1 hq
  have ht : Filter.Tendsto (fun t : ℝ => q + t • w) (nhds 0) (nhds q) := by
    have hc : Continuous (fun t : ℝ => q + t • w) := by fun_prop
    simpa using hc.tendsto 0
  have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), q + t • w ∈ S ∧ t ∈ Set.Ioi 0 :=
    ((ht.eventually_mem hn).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, h1, h2⟩ := hev.exists
  have h3 := hS _ h1
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h3
  have h4 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h5 : (0:ℝ) < t := h2
  nlinarith [mul_pos h5 (pow_pos h4 2)]

/-- `F P Q p ≤ 0` iff `p` is at least as near to `P` as to `Q`. -/
private noncomputable def F (P Q p : Pt) : ℝ := inner ℝ (p - (1/2 : ℝ) • (P + Q)) (Q - P)

private lemma F_swap (P Q p : Pt) : F Q P p = - F P Q p := by
  unfold F
  rw [add_comm Q P, show P - Q = -(Q - P) by abel, inner_neg_right]

private lemma F_int {S : Set Pt} {P Q : Pt} (hPQ : P ≠ Q) (hS : ∀ p ∈ S, F P Q p ≤ 0) :
    ∀ q ∈ interior S, F P Q q < 0 := by
  have h := int_lt (S := S) (w := Q - P) (c := inner ℝ ((1/2:ℝ) • (P + Q)) (Q - P))
    (sub_ne_zero.2 hPQ.symm)
    (fun p hp => by have := hS p hp; unfold F at this; rw [inner_sub_left] at this; linarith)
  intro q hq
  have := h q hq
  unfold F; rw [inner_sub_left]; linarith

/-- One of the six half-triangles of an equilateral triangle `XYZ`: `M` the midpoint of `XY`, `G` the centre. -/
private lemma core {X Y Z G M : Pt} (hG : G = (1/3 : ℝ) • (X + Y + Z)) (hM : M = (1/2 : ℝ) • (X + Y))
    (h1 : dist X Y = dist X Z) (h2 : dist X Y = dist Y Z) (h0 : 0 < dist X Y) :
    HalfEq M G X ∧ AffineIndependent ℝ ![M, G, X] ∧
    convexHull ℝ {M, G, X} ⊆ convexHull ℝ {X, Y, Z} ∧
    (∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x + y + z = 1 →
      x • X + y • Y + z • Z ∈ convexHull ℝ {M, G, X}) ∧
    (∀ q ∈ interior (convexHull ℝ {M, G, X}), F X Y q < 0 ∧ F Y Z q < 0 ∧ F X Z q < 0) := by
  have hu : ‖Y - X‖ = dist X Y := by rw [← dist_eq_norm, dist_comm]
  have hv : ‖Z - X‖ = dist X Y := by rw [← dist_eq_norm, dist_comm, h1]
  have hw : ‖Z - Y‖ = dist X Y := by rw [← dist_eq_norm, dist_comm, h2]
  have hS : 0 < dist X Y ^ 2 := by positivity
  have huu : inner ℝ (Y - X) (Y - X) = dist X Y ^ 2 := by rw [real_inner_self_eq_norm_sq, hu]
  have hvv : inner ℝ (Z - X) (Z - X) = dist X Y ^ 2 := by rw [real_inner_self_eq_norm_sq, hv]
  have huv : inner ℝ (Y - X) (Z - X) = dist X Y ^ 2 / 2 := by
    have e : Z - Y = (Z - X) - (Y - X) := by abel
    have := norm_sub_sq_real (Z - X) (Y - X)
    rw [← e, hw, hv, hu, real_inner_comm] at this
    linarith
  have hvu : inner ℝ (Z - X) (Y - X) = dist X Y ^ 2 / 2 := by rw [real_inner_comm]; exact huv
  have hXY : X ≠ Y := dist_pos.1 h0
  have hYZ : Y ≠ Z := dist_pos.1 (by rw [← h2]; exact h0)
  have hXZ : X ≠ Z := dist_pos.1 (by rw [← h1]; exact h0)
  have Fv : ∀ α β : ℝ,
      F X Y (X + α • (Y - X) + β • (Z - X)) = dist X Y ^ 2 * (α + β / 2 - 1 / 2) ∧
      F Y Z (X + α • (Y - X) + β • (Z - X)) = dist X Y ^ 2 / 2 * (β - α) ∧
      F X Z (X + α • (Y - X) + β • (Z - X)) = dist X Y ^ 2 * (α / 2 + β - 1 / 2) := by
    intro α β
    refine ⟨?_, ?_, ?_⟩ <;> unfold F
    · rw [show X + α • (Y - X) + β • (Z - X) - (1/2:ℝ) • (X + Y) =
          (α - 1/2) • (Y - X) + β • (Z - X) by module]
      simp only [inner_add_left, real_inner_smul_left, huu, hvu]; ring
    · rw [show X + α • (Y - X) + β • (Z - X) - (1/2:ℝ) • (Y + Z) =
          (α - 1/2) • (Y - X) + (β - 1/2) • (Z - X) by module,
        show Z - Y = (1:ℝ) • (Z - X) + (-1:ℝ) • (Y - X) by module]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hvu,
        huv, hvv]; ring
    · rw [show X + α • (Y - X) + β • (Z - X) - (1/2:ℝ) • (X + Z) =
          α • (Y - X) + (β - 1/2) • (Z - X) by module]
      simp only [inner_add_left, real_inner_smul_left, huv, hvv]; ring
  have hF : ∀ p ∈ convexHull ℝ {M, G, X}, F X Y p ≤ 0 ∧ F Y Z p ≤ 0 ∧ F X Z p ≤ 0 := by
    intro p hp
    obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := mem_tri.1 hp
    obtain rfl : c = 1 - a - b := by linarith
    have e : a • M + b • G + (1 - a - b) • X = X + (a/2 + b/3) • (Y - X) + (b/3) • (Z - X) := by
      rw [hM, hG]; module
    obtain ⟨e1, e2, e3⟩ := Fv (a/2 + b/3) (b/3)
    rw [e, e1, e2, e3]
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [mul_nonneg hS.le ha, mul_nonneg hS.le hb, mul_nonneg hS.le hc]
  have hsub : convexHull ℝ {M, G, X} ⊆ convexHull ℝ {X, Y, Z} := by
    intro p hp
    obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := mem_tri.1 hp
    refine mem_tri.2 ⟨a/2 + b/3 + c, a/2 + b/3, b/3, by positivity, by positivity, by positivity,
      by linarith, ?_⟩
    rw [hM, hG]; module
  have hcov : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → x + y + z = 1 →
      x • X + y • Y + z • Z ∈ convexHull ℝ {M, G, X} := by
    intro x y z hz hzy hyx hs
    refine mem_tri.2 ⟨2 * (y - z), 3 * z, x - y, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [hM, hG]; module
  have i1 : inner ℝ (G - M) (X - M) = 0 := by
    rw [show G - M = (-1/6:ℝ) • (Y - X) + (1/3:ℝ) • (Z - X) by rw [hG, hM]; module,
      show X - M = (-1/2:ℝ) • (Y - X) by rw [hM]; module]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, huu, hvu]; ring
  have eMG : M - G = (1/6:ℝ) • (Y - X) + (-1/3:ℝ) • (Z - X) := by rw [hG, hM]; module
  have eXG : X - G = (-1/3:ℝ) • (Y - X) + (-1/3:ℝ) • (Z - X) := by rw [hG]; module
  have i2 : inner ℝ (M - G) (X - G) = dist X Y ^ 2 / 12 := by
    rw [eMG, eXG]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hvu,
      huv, hvv]; ring
  have n1 : ‖M - G‖ ^ 2 = dist X Y ^ 2 / 12 := by
    rw [← real_inner_self_eq_norm_sq, eMG]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hvu,
      huv, hvv]; ring
  have n2 : ‖X - G‖ ^ 2 = dist X Y ^ 2 / 3 := by
    rw [← real_inner_self_eq_norm_sq, eXG]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, huu, hvu,
      huv, hvv]; ring
  have hprod : ‖M - G‖ * ‖X - G‖ = dist X Y ^ 2 / 6 := by
    have h : (‖M - G‖ * ‖X - G‖) ^ 2 = (dist X Y ^ 2 / 6) ^ 2 := by rw [mul_pow, n1, n2]; ring
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h
  have hA1 : ∠ G M X = π / 2 := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 i1
  have hA2 : ∠ M G X = π / 3 := by
    have hd : dist X Y ^ 2 ≠ 0 := hS.ne'
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle, i2, hprod,
      show dist X Y ^ 2 / 12 / (dist X Y ^ 2 / 6) = 1 / 2 by field_simp; try ring,
      ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hMG : M ≠ G := by
    intro h
    have : ‖M - G‖ ^ 2 = 0 := by simp [h]
    rw [n1] at this; linarith
  have hXG : X ≠ G := by
    intro h
    have : ‖X - G‖ ^ 2 = 0 := by simp [h]
    rw [n2] at this; linarith
  have hind : AffineIndependent ℝ ![M, G, X] := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    rcases (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi).1 hcol with
      h | h | h | h
    · exact hMG h
    · exact hXG h
    · rw [hA2] at h; linarith [Real.pi_pos]
    · rw [hA2] at h; linarith [Real.pi_pos]
  exact ⟨⟨hA1, hA2⟩, hind, hsub, hcov, fun q hq =>
    ⟨F_int hXY (fun p hp => (hF p hp).1) q hq, F_int hYZ (fun p hp => (hF p hp).2.1) q hq,
      F_int hXZ (fun p hp => (hF p hp).2.2) q hq⟩⟩

end Ha

open Ha

/-- **`plutarch-delphic-dialogues-number-passages-d31b`** (De def. or. 31, 427a). "… that, five bodies
equiangular and equilateral and bounded by equal planes having arisen in matter, so many worlds were straightway
produced from them." Stated (the mathematics the passage presupposes, R9): there are exactly five such solids up to
similarity: five pairwise non-similar regular solids, and every regular solid is similar to one of them. -/
def c01 : Prop :=
  ∃ V : Fin 5 → Finset E3, (∀ i, Regular (V i)) ∧ (∀ i j, i ≠ j → ¬ SimilarSolid (V i) (V j)) ∧
    ∀ W : Finset E3, Regular W → ∃ i, SimilarSolid (V i) W

/-- **`plutarch-delphic-dialogues-number-passages-d32a`** (De def. or. 32, 427b). "The pyramid is the finest and
smallest, the dodecahedron the greatest and of most parts; of the remaining two, the icosahedron is more than double
the octahedron in the number of its triangles." "Finest", "smallest", "greatest" and "of most parts" have no one
meaning. Stated: the icosahedron's triangles (twenty, by its name) are more than twice the octahedron's (eight). -/
def c02 : Prop := (20 : ℕ) > 2 * 8

theorem c02_true : c02 := by unfold c02; decide

/-- **`plutarch-delphic-dialogues-number-passages-d32b`** (De def. or. 32, 427d). "The seed of fire is the
pyramid, of twenty-four first triangles; the octahedron, being of air, is made of forty-eight of the same." Stated
(Timaeus' construction, the geometric content of the counts, R10): every equilateral triangle is composed of six
first triangles (half-triangles: right-angled, with an angle of a third of two right angles), and so the pyramid's
four faces give `4 · 6 = 24` and the octahedron's eight `8 · 6 = 48`. -/
def c03 : Prop :=
  (∀ A B C : Pt, Equilateral A B C → TiledBy (tri A B C) 6 HalfEq) ∧ 4 * 6 = 24 ∧ 8 * 6 = 48

theorem c03_true : c03 := by
  refine ⟨fun A B C hE => ?_, by norm_num, by norm_num⟩
  obtain ⟨hAB, h1, h2⟩ := hE
  have h0 : 0 < dist A B := dist_pos.2 hAB
  have eBA : dist B A = dist A B := dist_comm _ _
  have eBC : dist B C = dist A B := h1.symm
  have eCB : dist C B = dist A B := by rw [dist_comm]; exact h1.symm
  have eCA : dist C A = dist A B := h2.symm.trans h1.symm
  have eAC : dist A C = dist A B := by rw [dist_comm]; exact eCA
  obtain ⟨G, hG⟩ : ∃ G : Pt, G = (1/3 : ℝ) • (A + B + C) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M : Pt, M = (1/2 : ℝ) • (A + B) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : Pt, M = (1/2 : ℝ) • (B + C) := ⟨_, rfl⟩
  obtain ⟨M3, hM3⟩ : ∃ M : Pt, M = (1/2 : ℝ) • (C + A) := ⟨_, rfl⟩
  obtain ⟨a0, i0, s0, c0, n0⟩ := core (X := A) (Y := B) (Z := C) (G := G) (M := M1) hG hM1
    (by simp only [eAC]) (by simp only [eBC]) h0
  obtain ⟨a1, i1, s1, c1, n1⟩ := core (X := B) (Y := A) (Z := C) (G := G) (M := M1)
    (by rw [hG]; module) (by rw [hM1]; module)
    (by simp only [eBA, eBC]) (by simp only [eBA, eAC]) (by rw [eBA]; exact h0)
  obtain ⟨a2, i2, s2, c2, n2⟩ := core (X := B) (Y := C) (Z := A) (G := G) (M := M2)
    (by rw [hG]; module) hM2
    (by simp only [eBA, eBC]) (by simp only [eBC, eCA]) (by rw [eBC]; exact h0)
  obtain ⟨a3, i3, s3, c3, n3⟩ := core (X := C) (Y := B) (Z := A) (G := G) (M := M2)
    (by rw [hG]; module) (by rw [hM2]; module)
    (by simp only [eCB, eCA]) (by simp only [eCB, eBA]) (by rw [eCB]; exact h0)
  obtain ⟨a4, i4, s4, c4, n4⟩ := core (X := C) (Y := A) (Z := B) (G := G) (M := M3)
    (by rw [hG]; module) hM3
    (by simp only [eCA, eCB]) (by simp only [eCA]) (by rw [eCA]; exact h0)
  obtain ⟨a5, i5, s5, c5, n5⟩ := core (X := A) (Y := C) (Z := B) (G := G) (M := M3)
    (by rw [hG]; module) (by rw [hM3]; module)
    (by simp only [eAC]) (by simp only [eAC, eCB]) (by rw [eAC]; exact h0)
  have pBAC : ({B, A, C} : Set Pt) = {A, B, C} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have pBCA : ({B, C, A} : Set Pt) = {A, B, C} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have pCBA : ({C, B, A} : Set Pt) = {A, B, C} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have pCAB : ({C, A, B} : Set Pt) = {A, B, C} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have pACB : ({A, C, B} : Set Pt) = {A, B, C} := by
    ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [pBAC] at s1; rw [pBCA] at s2; rw [pCBA] at s3; rw [pCAB] at s4; rw [pACB] at s5
  obtain ⟨Tv, hTv⟩ : ∃ T : Fin 6 → Pt × Pt × Pt,
      T = ![(M1, G, A), (M1, G, B), (M2, G, B), (M2, G, C), (M3, G, C), (M3, G, A)] := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 6 → Set Pt,
      R = ![{q | F A B q < 0 ∧ F B C q < 0 ∧ F A C q < 0},
        {q | 0 < F A B q ∧ F B C q < 0 ∧ F A C q < 0},
        {q | 0 < F A B q ∧ F B C q < 0 ∧ 0 < F A C q},
        {q | 0 < F A B q ∧ 0 < F B C q ∧ 0 < F A C q},
        {q | F A B q < 0 ∧ 0 < F B C q ∧ 0 < F A C q},
        {q | F A B q < 0 ∧ 0 < F B C q ∧ F A C q < 0}] := ⟨_, rfl⟩
  have hRin : ∀ k : Fin 6, ∀ q ∈ interior (tri (Tv k).1 (Tv k).2.1 (Tv k).2.2), q ∈ R k := by
    intro k q hq
    have sw1 := F_swap A B q
    have sw2 := F_swap B C q
    have sw3 := F_swap A C q
    subst hTv hR
    fin_cases k
    · obtain ⟨x1, x2, x3⟩ := n0 q hq
      show _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨x1, x2, x3⟩ := n1 q hq
      show _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨x1, x2, x3⟩ := n2 q hq
      show _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨x1, x2, x3⟩ := n3 q hq
      show _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨x1, x2, x3⟩ := n4 q hq
      show _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · obtain ⟨x1, x2, x3⟩ := n5 q hq
      show _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hRd : ∀ i j : Fin 6, i ≠ j → ∀ q, q ∈ R i → q ∈ R j → False := by
    intro i j hij
    subst hR
    fin_cases i <;> fin_cases j <;> intro q h1 h2 <;>
      first
      | exact absurd rfl hij
      | (obtain ⟨x1, x2, x3⟩ := h1; obtain ⟨y1, y2, y3⟩ := h2; linarith)
  refine ⟨Tv, ?_, ?_, ?_, ?_⟩
  · intro i; subst hTv; fin_cases i
    exacts [a0, a1, a2, a3, a4, a5]
  · intro i; subst hTv; fin_cases i
    exacts [i0, i1, i2, i3, i4, i5]
  · intro i j hij
    rw [Set.disjoint_left]
    intro q hq1 hq2
    exact hRd i j hij q (hRin i q hq1) (hRin j q hq2)
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun k => ?_
      subst hTv
      fin_cases k
      exacts [s0, s1, s2, s3, s4, s5]
    · intro p hp
      obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := mem_tri.1 hp
      rw [Set.mem_iUnion]
      subst hTv
      rcases le_total b a with hab | hab <;> rcases le_total c b with hbc | hbc <;>
        rcases le_total c a with hac | hac <;>
        first
        | exact ⟨0, c0 a b c hc (by linarith) (by linarith) habc⟩
        | exact ⟨1, by
            rw [show a • A + b • B + c • C = b • B + a • A + c • C by abel]
            exact c1 b a c hc (by linarith) (by linarith) (by linarith)⟩
        | exact ⟨2, by
            rw [show a • A + b • B + c • C = b • B + c • C + a • A by abel]
            exact c2 b c a ha (by linarith) (by linarith) (by linarith)⟩
        | exact ⟨3, by
            rw [show a • A + b • B + c • C = c • C + b • B + a • A by abel]
            exact c3 c b a ha (by linarith) (by linarith) (by linarith)⟩
        | exact ⟨4, by
            rw [show a • A + b • B + c • C = c • C + a • A + b • B by abel]
            exact c4 c a b hb (by linarith) (by linarith) (by linarith)⟩
        | exact ⟨5, by
            rw [show a • A + b • B + c • C = a • A + c • C + b • B by abel]
            exact c5 a c b hb (by linarith) (by linarith) (by linarith)⟩

/-- **`plutarch-delphic-dialogues-number-passages-d33a`** (De def. or. 33, 428a). "… the triangles not being of
one kind: for the half-triangle underlies those [pyramid, octahedron, icosahedron] in common, but the isosceles is
proper to this one [the cube] alone, producing no convergence towards that one nor uniting blend." The changing of
the elements ("convergence", "blend") is Plato's physics (R9). Stated, every clause the "for" asserts (R10): every
equilateral triangle (the face of pyramid, octahedron, icosahedron) is composed of half-triangles; every square (the
cube's face) is composed of isosceles right triangles; no equilateral triangle is composed of isosceles right
triangles (the isosceles is the cube's "alone"); and no isosceles right triangle is similar to a half-triangle (the
two are "not of one kind"). -/
def c04 : Prop :=
  (∀ A B C : Pt, Equilateral A B C → ∃ n, TiledBy (tri A B C) n HalfEq) ∧
  (∀ A B C D : Pt, IsSq A B C D → ∃ n, TiledBy (convexHull ℝ {A, B, C, D}) n IsoRight) ∧
  (∀ A B C : Pt, Equilateral A B C → ¬ ∃ n, TiledBy (tri A B C) n IsoRight) ∧
  ∀ A B C P Q R : Pt, HalfTri A B C → IsoRight P Q R → ¬ SimilarTri ![A, B, C] ![P, Q, R]

/-- **`plutarch-delphic-dialogues-number-passages-d35`** (De def. or. 35, 429b). "Two is the first of the even
numbers and three of the odd, from which five is made, a number common to both by composition but odd in power."
Stated (numbers from 2): 2 is the least even number, 3 the least odd number, `5 = 2 + 3`, and 5 is odd. -/
def c06 : Prop :=
  IsLeast {n : ℕ | 2 ≤ n ∧ Even n} 2 ∧ IsLeast {n : ℕ | 2 ≤ n ∧ Odd n} 3 ∧ 5 = 2 + 3 ∧ Odd 5

theorem c06_true : c06 := by
  refine ⟨⟨⟨le_refl 2, even_two⟩, fun n hn => hn.1⟩, ⟨⟨by norm_num, by decide⟩, fun n hn => ?_⟩, rfl, by decide⟩
  obtain ⟨h2, k, hk⟩ := hn
  omega

/-- **`plutarch-delphic-dialogues-number-passages-d36a`** (De def. or. 36, 429d). "The others, multiplied by
others, come out into a number other than themselves; but five, if taken an even number of times, makes the perfect
ten, and if an odd number of times, gives itself back again." Stated (by the last digit, among the numbers below
ten): five times an even number ends in 0 (a number of tens), five times an odd number (a Greek number, so at least
three, as in c06) ends in 5, and every other
number from 2 to 9 has a multiple that does not end in itself. -/
def c07 : Prop :=
  (∀ m : ℕ, 0 < m → Even m → (5 * m) % 10 = 0) ∧ (∀ m : ℕ, 3 ≤ m → Odd m → (5 * m) % 10 = 5) ∧
    ∀ d : ℕ, 2 ≤ d → d ≤ 9 → d ≠ 5 → ∃ m : ℕ, 2 ≤ m ∧ (d * m) % 10 ≠ d

theorem c07_true : c07 := by
  refine ⟨fun m _ ⟨k, hk⟩ => by omega, fun m _ ⟨k, hk⟩ => by omega, fun d h1 h2 h3 => ⟨3, by norm_num, ?_⟩⟩
  interval_cases d <;> first | decide | exact absurd rfl h3

/-- **`plutarch-delphic-dialogues-number-passages-d36b`** (De def. or. 36, 429e). "Five is first composed of the
first two squares, the unit and four." Stated: 1 and 4 are the two least squares, `5 = 1 + 4`, and 5 is the least
number that is the sum of two different squares. -/
def c08 : Prop :=
  IsLeast {n : ℕ | 0 < n ∧ IsSquare n} 1 ∧ IsLeast {n : ℕ | 1 < n ∧ IsSquare n} 4 ∧ 5 = 1 + 4 ∧
    IsLeast {n : ℕ | ∃ a b : ℕ, 0 < a ∧ a < b ∧ n = a ^ 2 + b ^ 2} 5

theorem c08_true : c08 := by
  refine ⟨⟨⟨one_pos, ⟨1, rfl⟩⟩, fun n hn => hn.1⟩, ⟨⟨by norm_num, ⟨2, rfl⟩⟩, fun n ⟨h1, r, hr⟩ => ?_⟩, rfl,
    ⟨⟨1, 2, one_pos, by norm_num, by norm_num⟩, fun n ⟨a, b, ha, hab, hn⟩ => ?_⟩⟩
  · subst hr
    have : 2 ≤ r := by
      rcases Nat.lt_or_ge r 2 with h | h
      · interval_cases r <;> simp at h1
      · exact h
    nlinarith
  · subst hn; nlinarith

/-- **`plutarch-delphic-dialogues-number-passages-d36c`** (De def. or. 36, 429e). "Five is the first equal in
square to the two before it, and constitutes the most beautiful of right-angled triangles." "Most beautiful" is no
mathematics. Stated: `5² = 4² + 3²`; no number from 3 to 4 has this property with the two before it; and a triangle
whose sides are as 3, 4, 5 is right-angled, the right angle being opposite the side 5. -/
def c09 : Prop :=
  (5 : ℕ) ^ 2 = 4 ^ 2 + 3 ^ 2 ∧ (∀ n : ℕ, 3 ≤ n → n < 5 → n ^ 2 ≠ (n - 1) ^ 2 + (n - 2) ^ 2) ∧
    ∀ (A B C : Pt) (u : ℝ), 0 < u → dist C A = 3 * u → dist C B = 4 * u → dist A B = 5 * u → ∠ A C B = π / 2

theorem c09_true : c09 := by
  refine ⟨by norm_num, fun n h1 h2 => ?_, fun A B C u _ h1 h2 h3 => ?_⟩
  · interval_cases n <;> norm_num
  · apply (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).1
    rw [dist_comm A C, dist_comm B C, h1, h2, h3]; ring

/-- **`plutarch-table-talk-and-platonic-questions-mathematical-passages-qc8-2-2`** (Quaest. conv. VIII.2.4, 720A).
"For among the most geometrical theorems, or rather problems, is this: two figures being given, to apply a third
equal to the one and similar to the other." Stated (Elements VI.25; R6): for any two given rectilineal figures there
is a figure, its vertices constructible from the given vertices, similar to the first and equal in area to the
second. -/
def c11 : Prop :=
  ∀ (n m : ℕ) (P Q R : Fin n → Pt) (P' Q' R' : Fin m → Pt), 0 < n → 0 < m →
    (∀ i, AffineIndependent ℝ ![P i, Q i, R i]) →
    Pairwise (fun i j => Disjoint (interior (convexHull ℝ {P i, Q i, R i}))
      (interior (convexHull ℝ {P j, Q j, R j}))) →
    (∀ j, AffineIndependent ℝ ![P' j, Q' j, R' j]) →
    Pairwise (fun i j => Disjoint (interior (convexHull ℝ {P' i, Q' i, R' i}))
      (interior (convexHull ℝ {P' j, Q' j, R' j}))) →
    ∃ (k : ℝ) (f : Pt → Pt), 0 < k ∧ (∀ x y, dist (f x) (f y) = k * dist x y) ∧
      (∀ i, Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ Set.range P' ∪ Set.range Q' ∪
          Set.range R') (f (P i)) ∧
        Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ Set.range P' ∪ Set.range Q' ∪
          Set.range R') (f (Q i)) ∧
        Constructible (Set.range P ∪ Set.range Q ∪ Set.range R ∪ Set.range P' ∪ Set.range Q' ∪
          Set.range R') (f (R i))) ∧
      area (⋃ i, convexHull ℝ {f (P i), f (Q i), f (R i)}) = area (⋃ j, convexHull ℝ {P' j, Q' j, R' j})

/-- **`plutarch-table-talk-and-platonic-questions-mathematical-passages-qc8-2-3`** (Quaest. conv. VIII.2.4, 720A).
"… than that theorem which proved the hypotenuse equal in square to the sides about the right angle." Stated
(Elements I.47): in a triangle right-angled at `C`, `AB² = AC² + BC²`. -/
def c12 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2

theorem c12_true : c12 := by
  intro A B C _ h
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A C B).2 h
  rw [sq, sq, sq]; linarith

/-- **`plutarch-table-talk-and-platonic-questions-mathematical-passages-pq5-2`** (Plat. quaest. V.1, 1003D). "For
it has twenty solid angles, each of which three obtuse plane angles contain, for each is a right angle and a fifth
part; and it is fitted and joined together from twelve equiangular and equilateral pentagons." Stated: a regular
solid with twelve faces (a dodecahedron, by its name) has twenty vertices; three faces meet at each vertex; each
face is a pentagon (five vertices); the angle between two edges of a face at a vertex is `6/5` of a right angle
(so obtuse); and (R10) each equilateral, equiangular pentagon is composed of thirty "first scalene triangles", read by
the same text's use of the term (Plat. quaest. V.1, 1003B-C: the scalene triangle that builds pyramid, octahedron
and icosahedron, R12) as Timaeus' half-triangle. This last clause is false (no angle of `3π/5` is a sum of angles
`π/6`, `π/3`, `π/2`); no proof or refutation is given. -/
def c16 : Prop :=
  ∀ V : Finset E3, Regular V → {F | IsFlat (body V) F 2}.ncard = 12 →
    V.card = 20 ∧ (∀ v ∈ V, {F | IsFlat (body V) F 2 ∧ v ∈ F}.ncard = 3) ∧
    (∀ F, IsFlat (body V) F 2 → ((V : Set E3) ∩ F).ncard = 5) ∧
    (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ c → IsFlat (body V) (segment ℝ a b) 1 →
      IsFlat (body V) (segment ℝ b c) 1 → (∃ F, IsFlat (body V) F 2 ∧ a ∈ F ∧ b ∈ F ∧ c ∈ F) →
      ∠ a b c = 6 / 5 * (π / 2) ∧ π / 2 < ∠ a b c) ∧
  ∀ (c : Pt) (r θ : ℝ), 0 < r → TiledBy (convexHull ℝ (Set.range (pent c r θ))) 30 HalfEq

/-- **`plutarch-table-talk-and-platonic-questions-mathematical-passages-pq5-5`** (Plat. quaest. V.2, 1003F). "Least
of all [lines] is the straight." Stated: every line joining `A` to `B` is at least as long as the straight line
`AB`. -/
def c17 : Prop :=
  ∀ (A B : Pt) (γ : ℝ → Pt) (a b : ℝ), a ≤ b → ContinuousOn γ (Set.Icc a b) → γ a = A → γ b = B →
    edist A B ≤ eVariationOn γ (Set.Icc a b)

theorem c17_true : c17 := by
  intro A B γ a b hab _ ha hb
  subst ha hb
  exact eVariationOn.edist_le γ ⟨le_refl a, hab⟩ ⟨hab, le_refl b⟩

/-- **`plutarch-table-talk-and-platonic-questions-mathematical-passages-pq5-7`** (Plat. quaest. V.2, 1004A). "If
then the triangle is resolved into nothing circular, while the two diameters cut the circle into four triangles, ..."
The first clause has no one meaning (R9). Stated (R7, the words as written; the argument needs the pieces to be
rectilinear): two distinct diameters `AA'`, `BB'` cut the closed disc into the four triangles `cAB`, `cBA'`,
`cA'B'`, `cB'A`, i.e. the disc is their union. False: the four pieces are sectors, and a point of the disc near the
arc `AB` lies in none of the triangles. -/
def c19 : Prop :=
  ∀ (c A A' B B' : Pt) (r : ℝ), 0 < r → dist A c = r → dist B c = r → c = midpoint ℝ A A' →
    c = midpoint ℝ B B' → B ≠ A → B ≠ A' →
    Metric.closedBall c r = tri c A B ∪ tri c B A' ∪ tri c A' B' ∪ tri c B' A

theorem c19_false : ¬ c19 := by
  intro h
  have hL : ∀ X Y Z p : Pt, X 0 + X 1 ≤ 1 → Y 0 + Y 1 ≤ 1 → Z 0 + Z 1 ≤ 1 → p ∈ tri X Y Z →
      p 0 + p 1 ≤ 1 := by
    intro X Y Z p hX hY hZ hp
    obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := mem_tri.1 hp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hX ha, mul_le_mul_of_nonneg_left hY hb,
      mul_le_mul_of_nonneg_left hZ hc]
  set A : Pt := !₂[1, 0] with hA
  set B : Pt := !₂[0, 1] with hB
  set p : Pt := !₂[7/10, 7/10] with hp
  have hdA : dist A 0 = 1 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [hA, Fin.sum_univ_two]
  have hdB : dist B 0 = 1 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [hB, Fin.sum_univ_two]
  have hmA : (0 : Pt) = midpoint ℝ A (-A) := by simp [midpoint_eq_smul_add]
  have hmB : (0 : Pt) = midpoint ℝ B (-B) := by simp [midpoint_eq_smul_add]
  have hBA : B ≠ A := by
    intro e; have := congrArg (fun x : Pt => x 0) e; simp [hA, hB] at this
  have hBA' : B ≠ -A := by
    intro e; have := congrArg (fun x : Pt => x 0) e; simp [hA, hB] at this
  have hpin : p ∈ Metric.closedBall (0 : Pt) 1 := by
    have hn : ‖p‖ ^ 2 = 49 / 50 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [hp, Fin.sum_univ_two]; norm_num
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg p]
  rw [h 0 A (-A) B (-B) 1 one_pos hdA hdB hmA hmB hBA hBA'] at hpin
  have v0 : (0 : Pt) 0 + (0 : Pt) 1 ≤ 1 := by simp
  have vA : A 0 + A 1 ≤ 1 := by simp [hA]
  have vB : B 0 + B 1 ≤ 1 := by simp [hB]
  have vA' : (-A) 0 + (-A) 1 ≤ 1 := by simp [hA]
  have vB' : (-B) 0 + (-B) 1 ≤ 1 := by simp [hB]
  have hp1 : p 0 + p 1 = 7 / 5 := by simp [hp]; norm_num
  rcases hpin with ((h1 | h1) | h1) | h1
  · have := hL _ _ _ _ v0 vA vB h1; linarith
  · have := hL _ _ _ _ v0 vB vA' h1; linarith
  · have := hL _ _ _ _ v0 vA' vB' h1; linarith
  · have := hL _ _ _ _ v0 vB' vA h1; linarith

/-- **`plutarch-table-talk-and-platonic-questions-mathematical-passages-pq5-6`** (Plat. quaest. V.2, 1003F-1004A).
"And the unit is triangular: for every triangular number taken eight times and taking on a unit becomes square;
this happens to the unit too." Stated: `8 Tₙ + 1` is a square for every triangular number `Tₙ = n (n+1)/2`;
`8 · 1 + 1` is a square; and 1 is triangular. -/
def c18 : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 8 * (n * (n + 1) / 2) + 1 = m ^ 2) ∧ (∃ m : ℕ, 8 * 1 + 1 = m ^ 2) ∧
    ∃ n : ℕ, 1 ≤ n ∧ n * (n + 1) / 2 = 1

theorem c18_true : c18 := by
  refine ⟨fun n _ => ⟨2 * n + 1, ?_⟩, ⟨3, rfl⟩, ⟨1, le_refl 1, rfl⟩⟩
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have h2 : (k + k) / 2 = k := by omega
  have h3 : (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
  rw [hk, h2, h3, hk]; ring

/-- **`plutarch-table-talk-and-platonic-questions-mathematical-passages-np11-2`** (Non posse 11, 1094B).
"… whether about the hypotenuse, that it is equal in square to the sides containing the right angle, or a problem
about the area of the application." The second alternative names no definite problem. Stated (Elements I.47): in
a triangle right-angled at `C`, `AB² = AC² + BC²`. -/
def c21 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ A C B = π / 2 →
    dist A B ^ 2 = dist A C ^ 2 + dist B C ^ 2

theorem c21_true : c21 := c12_true

/-- **`plutarch-life-of-marcellus-archimedes-passages-17-7-tomb`** (Marc. 17.7). "… to set on his tomb the
cylinder enclosing the sphere within it, inscribing the ratio of the excess of the containing solid to the
contained." The ratio is not written out; the data determine it (R5), and "the ratio by which the containing solid
exceeds the contained" is read as containing : contained, Archimedes' result (Sphere and Cylinder I.34 cor., R8).
Stated: the right cylinder touching a sphere (radius `r`, height `2r`, any axis `u`) is to the ball as `3 : 2`, by
Lebesgue measure (R11). -/
def c23 : Prop :=
  ∀ (c u : E3) (r : ℝ), 0 < r → ‖u‖ = 1 →
    (MeasureTheory.volume {x : E3 | ‖(x - c) - (inner ℝ (x - c) u) • u‖ ≤ r ∧
        |inner ℝ (x - c) u| ≤ r}).toReal / (MeasureTheory.volume (Metric.closedBall c r)).toReal = 3 / 2

/-- **`marinus-of-tyre-geography-rhodes-ratio`** (Ptol. Geog. I.20.5). "He kept only the parallel through Rhodes in
proportion to the meridian, according to the ratio, very nearly epitetartic (5 : 4), on the sphere, of similar arcs
of the greatest circle to the parallel 36 degrees distant from the equator." Similar arcs of the great circle and of
the parallel at latitude `36°` are as `1 : cos 36°`. Stated, "very nearly epitetartic" read as: `5 : 4` is the
superparticular ratio `(n+1) : n` nearest to `1 : cos 36°`. -/
def c27 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |1 / Real.cos (36 * π / 180) - 5 / 4| ≤ |1 / Real.cos (36 * π / 180) - ((n : ℝ) + 1) / n|

theorem c27_true : c27 := by
  intro n hn
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo : 2.225 < Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < 2.25 := by nlinarith
  have hc : 1 / Real.cos (36 * π / 180) = Real.sqrt 5 - 1 := by
    rw [show 36 * π / 180 = π / 5 by ring, Real.cos_pi_div_five]
    field_simp
    nlinarith [h5]
  rw [hc]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_of_neg (by linarith)]
  rcases le_or_gt n 4 with h4 | h4
  · have h4' : (n:ℝ) ≤ 4 := by exact_mod_cast h4
    have : 5 / 4 ≤ ((n:ℝ) + 1) / n := by rw [le_div_iff₀ (by linarith)]; linarith
    rw [abs_of_nonpos (by linarith)]; linarith
  · have h4' : (5:ℝ) ≤ n := by exact_mod_cast h4
    have : ((n:ℝ) + 1) / n ≤ 6 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [abs_of_nonneg (by linarith)]; linarith

/-- **`marinus-of-tyre-geography-poles`** (Ptolemy, Geog. I.7.4, quoting Marinus). "For those going from the
equator to the summer tropic the north pole is always lifted above the horizon and the south pole comes to be
below the horizon; for those walking from the equator to the winter tropic the south pole is raised above the
horizon and the north comes below the horizon." Stated on the sphere: between the equator and the summer tropic
the north pole's altitude grows and the south pole's falls as one goes north, the north pole is above the horizon
and the south pole below; and the mirror statement between the equator and the winter tropic. -/
def c25 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π / 2 →
    (∀ φ₁ φ₂ l₁ l₂ : ℝ, 0 ≤ φ₁ → φ₁ < φ₂ → φ₂ ≤ ε →
      elev north (obs φ₁ l₁) < elev north (obs φ₂ l₂) ∧ elev south (obs φ₂ l₂) < elev south (obs φ₁ l₁)) ∧
    (∀ φ l : ℝ, 0 < φ → φ ≤ ε → 0 < elev north (obs φ l) ∧ elev south (obs φ l) < 0) ∧
    (∀ φ₁ φ₂ l₁ l₂ : ℝ, -ε ≤ φ₂ → φ₂ < φ₁ → φ₁ ≤ 0 →
      elev south (obs φ₁ l₁) < elev south (obs φ₂ l₂) ∧ elev north (obs φ₂ l₂) < elev north (obs φ₁ l₁)) ∧
    (∀ φ l : ℝ, -ε ≤ φ → φ < 0 → 0 < elev south (obs φ l) ∧ elev north (obs φ l) < 0)

theorem c25_true : c25 := by
  intro ε hε hε2
  refine ⟨fun φ₁ φ₂ l₁ l₂ h1 h2 h3 => ?_, fun φ l h1 h2 => ?_, fun φ₁ φ₂ l₁ l₂ h1 h2 h3 => ?_,
    fun φ l h1 h2 => ?_⟩
  · rw [elev_north _ _ (by linarith) (by linarith), elev_north _ _ (by linarith) (by linarith),
      elev_south _ _ (by linarith) (by linarith), elev_south _ _ (by linarith) (by linarith)]
    constructor <;> linarith
  · rw [elev_north _ _ (by linarith) (by linarith), elev_south _ _ (by linarith) (by linarith)]
    constructor <;> linarith
  · rw [elev_north _ _ (by linarith) (by linarith), elev_north _ _ (by linarith) (by linarith),
      elev_south _ _ (by linarith) (by linarith), elev_south _ _ (by linarith) (by linarith)]
    constructor <;> linarith
  · rw [elev_north _ _ (by linarith) (by linarith), elev_south _ _ (by linarith) (by linarith)]
    constructor <;> linarith

end OldestOpen.Listed.r3u38
