import Mathlib
import OldestOpen.Euclid.Basic

/-!
# Euclid, *Optics*, Props. 8, 10–32 (unit r3u04, half b)

Conventions (R15: the objects are defined from the *Optics*' own postulates).

* Postulates 1 and 3: visual rays are straight lines from the eye, and a thing is seen when a ray falls on it.
  `Hb.seen D K` is the set of points `X` of a body `K` reached by the straight line from the eye `D` before that
  line meets any other point of `K` (no point of the open segment from `D` to `X` lies in `K`).
* Postulate 4: apparent size is the visual angle (`∠`); Postulate 5: a thing seen by a higher ray appears higher.
  A ray from the eye `A` to `P` is higher the smaller its angle `Hb.tilt up A P` with the upward vertical `up`
  (a unit vector; a horizontal plane is a level set of `⟪·, up⟫`).
* Postulate 6 (right/left): a ray nearer the straight-ahead direction is less to the side.
* Space is `EuclideanSpace ℝ (Fin 3)`; figures lying in one plane (Props. 8, 12, 18–21, 28 alt.) are in the plane
  `Pt`. Props. 15–17 are in the vertical plane of the figure, with coordinates (horizontal position, height).
* "Less / more than a hemisphere (half)", "the part seen is less / equal" compare magnitudes of surface parts (R11):
  2-dimensional Hausdorff measure `μH[2]` of the curved surface seen (`Hb.SeenS`: the segment from the eye meets the
  body only at the point), an arc by `μH[1]`. "The whole hemisphere is seen" (Prop. 25) is containment of a closed
  hemisphere. With two eyes, what is seen is the union of what each eye sees.
* A cylinder or cone is the right solid with base disc centre `A`, radius `r`, axis direction `up`; for the
  cylinder and the cone the eye is in the plane of the base, as in Euclid's proofs (and the enunciation of 31).
* "Approaching" moves the eye along the straight line towards the centre (Euclid's figure for 24).
* The apparent size of a sphere, cylinder or cone is the angle between the tangent rays; we compare the half of
  it, the angle between a tangent ray and the line to the centre.
-/

namespace OldestOpen.Listed.r3u04

open EuclideanGeometry OldestOpen.Euclid MeasureTheory

namespace Hb

/-- Three-dimensional space. -/
abbrev Sp := EuclideanSpace ℝ (Fin 3)

/-- Postulates 1, 3: the points of the body `K` seen from the eye `D`. -/
def seen {V : Type*} [AddCommGroup V] [Module ℝ V] (D : V) (K : Set V) : Set V :=
  {X | X ∈ K ∧ ∀ t : ℝ, 0 < t → t < 1 → D + t • (X - D) ∉ K}

/-- Angle of the ray from `A` to `P` with the upward vertical `up` (smaller = higher ray). -/
noncomputable def tilt (up A P : Sp) : ℝ := InnerProductGeometry.angle (P - A) up

/-- Solid right cylinder: base disc centre `A`, radius `r`, axis `up` (unit), height `h`. -/
def cyl (up A : Sp) (r h : ℝ) : Set Sp :=
  {X | 0 ≤ inner ℝ (X - A) up ∧ inner ℝ (X - A) up ≤ h ∧
    ‖X - A - inner ℝ (X - A) up • up‖ ≤ r}

/-- Solid right cone: base disc centre `A`, radius `r`, axis `up` (unit), vertex `A + H • up`. -/
noncomputable def cone (up A : Sp) (r H : ℝ) : Set Sp :=
  {X | 0 ≤ inner ℝ (X - A) up ∧ inner ℝ (X - A) up ≤ H ∧
    ‖X - A - inner ℝ (X - A) up • up‖ ≤ r * (1 - inner ℝ (X - A) up / H)}

/-- Height at horizontal position `a` of the straight line from the eye `(e, y)` through `(c, g)`. -/
noncomputable def sightHeight (e y c g a : ℝ) : ℝ := g + (g - y) * (a - c) / (c - e)

lemma angle_lt_of {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y u : V}
    (h : inner ℝ x u / (‖x‖ * ‖u‖) < inner ℝ y u / (‖y‖ * ‖u‖)) :
    InnerProductGeometry.angle y u < InnerProductGeometry.angle x u := by
  unfold InnerProductGeometry.angle
  exact Real.arccos_lt_arccos (abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one x u)).1 h
    (abs_le.mp (abs_real_inner_div_norm_mul_norm_le_one y u)).2

lemma exists_s (a c W : ℝ) (hc : 0 ≤ c) (hW : 0 < W) (h : a < 0 ∨ 0 < c) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 2 * s * a + s ^ 2 * W ≤ c := by
  by_cases ha : a < 0
  · obtain ⟨s, hs⟩ : ∃ s, s = -a / (W - a) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
    have key : s * (W - a) = -a := by rw [hs, div_mul_cancel₀ _ (by linarith : W - a ≠ 0)]
    have hsW : s * W ≤ -a := by nlinarith
    refine ⟨s, hs0, hs1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hsW hs0.le]
  · push_neg at ha
    have hc' : 0 < c := h.resolve_left (not_lt.mpr ha)
    obtain ⟨s, hs⟩ : ∃ s, s = c / (c + 2 * a + W) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact div_pos hc' (by linarith)
    have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
    have key : s * (c + 2 * a + W) = c := by rw [hs, div_mul_cancel₀ _ (by linarith : c + 2 * a + W ≠ 0)]
    have hss : s ^ 2 ≤ s := by nlinarith
    refine ⟨s, hs0, hs1, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hss hW.le]

lemma seen_ball {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A D X : V) (r : ℝ)
    (hD : r < dist D A) :
    X ∈ seen D (Metric.closedBall A r) ↔ dist X A = r ∧ 0 ≤ inner ℝ (X - A) (D - X) := by
  have key : ∀ t : ℝ, D + t • (X - D) - A = (X - A) + (1 - t) • (D - X) := fun t => by module
  have nsq : ∀ s : ℝ, ‖(X - A) + s • (D - X)‖ ^ 2 =
      ‖X - A‖ ^ 2 + 2 * s * inner ℝ (X - A) (D - X) + s ^ 2 * ‖D - X‖ ^ 2 := fun s => by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simp only [seen, Set.mem_setOf_eq, Metric.mem_closedBall, dist_eq_norm]
  rw [dist_eq_norm] at hD
  have hW : ∀ X : V, ‖X - A‖ ≤ r → 0 < ‖D - X‖ := fun X hX => by
    have := norm_sub_le_norm_sub_add_norm_sub D X A
    linarith
  constructor
  · rintro ⟨hX, hseg⟩
    have hr : 0 ≤ r := le_trans (norm_nonneg _) hX
    by_contra hcon
    have hor : inner ℝ (X - A) (D - X) < 0 ∨ 0 < r ^ 2 - ‖X - A‖ ^ 2 := by
      by_cases h1 : inner ℝ (X - A) (D - X) < 0
      · exact Or.inl h1
      · right
        have hne : ‖X - A‖ ≠ r := fun h => hcon ⟨h, not_lt.mp h1⟩
        have hlt : ‖X - A‖ < r := lt_of_le_of_ne hX hne
        nlinarith [norm_nonneg (X - A)]
    have hc : 0 ≤ r ^ 2 - ‖X - A‖ ^ 2 := by nlinarith [norm_nonneg (X - A)]
    obtain ⟨s, hs0, hs1, hs⟩ := exists_s _ _ _ hc (pow_pos (hW X hX) 2) hor
    apply hseg (1 - s) (by linarith) (by linarith)
    rw [key, sub_sub_cancel]
    have := nsq s
    rw [← sq_le_sq₀ (norm_nonneg _) hr]
    linarith
  · rintro ⟨hX, hin⟩
    refine ⟨hX.le, fun t ht0 ht1 hle => ?_⟩
    rw [key] at hle
    have hw := hW X hX.le
    have h2 := nsq (1 - t)
    have h3 : ‖X - A‖ ^ 2 < ‖(X - A) + (1 - t) • (D - X)‖ ^ 2 := by
      rw [h2]
      have : 0 < (1 - t) ^ 2 * ‖D - X‖ ^ 2 := by
        have : 0 < 1 - t := by linarith
        positivity
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) hin]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [hX] at h3
    linarith

lemma seen_ball' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A D X : V) (r : ℝ)
    (hD : r < dist D A) :
    X ∈ seen D (Metric.closedBall A r) ↔ dist X A = r ∧ r ^ 2 ≤ inner ℝ (X - A) (D - A) := by
  rw [seen_ball A D X r hD]
  have e : inner ℝ (X - A) (D - X) = inner ℝ (X - A) (D - A) - ‖X - A‖ ^ 2 := by
    rw [show D - X = (D - A) - (X - A) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  rw [e, dist_eq_norm]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1] at h2; linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1]; linarith⟩

lemma dist_toward {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A B : V) {s : ℝ}
    (hs : 0 ≤ s) : dist (A + s • (B - A)) A = s * dist B A := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]

/-- Moving the eye towards the centre: what is seen of a ball from the nearer eye is seen from the farther. -/
lemma ball_approach {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A D Y : V) {r s : ℝ}
    (hr : 0 < r) (hD : r < dist D A) (hs : r / dist D A < s) (hs1 : s < 1) :
    r < dist (A + s • (D - A)) A ∧
    (Y ∈ seen (A + s • (D - A)) (Metric.closedBall A r) → Y ∈ seen D (Metric.closedBall A r)) := by
  have hd : 0 < dist D A := by linarith
  have hs0 : 0 < s := lt_trans (div_pos hr hd) hs
  have hD' : r < dist (A + s • (D - A)) A := by
    rw [dist_toward A D hs0.le]; rwa [div_lt_iff₀ hd] at hs
  refine ⟨hD', fun hY => ?_⟩
  obtain ⟨h1, h2⟩ := (seen_ball' A _ Y r hD').mp hY
  rw [add_sub_cancel_left, real_inner_smul_right] at h2
  refine (seen_ball' A D Y r hD).mpr ⟨h1, ?_⟩
  have : 0 < inner ℝ (Y - A) (D - A) := by
    by_contra hc; push_neg at hc; nlinarith [pow_pos hr 2]
  nlinarith

lemma exists_perp (u w : Sp) : ∃ v : Sp, ‖v‖ = 1 ∧ inner ℝ v u = 0 ∧ inner ℝ v w = 0 := by
  let K : Submodule ℝ Sp := Submodule.span ℝ (Set.range ![u, w])
  have h1 : Module.finrank ℝ K ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) ![u, w]
    rw [Fintype.card_fin] at this
    exact this
  have h2 := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h3
  have hz' : (z : Sp) ≠ 0 := fun h => hz (Subtype.ext h)
  have hmem := (Submodule.mem_orthogonal K (z : Sp)).mp z.2
  have hu := hmem u (Submodule.subset_span ⟨0, rfl⟩)
  have hw := hmem w (Submodule.subset_span ⟨1, rfl⟩)
  refine ⟨‖(z : Sp)‖⁻¹ • (z : Sp), ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz')]
  · rw [real_inner_smul_left, real_inner_comm, hu, mul_zero]
  · rw [real_inner_smul_left, real_inner_comm, hw, mul_zero]

/-- A point of contact of a tangent ray from `B`: on the sphere, with `⟪X - A, B - A⟫ = r²`, and at right angles
to a given `w` that is at right angles to `B - A`. -/
lemma cap_point (A B w : Sp) {r : ℝ} (hr : 0 < r) (hd : r < dist B A) (hw : inner ℝ (B - A) w = 0) :
    ∃ X : Sp, dist X A = r ∧ inner ℝ (X - A) (B - A) = r ^ 2 ∧ inner ℝ (X - A) w = 0 := by
  obtain ⟨v, hv1, hvu, hvw⟩ := exists_perp (B - A) w
  have hd' : dist B A = ‖B - A‖ := dist_eq_norm _ _
  have hn : 0 < ‖B - A‖ := by rw [← hd']; linarith
  set d := ‖B - A‖ with hddef
  set k := r ^ 2 / d ^ 2 with hk
  have hkd : k * d ^ 2 = r ^ 2 := by rw [hk]; field_simp
  have hρ : 0 ≤ r ^ 2 - k ^ 2 * d ^ 2 := by
    have : k ≤ 1 := by rw [hk, div_le_one (by positivity)]; nlinarith
    have hk0 : 0 ≤ k := by positivity
    nlinarith
  set ρ := Real.sqrt (r ^ 2 - k ^ 2 * d ^ 2)
  have hρ2 : ρ ^ 2 = r ^ 2 - k ^ 2 * d ^ 2 := Real.sq_sqrt hρ
  refine ⟨A + (k • (B - A) + ρ • v), ?_, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    have : ‖k • (B - A) + ρ • v‖ ^ 2 = r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm v (B - A), hvu, hv1, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs, ← hddef]
      nlinarith
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, this]
  · rw [add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvu,
      real_inner_self_eq_norm_sq, ← hddef]
    linarith
  · rw [add_sub_cancel_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvw, hw]
    ring

lemma tangent_angle_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A X D X' D' : V}
    {r : ℝ} (hr : 0 < r) (hX : dist X A = r) (hXr : ∠ A X D = Real.pi / 2) (hX' : dist X' A = r)
    (hX'r : ∠ A X' D' = Real.pi / 2) (hDD : dist D' A < dist D A) (hD' : r < dist D' A) :
    ∠ X D A < ∠ X' D' A := by
  have hAX : A ≠ X := by intro h; rw [h, dist_self] at hX; linarith
  have hAX' : A ≠ X' := by intro h; rw [h, dist_self] at hX'; linarith
  have s1 := sin_angle_of_angle_eq_pi_div_two hXr (Or.inl hAX)
  have s2 := sin_angle_of_angle_eq_pi_div_two hX'r (Or.inl hAX')
  have l1 := angle_le_pi_div_two_of_angle_eq_pi_div_two hXr
  by_contra hcon
  push_neg at hcon
  have := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [angle_nonneg X' D' A, Real.pi_pos]) l1 hcon
  rw [s1, s2, dist_comm A X, dist_comm A X', hX, hX', dist_comm A D, dist_comm A D'] at this
  have : r / dist D A < r / dist D' A := div_lt_div_of_pos_left hr (by linarith) hDD
  linarith

/-- With the eye `D` in the plane of the base (`⟪D - A, up⟫ = 0`): the point of the line from the eye. -/
lemma decomp (up A D X : Sp) (t : ℝ) (hD0 : inner ℝ (D - A) up = 0) :
    inner ℝ (D + t • (X - D) - A) up = t * inner ℝ (X - A) up ∧
    D + t • (X - D) - A - inner ℝ (D + t • (X - D) - A) up • up =
      (1 - t) • (D - A) + t • (X - A - inner ℝ (X - A) up • up) := by
  have e : D + t • (X - D) - A = (1 - t) • (D - A) + t • (X - A) := by module
  have e1 : inner ℝ (D + t • (X - D) - A) up = t * inner ℝ (X - A) up := by
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, hD0]; ring
  refine ⟨e1, ?_⟩
  rw [e1, e]; module

/-- What is seen of a cone from an eye in the plane of its base lies on its surface, on generators whose foot is
on the arc seen. -/
lemma cone_nec {up A D X : Sp} {r H : ℝ} (hr0 : 0 < r) (hH : 0 < H) (hD0 : inner ℝ (D - A) up = 0)
    (hD : r < dist D A) (hX : X ∈ seen D (cone up A r H)) :
    ‖X - A - inner ℝ (X - A) up • up‖ = r * (1 - inner ℝ (X - A) up / H) ∧
    ‖X - A - inner ℝ (X - A) up • up‖ * r ≤ inner ℝ (X - A - inner ℝ (X - A) up • up) (D - A) := by
  obtain ⟨hXc, hseg⟩ := hX
  have hXc' := hXc
  simp only [cone, Set.mem_setOf_eq] at hXc'
  obtain ⟨hz0, hzH, hu'⟩ := hXc'
  have hd : r < ‖D - A‖ := by rw [← dist_eq_norm]; exact hD
  have memY : ∀ t : ℝ, 0 < t → t < 1 →
      ‖(1 - t) • (D - A) + t • (X - A - inner ℝ (X - A) up • up)‖ ≤
        r * (1 - t * inner ℝ (X - A) up / H) → D + t • (X - D) ∈ cone up A r H := by
    intro t ht0 ht1 hle
    obtain ⟨e1, e2⟩ := decomp up A D X t hD0
    simp only [cone, Set.mem_setOf_eq]
    rw [e2, e1]
    exact ⟨mul_nonneg ht0.le hz0, by nlinarith, hle⟩
  set u := X - A - inner ℝ (X - A) up • up with hudef
  set z := inner ℝ (X - A) up with hz
  have hr : 0 ≤ r := hr0.le
  constructor
  · by_contra hne
    have hlt : ‖u‖ < r * (1 - z / H) := lt_of_le_of_ne hu' hne
    obtain ⟨g, hg⟩ : ∃ g, g = r * (1 - z / H) - ‖u‖ := ⟨_, rfl⟩
    have hg0 : 0 < g := by rw [hg]; linarith
    have hn0 : 0 < ‖D - A‖ := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = g / (g + ‖D - A‖) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact div_pos hg0 (by linarith)
    have hs1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
    have key : s * (g + ‖D - A‖) = g := by
      rw [hs, div_mul_cancel₀ _ (by linarith : g + ‖D - A‖ ≠ 0)]
    apply hseg (1 - s) (by linarith) (by linarith)
    apply memY (1 - s) (by linarith) (by linarith)
    rw [sub_sub_cancel]
    have tri := norm_add_le (s • (D - A)) ((1 - s) • u)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0,
      abs_of_pos (by linarith : (0:ℝ) < 1 - s)] at tri
    have h2 : r * (1 - z / H) ≤ r * (1 - (1 - s) * z / H) := by
      have : (1 - s) * z / H ≤ z / H := by
        apply div_le_div_of_nonneg_right _ hH.le; nlinarith
      nlinarith
    nlinarith [mul_nonneg hs0.le (norm_nonneg u)]
  · by_contra hneg
    push_neg at hneg
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖u‖ * r - inner ℝ u (D - A) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hn0 : 0 < ‖D - A‖ := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = δ / (δ + ‖D - A‖ ^ 2) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact div_pos hδ0 (by positivity)
    have hs1 : s < 1 := by
      rw [hs, div_lt_one (by positivity)]; nlinarith [pow_pos hn0 2]
    have key : s * (δ + ‖D - A‖ ^ 2) = δ := by
      rw [hs, div_mul_cancel₀ _ (by positivity : δ + ‖D - A‖ ^ 2 ≠ 0)]
    apply hseg (1 - s) (by linarith) (by linarith)
    apply memY (1 - s) (by linarith) (by linarith)
    rw [sub_sub_cancel]
    have hR : s * r + (1 - s) * ‖u‖ ≤ r * (1 - (1 - s) * z / H) := by
      have h1 : r * (z / H) ≤ r - ‖u‖ := by nlinarith
      have : r * (1 - (1 - s) * z / H) = r - (1 - s) * (r * (z / H)) := by ring
      rw [this]; nlinarith
    have hR0 : 0 ≤ s * r + (1 - s) * ‖u‖ := by
      have : 0 < 1 - s := by linarith
      positivity
    have e : s ^ 2 * ‖D - A‖ ^ 2 = s * (1 - s) * δ := by linear_combination s * key
    have hsq : ‖s • (D - A) + (1 - s) • u‖ ^ 2 ≤ (s * r + (1 - s) * ‖u‖) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0, abs_of_pos (by linarith : (0:ℝ) < 1 - s),
        real_inner_comm u (D - A)]
      have hpos : 0 < s * (1 - s) * δ := by
        have : 0 < 1 - s := by linarith
        positivity
      rw [hδ] at e hpos
      nlinarith [sq_nonneg (s * r)]
    exact le_trans ((sq_le_sq₀ (norm_nonneg _) hR0).mp hsq) hR

lemma cone_suff {up A D X : Sp} {r H : ℝ} (hr : 0 < r) (hD0 : inner ℝ (D - A) up = 0)
    (hD : r < dist D A) (hXc : X ∈ cone up A r H)
    (h1 : ‖X - A - inner ℝ (X - A) up • up‖ = r * (1 - inner ℝ (X - A) up / H))
    (h2 : ‖X - A - inner ℝ (X - A) up • up‖ * r ≤
      inner ℝ (X - A - inner ℝ (X - A) up • up) (D - A)) (hH : 0 < H) :
    X ∈ seen D (cone up A r H) := by
  refine ⟨hXc, fun t ht0 ht1 hin => ?_⟩
  obtain ⟨e1, e2⟩ := decomp up A D X t hD0
  simp only [cone, Set.mem_setOf_eq] at hin
  rw [e2, e1] at hin
  obtain ⟨-, -, hle⟩ := hin
  have hd : r < ‖D - A‖ := by rw [← dist_eq_norm]; exact hD
  set u := X - A - inner ℝ (X - A) up • up
  set z := inner ℝ (X - A) up
  have hR : r * (1 - t * z / H) = (1 - t) * r + t * ‖u‖ := by
    rw [h1]; field_simp; ring
  rw [hR] at hle
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < 1 - t), abs_of_pos ht0,
    real_inner_comm u (D - A)] at hsq
  have hpos : 0 < (1 - t) ^ 2 * (‖D - A‖ ^ 2 - r ^ 2) := by
    have : 0 < 1 - t := by linarith
    have : 0 < ‖D - A‖ ^ 2 - r ^ 2 := by nlinarith
    positivity
  nlinarith [mul_nonneg (mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 - t)) (sub_nonneg.mpr h2)]

lemma cyl_seen {up A D X : Sp} {r h : ℝ} (hD0 : inner ℝ (D - A) up = 0) :
    X ∈ seen D (cyl up A r h) ↔ X ∈ cyl up A r h ∧
      A + (X - A - inner ℝ (X - A) up • up) ∈ seen D (Metric.closedBall A r) := by
  have hY : ∀ t : ℝ, D + t • (A + (X - A - inner ℝ (X - A) up • up) - D) - A =
      (1 - t) • (D - A) + t • (X - A - inner ℝ (X - A) up • up) := fun t => by module
  have hmem : ∀ t : ℝ, 0 < t → t < 1 → X ∈ cyl up A r h →
      (D + t • (X - D) ∈ cyl up A r h ↔
        D + t • (A + (X - A - inner ℝ (X - A) up • up) - D) ∈ Metric.closedBall A r) := by
    intro t ht0 ht1 hX
    obtain ⟨e1, e2⟩ := decomp up A D X t hD0
    simp only [cyl, Set.mem_setOf_eq, Metric.mem_closedBall, dist_eq_norm] at hX ⊢
    rw [e2, e1, hY]
    constructor
    · rintro ⟨_, _, h3⟩; exact h3
    · intro h3
      exact ⟨mul_nonneg ht0.le hX.1, by nlinarith [hX.1, hX.2.1], h3⟩
  constructor
  · rintro ⟨hX, hseg⟩
    refine ⟨hX, ⟨?_, fun t ht0 ht1 hin => hseg t ht0 ht1 ((hmem t ht0 ht1 hX).mpr hin)⟩⟩
    simp only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hX.2.2
  · rintro ⟨hX, -, hseg⟩
    exact ⟨hX, fun t ht0 ht1 hin => hseg t ht0 ht1 ((hmem t ht0 ht1 hX).mp hin)⟩

/-- For the refutations of Props. 25, 26: a point of the sphere, in any given closed hemisphere, seen by neither
eye. -/
lemma hemi_unseen (P Q n e : Sp) (he : ‖e‖ = 1) (hPe : inner ℝ e P = 0) (hQe : inner ℝ e Q = 0)
    (hP : 1 < dist P 0) (hQ : 1 < dist Q 0) :
    ∃ X : Sp, dist X 0 = 1 ∧ 0 ≤ inner ℝ (X - 0) n ∧
      X ∉ seen P (Metric.closedBall 0 1) ∪ seen Q (Metric.closedBall 0 1) := by
  have key : ∀ X : Sp, (inner ℝ X P = 0) → (inner ℝ X Q = 0) →
      X ∉ seen P (Metric.closedBall 0 1) ∪ seen Q (Metric.closedBall 0 1) := by
    rintro X h1 h2 (hX | hX)
    · have := ((seen_ball' 0 P X 1 hP).mp hX).2
      rw [sub_zero, sub_zero, h1] at this; norm_num at this
    · have := ((seen_ball' 0 Q X 1 hQ).mp hX).2
      rw [sub_zero, sub_zero, h2] at this; norm_num at this
  rcases le_total 0 (inner ℝ e n) with h | h
  · exact ⟨e, by rw [dist_zero_right, he], by rwa [sub_zero], key e hPe hQe⟩
  · refine ⟨-e, by rw [dist_zero_right, norm_neg, he], by rw [sub_zero, inner_neg_left]; linarith,
      key (-e) (by rw [inner_neg_left, hPe, neg_zero]) (by rw [inner_neg_left, hQe, neg_zero])⟩

end Hb

/-! ## The records -/

/-- euclid-optics-8 (Prop. 8): "Equal and parallel magnitudes standing at unequal distances from the eye are not
seen in proportion to their distances." Figure: `AB`, `CD` (= ΑΒ, ΓΔ) at right angles to the line `EDB` from the
eye `E`; it is not the case that, as `CD` appears to `AB` (visual angles), so `BE` to `ED`. -/
def c26 : Prop :=
  ∀ (E A B C D : Pt), Sbtw ℝ E D B → ∠ A B E = Real.pi / 2 → ∠ C D E = Real.pi / 2 → A ≠ B →
    dist A B = dist C D → ∠ C E D / ∠ A E B ≠ dist B E / dist E D

lemma Hb.arctan_concave : StrictConcaveOn ℝ (Set.Ici 0) Real.arctan := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
  rw [interior_Ici, Real.deriv_arctan]
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

theorem c26_true : c26 := by
  intro E A B C D hS hA hC hAB hEq
  have hDE : D ≠ E := hS.2.1
  have hsum := hS.1.dist_add_dist
  have hDB : 0 < dist D B := dist_pos.mpr hS.2.2
  have hx : 0 < dist E D := dist_pos.mpr hDE.symm
  have hy : dist E D < dist E B := by linarith
  have hBE : B ≠ E := by intro h; rw [h, dist_self] at hy; linarith
  have a1 := angle_eq_arctan_of_angle_eq_pi_div_two hC hDE.symm
  have a2 := angle_eq_arctan_of_angle_eq_pi_div_two hA hBE.symm
  rw [angle_comm C E D, a1, angle_comm A E B, a2, dist_comm B E, ← hEq]
  have hh : 0 < dist A B := dist_pos.mpr hAB
  set h := dist A B
  set x := dist E D
  set y := dist E B
  have hy0 : 0 < y := by linarith
  have hab : h / y < h / x := div_lt_div_of_pos_left hh hx hy
  have hb0 : 0 < h / y := div_pos hh hy0
  have sec := Hb.arctan_concave.secant_strict_mono (a := 0) (x := h / y) (y := h / x)
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb0.le) (Set.mem_Ici.mpr (by linarith)) hb0.ne' (by linarith) hab
  simp only [Real.arctan_zero, sub_zero] at sec
  have hat : 0 < Real.arctan (h / y) := Real.arctan_pos.mpr hb0
  have ha0 : 0 < h / x := by linarith
  rw [div_lt_div_iff₀ ha0 hb0] at sec
  apply ne_of_lt
  have : y / x = (h / x) / (h / y) := by field_simp
  rw [this, div_lt_div_iff₀ hat hb0]
  linarith

/-- euclid-optics-10 (Prop. 10): "Of planes lying below the eye, the farther parts appear higher." For a horizontal
plane at depth `h` below the eye `A`, a farther point `Q` of it is seen by a higher ray than a nearer point `P`. -/
def c27 : Prop :=
  ∀ (up A P Q : Hb.Sp) (h : ℝ), ‖up‖ = 1 → 0 < h → inner ℝ (P - A) up = -h →
    inner ℝ (Q - A) up = -h → dist A P < dist A Q → Hb.tilt up A Q < Hb.tilt up A P

theorem c27_true : c27 := by
  intro up A P Q h hu hh hP hQ hd
  unfold Hb.tilt
  apply Hb.angle_lt_of
  rw [hP, hQ, hu, mul_one, mul_one]
  have hp : h ≤ ‖P - A‖ := by
    have := abs_real_inner_le_norm (P - A) up
    rw [hP, hu, mul_one, abs_neg, abs_of_pos hh] at this; exact this
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at hd
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hh (by linarith) hd

/-- euclid-optics-11 (Prop. 11): "Of planes lying above the eye, the farther parts appear lower." -/
def c28 : Prop :=
  ∀ (up A P Q : Hb.Sp) (h : ℝ), ‖up‖ = 1 → 0 < h → inner ℝ (P - A) up = h →
    inner ℝ (Q - A) up = h → dist A P < dist A Q → Hb.tilt up A P < Hb.tilt up A Q

theorem c28_true : c28 := by
  intro up A P Q h hu hh hP hQ hd
  unfold Hb.tilt
  apply Hb.angle_lt_of
  rw [hP, hQ, hu, mul_one, mul_one]
  have hp : h ≤ ‖P - A‖ := by
    have := abs_real_inner_le_norm (P - A) up
    rw [hP, hu, mul_one, abs_of_pos hh] at this; exact this
  rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm] at hd
  exact div_lt_div_of_pos_left hh (by linarith) hd

/-- euclid-optics-12 (Prop. 12): "Of things having length forward, those on the right seem to be drawn toward the
left, those on the left toward the right." A line on one side of the eye `E`, running in the forward direction
`f`: its farther points are seen by rays nearer the forward direction. -/
def c29 : Prop :=
  ∀ (E f n : Pt) (t₁ t₂ : ℝ), f ≠ 0 → n ≠ 0 → inner ℝ n f = 0 → 0 < t₁ → t₁ < t₂ →
    InnerProductGeometry.angle (E + n + t₂ • f - E) f < InnerProductGeometry.angle (E + n + t₁ • f - E) f

theorem c29_true : c29 := by
  intro E f n t₁ t₂ hf hn hnf h1 h12
  have e : ∀ t : ℝ, E + n + t • f - E = n + t • f := fun t => by abel
  rw [e, e]
  apply Hb.angle_lt_of
  have hF : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hN : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have ip : ∀ t : ℝ, inner ℝ (n + t • f) f = t * ‖f‖ ^ 2 := fun t => by
    rw [inner_add_left, real_inner_smul_left, hnf, real_inner_self_eq_norm_sq]; ring
  have nsq : ∀ t : ℝ, ‖n + t • f‖ ^ 2 = ‖n‖ ^ 2 + t ^ 2 * ‖f‖ ^ 2 := fun t => by
    rw [norm_add_sq_real, real_inner_smul_right, hnf, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have pos : ∀ t : ℝ, 0 < ‖n + t • f‖ := fun t => by
    have h := nsq t
    have : 0 < ‖n + t • f‖ ^ 2 := by rw [h]; exact add_pos_of_pos_of_nonneg (pow_pos hN 2) (by positivity)
    rcases (norm_nonneg (n + t • f)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at this; norm_num at this
  rw [ip, ip, div_lt_div_iff₀ (mul_pos (pos _) hF) (mul_pos (pos _) hF)]
  have key : t₁ * ‖n + t₂ • f‖ < t₂ * ‖n + t₁ • f‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (mul_pos (by linarith) (pos t₁)).le
    rw [mul_pow, mul_pow, nsq, nsq]
    have hsq : t₁ ^ 2 < t₂ ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hsq (pow_pos hN 2)]
  have l : t₁ * ‖f‖ ^ 2 * (‖n + t₂ • f‖ * ‖f‖) = (t₁ * ‖n + t₂ • f‖) * ‖f‖ ^ 3 := by ring
  have r : t₂ * ‖f‖ ^ 2 * (‖n + t₁ • f‖ * ‖f‖) = (t₂ * ‖n + t₁ • f‖) * ‖f‖ ^ 3 := by ring
  rw [l, r]
  exact mul_lt_mul_of_pos_right key (pow_pos hF 3)

/-- euclid-optics-13 (Prop. 13): "Of equal magnitudes lying under the same eye, the farther appear higher."
Equal upright magnitudes `Bᵢ`–`Bᵢ + ℓ • up` standing on one horizontal plane, their tops below the eye `H`:
the top of the farther is seen by a higher ray. -/
def c30 : Prop :=
  ∀ (up H B₁ B₂ : Hb.Sp) (ℓ : ℝ), ‖up‖ = 1 → 0 < ℓ → inner ℝ (B₂ - B₁) up = 0 →
    inner ℝ (B₁ + ℓ • up - H) up < 0 → dist H (B₁ + ℓ • up) < dist H (B₂ + ℓ • up) →
    Hb.tilt up H (B₂ + ℓ • up) < Hb.tilt up H (B₁ + ℓ • up)

theorem c30_true : c30 := by
  intro up H B₁ B₂ ℓ hu _ hB hT hd
  have e : inner ℝ (B₂ + ℓ • up - H) up = inner ℝ (B₁ + ℓ • up - H) up := by
    rw [show B₂ + ℓ • up - H = (B₁ + ℓ • up - H) + (B₂ - B₁) by abel, inner_add_left, hB, add_zero]
  exact c27_true up H _ _ (-inner ℝ (B₁ + ℓ • up - H) up) hu (by linarith) (by ring) (by rw [e]; ring) hd

/-- euclid-optics-14 (Prop. 14): "Of equal magnitudes lying higher than the eye, the farther appear lower."
Equal upright magnitudes `Bᵢ`–`Bᵢ + ℓ • up` standing on one horizontal plane above the eye `H`: the lower end of
the farther is seen by a lower ray. -/
def c31 : Prop :=
  ∀ (up H B₁ B₂ : Hb.Sp) (ℓ : ℝ), ‖up‖ = 1 → 0 < ℓ → inner ℝ (B₂ - B₁) up = 0 →
    0 < inner ℝ (B₁ - H) up → dist H B₁ < dist H B₂ → Hb.tilt up H B₁ < Hb.tilt up H B₂

theorem c31_true : c31 := by
  intro up H B₁ B₂ ℓ hu _ hB hT hd
  have e : inner ℝ (B₂ - H) up = inner ℝ (B₁ - H) up := by
    rw [show B₂ - H = (B₁ - H) + (B₂ - B₁) by abel, inner_add_left, hB, add_zero]
  exact c28_true up H _ _ _ hu hT rfl e hd

/-- euclid-optics-15 (Prop. 15): "Of magnitudes exceeding one another and lying under the same eye, as the eye
approaches the excess appears greater, as it recedes less." Vertical plane: the greater `AB` (bottom `bA`, top
`tA`, at horizontal position `a`) behind the smaller `CD` (at `c`, top `tC`); eye at `(e, y)` above both; the
excess is `tA` minus the height where the ray through the top of `CD` meets `AB`. The eye at `e₂` is nearer. -/
def c32 : Prop :=
  ∀ (a c bA tA bC tC y e₁ e₂ : ℝ), bA < tA → bC < tC → tC - bC < tA - bA → e₁ < e₂ → e₂ < c → c < a →
    tA < y → tC < y →
    bA ≤ Hb.sightHeight e₁ y c tC a → Hb.sightHeight e₁ y c tC a ≤ tA →
    bA ≤ Hb.sightHeight e₂ y c tC a → Hb.sightHeight e₂ y c tC a ≤ tA →
    tA - Hb.sightHeight e₁ y c tC a < tA - Hb.sightHeight e₂ y c tC a

theorem c32_true : c32 := by
  intro a c bA tA bC tC y e₁ e₂ _ _ _ h12 h2c hca _ hy _ _ _ _
  unfold Hb.sightHeight
  have : (tC - y) * (a - c) / (c - e₂) < (tC - y) * (a - c) / (c - e₁) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr hy) (sub_pos.mpr hca)]
  linarith

/-- euclid-optics-16 (Prop. 16): "Of unequal magnitudes exceeding one another above the eye, as the eye approaches
the excess appears less, as it recedes greater." As `c32`, with both magnitudes above the eye. -/
def c33 : Prop :=
  ∀ (a c bA tA bC tC y e₁ e₂ : ℝ), bA < tA → bC < tC → tC - bC < tA - bA → e₁ < e₂ → e₂ < c → c < a →
    y < bA → y < bC →
    bA ≤ Hb.sightHeight e₁ y c tC a → Hb.sightHeight e₁ y c tC a ≤ tA →
    bA ≤ Hb.sightHeight e₂ y c tC a → Hb.sightHeight e₂ y c tC a ≤ tA →
    tA - Hb.sightHeight e₂ y c tC a < tA - Hb.sightHeight e₁ y c tC a

theorem c33_true : c33 := by
  intro a c bA tA bC tC y e₁ e₂ _ hC _ h12 h2c hca _ hy _ _ _ _
  unfold Hb.sightHeight
  have : (tC - y) * (a - c) / (c - e₁) < (tC - y) * (a - c) / (c - e₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (by linarith : (0:ℝ) < tC - y) (sub_pos.mpr hca)]
  linarith

/-- euclid-optics-17 (Prop. 17): "Of magnitudes exceeding one another, when the eye approaches and recedes in a
straight line with the smaller magnitude, the excess will always seem to exceed the smaller by the same amount."
The eye `(e, y)` on the line through the top `(c, tC)` of the smaller and the point `(a, z₀)` of the greater: the
apparent excess is always `tA - z₀`. -/
def c34 : Prop :=
  ∀ (a c bA tA bC tC z₀ e y : ℝ), bA < tA → bC < tC → tC - bC < tA - bA → bA ≤ z₀ → z₀ < tA → c < a →
    e < c → y = tC + (tC - z₀) * (c - e) / (a - c) → tA - Hb.sightHeight e y c tC a = tA - z₀

theorem c34_true : c34 := by
  intro a c bA tA bC tC z₀ e y _ _ _ _ _ hca hec hy
  unfold Hb.sightHeight
  subst hy
  have h1 : a - c ≠ 0 := by linarith
  have h2 : c - e ≠ 0 := by linarith
  field_simp
  ring

/-- euclid-optics-18 (Prop. 18): "To know how great a given height is, when the sun is shining." The height `AB`,
its shadow `BΔ`, the sun's ray `AΔ`; an upright `EZ` reaching the ray at `Z`: as `ΔE` to `EZ`, so `ΔB` to `BA`. -/
def c35 : Prop :=
  ∀ (A B Δ E Z : Pt), A ≠ B → Sbtw ℝ Δ E B → Sbtw ℝ Δ Z A → ∠ A B Δ = Real.pi / 2 →
    ∠ Z E Δ = Real.pi / 2 → dist Δ E / dist Z E = dist Δ B / dist B A

theorem c35_true : c35 := by
  intro A B Δ E Z _ hE hZ h1 h2
  have t1 := tan_angle_of_angle_eq_pi_div_two h1
  have t2 := tan_angle_of_angle_eq_pi_div_two h2
  have ang : ∠ E Δ Z = ∠ B Δ A := by
    rw [hE.angle_eq_left Z, hZ.angle_eq_right B]
  rw [ang, t1] at t2
  rw [dist_comm B A]
  have := congrArg (·⁻¹) t2
  simpa [inv_div] using this.symm

/-- euclid-optics-19 (Prop. 19): "To know how great a given height is, when there is no sun." The height `AB`, the
eye `Γ` with `ΓΘ` at right angles to the ground, a mirror at `H` on the ground between `B` and `Θ`, the ray
reflected at equal angles: as `ΓΘ` to `ΘH`, so `AB` to `BH`. -/
def c36 : Prop :=
  ∀ (A B Γ H Θ : Pt), A ≠ B → Γ ≠ Θ → Sbtw ℝ B H Θ → ∠ A B H = Real.pi / 2 → ∠ Γ Θ H = Real.pi / 2 →
    ∠ Γ H Θ = ∠ A H B → dist Γ Θ / dist Θ H = dist A B / dist B H

theorem c36_true : c36 := by
  intro A B Γ H Θ _ _ _ h1 h2 h3
  have t1 := tan_angle_of_angle_eq_pi_div_two h1
  have t2 := tan_angle_of_angle_eq_pi_div_two h2
  rw [angle_comm, h3, angle_comm, t1] at t2
  rw [dist_comm Θ H, dist_comm B H]
  exact t2.symm

/-- euclid-optics-20 (Prop. 20): "To know how great a given depth is." The depth `AΔ`, the eye `E`, the sight-line
`EΔ` meeting the plane at `B`, `BZ` produced in line with `AB`, `EZ` at right angles to it: as `EZ` to `ZB`, so
`ΔA` to `AB`. -/
def c37 : Prop :=
  ∀ (A Δ E B Z : Pt), A ≠ Δ → E ≠ Z → Sbtw ℝ E B Δ → Sbtw ℝ A B Z → ∠ E Z B = Real.pi / 2 →
    ∠ Δ A B = Real.pi / 2 → dist E Z / dist Z B = dist Δ A / dist A B

theorem c37_true : c37 := by
  intro A Δ E B Z _ _ hEB hAB h1 h2
  have t1 := tan_angle_of_angle_eq_pi_div_two h1
  have t2 := tan_angle_of_angle_eq_pi_div_two h2
  have p1 : ∠ Z B A = Real.pi := by rw [angle_comm]; exact hAB.angle₁₂₃_eq_pi
  have p2 : ∠ E B Δ = Real.pi := hEB.angle₁₂₃_eq_pi
  have ang := angle_eq_angle_of_angle_eq_pi_of_angle_eq_pi p1 p2
  rw [ang, t2] at t1
  rw [dist_comm Z B, dist_comm A B]
  exact t1.symm

/-- euclid-optics-21 (Prop. 21): "To know how great a given length is. Let `AB` be the given length, `Γ` the eye
... take a point `Δ` on the ray near the eye and draw through `Δ` the parallel `ΔE` to `AB`: as `ΓΔ` to `ΔE`, so
[`ΓA`] to `AB`." (The manuscripts lose the letters of `ΓA`.) -/
def c38 : Prop :=
  ∀ (A B Γ Δ E : Pt) (k : ℝ), ¬ Collinear ℝ {Γ, A, B} → Sbtw ℝ Γ Δ A → Wbtw ℝ Γ E B →
    E - Δ = k • (B - A) → dist Γ Δ / dist Δ E = dist Γ A / dist A B

theorem c38_true : c38 := by
  intro A B Γ Δ E k hnc hΔ hE hpar
  obtain ⟨⟨s, ⟨hs0, _⟩, hsΔ⟩, hΔΓ, _⟩ := hΔ
  obtain ⟨t, _, htE⟩ := hE
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hsΔ htE
  have hBΓ : B ≠ Γ := by
    intro h; apply hnc; rw [h]; simp [collinear_pair]
  have lin : (t - k) • (B - Γ) = (s - k) • (A - Γ) := by
    have : E - Δ = t • (B - Γ) - s • (A - Γ) := by rw [← hsΔ, ← htE]; abel
    rw [this] at hpar
    have h2 : k • (B - A) = k • (B - Γ) - k • (A - Γ) := by module
    rw [h2] at hpar
    rw [sub_smul, sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mp hpar
  have hsk : s = k := by
    by_contra hsk
    apply hnc
    rw [collinear_iff_of_mem (p₀ := Γ) (by simp)]
    refine ⟨B - Γ, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨(t - k) / (s - k), ?_⟩
      have hsk' : s - k ≠ 0 := sub_ne_zero.mpr hsk
      rw [vadd_eq_add, div_eq_mul_inv, mul_comm, mul_smul, lin, smul_smul,
        inv_mul_cancel₀ hsk', one_smul]
      abel
    · exact ⟨1, by simp⟩
  subst hsk
  have hs : 0 < s := by
    rcases hs0.lt_or_eq with h | h
    · exact h
    · exfalso; apply hΔΓ; rw [← hsΔ, ← h]; simp
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev Δ E, hpar, ← hsΔ,
    show Γ - (s • (A - Γ) + Γ) = -(s • (A - Γ)) by abel, norm_neg, norm_smul, norm_smul,
    norm_sub_rev Γ A, norm_sub_rev A B]
  have hBA : 0 < ‖B - A‖ := by
    apply norm_pos_iff.mpr; intro h; apply hnc; rw [sub_eq_zero.mp h]; simp [collinear_pair]
  have hs' : ‖s‖ ≠ 0 := by rw [Real.norm_eq_abs, abs_of_pos hs]; exact hs.ne'
  rw [mul_div_mul_left _ _ hs']

/-! ### Surface comparisons (R11): parts of curved surfaces are compared by 2-dimensional Hausdorff measure,
arcs by 1-dimensional Hausdorff measure. -/

namespace Hb

/-- Points of `K` seen from `E`: the straight segment from `E` meets `K` only at the point. -/
private def SeenS {V : Type*} [AddCommGroup V] [Module ℝ V] (K : Set V) (E : V) : Set V :=
  {X | X ∈ K ∧ ∀ Y ∈ segment ℝ E X, Y ∈ K → Y = X}

/-- Points of the sphere (centre `O`, radius `r`) touched by the rays from `E`. -/
private def tangency (O E : Sp) (r : ℝ) : Set Sp := {X | dist X O = r ∧ inner ℝ (X - O) (E - X) = 0}

/-- Two eyes `O + v ± s b` (as in the proof of Prop. 25). -/
private def EyePair (v b : Sp) : Prop := ‖b‖ = 1 ∧ v ≠ 0 ∧ inner ℝ v b = 0

/-- Curved surface of the right cylinder: base centre `P`, unit axis `a`, radius `r`, height `L`. -/
private def cylSurf (P a : Sp) (r L : ℝ) : Set Sp :=
  {X | 0 ≤ inner ℝ (X - P) a ∧ inner ℝ (X - P) a ≤ L ∧ ‖X - P - inner ℝ (X - P) a • a‖ = r}

/-- Curved surface of the right cone: base centre `P`, unit axis `a`, base radius `r`, apex `P + L • a`. -/
private noncomputable def coneSurf (P a : Sp) (r L : ℝ) : Set Sp :=
  {X | 0 ≤ inner ℝ (X - P) a ∧ inner ℝ (X - P) a ≤ L ∧
    ‖X - P - inner ℝ (X - P) a • a‖ = r * (1 - inner ℝ (X - P) a / L)}

/-- The two-eye results of Props. 25-27 for a body `K` with curved surface `S` and base circle (centre `P`,
axis `a`, radius `r`), the eyes in the base plane. -/
private def TwoEyeLaws (K S : Set Sp) (P a : Sp) (r : ℝ) : Prop :=
  ∀ (v b : Sp) (s : ℝ), EyePair v b → inner ℝ v a = 0 → inner ℝ b a = 0 → 0 < s →
    r < dist (P + v + s • b) P →
    (s = r → μH[2] ((SeenS K (P + v + s • b) ∪ SeenS K (P + v - s • b)) ∩ S) = μH[2] S / 2) ∧
    (r < s → μH[2] S / 2 < μH[2] ((SeenS K (P + v + s • b) ∪ SeenS K (P + v - s • b)) ∩ S)) ∧
    (s < r → μH[2] ((SeenS K (P + v + s • b) ∪ SeenS K (P + v - s • b)) ∩ S) < μH[2] S / 2)

end Hb

/-- euclid-optics-23 (Prop. 23): "When a sphere is seen in any way by one eye, less than a hemisphere always
appears, and the part of the sphere seen appears [bounded by] a circumference of a circle." -/
def c40 : Prop :=
  ∀ (O E : Hb.Sp) (r : ℝ), 0 < r → r < dist E O →
    μH[2] (Hb.SeenS (Metric.closedBall O r) E) < μH[2] (Metric.sphere O r) / 2 ∧
    ∃ (C : Hb.Sp) (ρ : ℝ), 0 < ρ ∧ Hb.tangency O E r = {X | dist X C = ρ ∧ inner ℝ (X - C) (E - O) = 0}

/-- euclid-optics-24 (Prop. 24): "As the eye approaches the sphere, the part seen will be less, but will seem to
be seen greater." For any nearer eye `E₁` the part seen has smaller surface measure, and the tangent rays make a
greater angle with the line to the centre. -/
def c41 : Prop :=
  ∀ (O E₁ E₂ : Hb.Sp) (r : ℝ), 0 < r → r < dist E₁ O → dist E₁ O < dist E₂ O →
    μH[2] (Hb.SeenS (Metric.closedBall O r) E₁) < μH[2] (Hb.SeenS (Metric.closedBall O r) E₂) ∧
    ∀ X₁ ∈ Hb.tangency O E₁ r, ∀ X₂ ∈ Hb.tangency O E₂ r, ∠ O E₂ X₂ < ∠ O E₁ X₁

/-- euclid-optics-25 (Prop. 25): "When a sphere is seen through two eyes, if the diameter of the sphere is equal
to the straight line by which the eyes stand apart, the whole hemisphere will be seen." -/
def c42 : Prop :=
  ∀ (A P Q : Hb.Sp) (r : ℝ), 0 < r → r < dist P A → r < dist Q A → dist P Q = 2 * r →
    ∃ n : Hb.Sp, n ≠ 0 ∧ {X | dist X A = r ∧ 0 ≤ inner ℝ (X - A) n} ⊆
      Hb.seen P (Metric.closedBall A r) ∪ Hb.seen Q (Metric.closedBall A r)

/-- euclid-optics-26 (Prop. 26): "If the distance between the eyes is greater than the diameter in the sphere,
more than the hemisphere of the sphere will be seen." -/
def c43 : Prop :=
  ∀ (O v b : Hb.Sp) (r s : ℝ), 0 < r → Hb.EyePair v b → r < s →
    μH[2] (Metric.sphere O r) / 2 <
      μH[2] (Hb.SeenS (Metric.closedBall O r) (O + v + s • b) ∪ Hb.SeenS (Metric.closedBall O r) (O + v - s • b))

namespace Hb

/-- The eyes `(±a, 1, 0)` and the unit point `(0, 0, 1)` for the refutations. -/
lemma refute_data (a : ℝ) :
    let e0 : Sp := EuclideanSpace.single 0 1
    let e1 : Sp := EuclideanSpace.single 1 1
    let e2 : Sp := EuclideanSpace.single 2 1
    ‖e2‖ = 1 ∧ inner ℝ e2 (a • e0 + e1) = 0 ∧ inner ℝ e2 ((-a) • e0 + e1) = 0 ∧
      dist (a • e0 + e1) 0 = Real.sqrt (a ^ 2 + 1) ∧ dist ((-a) • e0 + e1) 0 = Real.sqrt (a ^ 2 + 1) ∧
      dist (a • e0 + e1) ((-a) • e0 + e1) = 2 * |a| := by
  intro e0 e1 e2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [e2]
  · simp [e2, e0, e1, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
  · simp [e2, e0, e1, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_left]
  · rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [e0, e1, Fin.sum_univ_three]
  · rw [dist_zero_right, EuclideanSpace.norm_eq]; simp [e0, e1, Fin.sum_univ_three]
  · rw [dist_eq_norm, show a • e0 + e1 - ((-a) • e0 + e1) = (2 * a) • e0 by module, norm_smul]
    simp [e0]

end Hb

theorem c42_false : ¬ c42 := by
  intro h
  obtain ⟨he, hP0, hQ0, hP, hQ, hPQ⟩ := Hb.refute_data 1
  have hs : 1 < Real.sqrt (1 ^ 2 + 1) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨n, -, hsub⟩ := h 0 _ _ 1 one_pos (by rw [hP]; exact hs) (by rw [hQ]; exact hs)
    (by rw [hPQ]; norm_num)
  obtain ⟨X, hX1, hX2, hX3⟩ := Hb.hemi_unseen _ _ n _ he hP0 hQ0 (by rw [hP]; exact hs)
    (by rw [hQ]; exact hs)
  exact hX3 (hsub ⟨hX1, hX2⟩)

/-- euclid-optics-27 (Prop. 27): "If the distance between the eyes is less than the diameter in the sphere, less
than a hemisphere will be seen." -/
def c44 : Prop :=
  ∀ (O v b : Hb.Sp) (r s : ℝ), 0 < r → Hb.EyePair v b → 0 < s → s < r → r < dist (O + v + s • b) O →
    μH[2] (Hb.SeenS (Metric.closedBall O r) (O + v + s • b) ∪ Hb.SeenS (Metric.closedBall O r) (O + v - s • b)) <
      μH[2] (Metric.sphere O r) / 2

/-- euclid-optics-28 (Prop. 28): "When a cylinder is seen in any way by one eye, less than a half-cylinder will be
seen." The eye anywhere outside ("in any way"); the curved surface seen has less than half its measure; the
two-eye clause ("with two eyes the results for the sphere hold") with the eyes in the base plane. -/
def c45 : Prop :=
  ∀ (P a : Hb.Sp) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L →
    (∀ E, E ∉ Hb.cyl a P r L →
      μH[2] (Hb.SeenS (Hb.cyl a P r L) E ∩ Hb.cylSurf P a r L) < μH[2] (Hb.cylSurf P a r L) / 2) ∧
    Hb.TwoEyeLaws (Hb.cyl a P r L) (Hb.cylSurf P a r L) P a r

/-- euclid-optics-28, alternative proof: "Let there be a circle with centre `A`, and a point `Z` outside ...
`ZB`, `ZE` touch, since the angles at `B`, `E` are right. Since from a point rays have fallen on the circumference,
the part `BE` of the circle will be seen. And `ΓBEΔ` is a semicircle; `BE` is therefore less than a semicircle." -/
def c46 : Prop :=
  ∀ (A Z : Pt) (r : ℝ), 0 < r → r < dist Z A →
    (∀ B : Pt, dist B A = r → ∠ A B Z = Real.pi / 2 → ∀ c : ℝ, c ≠ 0 → r < dist (B + c • (Z - B)) A) ∧
    Hb.seen Z (Metric.closedBall A r) = {X | dist X A = r ∧ r ^ 2 ≤ inner ℝ (X - A) (Z - A)} ∧
    μH[1] (Hb.seen Z (Metric.closedBall A r)) < ENNReal.ofReal (Real.pi * r)

/-- euclid-optics-29 (Prop. 29): "When the eye is placed nearer the cylinder, the part of the cylinder enclosed by
the rays is less, but will seem to be seen greater." -/
def c47 : Prop :=
  ∀ (P a E₁ E₂ : Hb.Sp) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L → inner ℝ (E₁ - P) a = 0 →
    inner ℝ (E₂ - P) a = 0 → r < dist E₁ P → dist E₁ P < dist E₂ P →
    μH[2] (Hb.SeenS (Hb.cyl a P r L) E₁ ∩ Hb.cylSurf P a r L) <
      μH[2] (Hb.SeenS (Hb.cyl a P r L) E₂ ∩ Hb.cylSurf P a r L) ∧
    ∀ X₁ ∈ Hb.tangency P E₁ r, ∀ X₂ ∈ Hb.tangency P E₂ r, inner ℝ (X₁ - P) a = 0 → inner ℝ (X₂ - P) a = 0 →
      ∠ P E₂ X₂ < ∠ P E₁ X₁

/-- euclid-optics-30 (Prop. 30): "When a cone having a circle as base and its axis at right angles to it is seen
by one eye, less than a half-cone will be seen." (Eye in the plane of the base, as in the proof; the curved
surface seen has less than half its measure.) -/
def c48 : Prop :=
  ∀ (P a E : Hb.Sp) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L → inner ℝ (E - P) a = 0 → r < dist E P →
    μH[2] (Hb.SeenS (Hb.cone a P r L) E ∩ Hb.coneSurf P a r L) < μH[2] (Hb.coneSurf P a r L) / 2

/-- euclid-optics-31 (Prop. 31): "When the eye is placed nearer, in the same plane in which is the base of the
cone, the part enclosed by the visual rays will be less, but will seem to be seen greater." -/
def c49 : Prop :=
  ∀ (P a : Hb.Sp) (r L : ℝ), ‖a‖ = 1 → 0 < r → 0 < L →
    (∀ E₁ E₂ : Hb.Sp, inner ℝ (E₁ - P) a = 0 → inner ℝ (E₂ - P) a = 0 → r < dist E₁ P → dist E₁ P < dist E₂ P →
      μH[2] (Hb.SeenS (Hb.cone a P r L) E₁ ∩ Hb.coneSurf P a r L) <
          μH[2] (Hb.SeenS (Hb.cone a P r L) E₂ ∩ Hb.coneSurf P a r L) ∧
      ∀ X₁ ∈ Hb.tangency P E₁ r, ∀ X₂ ∈ Hb.tangency P E₂ r, inner ℝ (X₁ - P) a = 0 → inner ℝ (X₂ - P) a = 0 →
        ∠ P E₂ X₂ < ∠ P E₁ X₁) ∧
    Hb.TwoEyeLaws (Hb.cone a P r L) (Hb.coneSurf P a r L) P a r

/-- euclid-optics-32 (Prop. 32): "If rays fall from the eye on the base of the cone, and from the points of
contact of the touching rays straight lines are drawn through the surface of the cone to its vertex, and planes are
produced through these lines and the rays, and the eye is placed on their common section, the part of the cone
seen will always be seen equal, the eye being on a plane parallel to the underlying plane." The two tangent planes
meet in the line through the eye `D` (in the plane of the base) and the vertex; from any point of the ray from the
vertex through `D` the curved surface seen has the same measure as from `D`. -/
def c50 : Prop :=
  ∀ (P a D : Hb.Sp) (r L t : ℝ), ‖a‖ = 1 → 0 < r → 0 < L → inner ℝ (D - P) a = 0 → r < dist D P → 0 < t →
    μH[2] (Hb.SeenS (Hb.cone a P r L) (P + L • a + t • (D - (P + L • a))) ∩ Hb.coneSurf P a r L) =
      μH[2] (Hb.SeenS (Hb.cone a P r L) D ∩ Hb.coneSurf P a r L)

end OldestOpen.Listed.r3u04
