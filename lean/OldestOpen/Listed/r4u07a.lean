import Mathlib

/-!
# Unit r4u07, half a: Menelaus, *Sphaerica* I.13–I.31 (Halley's Latin edition, Oxford 1758)

Conventions and the definitions relied on (R15):
* The sphere is the unit sphere of `EuclideanSpace ℝ (Fin 3)`. An arc of a great circle between two points of the
  sphere is the minor arc, measured by the angle between the two vectors (`Ha.arc`); a semicircle is `π`, a
  quadrant `π / 2`.
* The spherical angle at `v` between the arcs `vp` and `vq` is the angle between the tangent vectors at `v` pointing
  along the great circles towards `p` and `q` (`Ha.sAngle`). A right angle is `π / 2`.
* A spherical triangle (`Ha.Triangle`) is three points of the sphere not on one great circle (linearly independent
  vectors); its sides are the minor arcs between the vertices, so each is less than a semicircle.
* `Ha.OnArc p q x`: `x` lies strictly inside the minor arc `pq` (`x = s • p + t • q`, `s, t > 0`).
* `Ha.IsMid p q m`: `m` is the point of the sphere bisecting the arc `pq`.
* `Ha.IsPole x p q`: `x` is a pole of the great circle through `p`, `q` (a quadrant from both).
* An arc "drawn from the vertex `B` to the third side `AΓ`" ends at a point `Δ` of the sphere with `OnArc A Γ Δ`; it
  "bisects the angle" when `sAngle B A Δ = sAngle B Δ Γ` and "bisects the side" when `arc A Δ = arc Δ Γ`.
-/

namespace OldestOpen.Listed.r4u07

open InnerProductGeometry Real
open scoped RealInnerProductSpace

namespace Ha

/-- Euclidean 3-space; the sphere is its unit sphere. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `p` lies on the unit sphere. -/
def OnSphere (p : E3) : Prop := ‖p‖ = 1

/-- The (minor) arc of a great circle between two points of the sphere, measured by the angle between them. -/
noncomputable def arc (p q : E3) : ℝ := angle p q

/-- The tangent vector at `v` pointing along the great circle towards `p`. -/
noncomputable def tangentToward (v p : E3) : E3 := p - ⟪v, p⟫ • v

/-- The spherical angle at `v` between the arcs `vp` and `vq`. -/
noncomputable def sAngle (v p q : E3) : ℝ := angle (tangentToward v p) (tangentToward v q)

/-- `x` lies strictly inside the minor great-circle arc from `p` to `q`. -/
def OnArc (p q x : E3) : Prop := ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x = s • p + t • q

/-- A spherical triangle: three points of the sphere not on one great circle. -/
def Triangle (a b c : E3) : Prop :=
  OnSphere a ∧ OnSphere b ∧ OnSphere c ∧
    ∀ r s t : ℝ, r • a + s • b + t • c = 0 → r = 0 ∧ s = 0 ∧ t = 0

/-- `m` is the point of the sphere bisecting the arc `pq`. -/
def IsMid (p q m : E3) : Prop := OnSphere m ∧ OnArc p q m ∧ arc p m = arc m q

/-- `x` is a pole of the great circle through `p` and `q`. -/
def IsPole (x p q : E3) : Prop := arc x p = π / 2 ∧ arc x q = π / 2

lemma mem_arc (p q : E3) : arc p q ∈ Set.Icc 0 π := ⟨angle_nonneg p q, angle_le_pi p q⟩

lemma lt_iff_cos {a b : ℝ} (ha : a ∈ Set.Icc 0 π) (hb : b ∈ Set.Icc 0 π) : a < b ↔ cos b < cos a :=
by
  constructor
  · intro h; exact Real.strictAntiOn_cos ha hb h
  · intro h
    by_contra h'
    push Not at h'
    rcases h'.lt_or_eq with h'' | h''
    · have := Real.strictAntiOn_cos hb ha h''; linarith
    · rw [h''] at h; linarith

lemma eq_iff_cos {a b : ℝ} (ha : a ∈ Set.Icc 0 π) (hb : b ∈ Set.Icc 0 π) : a = b ↔ cos a = cos b :=
  (Set.InjOn.eq_iff Real.injOn_cos ha hb).symm

lemma mem_angle (x y : E3) : angle x y ∈ Set.Icc 0 π := ⟨angle_nonneg x y, angle_le_pi x y⟩

lemma cos_arc' (p q : E3) : cos (arc p q) = ⟪p, q⟫ / (‖p‖ * ‖q‖) := cos_angle p q

lemma cos_arc {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : cos (arc p q) = ⟪p, q⟫ := by
  rw [arc, cos_angle, hp, hq]; simp

lemma arc_lt_iff {p q r s : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
    arc p q < arc r s ↔ ⟪r, s⟫ < ⟪p, q⟫ := by
  rw [lt_iff_cos (mem_arc p q) (mem_arc r s), cos_arc hp hq, cos_arc hr hs]

lemma arc_eq_iff {p q r s : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) :
    arc p q = arc r s ↔ ⟪p, q⟫ = ⟪r, s⟫ := by
  rw [eq_iff_cos (mem_arc p q) (mem_arc r s), cos_arc hp hq, cos_arc hr hs]

lemma arc_lt_half_pi {p q : E3} : arc p q < π / 2 ↔ 0 < ⟪p, q⟫ := by
  unfold arc; rw [← not_le, ← inner_nonpos_iff_pi_div_two_le_angle, not_le]

lemma half_pi_lt_arc {p q : E3} : π / 2 < arc p q ↔ ⟪p, q⟫ < 0 := by
  unfold arc; exact inner_neg_iff_pi_div_two_lt_angle.symm

lemma arc_eq_half_pi {p q : E3} : arc p q = π / 2 ↔ ⟪p, q⟫ = 0 := by
  unfold arc; exact (inner_eq_zero_iff_angle_eq_pi_div_two p q).symm

lemma sAngle_lt_half_pi {v p q : E3} :
    sAngle v p q < π / 2 ↔ 0 < ⟪tangentToward v p, tangentToward v q⟫ := by
  unfold sAngle; rw [← not_le, ← inner_nonpos_iff_pi_div_two_le_angle, not_le]

lemma half_pi_le_sAngle {v p q : E3} :
    π / 2 ≤ sAngle v p q ↔ ⟪tangentToward v p, tangentToward v q⟫ ≤ 0 := by
  unfold sAngle; exact inner_nonpos_iff_pi_div_two_le_angle.symm

lemma inner_T {v : E3} (hv : ‖v‖ = 1) (p q : E3) :
    ⟪tangentToward v p, tangentToward v q⟫ = ⟪p, q⟫ - ⟪v, p⟫ * ⟪v, q⟫ := by
  simp only [tangentToward, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv, real_inner_comm v p]
  ring

lemma T_lin (v a c : E3) (s t : ℝ) :
    tangentToward v (s • a + t • c) = s • tangentToward v a + t • tangentToward v c := by
  simp only [tangentToward, inner_add_right, real_inner_smul_right, add_smul, smul_sub, mul_smul]
  abel

lemma normT_sq {v p : E3} (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) :
    ‖tangentToward v p‖ ^ 2 = 1 - ⟪v, p⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_T hv, real_inner_self_eq_norm_sq, hp]; ring

lemma pos_of_sq {r : ℝ} (h0 : 0 ≤ r) (h : 0 < r ^ 2) : 0 < r := by
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at h; norm_num at h

lemma pair_sq_lt_one {P Q : E3} (hP : ‖P‖ = 1) (hQ : ‖Q‖ = 1)
    (hind : ∀ r s : ℝ, r • P + s • Q = 0 → r = 0 ∧ s = 0) : ⟪P, Q⟫ ^ 2 < 1 := by
  have hv : P - ⟪P, Q⟫ • Q ≠ 0 := by
    intro h0
    have := hind 1 (-⟪P, Q⟫) (by rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact h0)
    exact one_ne_zero this.1
  have hn : ‖P - ⟪P, Q⟫ • Q‖ ^ 2 = 1 - ⟪P, Q⟫ ^ 2 := by
    have hPP : ⟪P, P⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hP]; norm_num
    have hQQ : ⟪Q, Q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hQ]; norm_num
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hPP, hQQ, real_inner_comm P Q]
    ring
  have := pow_pos (norm_pos_iff.2 hv) 2
  linarith

variable {a b c : E3}

lemma Triangle.ab (h : Triangle a b c) : ⟪a, b⟫ ^ 2 < 1 :=
  pair_sq_lt_one h.1 h.2.1 fun r s h0 => by
    have := h.2.2.2 r s 0 (by rw [zero_smul, add_zero]; exact h0)
    exact ⟨this.1, this.2.1⟩

lemma Triangle.bc (h : Triangle a b c) : ⟪b, c⟫ ^ 2 < 1 :=
  pair_sq_lt_one h.2.1 h.2.2.1 fun r s h0 => by
    have := h.2.2.2 0 r s (by rw [zero_smul, zero_add]; exact h0)
    exact ⟨this.2.1, this.2.2⟩

lemma Triangle.ac (h : Triangle a b c) : ⟪a, c⟫ ^ 2 < 1 :=
  pair_sq_lt_one h.1 h.2.2.1 fun r s h0 => by
    have := h.2.2.2 r 0 s (by rw [zero_smul, add_zero]; exact h0)
    exact ⟨this.1, this.2.2⟩

/-- The Gram determinant of the three vertices is positive. -/
lemma Triangle.gram (h : Triangle a b c) :
    0 < 1 - ⟪a, b⟫ ^ 2 - ⟪b, c⟫ ^ 2 - ⟪a, c⟫ ^ 2 + 2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪a, c⟫ := by
  have hx := h.ab
  obtain ⟨ha, hb, hc, hind⟩ := h
  have ha' : ‖a‖ = 1 := ha
  have hb' : ‖b‖ = 1 := hb
  have hc' : ‖c‖ = 1 := hc
  have hv : (1 - ⟪a, b⟫ ^ 2) • c - (⟪a, c⟫ - ⟪a, b⟫ * ⟪b, c⟫) • a
      - (⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫) • b ≠ 0 := by
    intro h0
    have := hind (-(⟪a, c⟫ - ⟪a, b⟫ * ⟪b, c⟫)) (-(⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫)) (1 - ⟪a, b⟫ ^ 2)
      (by rw [← h0]; simp only [neg_smul]; abel)
    linarith [this.2.2]
  have hn : ‖(1 - ⟪a, b⟫ ^ 2) • c - (⟪a, c⟫ - ⟪a, b⟫ * ⟪b, c⟫) • a
      - (⟪b, c⟫ - ⟪a, b⟫ * ⟪a, c⟫) • b‖ ^ 2
      = (1 - ⟪a, b⟫ ^ 2) * (1 - ⟪a, b⟫ ^ 2 - ⟪b, c⟫ ^ 2 - ⟪a, c⟫ ^ 2
        + 2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪a, c⟫) := by
    have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha']; norm_num
    have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb']; norm_num
    have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc']; norm_num
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      haa, hbb, hcc, real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]
    ring
  have hp := pow_pos (norm_pos_iff.2 hv) 2
  rw [hn] at hp
  have h1 : 0 < 1 - ⟪a, b⟫ ^ 2 := by linarith
  by_contra hG
  push Not at hG
  nlinarith

lemma Triangle.tA (h : Triangle a b c) : 0 < ‖tangentToward b a‖ :=
  pos_of_sq (norm_nonneg _) (by rw [normT_sq h.2.1 h.1, real_inner_comm a b]; linarith [h.ab])

lemma Triangle.tC (h : Triangle a b c) : 0 < ‖tangentToward b c‖ :=
  pos_of_sq (norm_nonneg _) (by rw [normT_sq h.2.1 h.2.2.1]; linarith [h.bc])

lemma Triangle.hk (h : Triangle a b c) :
    |⟪tangentToward b a, tangentToward b c⟫| < ‖tangentToward b a‖ * ‖tangentToward b c‖ := by
  have G := h.gram
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  rw [inner_T h.2.1, mul_pow, normT_sq h.2.1 h.1, normT_sq h.2.1 h.2.2.1, real_inner_comm a b]
  nlinarith [G]

/-- How a vector `s • u + t • w` between `u` and `w` divides the angle between them. -/
lemma split_lt (u w : E3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < ‖u‖) (hw : 0 < ‖w‖)
    (hk : |⟪u, w⟫| < ‖u‖ * ‖w‖) :
    angle u (s • u + t • w) < angle (s • u + t • w) w ↔ t * ‖w‖ < s * ‖u‖ := by
  have hk1 := abs_lt.1 hk
  have hN2 : ‖s • u + t • w‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 + 2 * s * t * ⟪u, w⟫ + t ^ 2 * ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u w]
    rw [real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq w]
    ring
  have hN : 0 < ‖s • u + t • w‖ := pos_of_sq (norm_nonneg _) (by
    rw [hN2]
    nlinarith [mul_pos (mul_pos hs ht) (by linarith [hk1.1] : 0 < ⟪u, w⟫ + ‖u‖ * ‖w‖),
      sq_nonneg (s * ‖u‖ - t * ‖w‖)])
  have e1 : ⟪u, s • u + t • w⟫ = s * ‖u‖ ^ 2 + t * ⟪u, w⟫ := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 : ⟪s • u + t • w, w⟫ = s * ⟪u, w⟫ + t * ‖w‖ ^ 2 := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [lt_iff_cos (mem_angle u (s • u + t • w)) (mem_angle (s • u + t • w) w),
    cos_angle, cos_angle, div_lt_div_iff₀ (mul_pos hN hw) (mul_pos hu hN), e1, e2]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hk1.2.le)) hN.le]
  · intro h
    nlinarith [mul_pos (mul_pos (sub_pos.2 h) (sub_pos.2 hk1.2)) hN]

lemma split_gt (u w : E3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < ‖u‖) (hw : 0 < ‖w‖)
    (hk : |⟪u, w⟫| < ‖u‖ * ‖w‖) :
    angle (s • u + t • w) w < angle u (s • u + t • w) ↔ s * ‖u‖ < t * ‖w‖ := by
  have := split_lt w u ht hs hw hu (by rw [real_inner_comm, mul_comm]; exact hk)
  rwa [add_comm (t • w), angle_comm w, angle_comm (s • u + t • w) u] at this

lemma split_eq (u w : E3) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < ‖u‖) (hw : 0 < ‖w‖)
    (hk : |⟪u, w⟫| < ‖u‖ * ‖w‖) :
    angle u (s • u + t • w) = angle (s • u + t • w) w ↔ s * ‖u‖ = t * ‖w‖ := by
  have L := split_lt u w hs ht hu hw hk
  have R := split_gt u w hs ht hu hw hk
  constructor
  · intro h
    rcases lt_trichotomy (s * ‖u‖) (t * ‖w‖) with h1 | h1 | h1
    · have := R.2 h1; linarith
    · exact h1
    · have := L.2 h1; linarith
  · intro h
    rcases lt_trichotomy (angle u (s • u + t • w)) (angle (s • u + t • w) w) with h1 | h1 | h1
    · have := L.1 h1; linarith
    · exact h1
    · have := R.1 h1; linarith

/-- An arc from the vertex `b` to the point `s • a + t • c` of the third side: how it divides the angle `b`. -/
lemma bis (h : Triangle a b c) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (sAngle b a (s • a + t • c) = sAngle b (s • a + t • c) c ↔
        s * ‖tangentToward b a‖ = t * ‖tangentToward b c‖) ∧
    (sAngle b a (s • a + t • c) < sAngle b (s • a + t • c) c ↔
        t * ‖tangentToward b c‖ < s * ‖tangentToward b a‖) ∧
    (sAngle b (s • a + t • c) c < sAngle b a (s • a + t • c) ↔
        s * ‖tangentToward b a‖ < t * ‖tangentToward b c‖) := by
  simp only [sAngle, T_lin]
  exact ⟨split_eq _ _ hs ht h.tA h.tC h.hk, split_lt _ _ hs ht h.tA h.tC h.hk,
    split_gt _ _ hs ht h.tA h.tC h.hk⟩

lemma inner_D_left {s t : ℝ} (ha : ‖a‖ = 1) : ⟪a, s • a + t • c⟫ = s + t * ⟪a, c⟫ := by
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha]; ring

lemma inner_D_right {s t : ℝ} (hc : ‖c‖ = 1) : ⟪s • a + t • c, c⟫ = s * ⟪a, c⟫ + t := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hc]; ring

lemma inner_D_b {s t : ℝ} : ⟪b, s • a + t • c⟫ = s * ⟪a, b⟫ + t * ⟪b, c⟫ := by
  simp only [inner_add_right, real_inner_smul_right, real_inner_comm a b]

/-- How the point `s • a + t • c` divides the third side. -/
lemma seg (h : Triangle a b c) {s t : ℝ} (hD : OnSphere (s • a + t • c)) :
    (arc a (s • a + t • c) < arc (s • a + t • c) c ↔ t < s) ∧
    (arc (s • a + t • c) c < arc a (s • a + t • c) ↔ s < t) ∧
    (arc a (s • a + t • c) = arc (s • a + t • c) c ↔ s = t) := by
  have hz : ⟪a, c⟫ < 1 := by nlinarith [h.ac]
  rw [arc_lt_iff h.1 hD hD h.2.2.1, arc_lt_iff hD h.2.2.1 h.1 hD, arc_eq_iff h.1 hD hD h.2.2.1,
    inner_D_left h.1, inner_D_right h.2.2.1]
  refine ⟨⟨fun H => ?_, fun H => ?_⟩, ⟨fun H => ?_, fun H => ?_⟩, ⟨fun H => ?_, fun H => ?_⟩⟩
  · by_contra hc; push Not at hc; nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hz).le]
  · nlinarith [mul_pos (sub_pos.2 H) (sub_pos.2 hz)]
  · by_contra hc; push Not at hc; nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hz).le]
  · nlinarith [mul_pos (sub_pos.2 H) (sub_pos.2 hz)]
  · have h0 : (s - t) * (1 - ⟪a, c⟫) = 0 := by linear_combination H
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · linarith
  · rw [H]; ring

lemma mid_eq {p q m : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ ^ 2 < 1) (hm : IsMid p q m) :
    ∃ s : ℝ, 0 < s ∧ m = s • (p + q) := by
  obtain ⟨hm1, ⟨s, t, hs, ht, rfl⟩, he⟩ := hm
  rw [arc_eq_iff hp hm1 hm1 hq] at he
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, hq] at he
  have hz : ⟪p, q⟫ < 1 := by nlinarith
  have h0 : (s - t) * (1 - ⟪p, q⟫) = 0 := by linear_combination he
  have hst : s = t := by
    rcases mul_eq_zero.1 h0 with h1 | h1
    · linarith
    · linarith
  refine ⟨s, hs, ?_⟩
  rw [smul_add, hst]

lemma sum_eq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : arc a b + arc b c = π) :
    ⟪a, b⟫ + ⟪b, c⟫ = 0 := by
  have h1 : arc b c = π - arc a b := by linarith
  have := congrArg cos h1
  rw [cos_pi_sub, cos_arc hb hc, cos_arc ha hb] at this
  linarith

lemma sum_lt (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : arc a b + arc b c < π) :
    0 < ⟪a, b⟫ + ⟪b, c⟫ := by
  have h1 : arc b c < π - arc a b := by linarith
  have hm : π - arc a b ∈ Set.Icc 0 π := ⟨by linarith [(mem_arc a b).2], by linarith [(mem_arc a b).1]⟩
  rw [lt_iff_cos (mem_arc b c) hm,
    cos_pi_sub, cos_arc hb hc, cos_arc ha hb] at h1
  linarith

lemma sum_gt (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (h : π < arc a b + arc b c) :
    ⟪a, b⟫ + ⟪b, c⟫ < 0 := by
  have h1 : π - arc a b < arc b c := by linarith
  have hm : π - arc a b ∈ Set.Icc 0 π := ⟨by linarith [(mem_arc a b).2], by linarith [(mem_arc a b).1]⟩
  rw [lt_iff_cos hm (mem_arc b c),
    cos_pi_sub, cos_arc hb hc, cos_arc ha hb] at h1
  linarith

/-- With `p = sin c`, `q = sin a` (`x = cos c`, `y = cos a`): `sin (a + c) > 0` when `a + c < π`. -/
lemma key {x y p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp2 : p ^ 2 = 1 - x ^ 2) (hq2 : q ^ 2 = 1 - y ^ 2)
    (h : 0 < x + y) : 0 < q * x + p * y := by
  have e : (p * y + q * x) * (p * y - q * x) = y ^ 2 - x ^ 2 := by
    have : (p * y + q * x) * (p * y - q * x) = p ^ 2 * y ^ 2 - q ^ 2 * x ^ 2 := by ring
    rw [this, hp2, hq2]; ring
  have e' : (q * x + p * y) * (q * x - p * y) = x ^ 2 - y ^ 2 := by
    have : (q * x + p * y) * (q * x - p * y) = q ^ 2 * x ^ 2 - p ^ 2 * y ^ 2 := by ring
    rw [this, hp2, hq2]; ring
  rcases lt_or_ge x 0 with hx | hx
  · have hy : 0 < y := by linarith
    have h1 : 0 < p * y - q * x := by nlinarith [mul_pos hp hy, mul_pos hq (neg_pos.2 hx)]
    have h2 : 0 < y ^ 2 - x ^ 2 := by nlinarith
    nlinarith
  · rcases lt_or_ge y 0 with hy | hy
    · have hx' : 0 < x := by linarith
      have h1 : 0 < q * x - p * y := by nlinarith [mul_pos hq hx', mul_pos hp (neg_pos.2 hy)]
      have h2 : 0 < x ^ 2 - y ^ 2 := by nlinarith
      nlinarith
    · rcases hx.lt_or_eq with hx' | hx'
      · nlinarith [mul_pos hq hx', mul_nonneg hp.le hy]
      · subst hx'
        nlinarith [mul_pos hp (show 0 < y by linarith)]

end Ha

open Ha

/-! ### Statements -/

/-- **menelaus-sphaerica-i-13** (Halley p. 13). "If in two spherical triangles two angles are equal, and likewise
two arcs not containing those angles are equal, each to its correspondent, and the remaining two angles are not
right [but each either acute or obtuse], the remaining arc of the one will be equal to the remaining arc of the
other, and the remaining two angles of the one to the remaining two angles of the other, each to its
correspondent." Setting-out: angle `A` = angle `Δ`, `BΓ = EZ`, `AΓ = ΔZ` (containing the angles `Γ`, `Z`), the
angles `B`, `E` both greater or both less than right; then `AB = ΔE`, `Γ = Z`, `B = E`. -/
def c01 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    sAngle A B Γ = sAngle Δ E Z → arc B Γ = arc E Z → arc A Γ = arc Δ Z →
    ((sAngle B A Γ < π / 2 ∧ sAngle E Δ Z < π / 2) ∨ (π / 2 < sAngle B A Γ ∧ π / 2 < sAngle E Δ Z)) →
    arc A B = arc Δ E ∧ sAngle Γ A B = sAngle Z Δ E ∧ sAngle B A Γ = sAngle E Δ Z

/-- **menelaus-sphaerica-i-13-b** (Halley p. 13–14). "But if each angle `A`, `Δ` is right, … the arc `AB` is equal
to the arc `ΔE`; and since all the arcs comprising the triangles are equal, each to its correspondent, it is
manifest (by 4 of this) that their angles too are equal." The case of I.13 in which the equal angles are right. -/
def c02 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    sAngle A B Γ = π / 2 → sAngle Δ E Z = π / 2 → arc B Γ = arc E Z → arc A Γ = arc Δ Z →
    ((sAngle B A Γ < π / 2 ∧ sAngle E Δ Z < π / 2) ∨ (π / 2 < sAngle B A Γ ∧ π / 2 < sAngle E Δ Z)) →
    arc A B = arc Δ E ∧ sAngle Γ A B = sAngle Z Δ E ∧ sAngle B A Γ = sAngle E Δ Z

/-- **menelaus-sphaerica-i-14** (Halley p. 14–15). "If two spherical triangles have two angles of the one equal to
two angles of the other, each to its correspondent, and also the arcs at which those equal angles are, equal: the
remaining two arcs of the one will be equal to the remaining two of the other, each to its correspondent, and the
remaining angle to the remaining angle." (`A = Δ`, `Γ = Z`, `ΔZ = AΓ`.) -/
def c03 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    sAngle A B Γ = sAngle Δ E Z → sAngle Γ A B = sAngle Z Δ E → arc Δ Z = arc A Γ →
    arc B A = arc E Δ ∧ arc Z E = arc Γ B ∧ sAngle B A Γ = sAngle E Δ Z

/-- **menelaus-sphaerica-i-15** (Halley p. 15–17). "If two spherical triangles have two angles of the one equal to
two angles of the other, each to its correspondent, and the sides containing the remaining angles in each equal,
each to its correspondent, and the points at those remaining angles are not poles of the remaining arcs: the
remaining sides too will be equal." (`A = Δ`, `Γ = Z`, `EZ = BΓ`, `ΔE = AB`, `B`, `E` not poles of `AΓ`, `ΔZ`;
then `ΔZ = AΓ`.) -/
def c04 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    sAngle A B Γ = sAngle Δ E Z → sAngle Γ A B = sAngle Z Δ E → arc E Z = arc B Γ → arc Δ E = arc A B →
    ¬ IsPole B A Γ → ¬ IsPole E Δ Z → arc Δ Z = arc A Γ

/-- **menelaus-sphaerica-i-16** (Halley p. 17–18). "If two spherical triangles have two angles of the one equal to
two angles of the other, and the side opposite one of the equal angles in the one equal to its correspondent in the
other, and the sides opposite the other equal angles taken together do not make a semicircle, the remaining sides
and the remaining angles are equal." (`A = Δ`, `Γ = Z`, `BΓ = EZ`, `AB + ΔE ≠` semicircle; then `AB = ΔE`,
`AΓ = ΔZ`, `B = E`.) -/
def c05 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    sAngle A B Γ = sAngle Δ E Z → sAngle Γ A B = sAngle Z Δ E → arc B Γ = arc E Z →
    arc A B + arc Δ E ≠ π →
    arc A B = arc Δ E ∧ arc A Γ = arc Δ Z ∧ sAngle B A Γ = sAngle E Δ Z

/-- **menelaus-sphaerica-i-17** (Halley p. 18–19). "If two spherical triangles have three angles of the one equal to
three angles of the other, each to its correspondent, the arcs containing those triangles will also be equal to one
another, each to its correspondent." -/
def c06 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    sAngle A B Γ = sAngle Δ E Z → sAngle B A Γ = sAngle E Δ Z → sAngle Γ A B = sAngle Z Δ E →
    arc A B = arc Δ E ∧ arc B Γ = arc E Z ∧ arc A Γ = arc Δ Z

/-- **menelaus-sphaerica-i-18** (Halley p. 19–23). "If two spherical triangles have two angles of the one equal to
two angles of the other, each to its correspondent, and the remaining angle of the one greater than the remaining
angle of the other: the arc subtending the greater angle is greater than that subtending the smaller. If one of the
remaining arcs of one triangle together with its correspondent in the other is equal to a semicircle, the remaining
arc in the one is equal to its correspondent in the other; if they are greater than a semicircle, the remaining arc
of the triangle whose angle is smaller is greater than its correspondent in the other; if less than a semicircle,
it is smaller." Setting-out (letters as the proof uses them): `B = Δ`, `Γ = Z`, the angle `E` greater than `A`;
then `ΔZ > BΓ`; `AΓ + EZ` equal to, greater than, less than a semicircle gives `AB` equal to, greater than, less
than `ΔE`. -/
def c07 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    sAngle B A Γ = sAngle Δ E Z → sAngle Γ A B = sAngle Z Δ E → sAngle A B Γ < sAngle E Δ Z →
    arc B Γ < arc Δ Z ∧
    (arc A Γ + arc E Z = π → arc A B = arc Δ E) ∧
    (π < arc A Γ + arc E Z → arc Δ E < arc A B) ∧
    (arc A Γ + arc E Z < π → arc A B < arc Δ E)

/-- **menelaus-sphaerica-i-19** (Halley p. 23–24). "Let `ABΓ`, `ΔEZ` be two spherical triangles, the arc `AΓ`
equal to the arc `ΔZ`, the angle `A` greater than the angle `Δ`, the angle `Γ` less than the angle `Z`, and neither
of the angles `B`, `E` less than right: I say the arc `BΓ` is greater than the arc `EZ`, and the arc `ΔE` greater
than the arc `AB`" (as the proof concludes). -/
def c08 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → Triangle Δ E Z →
    arc A Γ = arc Δ Z → sAngle Δ E Z < sAngle A B Γ → sAngle Γ A B < sAngle Z Δ E →
    π / 2 ≤ sAngle B A Γ → π / 2 ≤ sAngle E Δ Z →
    arc E Z < arc B Γ ∧ arc A B < arc Δ E

/-- **menelaus-sphaerica-i-20** (Halley p. 24–25). In every spherical triangle `ABΓ`, with `AΓ` bisected at `Δ` and
the arc `BΔ` drawn: if the angle `B` equals the two angles `A`, `Γ` together, `BΔ` equals `AΔ` (half of `AΓ`); if
`B` is greater than them, `BΔ` is less than half of `AΓ`; if less, greater; and "if the angle `B` is not greater
than right, the arc `BΔ` will be greater than the arc `AΔ`." -/
def c09 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → IsMid A Γ Δ →
    (sAngle B A Γ = sAngle A B Γ + sAngle Γ A B → arc B Δ = arc A Δ) ∧
    (sAngle A B Γ + sAngle Γ A B < sAngle B A Γ → arc B Δ < arc A Δ) ∧
    (sAngle B A Γ < sAngle A B Γ + sAngle Γ A B → arc A Δ < arc B Δ) ∧
    (sAngle B A Γ ≤ π / 2 → arc A Δ < arc B Δ)

/-- **menelaus-sphaerica-i-20-cor** (Halley p. 25). "Hence it is manifest that the angle in a semicircle, which in
the plane is right, on the surface of the sphere is always greater than right. In this they agree, that that angle
is everywhere equal to the two remaining angles of the triangle taken together." (The angle in a semicircle: `B`
with `BΔ = AΔ = ΔΓ`, `Δ` the midpoint of `AΓ`.) -/
def c10 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → IsMid A Γ Δ → arc B Δ = arc A Δ →
    π / 2 < sAngle B A Γ ∧ sAngle B A Γ = sAngle A B Γ + sAngle Γ A B

/-- **menelaus-sphaerica-i-21** (Halley p. 25–26). "In every spherical triangle, if some angle, not less than right,
is contained by arcs each of which is less than a quadrant, each of the remaining angles will be acute." -/
def c11 : Prop :=
  ∀ A B Γ : E3, Triangle A B Γ → π / 2 ≤ sAngle B A Γ → arc A B < π / 2 → arc B Γ < π / 2 →
    sAngle A B Γ < π / 2 ∧ sAngle Γ A B < π / 2

/-- **menelaus-sphaerica-i-22** (Halley p. 26–28). "In every spherical triangle, if one of the angles is not less
than right, and each of the arcs [`AB`, `BΓ`] is less than a quadrant, the remaining [arc] is less than a quadrant
and each of the remaining angles acute." Setting-out: "let the angle `A` be not less than right, and the arcs
`AB`, `BΓ` less than a quadrant: I say the arc `AΓ` is less than a quadrant and each angle `B`, `Γ` less than
right." -/
def c12 : Prop :=
  ∀ A B Γ : E3, Triangle A B Γ → π / 2 ≤ sAngle A B Γ → arc A B < π / 2 → arc B Γ < π / 2 →
    arc A Γ < π / 2 ∧ sAngle B A Γ < π / 2 ∧ sAngle Γ A B < π / 2

/-- **menelaus-sphaerica-i-23** (Halley p. 28). "If any two sides of a spherical triangle are bisected, the arc of a
great circle joining the points of bisection is greater than half of the remaining side." -/
def c13 : Prop :=
  ∀ A B Γ Δ E : E3, Triangle A B Γ → IsMid A B Δ → IsMid B Γ E → arc A Γ / 2 < arc Δ E

/-- **menelaus-sphaerica-i-24** (Halley p. 28–30). "If some angle of a spherical triangle is not less than right,
and the sides containing it are bisected, and an arc of a great circle is drawn through the points of bisection,
the angles contained by the drawn arc and the bisected sides, interior with respect to the angle not less than
right, are less than the angles of the triangle, each its correspondent." (Angle `B`; `AB`, `BΓ` bisected at `Δ`,
`E`: angle `BΔE` < angle `A`, angle `BEΔ` < angle `Γ`.) -/
def c14 : Prop :=
  ∀ A B Γ Δ E : E3, Triangle A B Γ → π / 2 ≤ sAngle B A Γ → IsMid A B Δ → IsMid B Γ E →
    sAngle Δ B E < sAngle A B Γ ∧ sAngle E B Δ < sAngle Γ A B

/-- **menelaus-sphaerica-i-25** (Halley p. 30–31). "If some angle of a spherical triangle is not less than right,
and the side opposite it is bisected, and from the point of bisection two arcs of great circles are drawn to the
points bisecting the two remaining sides: the angles which the arcs so drawn contain with the sides containing the
angle not less than right are less than that angle." ("I say each angle `BΔE`, `EZΓ` is less than the angle
`A`.") -/
def c15 : Prop :=
  ∀ A B Γ Δ E Z : E3, Triangle A B Γ → π / 2 ≤ sAngle A B Γ →
    IsMid B Γ E → IsMid A B Δ → IsMid A Γ Z →
    sAngle Δ B E < sAngle A B Γ ∧ sAngle Z E Γ < sAngle A B Γ

/-- **menelaus-sphaerica-i-26** (Halley p. 32). "If any two sides of a spherical triangle taken together are equal
to a semicircle, and from the angle contained by them an arc of a great circle is drawn to the remaining side
bisecting that angle, the arc will bisect the remaining side. And if it bisects the remaining side, the angle too
will be bisected, and the arc drawn will be a quadrant of a circle." -/
def c16 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B + arc B Γ = π → OnSphere Δ → OnArc A Γ Δ →
    (sAngle B A Δ = sAngle B Δ Γ → arc A Δ = arc Δ Γ) ∧
    (arc A Δ = arc Δ Γ → sAngle B A Δ = sAngle B Δ Γ) ∧
    (sAngle B A Δ = sAngle B Δ Γ ∨ arc A Δ = arc Δ Γ → arc B Δ = π / 2)

/-- **menelaus-sphaerica-i-27** (Halley p. 33). "If two sides of a spherical triangle taken together are equal to a
semicircle, and from the angle contained by them two other arcs fall on the remaining side, containing equal angles
with the former sides, these arcs will cut off equal portions from the remaining side. And conversely, if the arcs
falling on the remaining side cut off two equal arcs from it, they will contain equal angles with the sides equal to
a semicircle; and the arcs themselves in either case will be equal to a semicircle." (`ABΔ = EBΓ` iff
`AΔ = EΓ`; then `BΔ + BE` is a semicircle.) -/
def c17 : Prop :=
  ∀ A B Γ Δ E : E3, Triangle A B Γ → arc A B + arc B Γ = π →
    OnSphere Δ → OnArc A Γ Δ → OnSphere E → OnArc A Γ E → Δ ≠ E →
    (sAngle B A Δ = sAngle B E Γ → arc A Δ = arc E Γ) ∧
    (arc A Δ = arc E Γ → sAngle B A Δ = sAngle B E Γ) ∧
    (sAngle B A Δ = sAngle B E Γ ∨ arc A Δ = arc E Γ → arc B Δ + arc B E = π)

/-- **menelaus-sphaerica-i-29** (Halley p. 36, end of the proof only). "But the angle `ABΔ` is equal to the angle
`ΔBΓ` … therefore the arc `BK` is equal to the arc `KE`. But the arc `BK` is a quadrant of a circle, than which the
arc `BΔ` is less; therefore the arc `BΔ` is less than a quadrant." Two sides `AB`, `BΓ` together less than a
semicircle; the arc `BΔ` from their vertex that bisects the angle is less than a quadrant (only the angle
bisector: the surviving words treat no other arc). -/
def c18 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B + arc B Γ < π → OnSphere Δ → OnArc A Γ Δ →
    sAngle B A Δ = sAngle B Δ Γ → arc B Δ < π / 2

/-- **menelaus-sphaerica-i-29-cor** (Halley p. 36). "Hence it is also manifest that, if two sides of a triangle
taken together exceed a semicircle, the arc bisecting either the angle or the third side will be greater than a
quadrant." -/
def c19 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → π < arc A B + arc B Γ → OnSphere Δ → OnArc A Γ Δ →
    (sAngle B A Δ = sAngle B Δ Γ → π / 2 < arc B Δ) ∧ (arc A Δ = arc Δ Γ → π / 2 < arc B Δ)

/-- **menelaus-sphaerica-i-30** (Halley p. 36–37). "If two sides of a spherical triangle are unequal and together
less than a semicircle, and from the angle contained by them an arc is drawn bisecting it: the remaining side will be
divided into unequal segments, of which the greater will be adjacent to the greater of the sides containing the
angle. But if the arc drawn bisects the remaining side, it will divide the angle into unequal portions, of which the
greater will be adjacent to the smaller of the arcs containing the divided angle." (`BΓ` the greater side.) -/
def c20 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B < arc B Γ → arc A B + arc B Γ < π → OnSphere Δ → OnArc A Γ Δ →
    (sAngle B A Δ = sAngle B Δ Γ → arc A Δ < arc Δ Γ) ∧
    (arc A Δ = arc Δ Γ → sAngle B Δ Γ < sAngle B A Δ)

/-- **menelaus-sphaerica-i-30-cor1** (Halley p. 37). "But if the sides of the triangle taken together are greater
than a semicircle, and from the angle contained by them an arc is drawn bisecting that angle, then conversely the
greater segment of the third side will be adjacent to the smaller side of the triangle, the smaller to the
greater." -/
def c21 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B < arc B Γ → π < arc A B + arc B Γ → OnSphere Δ → OnArc A Γ Δ →
    sAngle B A Δ = sAngle B Δ Γ → arc Δ Γ < arc A Δ

/-- **menelaus-sphaerica-i-30-cor2** (Halley p. 37). "And if, the same being supposed, the arc drawn bisects the
third side, the greater part of the divided angle will be adjacent to the greater side of the triangle, the smaller
to the smaller." -/
def c22 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B < arc B Γ → π < arc A B + arc B Γ → OnSphere Δ → OnArc A Γ Δ →
    arc A Δ = arc Δ Γ → sAngle B A Δ < sAngle B Δ Γ

/-- **menelaus-sphaerica-i-30-ii** (Halley p. 37–38). "The same being supposed, whether the angle or the side
subtending it is bisected, the sides of the triangle containing that angle taken together are greater than double
the bisecting arc." (Sides `AB < BΓ`, together less than a semicircle.) -/
def c23 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B < arc B Γ → arc A B + arc B Γ < π → OnSphere Δ → OnArc A Γ Δ →
    (sAngle B A Δ = sAngle B Δ Γ ∨ arc A Δ = arc Δ Γ) → 2 * arc B Δ < arc A B + arc B Γ

/-- **menelaus-sphaerica-i-30-ii-cor** (Halley p. 38). "But conversely, if the sides of the triangle taken together
are greater than a semicircle, the arc bisecting either the contained angle or the third side will be greater than
half the containing sides taken together." -/
def c24 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B < arc B Γ → π < arc A B + arc B Γ → OnSphere Δ → OnArc A Γ Δ →
    (sAngle B A Δ = sAngle B Δ Γ ∨ arc A Δ = arc Δ Γ) → (arc A B + arc B Γ) / 2 < arc B Δ

/-- **menelaus-sphaerica-i-31** (Halley p. 39–40). "If two sides of a spherical triangle taken together are less
than a semicircle, and from the angle contained by them an arc is drawn to the remaining side equal to half the
containing sides together: this arc will divide both the angle and the remaining side into unequal segments, and of
each the greater portion is adjacent to the smaller side of the triangle, the smaller to the greater." Setting-out:
`BΓ` greater than `BA`, `BΔ` half of `AB`, `BΓ` together; "I say the arc `AΔ` is greater than `ΔΓ`, and the angle
`ABΔ` greater than the angle `ΔBΓ`." -/
def c25 : Prop :=
  ∀ A B Γ Δ : E3, Triangle A B Γ → arc A B < arc B Γ → arc A B + arc B Γ < π → OnSphere Δ → OnArc A Γ Δ →
    arc B Δ = (arc A B + arc B Γ) / 2 → arc Δ Γ < arc A Δ ∧ sAngle B Δ Γ < sAngle B A Δ

/-! ### Resolutions -/

theorem c11_true : c11 := by
  intro A B C h hB hAB hBC
  have x2 := h.ab
  have y2 := h.bc
  rw [arc_lt_half_pi] at hAB hBC
  rw [half_pi_le_sAngle, inner_T h.2.1, real_inner_comm A B] at hB
  rw [sAngle_lt_half_pi, sAngle_lt_half_pi, inner_T h.1, inner_T h.2.2.1, real_inner_comm A C,
    real_inner_comm B C]
  have hB' : ⟪A, C⟫ ≤ ⟪A, B⟫ * ⟪B, C⟫ := by linarith
  constructor
  · nlinarith [mul_pos hBC (sub_pos.2 x2), mul_nonneg hAB.le (sub_nonneg.2 hB')]
  · nlinarith [mul_pos hAB (sub_pos.2 y2), mul_nonneg hBC.le (sub_nonneg.2 hB')]

theorem c12_true : c12 := by
  intro A B C h hA hAB hBC
  have x2 := h.ab
  have z2 := h.ac
  rw [arc_lt_half_pi] at hAB hBC
  rw [half_pi_le_sAngle, inner_T h.1] at hA
  have hA' : ⟪B, C⟫ ≤ ⟪A, B⟫ * ⟪A, C⟫ := by linarith
  have hz : 0 < ⟪A, C⟫ := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg hAB.le (neg_nonneg.2 hc)]
  rw [arc_lt_half_pi, sAngle_lt_half_pi, sAngle_lt_half_pi, inner_T h.2.1, inner_T h.2.2.1,
    real_inner_comm A B, real_inner_comm A C, real_inner_comm B C]
  refine ⟨hz, ?_, ?_⟩
  · nlinarith [mul_nonneg hAB.le (sub_nonneg.2 hA'), mul_pos hz (sub_pos.2 x2)]
  · nlinarith [mul_nonneg hz.le (sub_nonneg.2 hA'), mul_pos hAB (sub_pos.2 z2)]

theorem c13_true : c13 := by
  intro A B C D E h hD hE
  have x2 := h.ab
  have y2 := h.bc
  have z2 := h.ac
  have G := h.gram
  have hA : ‖A‖ = 1 := h.1
  have hB : ‖B‖ = 1 := h.2.1
  have hC : ‖C‖ = 1 := h.2.2.1
  obtain ⟨s, hs, rfl⟩ := mid_eq hA hB x2 hD
  obtain ⟨s', hs', rfl⟩ := mid_eq hB hC y2 hE
  have harc : arc (s • (A + B)) (s' • (B + C)) = arc (A + B) (B + C) := by
    unfold arc; rw [angle_smul_left_of_pos _ _ hs, angle_smul_right_of_pos _ _ hs']
  rw [harc]
  have hAC : arc A C < π := by
    rcases (mem_arc A C).2.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := cos_arc hA hC
      rw [h1, cos_pi] at this
      nlinarith
  have h0 := (mem_arc A C).1
  have hc : 0 < cos (arc A C / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hc2 : cos (arc A C / 2) ^ 2 = 1 / 2 + ⟪A, C⟫ / 2 := by
    rw [Real.cos_sq, show 2 * (arc A C / 2) = arc A C by ring, cos_arc hA hC]
  have n1 : ‖A + B‖ ^ 2 = 2 + 2 * ⟪A, B⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_comm A B]
    rw [real_inner_self_eq_norm_sq A, real_inner_self_eq_norm_sq B, hA, hB]
    ring
  have n2 : ‖B + C‖ ^ 2 = 2 + 2 * ⟪B, C⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_comm B C]
    rw [real_inner_self_eq_norm_sq B, real_inner_self_eq_norm_sq C, hB, hC]
    ring
  have m : ⟪A + B, B + C⟫ = ⟪A, B⟫ + ⟪A, C⟫ + 1 + ⟪B, C⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, hB]; ring
  have hn1 : 0 < ‖A + B‖ := pos_of_sq (norm_nonneg _) (by rw [n1]; nlinarith)
  have hn2 : 0 < ‖B + C‖ := pos_of_sq (norm_nonneg _) (by rw [n2]; nlinarith)
  have hm1 : arc A C / 2 ∈ Set.Icc 0 π := ⟨by linarith, by linarith [pi_pos]⟩
  rw [lt_iff_cos hm1 (mem_arc _ _), cos_arc',
    div_lt_iff₀ (mul_pos hn1 hn2), m]
  refine lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq ?_ (mul_pos hc (mul_pos hn1 hn2)).le)
  rw [mul_pow, mul_pow, hc2, n1, n2]
  nlinarith [G]

theorem c16_true : c16 := by
  intro A B C D h hsum hD hDon
  obtain ⟨s, t, hs, ht, rfl⟩ := hDon
  have hxy := sum_eq h.1 h.2.1 h.2.2.1 hsum
  have hu := h.tA
  have hw := h.tC
  have hpq : ‖tangentToward B A‖ = ‖tangentToward B C‖ := by
    have e1 := normT_sq h.2.1 h.1
    have e2 := normT_sq h.2.1 h.2.2.1
    rw [real_inner_comm A B] at e1
    have : ⟪B, C⟫ = -⟪A, B⟫ := by linarith
    rw [this] at e2
    apply le_antisymm <;> nlinarith [hu, hw, e1, e2]
  have hseg := seg h hD
  have hb := bis h hs ht
  have hst : sAngle B A (s • A + t • C) = sAngle B (s • A + t • C) C → s = t := by
    intro H
    have := hb.1.1 H
    rw [hpq] at this
    exact mul_right_cancel₀ hw.ne' this
  refine ⟨fun H => ?_, fun H => ?_, fun H => ?_⟩
  · exact hseg.2.2.2 (hst H)
  · rw [hb.1, hpq, hseg.2.2.1 H]
  · have e : s = t := by
      rcases H with H | H
      · exact hst H
      · exact hseg.2.2.1 H
    rw [arc_eq_half_pi, inner_D_b, e, ← mul_add, hxy, mul_zero]

theorem c18_true : c18 := by
  intro A B C D h hsum hD hDon
  obtain ⟨s, t, hs, ht, rfl⟩ := hDon
  have hxy := sum_lt h.1 h.2.1 h.2.2.1 hsum
  have hb := bis h hs ht
  have hseg := seg h hD
  have e1 := normT_sq h.2.1 h.1
  rw [real_inner_comm A B] at e1
  have e2 := normT_sq h.2.1 h.2.2.1
  have hk := key h.tA h.tC e1 e2 hxy
  have hu := h.tA
  intro H
  have hst := hb.1.1 H
  rw [arc_lt_half_pi, inner_D_b]
  have : ‖tangentToward B A‖ * (s * ⟪A, B⟫ + t * ⟪B, C⟫)
      = t * (‖tangentToward B C‖ * ⟪A, B⟫ + ‖tangentToward B A‖ * ⟪B, C⟫) := by
    linear_combination ⟪A, B⟫ * hst
  nlinarith [mul_pos ht hk, hu, this]

theorem c19_true : c19 := by
  intro A B C D h hsum hD hDon
  obtain ⟨s, t, hs, ht, rfl⟩ := hDon
  have hxy := sum_gt h.1 h.2.1 h.2.2.1 hsum
  have hb := bis h hs ht
  have hseg := seg h hD
  have e1 := normT_sq h.2.1 h.1
  rw [real_inner_comm A B] at e1
  have e2 := normT_sq h.2.1 h.2.2.1
  have hk := key (x := -⟪A, B⟫) (y := -⟪B, C⟫) h.tA h.tC (by rw [neg_sq]; exact e1)
    (by rw [neg_sq]; exact e2) (by linarith)
  have hu := h.tA
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have hst := hb.1.1 H
    rw [half_pi_lt_arc, inner_D_b]
    have : ‖tangentToward B A‖ * (s * ⟪A, B⟫ + t * ⟪B, C⟫)
        = -(t * (‖tangentToward B C‖ * -⟪A, B⟫ + ‖tangentToward B A‖ * -⟪B, C⟫)) := by
      linear_combination ⟪A, B⟫ * hst
    nlinarith [mul_pos ht hk, hu, this]
  · have hst := hseg.2.2.1 H
    rw [half_pi_lt_arc, inner_D_b, hst]
    nlinarith [mul_pos ht (neg_pos.2 hxy)]

theorem c20_true : c20 := by
  intro A B C D h hlt hsum hD hDon
  obtain ⟨s, t, hs, ht, rfl⟩ := hDon
  have hxy := sum_lt h.1 h.2.1 h.2.2.1 hsum
  rw [arc_lt_iff h.1 h.2.1 h.2.1 h.2.2.1] at hlt
  have hb := bis h hs ht
  have hseg := seg h hD
  have e1 := normT_sq h.2.1 h.1
  rw [real_inner_comm A B] at e1
  have e2 := normT_sq h.2.1 h.2.2.1
  have hu := h.tA
  have hw := h.tC
  have hsq : ‖tangentToward B A‖ ^ 2 < ‖tangentToward B C‖ ^ 2 := by
    rw [e1, e2]; nlinarith [mul_pos (sub_pos.2 hlt) hxy]
  have hpq : ‖tangentToward B A‖ < ‖tangentToward B C‖ := by nlinarith [hsq, hu, hw]
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have hst := hb.1.1 H
    rw [hseg.1]
    nlinarith [mul_pos ht (sub_pos.2 hpq), hu, hst]
  · rw [hb.2.2, hseg.2.2.1 H]
    exact mul_lt_mul_of_pos_left hpq ht

theorem c21_true : c21 := by
  intro A B C D h hlt hsum hD hDon H
  obtain ⟨s, t, hs, ht, rfl⟩ := hDon
  have hxy := sum_gt h.1 h.2.1 h.2.2.1 hsum
  rw [arc_lt_iff h.1 h.2.1 h.2.1 h.2.2.1] at hlt
  have hb := bis h hs ht
  have hseg := seg h hD
  have e1 := normT_sq h.2.1 h.1
  rw [real_inner_comm A B] at e1
  have e2 := normT_sq h.2.1 h.2.2.1
  have hu := h.tA
  have hw := h.tC
  have hsq : ‖tangentToward B C‖ ^ 2 < ‖tangentToward B A‖ ^ 2 := by
    rw [e1, e2]; nlinarith [mul_pos (sub_pos.2 hlt) (neg_pos.2 hxy)]
  have hpq : ‖tangentToward B C‖ < ‖tangentToward B A‖ := by nlinarith [hsq, hu, hw]
  have hst := hb.1.1 H
  rw [hseg.2.1]
  nlinarith [mul_pos ht (sub_pos.2 hpq), hu, hst]

theorem c22_true : c22 := by
  intro A B C D h hlt hsum hD hDon H
  obtain ⟨s, t, hs, ht, rfl⟩ := hDon
  have hxy := sum_gt h.1 h.2.1 h.2.2.1 hsum
  rw [arc_lt_iff h.1 h.2.1 h.2.1 h.2.2.1] at hlt
  have hb := bis h hs ht
  have hseg := seg h hD
  have e1 := normT_sq h.2.1 h.1
  rw [real_inner_comm A B] at e1
  have e2 := normT_sq h.2.1 h.2.2.1
  have hu := h.tA
  have hw := h.tC
  have hsq : ‖tangentToward B C‖ ^ 2 < ‖tangentToward B A‖ ^ 2 := by
    rw [e1, e2]; nlinarith [mul_pos (sub_pos.2 hlt) (neg_pos.2 hxy)]
  have hpq : ‖tangentToward B C‖ < ‖tangentToward B A‖ := by nlinarith [hsq, hu, hw]
  rw [hb.2.1, hseg.2.2.1 H]
  exact mul_lt_mul_of_pos_left hpq ht

end OldestOpen.Listed.r4u07
