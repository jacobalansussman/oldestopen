import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u36, half b: Balbus, Aelian, Hyginus Gromaticus (statable claims)

Conventions not fixed by the rules:
- Plane claims live in `OldestOpen.Euclid.Pt`; space claims in `EuclideanSpace ℝ (Fin 3)`.
- Balbus's "angles of their kind" between a straight line and a circular arc, or between two arcs (mixed or
  circular angles), are read (R8) by tangents: the angle a circular arc makes at a point is the angle of its tangent
  ray there, the ray pointing along the arc into the region the angle bounds. The tangent direction at a point `P` of
  a circle with centre `O` is any nonzero `t` with `⟪t, P - O⟫ = 0`.
- "A chord ordered to the diameter" is a chord parallel to the diameter. For a point `P`, the component of
  `P - O` perpendicular to the diameter direction `u` is `P - O - (⟪P - O, u⟫ / ⟪u, u⟫) u`; the arc at `P` runs
  towards the diameter when its tangent ray has negative inner product with that component.
-/

namespace OldestOpen.Listed.r3u36

open EuclideanGeometry OldestOpen.Euclid Real

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-5`: For every triangle ABC whose base angles at A and B are equal and acute, there is a point H strictly between A and B with CH perpendicular to AB. -/
def c26 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ C A B = ∠ C B A → ∠ C A B < π / 2 →
    ∃ H : Pt, Sbtw ℝ A H B ∧ inner ℝ (C -ᵥ H) (B -ᵥ A) = 0

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-8`: Reading circle-line angles by tangents: at an end A of a diameter of a circle with centre O, the diameter (towards O) makes a right angle with the tangent ray on each side. -/
def c27 : Prop :=
  ∀ O A t : Pt, A ≠ O → t ≠ 0 → inner ℝ t (A -ᵥ O) = 0 →
    InnerProductGeometry.angle (O -ᵥ A) t = π / 2 ∧ InnerProductGeometry.angle (O -ᵥ A) (-t) = π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-9`: For a chord PQ of a circle parallel to a diameter, at P the angle between the chord (towards Q) and the tangent ray of the arc running towards the diameter is obtuse. -/
def c28 : Prop :=
  ∀ O A P Q t : Pt, A ≠ O → P ≠ Q → dist P O = dist A O → dist Q O = dist A O →
    (∃ c : ℝ, Q -ᵥ P = c • (A -ᵥ O)) → t ≠ 0 → inner ℝ t (P -ᵥ O) = 0 →
    inner ℝ t ((P -ᵥ O) - (inner ℝ (P -ᵥ O) (A -ᵥ O) / inner ℝ (A -ᵥ O) (A -ᵥ O)) • (A -ᵥ O)) < 0 →
    π / 2 < InnerProductGeometry.angle (Q -ᵥ P) t

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-10`: For a chord PQ of a circle parallel to a diameter, at P the angle between the chord (towards Q) and the tangent ray of the arc running away from the diameter (around the cap) is acute. -/
def c29 : Prop :=
  ∀ O A P Q t : Pt, A ≠ O → P ≠ Q → dist P O = dist A O → dist Q O = dist A O →
    (∃ c : ℝ, Q -ᵥ P = c • (A -ᵥ O)) → t ≠ 0 → inner ℝ t (P -ᵥ O) = 0 →
    0 < inner ℝ t ((P -ᵥ O) - (inner ℝ (P -ᵥ O) (A -ᵥ O) / inner ℝ (A -ᵥ O) (A -ᵥ O)) • (A -ᵥ O)) →
    InnerProductGeometry.angle (Q -ᵥ P) t < π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-iv-12`: For circles with centres O, O' and radius OO', at an intersection C (angles of arcs read by tangent rays): the interior (lens) angle is right, the exterior obtuse, and the two lunate angles acute. -/
def c30 : Prop :=
  ∀ O O' C t t' : Pt, O ≠ O' → dist C O = dist O O' → dist C O' = dist O O' → t ≠ 0 → t' ≠ 0 →
    inner ℝ t (C -ᵥ O) = 0 → inner ℝ t' (C -ᵥ O') = 0 → 0 < inner ℝ t (O' -ᵥ C) → 0 < inner ℝ t' (O -ᵥ C) →
    InnerProductGeometry.angle t t' = π / 2 ∧ π / 2 < InnerProductGeometry.angle (-t) (-t') ∧
      InnerProductGeometry.angle t (-t') < π / 2 ∧ InnerProductGeometry.angle (-t) t' < π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-2`: For a line through P and Q (P ≠ Q) there is a point F ≠ P, constructible from P and Q, with PF perpendicular to PQ. -/
def c32 : Prop :=
  ∀ P Q : Pt, P ≠ Q → ∃ F : Pt, Constructible {P, Q} F ∧ F ≠ P ∧ inner ℝ (F -ᵥ P) (Q -ᵥ P) = 0

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-4`: For a line AB and any centre O off it, the circle about O through A meets the line at a constructible D (D = A if tangent), the other end E of the diameter through D is constructible, E ≠ A, and AE is perpendicular to AB. -/
def c33 : Prop :=
  ∀ A B O : Pt, A ≠ B → O ∉ line[ℝ, A, B] →
    ∃ D E : Pt, Constructible {A, B, O} D ∧ Constructible {A, B, O} E ∧ D ∈ line[ℝ, A, B] ∧
      dist D O = dist A O ∧ midpoint ℝ D E = O ∧ E ≠ A ∧ inner ℝ (E -ᵥ A) (B -ᵥ A) = 0

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-6`: Any triangle ABC with AB = 6, AC = 8, BC = 10 has a right angle at A. -/
def c34 : Prop :=
  ∀ A B C : Pt, dist A B = 6 → dist A C = 8 → dist B C = 10 → ∠ B A C = π / 2

/-- `balbus-expositio-et-ratio-omnium-formarum-vi-7`: For A ≠ B and any point C ≠ A, B on the circle with diameter AB, the angle ACB is right. -/
def c35 : Prop :=
  ∀ A B C : Pt, A ≠ B → C ≠ A → C ≠ B → dist C (midpoint ℝ A B) = dist A (midpoint ℝ A B) → ∠ A C B = π / 2

/-- **aelian-tactical-theory-phalanx-arithmetic-viii-3a** (Aelian VIII.3). "For the number 16,384 is divided in two
down to the unit." -/
def c36 : Prop := ∃ k : ℕ, (16384 : ℕ) = 2 ^ k

/-- **hyginus-gromaticus-constitutio-limitum-h13** (Hyginus Gromaticus, Thulin p. 149). "They divide the sky itself
by five circles into six parts" (the arctic, summer, equinoctial, winter and antarctic circles, all parallel). The
mathematics: five distinct parallel circles of a sphere (planes perpendicular to one axis `a`, at heights strictly
between `-r` and `r`) cut its surface into exactly six connected parts. -/
def c42 : Prop :=
  ∀ (c a : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (h : Fin 5 → ℝ), 0 < r → ‖a‖ = 1 → StrictMono h → -r < h 0 →
    h 4 < r →
    Set.ncard {K : Set (EuclideanSpace ℝ (Fin 3)) | ∃ x ∈ {p | dist p c = r ∧ ∀ i, inner ℝ (p - c) a ≠ h i},
      K = connectedComponentIn {p | dist p c = r ∧ ∀ i, inner ℝ (p - c) a ≠ h i} x} = 6

/-- `greek-astronomical-tables-papyri-to-120-tebt1719`: With daily motion 0;4,30,37 degrees on day 1 increasing by 0;0,0,43 each day, the running total is below 1 after day 13, at least 1 after day 14, below 2 after day 25 and at least 2 after day 26. -/
def c49 : Prop :=
  let dm : ℕ → ℚ := fun n => 4 / 60 + 30 / 3600 + 37 / 216000 + ((n : ℚ) - 1) * (43 / 216000)
  let tot : ℕ → ℚ := fun n => ∑ i ∈ Finset.Icc 1 n, dm i
  tot 13 < 1 ∧ 1 ≤ tot 14 ∧ tot 25 < 2 ∧ 2 ≤ tot 26

namespace Hb

/-- For a chord `PQ` parallel to the diameter direction `A - O`, the chord meets a tangent ray `t` at `P` with inner
product twice that of `t` with the perpendicular component of `P - O`. -/
theorem chord_inner (O A P Q t : Pt) (hAO : A ≠ O) (hPQ : P ≠ Q) (hP : dist P O = dist A O)
    (hQ : dist Q O = dist A O) (c : ℝ) (hc : Q -ᵥ P = c • (A -ᵥ O)) (htP : inner ℝ t (P -ᵥ O) = 0) :
    inner ℝ (Q -ᵥ P) t =
      2 * inner ℝ t ((P -ᵥ O) - (inner ℝ (P -ᵥ O) (A -ᵥ O) / inner ℝ (A -ᵥ O) (A -ᵥ O)) • (A -ᵥ O)) := by
  simp only [vsub_eq_sub] at *
  have hn : 0 < inner ℝ (A - O) (A - O) := real_inner_self_pos.mpr (sub_ne_zero.mpr hAO)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hc
    exact hPQ hc.symm
  have hnorm : ‖Q - O‖ = ‖P - O‖ := by rw [← dist_eq_norm, ← dist_eq_norm, hQ, hP]
  rw [show Q - O = (P - O) + c • (A - O) by rw [← hc]; abel] at hnorm
  have h2 : ‖P - O + c • (A - O)‖ ^ 2 = ‖P - O‖ ^ 2 := by rw [hnorm]
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    ← real_inner_self_eq_norm_sq (A - O)] at h2
  have hcn : c * inner ℝ (A - O) (A - O) = -2 * inner ℝ (P - O) (A - O) := by
    have : c * (2 * inner ℝ (P - O) (A - O) + c * inner ℝ (A - O) (A - O)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc0
    · linarith
  have hc' : c = -2 * inner ℝ (P - O) (A - O) / inner ℝ (A - O) (A - O) := by
    field_simp; linarith
  rw [hc, real_inner_smul_left, inner_sub_right, real_inner_smul_right, htP, real_inner_comm (A - O) t, hc']
  ring

end Hb

theorem c26_true : c26 := by
  intro A B C hT hang _
  have hAB : A ≠ B := by
    intro h
    have := hT.injective.ne (show (0 : Fin 3) ≠ 1 by decide)
    simp [h] at this
  have hpi : ∠ A C B ≠ π := by
    intro h
    rw [EuclideanGeometry.angle_eq_pi_iff_sbtw] at h
    apply affineIndependent_iff_not_collinear_set.mp hT
    have := h.wbtw.collinear
    rwa [Set.pair_comm C B] at this
  have hCA : dist C A = dist C B := EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi hang hpi
  refine ⟨midpoint ℝ A B, sbtw_midpoint_of_ne ℝ hAB, ?_⟩
  exact EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
    (by rw [dist_left_midpoint, dist_right_midpoint]) (by rw [dist_comm A C, dist_comm B C]; exact hCA)

theorem c27_true : c27 := by
  intro O A t _ _ htA
  constructor <;> rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  · rw [← neg_vsub_eq_vsub_rev, inner_neg_left, real_inner_comm, htA, neg_zero]
  · rw [← neg_vsub_eq_vsub_rev, inner_neg_left, inner_neg_right, real_inner_comm, htA, neg_zero, neg_zero]

theorem c28_true : c28 := by
  intro O A P Q t hAO hPQ hP hQ ⟨c, hc⟩ _ htP htw
  rw [← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle, Hb.chord_inner O A P Q t hAO hPQ hP hQ c hc htP]
  linarith

theorem c29_true : c29 := by
  intro O A P Q t hAO hPQ hP hQ ⟨c, hc⟩ _ htP htw
  have hpos := Hb.chord_inner O A P Q t hAO hPQ hP hQ c hc htP
  have h : π / 2 < InnerProductGeometry.angle (Q -ᵥ P) (-t) :=
    InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp (by rw [inner_neg_right, hpos]; linarith)
  rw [InnerProductGeometry.angle_neg_right] at h
  linarith

theorem c30_false : ¬ c30 := by
  intro h
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  obtain ⟨h1, -⟩ := h !₂[0, 0] !₂[2, 0] !₂[1, √3] !₂[√3, -1] !₂[-√3, -1]
    (by intro e; have := congrArg (· 0) e; simp at this)
    (by rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
        simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]; simp; nlinarith)
    (by rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
        simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]; simp; nlinarith)
    (by intro e; have := congrArg (· 1) e; simp at this)
    (by intro e; have := congrArg (· 1) e; simp at this)
    (by simp [PiLp.inner_apply, Fin.sum_univ_two])
    (by simp [PiLp.inner_apply, Fin.sum_univ_two] <;> ring)
    (by simp [PiLp.inner_apply, Fin.sum_univ_two] <;> nlinarith)
    (by simp [PiLp.inner_apply, Fin.sum_univ_two] <;> nlinarith)
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h1
  simp [PiLp.inner_apply, Fin.sum_univ_two] at h1
  nlinarith

theorem c32_true : c32 := by
  intro P Q hPQ
  obtain ⟨F, hF, hne, hi⟩ := OldestOpen.Euclid.BookI.Prop11_true P Q P hPQ (left_mem_affineSpan_pair ℝ P Q)
  refine ⟨F, hF.mono ?_, hne, hi⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  tauto

theorem c33_true : c33 := by
  intro A B O hAB hO
  simp only [vsub_eq_sub]
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hn : 0 < inner ℝ (B - A) (B - A) := real_inner_self_pos.mpr hBA
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * inner ℝ (O - A) (B - A) / inner ℝ (B - A) (B - A) := ⟨_, rfl⟩
  have htn : t * inner ℝ (B - A) (B - A) = 2 * inner ℝ (O - A) (B - A) := by
    rw [ht]; field_simp
  have hmem : ∀ s : ℝ, A + s • (B - A) ∈ line[ℝ, A, B] := by
    intro s
    have := AffineMap.lineMap_mem_affineSpan_pair s A B
    rwa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] at this
  obtain ⟨D, hD⟩ : ∃ D : Pt, D = A + t • (B - A) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Pt, E = (2 : ℝ) • O - D := ⟨_, rfl⟩
  have hDm : D ∈ line[ℝ, A, B] := hD ▸ hmem t
  have hDO : D ≠ O := by
    intro h; apply hO; rw [← h]; exact hDm
  have hdist : dist D O = dist A O := by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have e : D - O = (A - O) + t • (B - A) := by rw [hD]; abel
    have hi : inner ℝ (A - O) (B - A) = - inner ℝ (O - A) (B - A) := by rw [← inner_neg_left, neg_sub]
    rw [e, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      ← real_inner_self_eq_norm_sq (B - A), hi]
    linear_combination t * htn
  have hEdist : dist E O = dist A O := by
    rw [← hdist, dist_eq_norm, dist_eq_norm, show E - O = -(D - O) by rw [hE]; module, norm_neg]
  have hcA : Constructible {A, B, O} A := .base (by simp)
  have hcB : Constructible {A, B, O} B := .base (by simp)
  have hcO : Constructible {A, B, O} O := .base (by simp)
  have hcD : Constructible {A, B, O} D := Constructible.lineCircle hcA hcB hcO hcA hAB hDm hdist
  have hEmem : E ∈ line[ℝ, D, O] := by
    have := AffineMap.lineMap_mem_affineSpan_pair (2 : ℝ) D O
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at this
    convert this using 1
    rw [hE]; module
  have hcE : Constructible {A, B, O} E := Constructible.lineCircle hcD hcO hcO hcA hDO hEmem hEdist
  refine ⟨D, E, hcD, hcE, hDm, hdist, ?_, ?_, ?_⟩
  · rw [midpoint_eq_smul_add, invOf_eq_inv, hE]; module
  · intro h
    apply hO
    have e : O = (1 / 2 : ℝ) • (E + D) := by rw [hE]; module
    rw [h, hD] at e
    rw [e]
    convert hmem (t / 2) using 1
    module
  · have e : E - A = (2 : ℝ) • (O - A) - t • (B - A) := by rw [hE, hD]; module
    rw [e, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linarith

theorem c34_true : c34 := by
  intro A B C h1 h2 h3
  rw [← EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two, dist_comm B A, dist_comm C A,
    h1, h2, h3]
  norm_num

theorem c35_true : c35 := by
  intro A B C _ _ _ h
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp only [vsub_eq_sub]
  have e1 : C - midpoint ℝ A B = (1 / 2 : ℝ) • (-((A - C) + (B - C))) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  have e2 : A - midpoint ℝ A B = (1 / 2 : ℝ) • ((A - C) - (B - C)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]; module
  rw [dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, norm_smul, norm_neg] at h
  have h' := mul_left_cancel₀ (by norm_num : ‖(1 / 2 : ℝ)‖ ≠ 0) h
  have h2 : ‖A - C + (B - C)‖ ^ 2 = ‖A - C - (B - C)‖ ^ 2 := by rw [h']
  rw [norm_add_sq_real (A - C) (B - C), norm_sub_sq_real (A - C) (B - C)] at h2
  linarith

theorem c36_true : c36 := ⟨14, by norm_num⟩

private lemma c49_tot (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, ((4 : ℚ) / 60 + 30 / 3600 + 37 / 216000 + ((i : ℚ) - 1) * (43 / 216000))) =
      n * (4 / 60 + 30 / 3600 + 37 / 216000) + 43 / 216000 * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

theorem c49_true : c49 := by
  simp only [c49, c49_tot]
  norm_num

end OldestOpen.Listed.r3u36
