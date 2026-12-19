import Mathlib
import OldestOpen.Euclid.BookI

/-!
# Unit r3u33, half b: Hero (Catoptrica 22-23; on Euclid I.20, I.25; Dioptra 6-20)

Conventions not fixed by the rules:
* Plane figures live in `OldestOpen.Euclid.Pt`; figures in space (heights, slopes, cones) live in
  `Hb.Sp = EuclideanSpace ℝ (Fin 3)`. For Hero's surveying figures in space, "vertical" is the
  direction of the third coordinate (index 2): a vector is horizontal when its third coordinate
  is 0, vertical when its first two coordinates are 0.
* "Line AB parallel to line CD" is Mathlib's `AffineSubspace.Parallel` of the two lines.
* A "part" (μέρος) of a magnitude is, as in Euclid V def. 1, one n-th of it with n ≥ 2.
* Where Hero sets two perpendiculars on the same side of a line (Dioptra 10, 15) we write the
  second segment as a positive multiple of a common perpendicular direction.
* Field procedures ("find ... without approaching", with the dioptra and staffs) are not statable
  as such; where the passage asserts a geometric fact used by the procedure, that fact is stated.
-/

namespace OldestOpen.Listed.r3u33

open EuclideanGeometry OldestOpen.Euclid
open scoped Real

namespace Hb

/-- Three-dimensional Euclidean space. -/
abbrev Sp := EuclideanSpace ℝ (Fin 3)

/-- A horizontal vector: its vertical (third) coordinate is zero. -/
def Horiz (v : Sp) : Prop := v 2 = 0

/-- A vertical vector: its two horizontal coordinates are zero. -/
def Vert (v : Sp) : Prop := v 0 = 0 ∧ v 1 = 0

lemma inner2 (u v : Pt) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring

/-- If `Q` lies strictly between `P` and `R`, then `R - Q` is a positive multiple of `Q - P`. -/
lemma sbtw_vec {V : Type*} [AddCommGroup V] [Module ℝ V] {P Q R : V} (h : Sbtw ℝ P Q R) :
    ∃ l : ℝ, 0 < l ∧ R - Q = l • (Q - P) := by
  obtain ⟨⟨r, ⟨hr0, hr1⟩, hQ⟩, hQP, hQR⟩ := h
  have hr0' : r ≠ 0 := by rintro rfl; apply hQP; rw [← hQ]; simp
  have hr1' : r ≠ 1 := by rintro rfl; apply hQR; rw [← hQ]; simp
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
  have hrlt : r < 1 := lt_of_le_of_ne hr1 hr1'
  refine ⟨(1 - r) / r, div_pos (by linarith) hrpos, ?_⟩
  rw [← hQ, AffineMap.lineMap_apply_module]
  have hc : (1 - r) / r * r = 1 - r := by field_simp
  calc R - ((1 - r) • P + r • R) = (1 - r) • (R - P) := by module
    _ = ((1 - r) / r * r) • (R - P) := by rw [hc]
    _ = ((1 - r) / r) • (r • (R - P)) := by rw [smul_smul]
    _ = ((1 - r) / r) • ((1 - r) • P + r • R - P) := by congr 1; module

/-- Two lines whose direction vectors are proportional are parallel. -/
lemma par_of_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P Q R T : V)
    (c : ℝ) (hc : c ≠ 0) (h : Q - P = c • (T - R)) : (line[ℝ, P, Q]).Parallel (line[ℝ, R, T]) := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair,
    vsub_eq_sub, vsub_eq_sub]
  have : P - Q = c • (R - T) := by
    rw [← neg_sub Q P, h, ← neg_sub T R, smul_neg]
  rw [this, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

/-- A horizontal-plus-vertical decomposition is unique. -/
lemma split {p q u w : Sp} (l : ℝ) (hp : Horiz p) (hq : Vert q) (hu : Horiz u) (hw : Vert w)
    (h : p + q = l • (u + w)) : p = l • u ∧ q = l • w := by
  have h0 := congrArg (fun v : Sp => v 0) h
  have h1 := congrArg (fun v : Sp => v 1) h
  have h2 := congrArg (fun v : Sp => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
  unfold Horiz at hp hu; unfold Vert at hq hw
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨hw0, hw1⟩ := hw
  rw [hq0, hw0] at h0
  rw [hq1, hw1] at h1
  rw [hp, hu] at h2
  constructor <;> ext i <;> fin_cases i <;> simp [hp, hu, hq0, hq1, hw0, hw1] <;> linarith

/-- In the plane, `z ⟂ m`, `e ⟂ n`, `m ⟂ n` with `m, n ≠ 0` give `z ⟂ e`. -/
lemma perp2 (z e m n : Pt) (hm : m ≠ 0) (hn : n ≠ 0) (hz : inner ℝ z m = 0)
    (he : inner ℝ e n = 0) (hmn : inner ℝ m n = 0) : inner ℝ z e = 0 := by
  rw [inner2] at hz he hmn ⊢
  have hm' : m 0 ^ 2 + m 1 ^ 2 ≠ 0 := by
    intro h0; apply hm; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
  have hn' : n 0 ^ 2 + n 1 ^ 2 ≠ 0 := by
    intro h0; apply hn; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
  have key : (m 0 ^ 2 + m 1 ^ 2) * (n 0 ^ 2 + n 1 ^ 2) * (z 0 * e 0 + z 1 * e 1) = 0 := by
    linear_combination
      ((e 0 * n 0 + e 1 * n 1) * (m 0 * n 0 + m 1 * n 1)
        + (e 1 * n 0 - e 0 * n 1) * (m 1 * n 0 - m 0 * n 1)) * hz
      + ((z 1 * m 0 - z 0 * m 1) * (m 0 * n 1 - m 1 * n 0)) * he
      + ((z 1 * m 0 - z 0 * m 1) * (e 1 * n 0 - e 0 * n 1)) * hmn
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (mul_ne_zero hm' hn')
  · exact h


private lemma memLineB {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P Q X : V} :
    X ∈ line[ℝ, P, Q] ↔ ∃ r : ℝ, X = P + r • (Q - P) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨r, h⟩; exact ⟨r, by rw [← h]; abel⟩
  · rintro ⟨r, h⟩; exact ⟨r, by rw [h]; abel⟩

/-- Three collinear points of the plane: the cross product of the two steps vanishes. -/
private lemma col_cross {P Q R : Pt} (h : Collinear ℝ {P, Q, R}) :
    (Q 0 - P 0) * (R 1 - Q 1) = (Q 1 - P 1) * (R 0 - Q 0) := by
  rw [collinear_iff_of_mem (p₀ := P) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha⟩ := hv Q (by simp)
  obtain ⟨b, hb⟩ := hv R (by simp)
  rw [ha, hb]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma nsqB {u w : Pt} (huw : inner ℝ u w = 0) (α β : ℝ) :
    ‖α • u + β • w‖ ^ 2 = α ^ 2 * ‖u‖ ^ 2 + β ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huw, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

private lemma sqrt_eqB {x y : Pt} (h : ‖x‖ ^ 2 = ‖y‖ ^ 2) : ‖x‖ = ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg y), h]

/-- In the plane, two vectors perpendicular to the same nonzero vector are proportional. -/
private lemma par2 {m z t : Pt} (ht : t ≠ 0) (hz : z ≠ 0) (h1 : inner ℝ t m = 0)
    (h2 : inner ℝ t z = 0) : ∃ c : ℝ, m = c • z := by
  rw [inner2] at h1 h2
  have ht' : t 0 ≠ 0 ∨ t 1 ≠ 0 := by
    by_contra h; push_neg at h; apply ht; ext i; fin_cases i <;> simp [h.1, h.2]
  have hz' : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h; push_neg at h; apply hz; ext i; fin_cases i <;> simp [h.1, h.2]
  have cross : m 0 * z 1 = m 1 * z 0 := by
    rcases ht' with h | h
    · apply mul_left_cancel₀ h; linear_combination z 1 * h1 - m 1 * h2
    · apply mul_left_cancel₀ h; linear_combination (-z 0) * h1 + m 0 * h2
  rcases hz' with h | h
  · refine ⟨m 0 / z 0, ?_⟩
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith
  · refine ⟨m 1 / z 1, ?_⟩
    ext i; fin_cases i <;> simp <;> field_simp <;> linarith

/-- The upward unit vector. -/
noncomputable def up : Sp := EuclideanSpace.single 2 1

/-- The point vertically below or above `X` at height `h`. -/
noncomputable def foot (X : Sp) (h : ℝ) : Sp := X + (h - X 2) • up

/-- Orientation of three points of a horizontal plane (by their horizontal coordinates). -/
def orient (P Q R : Sp) : ℝ := (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0)

lemma up0 : up 0 = 0 := by simp [up]
lemma up1 : up 1 = 0 := by simp [up]
lemma up2 : up 2 = 1 := by simp [up]
lemma up_norm : ‖up‖ = 1 := by simp [up]
end Hb

open Hb

/-- `hero-catoptrica-22`: For A off the line BD and G strictly between B and D, there are points E, Z, H constructible from A, B, G, D with E ≠ D, DE bisecting angle ADB, D the midpoint of ZH strictly between Z and H, ZH ⟂ DE, and ∠ZDA = ∠HDB. -/
def c26 : Prop :=
  ∀ A B G D : Pt, Sbtw ℝ B G D → ¬ Collinear ℝ {A, B, D} →
    ∃ E Z H : Pt, Constructible {A, B, G, D} E ∧ Constructible {A, B, G, D} Z ∧
      Constructible {A, B, G, D} H ∧ E ≠ D ∧ ∠ A D E = ∠ E D B ∧
      Sbtw ℝ Z D H ∧ dist D Z = dist D H ∧ inner ℝ (H - Z) (E - D) = 0 ∧ ∠ Z D A = ∠ H D B

private lemma c26_angle {u v : Pt} (h : ‖u‖ = ‖v‖) :
    InnerProductGeometry.angle u (u + v) = InnerProductGeometry.angle (u + v) v := by
  unfold InnerProductGeometry.angle
  rw [inner_add_right, inner_add_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h]
  congr 1
  ring

private lemma c26_angle' {u v : Pt} (h : ‖u‖ = ‖v‖) :
    InnerProductGeometry.angle (u - v) u = InnerProductGeometry.angle (v - u) v := by
  unfold InnerProductGeometry.angle
  rw [inner_sub_left, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm u v, norm_sub_rev, h]

theorem c26_true : c26 := by
  intro A B G D hBGD hcol
  have hBD : B ≠ D := hBGD.left_ne_right
  have npar : ∀ c : ℝ, A - D ≠ c • (B - D) := by
    intro c hc
    apply hcol
    rw [collinear_iff_of_mem (p₀ := D) (by simp)]
    refine ⟨B - D, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨c, by rw [vadd_eq_add, ← hc]; abel⟩
    · exact ⟨1, by rw [vadd_eq_add, one_smul]; abel⟩
    · exact ⟨0, by simp⟩
  have hAD : A ≠ D := fun h => npar 0 (by rw [h, sub_self, zero_smul])
  have hr0 : 0 < dist D A := dist_pos.2 hAD.symm
  have hs0 : 0 < dist D B := dist_pos.2 hBD.symm
  obtain ⟨v, hv⟩ : ∃ v : Pt, v = (dist D A / dist D B) • (B - D) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Pt, u = A - D := ⟨_, rfl⟩
  have nv : ‖v‖ = dist D A := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr0 hs0), ← dist_eq_norm,
      dist_comm B D]
    field_simp
  have nu : ‖u‖ = dist D A := by rw [hu, ← dist_eq_norm, dist_comm]
  have huv : ∀ c : ℝ, u ≠ c • v := by
    intro c h; apply npar (c * (dist D A / dist D B)); rw [← hu, h, hv, smul_smul]
  have hBv : B - D = (dist D B / dist D A) • v := by
    rw [hv, smul_smul, show dist D B / dist D A * (dist D A / dist D B) = 1 by field_simp, one_smul]
  have hA : A = D + u := by rw [hu]; abel
  have cA : Constructible {A, B, G, D} A := .base (by simp)
  have cB : Constructible {A, B, G, D} B := .base (by simp)
  have cD : Constructible {A, B, G, D} D := .base (by simp)
  have cA1 : Constructible {A, B, G, D} (D + v) :=
    .lineCircle cD cB cD cA hBD.symm (memLineB.2 ⟨_, by rw [hv]⟩)
      (by rw [dist_eq_norm, add_sub_cancel_left, nv, dist_comm])
  have cA2 : Constructible {A, B, G, D} (D - v) :=
    .lineCircle cD cB cD cA hBD.symm (memLineB.2 ⟨-(dist D A / dist D B), by rw [hv]; module⟩)
      (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, nv, dist_comm])
  have cA3 : Constructible {A, B, G, D} (D - u) :=
    .lineCircle cA cD cD cA hAD (memLineB.2 ⟨2, by rw [hu]; module⟩)
      (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, nu, dist_comm])
  have ne1 : A ≠ D + v := by
    intro h; apply huv 1; rw [one_smul, hu, h]; abel
  have ne2 : A ≠ D - v := by
    intro h; apply huv (-1); rw [neg_one_smul, hu, h]; abel
  have ne3 : D + v ≠ D - u := by
    intro h; apply huv (-1); rw [neg_one_smul]
    have : v = -u := by
      calc v = D + v - D := by abel
        _ = D - u - D := by rw [h]
        _ = -u := by abel
    rw [this, neg_neg]
  have cE : Constructible {A, B, G, D} (A + v) :=
    .circleCircle cA cD cA1 cD ne1 (by rw [dist_eq_norm, add_sub_cancel_left, nv])
      (by rw [dist_eq_norm, dist_eq_norm, show A + v - (D + v) = u by rw [hu]; abel,
        show D - (D + v) = -v by abel, norm_neg, nu, nv])
  have cZ : Constructible {A, B, G, D} (A - v) :=
    .circleCircle cA cD cA2 cD ne2 (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, nv])
      (by rw [dist_eq_norm, dist_eq_norm, show A - v - (D - v) = u by rw [hu]; abel,
        show D - (D - v) = v by abel, nu, nv])
  have cH : Constructible {A, B, G, D} (D + v - u) :=
    .circleCircle cA1 cD cA3 cD ne3
      (by rw [dist_eq_norm, dist_eq_norm, show D + v - u - (D + v) = -u by abel,
        show D - (D + v) = -v by abel, norm_neg, norm_neg, nu, nv])
      (by rw [dist_eq_norm, dist_eq_norm, show D + v - u - (D - u) = v by abel,
        show D - (D - u) = u by abel, nu, nv])
  have nuv : ‖u‖ = ‖v‖ := nu.trans nv.symm
  have hpos : 0 < dist D B / dist D A := div_pos hs0 hr0
  refine ⟨A + v, A - v, D + v - u, cE, cZ, cH, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply huv (-1); rw [neg_one_smul, hu]
    calc A - D = A + v - D - v := by abel
      _ = -v := by rw [h]; abel
  · unfold EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    rw [← hu, show A + v - D = u + v by rw [hu]; abel, hBv,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpos]
    exact c26_angle nuv
  · refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_module, hA]; module
    · intro h; apply huv 1; rw [one_smul, hu]
      calc A - D = A - v - D + v := by abel
        _ = v := by rw [← h]; abel
    · intro h; apply huv 1; rw [one_smul, hu]
      calc A - D = A - (D + v - u) + v - u := by abel
        _ = v := by rw [← h, hu]; abel
  · rw [dist_eq_norm, dist_eq_norm, show D - (A - v) = v - u by rw [hu]; abel,
      show D - (D + v - u) = u - v by abel, norm_sub_rev]
  · rw [show D + v - u - (A - v) = (2 : ℝ) • (v - u) by rw [hu]; module,
      show A + v - D = u + v by rw [hu]; abel, real_inner_smul_left, inner_sub_left,
      inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm u v, nuv]
    ring
  · unfold EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    rw [← hu, show A - v - D = u - v by rw [hu]; abel, show D + v - u - D = v - u by abel, hBv,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hpos]
    exact c26_angle' nuv

/-- `hero-catoptrica-22-21`: For a triangle A, D, G and E strictly between A and G with AE/EG = AD/DG: angle ADE = angle EDG; and if A, D, G are constructible from a set S, AE/EG equals a ratio of two positive distances between points constructible from S. -/
def c27 : Prop :=
  ∀ (S : Set Pt) (A D G E : Pt), AffineIndependent ℝ ![A, D, G] → Sbtw ℝ A E G →
    dist A E / dist E G = dist A D / dist D G →
    ∠ A D E = ∠ E D G ∧
    (Constructible S A → Constructible S D → Constructible S G →
      ∃ P Q R T : Pt, Constructible S P ∧ Constructible S Q ∧ Constructible S R ∧
        Constructible S T ∧ 0 < dist P Q ∧ 0 < dist R T ∧
        dist A E / dist E G = dist P Q / dist R T)

theorem c27_true : c27 := by
  intro S A D G E hT hE hr
  have hAD : A ≠ D := fun h => by
    have := hT.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simp_all
  have hGD : G ≠ D := fun h => by
    have := hT.injective.ne (show (2 : Fin 3) ≠ 1 by decide); simp_all
  have hAG : A ≠ G := fun h => by
    have := hT.injective.ne (show (0 : Fin 3) ≠ 2 by decide); simp_all
  refine ⟨?_, fun hA hD hG => ⟨A, D, D, G, hA, hD, hD, hG, dist_pos.2 hAD, dist_pos.2 hGD.symm, hr⟩⟩
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hEt⟩, hEA, hEG⟩ := hE
  have ht0' : t ≠ 0 := by rintro rfl; apply hEA; rw [← hEt]; simp
  have ht1' : t ≠ 1 := by rintro rfl; apply hEG; rw [← hEt]; simp
  have dAE : dist A E = t * dist A G := by
    rw [← hEt, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht0]
  have dEG : dist E G = (1 - t) * dist A G := by
    rw [← hEt, dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hAG' : dist A G ≠ 0 := dist_ne_zero.2 hAG
  have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1')
  rw [dAE, dEG, mul_div_mul_right _ _ hAG', dist_eq_norm, dist_comm D G, dist_eq_norm] at hr
  set a := A - D with ha
  set g := G - D with hg
  have na : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hAD)
  have ng : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hGD)
  have key : t * ‖g‖ = (1 - t) * ‖a‖ := by
    rw [div_eq_div_iff h1t ng] at hr; linarith
  have hw : E - D = (1 - t) • a + t • g := by
    rw [← hEt, AffineMap.lineMap_apply_module, ha, hg]; module
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [hw]
  set w := (1 - t) • a + t • g
  unfold InnerProductGeometry.angle
  congr 1
  by_cases hw0 : ‖w‖ = 0
  · simp [hw0]
  have i1 : inner ℝ a w = (1 - t) * ‖a‖ ^ 2 + t * inner ℝ a g := by
    simp only [w, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have i2 : inner ℝ w g = (1 - t) * inner ℝ a g + t * ‖g‖ ^ 2 := by
    simp only [w, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [i1, i2, div_eq_div_iff (mul_ne_zero na hw0) (mul_ne_zero hw0 ng)]
  linear_combination (‖w‖ * inner ℝ a g - ‖w‖ * ‖a‖ * ‖g‖) * key

/-- `hero-catoptrica-23`: For mirrors at the vertices of a regular polygon with centre A, a sight line from A to a vertex V reflected at equal angles on the mirror line through V perpendicular to AV returns through A (A lies on the reflected line). -/
def c28 : Prop :=
  ∀ (n : ℕ) (A : Pt) (V : Fin n → Pt) (r : ℝ), 3 ≤ n → 0 < r → Function.Injective V →
    (∀ i, dist A (V i) = r) →
    (∀ i j, dist (V i) (V (finRotate n i)) = dist (V j) (V (finRotate n j))) →
    ∀ i Z, Z ≠ V i →
      (∃ X Y : Pt, inner ℝ (X - V i) (V i - A) = 0 ∧ inner ℝ (Y - V i) (V i - A) = 0 ∧
        Sbtw ℝ X (V i) Y ∧ ∠ A (V i) X = ∠ Z (V i) Y) →
      A ∈ line[ℝ, V i, Z]

theorem c28_true : c28 := by
  intro n A V r _ hr _ hd _ i Z hZ ⟨X, Y, hX, hY, hXY, hang⟩
  have h1 : inner ℝ (A - V i) (X - V i) = 0 := by
    rw [show A - V i = -(V i - A) by abel, inner_neg_left, real_inner_comm, hX, neg_zero]
  have a1 : ∠ A (V i) X = π / 2 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A -ᵥ V i) (X -ᵥ V i)).1 h1
  have a2 : ∠ Z (V i) Y = π / 2 := by rw [← hang]; exact a1
  have h2 : inner ℝ (Z -ᵥ V i) (Y -ᵥ V i) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (Z -ᵥ V i) (Y -ᵥ V i)).2 a2
  have hYV : Y - V i ≠ 0 := sub_ne_zero.2 hXY.ne_right.symm
  have hm : inner ℝ (Y - V i) (A - V i) = 0 := by
    rw [show A - V i = -(V i - A) by abel, inner_neg_right, hY, neg_zero]
  have hz : inner ℝ (Y - V i) (Z - V i) = 0 := by rw [real_inner_comm]; exact h2
  obtain ⟨c, hc⟩ := par2 hYV (sub_ne_zero.2 hZ) hm hz
  exact memLineB.2 ⟨c, by rw [← hc]; abel⟩

/-- **hero-commentary-on-euclid-i-20** (Proclus 323.9-21, the proof of Hero and Porphyry).
"Let there be a triangle ABC. It must be shown that AB, AC are greater than BC." -/
def c29 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist B C < dist A B + dist A C

theorem c29_true : c29 := by
  intro A B C h
  have := (BookI.Prop20_true A B C h).1
  rwa [dist_comm B A] at this

/-- **hero-commentary-on-euclid-i-25** (Proclus 346.12-347.11). "Hero the mechanician shows the
same not by reductio. Let there be triangles ABC, DEF and the same hypotheses [AB, AC equal to DE,
DF, and BC greater than EF] ... therefore the angle BAC is greater than EDF." -/
def c30 : Prop :=
  ∀ A B C D E F : Pt, AffineIndependent ℝ ![A, B, C] → AffineIndependent ℝ ![D, E, F] →
    dist A B = dist D E → dist A C = dist D F → dist E F < dist B C → ∠ E D F < ∠ B A C

theorem c30_true : c30 := BookI.Prop25_true

/- c31: **hero-dioptra-c06-rule** (Hero, *Dioptra* 6). "Since the number of the descent is greater,
the water will flow down ... If the numbers are equal, the points A, B were level ... if the number
of the descent were less, the water cannot flow of itself; we need lifting."
Not statable: a claim about the flow of water. -/

/-- **hero-dioptra-c06-shortest** (Hero, *Dioptra* 6). "The straight line joining the two points
... is the least of all lines having the same ends."
Stated for curves in space: every continuous curve from A to B has length (variation) at least
AB. -/
def c32 : Prop :=
  ∀ (A B : Sp) (γ : ℝ → Sp), Continuous γ → γ 0 = A → γ 1 = B →
    ENNReal.ofReal (dist A B) ≤ eVariationOn γ (Set.Icc 0 1)

theorem c32_true : c32 := by
  intro A B γ _ h0 h1
  rw [← edist_dist, ← h0, ← h1]
  exact eVariationOn.edist_le γ (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)

/-- **hero-dioptra-c08** (Hero, *Dioptra* 8). "C lies in a straight line with A, B on our side;
to BC at right angles from A I draw AD, and another from C, CE, and take on it any E ... and D on
AD in a straight line with B, E. There arises the triangle BCE having AD parallel to CE; therefore
as CE is to AD, so is CB to BA ... let CE be found, say, five times AD; then BC will be five times
BA, so CA is four times AB." -/
def c33 : Prop :=
  ∀ A B C D E : Pt, Sbtw ℝ B A C → ¬ Collinear ℝ {B, C, E} → Sbtw ℝ B D E →
    inner ℝ (E - C) (B - C) = 0 → inner ℝ (D - A) (B - C) = 0 →
    (line[ℝ, A, D]).Parallel (line[ℝ, C, E]) ∧
      dist C E / dist A D = dist C B / dist B A ∧
      (dist C E = 5 * dist A D → dist C A = 4 * dist A B)

theorem c33_true : c33 := by
  intro A B C D E hA hcol hD hE hDA
  obtain ⟨⟨s, ⟨hs0, hs1⟩, hAs⟩, hAB, _⟩ := hA
  obtain ⟨⟨t, ⟨_, _⟩, hDt⟩, _, _⟩ := hD
  have hs0' : s ≠ 0 := by rintro rfl; apply hAB; rw [← hAs]; simp
  have hBC : B ≠ C := by rintro rfl; apply hAB; rw [← hAs]; simp
  have hEC : E ≠ C := by
    rintro rfl; apply hcol
    rw [Set.pair_eq_singleton]; exact collinear_pair ℝ _ _
  obtain ⟨v, hv⟩ : ∃ v : Pt, v = C - B := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Pt, w = E - C := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := by rw [hv]; exact sub_ne_zero.2 hBC.symm
  have hw0 : w ≠ 0 := by rw [hw]; exact sub_ne_zero.2 hEC
  have hE' : inner ℝ w v = 0 := by
    rw [hv, hw, show C - B = -(B - C) by abel, inner_neg_right, hE, neg_zero]
  have hAe : A = B + s • v := by rw [← hAs, AffineMap.lineMap_apply_module, hv]; module
  have hDe : D = B + t • (v + w) := by rw [← hDt, AffineMap.lineMap_apply_module, hv, hw]; module
  have hDA' : D - A = (t - s) • v + t • w := by rw [hAe, hDe]; module
  have hD0 : inner ℝ (D - A) v = 0 := by
    rw [hv, show C - B = -(B - C) by abel, inner_neg_right, hDA, neg_zero]
  rw [hDA', inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hE', mul_zero, add_zero] at hD0
  have nv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have nw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have hts : t = s := by
    rcases mul_eq_zero.1 hD0 with h | h
    · linarith
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) nv
  have hDA2 : D - A = s • (E - C) := by rw [hDA', hts, sub_self, zero_smul, zero_add, hw]
  have dAD : dist A D = s * ‖w‖ := by
    rw [dist_comm, dist_eq_norm, hDA2, ← hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  have dBA : dist B A = s * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, hAe, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs0]
  have dCA : dist C A = (1 - s) * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, show A - C = (s - 1) • v by rw [hAe, hv]; module, norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
  have dCE : dist C E = ‖w‖ := by rw [dist_comm, dist_eq_norm, hw]
  have dCB : dist C B = ‖v‖ := by rw [dist_eq_norm, hv]
  refine ⟨par_of_smul A D C E s hs0' hDA2, ?_, fun h5 => ?_⟩
  · rw [dCE, dAD, dCB, dBA, div_eq_div_iff (mul_ne_zero hs0' nw) (mul_ne_zero hs0' nv)]; ring
  · rw [dCE, dAD] at h5
    have h15 : s = 1 / 5 := by
      have h' : (5 * s - 1) * ‖w‖ = 0 := by linear_combination -h5
      rcases mul_eq_zero.1 h' with h | h
      · linarith
      · exact absurd h nw
    rw [dCA, dist_comm, dBA, h15]; ring

/-- **hero-dioptra-c09** (Hero, *Dioptra* 9). "EZ will be the least breadth of the river; for EZ is
as it were perpendicular to both banks, if we conceive them parallel."
Stated: the banks are the parallel lines through E and through Z with common direction d, and
EZ ⟂ d; then EZ is no longer than any segment from one bank to the other. -/
def c34 : Prop :=
  ∀ E Z d : Pt, d ≠ 0 → inner ℝ (Z - E) d = 0 →
    ∀ x y : ℝ, dist E Z ≤ dist (E + x • d) (Z + y • d)

theorem c34_true : c34 := by
  intro E Z d _ h x y
  rw [dist_eq_norm, dist_eq_norm]
  have hx : E + x • d - (Z + y • d) = (E - Z) + (x - y) • d := by module
  have hi : inner ℝ (E - Z) d = 0 := by
    rw [← neg_sub Z E, inner_neg_left, h, neg_zero]
  have hsq : ‖E - Z‖ ^ 2 ≤ ‖E + x • d - (Z + y • d)‖ ^ 2 := by
    rw [hx, norm_add_sq_real, real_inner_smul_right, hi, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    nlinarith [sq_nonneg (x - y), sq_nonneg ‖d‖]
  nlinarith [norm_nonneg (E - Z), norm_nonneg (E + x • d - (Z + y • d))]

/-- **hero-dioptra-c10a** (Hero, *Dioptra* 10). "BK is at right angles to CD; therefore AC is
parallel to BE ... if the distance CA is equal to BE, I shall declare CE equal to AB ... Let BE be
less than CA by, say, 20 cubits; I cut off from E on BE, on our side, EZ of 20 cubits. Then AC will
be equal to BZ in magnitude, and it is also parallel to it; so AB is both equal and parallel to CZ."
Stated: AC and BE stand at right angles on the line CE, on the same side (A - C = a n,
B - E = b n with n ⟂ CE, a, b > 0); Z is on BE produced beyond E. -/
def c35 : Prop :=
  ∀ (A B C E n : Pt) (a b : ℝ), C ≠ E → n ≠ 0 → inner ℝ n (E - C) = 0 → 0 < a → 0 < b →
    A - C = a • n → B - E = b • n →
    (line[ℝ, A, C]).Parallel (line[ℝ, B, E]) ∧
    (dist C A = dist B E → dist C E = dist A B) ∧
    (dist B E < dist C A → ∀ Z : Pt, Sbtw ℝ B E Z → dist E Z = dist C A - dist B E →
      dist A C = dist B Z ∧ (line[ℝ, A, C]).Parallel (line[ℝ, B, Z]) ∧
      dist A B = dist C Z ∧ (line[ℝ, A, B]).Parallel (line[ℝ, C, Z]))

theorem c35_true : c35 := by
  intro A B C E n a b _ hn _ ha hb hA hB
  have nn : ‖n‖ ≠ 0 := norm_ne_zero_iff.2 hn
  have dCA : dist C A = a * ‖n‖ := by
    rw [dist_comm, dist_eq_norm, hA, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have dBE : dist B E = b * ‖n‖ := by
    rw [dist_eq_norm, hB, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  have h1 : A = C + a • n := by rw [← hA]; abel
  have h2 : B = E + b • n := by rw [← hB]; abel
  refine ⟨par_of_smul A C B E (a / b) (div_pos ha hb).ne' ?_, fun h => ?_, fun h Z hZ hEZ => ?_⟩
  · rw [h1, h2, show C - (C + a • n) = -(a • n) by abel, show E - (E + b • n) = -(b • n) by abel,
      smul_neg, smul_smul, div_mul_cancel₀ _ hb.ne']
  · rw [dCA, dBE] at h
    have hab : a = b := mul_right_cancel₀ nn h
    rw [dist_eq_norm, dist_eq_norm]
    have : A - B = C - E := by rw [h1, h2, hab]; abel
    rw [this]
  · obtain ⟨l, hl, hZE⟩ := sbtw_vec hZ
    have hZE' : Z - E = -(l * b) • n := by
      rw [hZE, ← neg_sub B E, hB, smul_neg, smul_smul, neg_smul]
    have dEZ : dist E Z = l * b * ‖n‖ := by
      rw [dist_comm, dist_eq_norm, hZE', norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (mul_pos hl hb)]
    rw [dEZ, dCA, dBE] at hEZ
    have hlb : l * b = a - b := by
      have := mul_right_cancel₀ nn (show (l * b) * ‖n‖ = (a - b) * ‖n‖ by linarith)
      exact this
    have h3 : Z = E + -(l * b) • n := by rw [← hZE']; abel
    have key : B - A = Z - C := by rw [h1, h2, h3, hlb]; module
    have key2 : Z - B = C - A := by rw [h1, h2, h3, hlb]; module
    refine ⟨?_, par_of_smul A C B Z 1 one_ne_zero (by rw [key2, one_smul]), ?_,
      par_of_smul A B C Z 1 one_ne_zero (by rw [key, one_smul])⟩
    · rw [dist_eq_norm, dist_eq_norm, ← neg_sub C A, ← key2, neg_sub]
    · rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, key]

/-- **hero-dioptra-c10b** (Hero, *Dioptra* 10, second method). "I took from C some part of CA,
for instance a tenth, CD, and the same part of CB, CE; then the line joining D, E will be a tenth
part of AB and parallel to it." -/
def c36 : Prop :=
  ∀ (A B C : Pt) (k : ℕ), AffineIndependent ℝ ![A, B, C] → 2 ≤ k →
    ∀ D E : Pt, D = AffineMap.lineMap C A (1 / (k : ℝ)) → E = AffineMap.lineMap C B (1 / (k : ℝ)) →
      dist D E = dist A B / k ∧ (line[ℝ, D, E]).Parallel (line[ℝ, A, B])

theorem c36_true : c36 := by
  intro A B C k _ hk D E hD hE
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have key : E - D = (1 / (k : ℝ)) • (B - A) := by
    rw [hD, hE, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module
  constructor
  · rw [dist_comm, dist_eq_norm, key, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm, dist_comm]
    ring
  · exact par_of_smul D E A B _ (by positivity) key

/-- **hero-dioptra-c10c** (Hero, *Dioptra* 10, third method). "I set the dioptra at C and took some
part of AC, CD, in a straight line with AC, and likewise the same part of BC, CE, in a straight line
with BC. Then ED will be the same part of AB and parallel to it." -/
def c37 : Prop :=
  ∀ (A B C : Pt) (k : ℕ), AffineIndependent ℝ ![A, B, C] → 2 ≤ k →
    ∀ D E : Pt, D = AffineMap.lineMap C A (-(1 / (k : ℝ))) →
      E = AffineMap.lineMap C B (-(1 / (k : ℝ))) →
      dist E D = dist A B / k ∧ (line[ℝ, E, D]).Parallel (line[ℝ, A, B])

theorem c37_true : c37 := by
  intro A B C k _ hk D E hD hE
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have key : D - E = (1 / (k : ℝ)) • (B - A) := by
    rw [hD, hE, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module
  constructor
  · rw [dist_comm, dist_eq_norm, key, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm, dist_comm]
    ring
  · exact par_of_smul E D A B _ (by positivity) key

/-- **hero-dioptra-c11** (Hero, *Dioptra* 11). "To draw at right angles to a given straight line
from its end, without approaching either the line or the end." With CD parallel to the given line
AB, the dioptra is carried along CD until, sighting at right angles to CD, it sees A; let it be at
E: "AE will be at right angles" (to AB). Stated (the sighting is mechanical, R6): such a point E of
CD exists, and every point E of CD with AE ⟂ CD gives AE ⟂ AB. -/
def c38 : Prop :=
  ∀ A B C D : Pt, A ≠ B → C ≠ D → (line[ℝ, A, B]).Parallel (line[ℝ, C, D]) →
    line[ℝ, A, B] ≠ line[ℝ, C, D] →
    (∃ E : Pt, E ∈ line[ℝ, C, D] ∧ inner ℝ (A - E) (D - C) = 0) ∧
    ∀ E ∈ line[ℝ, C, D], inner ℝ (A - E) (D - C) = 0 → inner ℝ (A - E) (B - A) = 0

theorem c38_true : c38 := by
  intro A B C D _ hCD hpar _
  have hdir : B - A ∈ (line[ℝ, C, D]).direction := by
    rw [← hpar.direction_eq, direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (by simp) (by simp)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
  obtain ⟨k, hk⟩ := hdir
  have nCD : ‖D - C‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hCD.symm)
  refine ⟨⟨AffineMap.lineMap C D (inner ℝ (A - C) (D - C) / ‖D - C‖ ^ 2),
    AffineMap.lineMap_mem_affineSpan_pair _ _ _, ?_⟩, fun E _ hE => ?_⟩
  · rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      show A - ((inner ℝ (A - C) (D - C) / ‖D - C‖ ^ 2) • (D - C) + C) =
        (A - C) - (inner ℝ (A - C) (D - C) / ‖D - C‖ ^ 2) • (D - C) by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 nCD), sub_self]
  · rw [← hk, vsub_eq_sub, show C - D = -(D - C) by abel, smul_neg, inner_neg_right,
      real_inner_smul_right, hE, mul_zero, neg_zero]

/-- **hero-dioptra-c12** (Hero, *Dioptra* 12). In the vertical plane of the sight line: "let the
line of sight through the staffs ZH, ΘK be in a straight line with A ... HΞ, KO drawn parallel to
BΛ ... let HΞ be found, say, five times ΞK ... so KO will also be five times OA. And since we know
KO, we shall have AO; and we have OΠ, for it is equal to KN, so that we shall have the whole AΠ,
the perpendicular on the plane through us."
Stated in that vertical plane (coordinate 0 horizontal, away from the observer; coordinate 1 the
height): the staff tops H, K and the point A in a straight line, rising; then KO : OA = HΞ : ΞK
(with the five-to-one example), and the height of A above the level of B is AO + KN, where
AO = KO · ΞK / HΞ and KN is the height of K above B. -/
def c39 : Prop :=
  ∀ B H K A : Pt, H 0 < K 0 → K 0 < A 0 → H 1 < K 1 → K 1 < A 1 → Collinear ℝ {H, K, A} →
    (A 0 - K 0) / (A 1 - K 1) = (K 0 - H 0) / (K 1 - H 1) ∧
    (K 0 - H 0 = 5 * (K 1 - H 1) → A 0 - K 0 = 5 * (A 1 - K 1)) ∧
    A 1 - B 1 = (A 0 - K 0) * (K 1 - H 1) / (K 0 - H 0) + (K 1 - B 1)

theorem c39_true : c39 := by
  intro B H K A h1 h2 h3 h4 hc
  have x := col_cross hc
  refine ⟨?_, fun h5 => ?_, ?_⟩
  · rw [div_eq_div_iff (sub_pos.2 h4).ne' (sub_pos.2 h3).ne']
    linear_combination -x
  · rw [h5] at x
    have : (K 1 - H 1) * (5 * (A 1 - K 1) - (A 0 - K 0)) = 0 := by linear_combination x
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · have q : (A 0 - K 0) * (K 1 - H 1) / (K 0 - H 0) = A 1 - K 1 := by
      rw [div_eq_iff (sub_pos.2 h1).ne']
      linear_combination -x
    rw [q]; ring

/-- **hero-dioptra-c13a** (Hero, *Dioptra* 13). "Given two visible points, to find the
perpendicular from one of them to the plane through the other parallel to the horizon ... let the
perpendicular from A to the plane through us be CA, and that from B be BD; and through A let AE be
drawn parallel to CD, and let it cut BD at E; then the required perpendicular is BE."
Stated: C, D are the feet of A, B on the horizontal plane at height `h₀`; E on the vertical BD with
AE parallel to CD lies at the height of A, is the foot of B on the horizontal plane through A, and
BE is the difference of the heights. -/
def c40 : Prop :=
  ∀ (A B E : Sp) (h₀ : ℝ), foot A h₀ ≠ foot B h₀ → E ∈ line[ℝ, B, foot B h₀] →
    (∃ t : ℝ, E - A = t • (foot B h₀ - foot A h₀)) →
    E 2 = A 2 ∧ E = foot B (A 2) ∧ dist B E = |B 2 - A 2|

theorem c40_true : c40 := by
  intro A B E h₀ _ hE ⟨t, ht⟩
  obtain ⟨s, hs⟩ := memLineB.1 hE
  have c2 := congrArg (fun x : Sp => x 2) ht
  simp only [foot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, up2,
    mul_one] at c2
  have e2 : E 2 = A 2 := by linear_combination c2
  have hs' : E = B + (s * (h₀ - B 2)) • up := by rw [hs, foot]; module
  have d2 := congrArg (fun x : Sp => x 2) hs'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, up2, mul_one] at d2
  have hk : s * (h₀ - B 2) = A 2 - B 2 := by linarith
  have hfoot : E = foot B (A 2) := by rw [hs', hk, foot]
  refine ⟨e2, hfoot, ?_⟩
  rw [hfoot, foot, dist_eq_norm, show B - (B + (A 2 - B 2) • up) = (B 2 - A 2) • up by module,
    norm_smul, up_norm, mul_one, Real.norm_eq_abs]

/-- **hero-dioptra-c13b** (Hero, *Dioptra* 13). "It is possible to find how great the straight
line joining two visible points is, since the perpendicular from one to the horizontal plane
through the other is given, and the distance between them is given, and these are at right
angles; so the hypotenuse, which joins the given points, is given."
Stated: if the angle AEB is right, AB = √(AE² + EB²). -/
def c41 : Prop :=
  ∀ A B E : Sp, ∠ A E B = π / 2 → dist A B = Real.sqrt (dist A E ^ 2 + dist E B ^ 2)

theorem c41_true : c41 := by
  intro A B E h
  have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A E B).2 h
  rw [dist_comm E B, show dist A E ^ 2 + dist B E ^ 2 = dist A B ^ 2 by nlinarith [this]]
  exact (Real.sqrt_sq dist_nonneg).symm

/-- **hero-dioptra-c13c** (Hero, *Dioptra* 13). "Through A let AE be parallel to ΓΔ, which is
parallel to HZ ... from Z let ZΘ stand at right angles to the horizon; it is then parallel to ΔB;
and let HZ be to ZΘ as AE to EB; the joined HΘ will be parallel to AB."
Stated: AE ⟂ EB; HZ in the direction of AE, ZΘ in the direction of EB (Θ written T). -/
def c42 : Prop :=
  ∀ (A B E H Z T : Sp) (l m : ℝ), A ≠ E → B ≠ E → inner ℝ (A - E) (B - E) = 0 → 0 < l → 0 < m →
    Z - H = l • (E - A) → T - Z = m • (B - E) →
    dist H Z / dist Z T = dist A E / dist E B → (line[ℝ, H, T]).Parallel (line[ℝ, A, B])

theorem c42_true : c42 := by
  intro A B E H Z T l m hAE hBE _ hl hm h1 h2 hr
  have nAE : dist A E ≠ 0 := dist_ne_zero.2 hAE
  have nEB : dist E B ≠ 0 := dist_ne_zero.2 hBE.symm
  have dHZ : dist H Z = l * dist A E := by
    rw [dist_comm, dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_pos hl, ← dist_eq_norm,
      dist_comm]
  have dZT : dist Z T = m * dist E B := by
    rw [dist_comm, dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hm, ← dist_eq_norm,
      dist_comm]
  rw [dHZ, dZT, div_eq_div_iff (mul_ne_zero hm.ne' nEB) nEB] at hr
  have hlm : l = m := by
    have : (l - m) * (dist A E * dist E B) = 0 := by linear_combination hr
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (mul_ne_zero nAE nEB)
  have key : T - H = l • (B - A) := by
    rw [show T - H = (T - Z) + (Z - H) by abel, h1, h2, hlm]; module
  exact par_of_smul H T A B l hl.ne' key

/- c43: **hero-dioptra-c13d** (Hero, *Dioptra* 13). "From what has been taught it is clear that it is
possible, a mountain being given, to find the perpendicular from its summit to the plane through
us parallel to the horizon, without approaching the mountain ..."
Not statable: a claim about what can be measured in the field. -/

/-- **hero-dioptra-c14** (Hero, *Dioptra* 14). In the vertical plane of the sight line to the point
B at the bottom of the ditch: "through N let NP be drawn parallel to ΔO ... let NP be found, say,
four times PΞ; then BΠ will also be four times ΞΠ ... so we can find ΞΠ, for it is a fourth part of
BΠ. And we have ΞO too; so that we shall have OΠ, that is the perpendicular AB."
Stated in that vertical plane (coordinate 0 horizontal, coordinate 1 the height): the staff tops
N, Ξ and the point B in a straight line, descending; then BΠ : ΞΠ = NP : PΞ (with the four-to-one
example), and the depth of B below the level of Δ is ΞΠ − ΞO, where ΞΠ = BΠ · PΞ / NP and ΞO is
the height of Ξ above Δ (Ξ written Ξ, Δ written D). -/
def c44 : Prop :=
  ∀ D N Ξ B : Pt, N 0 < Ξ 0 → Ξ 0 < B 0 → B 1 < Ξ 1 → Ξ 1 < N 1 → Collinear ℝ {N, Ξ, B} →
    (B 0 - Ξ 0) / (Ξ 1 - B 1) = (Ξ 0 - N 0) / (N 1 - Ξ 1) ∧
    (Ξ 0 - N 0 = 4 * (N 1 - Ξ 1) → B 0 - Ξ 0 = 4 * (Ξ 1 - B 1)) ∧
    D 1 - B 1 = (B 0 - Ξ 0) * (N 1 - Ξ 1) / (Ξ 0 - N 0) - (Ξ 1 - D 1)

theorem c44_true : c44 := by
  intro D N Ξ B h1 h2 h3 h4 hc
  have x := col_cross hc
  refine ⟨?_, fun h5 => ?_, ?_⟩
  · rw [div_eq_div_iff (sub_pos.2 h3).ne' (sub_pos.2 h4).ne']
    linear_combination x
  · rw [h5] at x
    have : (N 1 - Ξ 1) * (4 * (Ξ 1 - B 1) - (B 0 - Ξ 0)) = 0 := by linear_combination -x
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · have q : (B 0 - Ξ 0) * (N 1 - Ξ 1) / (Ξ 0 - N 0) = Ξ 1 - B 1 := by
      rw [div_eq_iff (sub_pos.2 h1).ne']
      linear_combination x
    rw [q]; ring

/-- **hero-dioptra-c15** (Hero, *Dioptra* 15). "Let BN be found, say, five times ΔN ... taking on
BE any point O, and drawing OΞ at right angles to BO, we shall make OΞ a fifth part of BO; and BΞ
will be pointing toward B [sic; read Δ]. Likewise again, setting ΠΡ a fifth part of ΔΡ, we shall
have ΔΠ pointing toward Δ [sic; read B]." (The traverse makes ΔM parallel to BE.)
Stated generally for both mouths: ΔN ⟂ BN. At B: O on the ray BN, OΞ parallel to NΔ and in its
direction, with BO : OΞ = BN : ΔN; then Ξ lies on the ray from B through Δ. At Δ: Ρ on the ray from
Δ parallel to NB, ΡΠ parallel to ΔN and toward the line BN, with ΔΡ : ΡΠ = BN : ΔN; then Π lies on
the ray from Δ through B (Δ written D, Ξ written X, Ρ written P, Π written Q). -/
def c45 : Prop :=
  ∀ B D N : Pt, N ≠ B → D ≠ N → inner ℝ (D - N) (N - B) = 0 →
    (∀ (O X : Pt) (ν μ : ℝ), 0 < ν → 0 < μ → O - B = ν • (N - B) → X - O = μ • (D - N) →
      dist B O / dist O X = dist B N / dist D N → ∃ t : ℝ, 0 < t ∧ X - B = t • (D - B)) ∧
    (∀ (P Q : Pt) (ν μ : ℝ), 0 < ν → 0 < μ → P - D = ν • (B - N) → Q - P = μ • (N - D) →
      dist D P / dist P Q = dist B N / dist D N → ∃ t : ℝ, 0 < t ∧ Q - D = t • (B - D))

private lemma c45_end (B D N O X : Pt) (ν μ : ℝ) (hNB : N ≠ B) (hDN : D ≠ N) (hν : 0 < ν)
    (hμ : 0 < μ) (h1 : O - B = ν • (N - B)) (h2 : X - O = μ • (D - N))
    (hr : dist B O / dist O X = dist B N / dist D N) : ∃ t : ℝ, 0 < t ∧ X - B = t • (D - B) := by
  have nBN : dist B N ≠ 0 := dist_ne_zero.2 hNB.symm
  have nDN : dist D N ≠ 0 := dist_ne_zero.2 hDN
  have dBO : dist B O = ν * dist B N := by
    rw [dist_comm, dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_pos hν, ← dist_eq_norm,
      dist_comm]
  have dOX : dist O X = μ * dist D N := by
    rw [dist_comm, dist_eq_norm, h2, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, ← dist_eq_norm]
  rw [dBO, dOX, div_eq_div_iff (mul_ne_zero hμ.ne' nDN) nDN] at hr
  have hνμ : ν = μ := by
    have : (ν - μ) * (dist B N * dist D N) = 0 := by linear_combination hr
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (mul_ne_zero nBN nDN)
  refine ⟨ν, hν, ?_⟩
  rw [show X - B = (X - O) + (O - B) by abel, h1, h2, hνμ]; module

theorem c45_true : c45 := by
  intro B D N hNB hDN _
  refine ⟨fun O X ν μ hν hμ h1 h2 hr => c45_end B D N O X ν μ hNB hDN hν hμ h1 h2 hr,
    fun P Q ν μ hν hμ h1 h2 hr => ?_⟩
  -- the same figure seen from Δ, with N' = Δ + (B - N) in place of N
  have hN' : D + (B - N) ≠ D := by
    intro h; apply hNB; have : B - N = 0 := by
      calc B - N = D + (B - N) - D := by abel
        _ = 0 := by rw [h, sub_self]
    exact (sub_eq_zero.1 this).symm
  have hBN' : B ≠ D + (B - N) := by
    intro h; apply hDN; have : D - N = 0 := by
      calc D - N = D + (B - N) - B := by abel
        _ = 0 := by rw [← h, sub_self]
    exact sub_eq_zero.1 this
  refine c45_end D B (D + (B - N)) P Q ν μ hN' hBN' hν hμ
    (by rw [h1]; module) (by rw [h2]; module) ?_
  rw [hr, dist_eq_norm D (D + (B - N)), dist_eq_norm B (D + (B - N)), dist_eq_norm B N,
      dist_eq_norm D N, show D - (D + (B - N)) = N - B by abel,
      show B - (D + (B - N)) = N - D by abel, norm_sub_rev N B, norm_sub_rev N D]

/-- **hero-dioptra-c16** (Hero, *Dioptra* 16). Sinking shafts onto a straight conduit with ends
A, B: staffs stand at A and at C on AB produced; the dioptra's sight is set so that both staffs are
seen through it, and a staff MN carried before the dioptra is moved until it too is seen through
the same sight: "and the point M will lie vertically above the conduit."
Stated (the mathematics): a point M in the vertical plane through A and C (C on the line AB, not
vertically above A) lies vertically above a point of the line AB. -/
def c46 : Prop :=
  ∀ A B C M : Sp, A ≠ B → C ∈ line[ℝ, A, B] → (A 0 ≠ C 0 ∨ A 1 ≠ C 1) →
    (M 0 - A 0) * (C 1 - A 1) = (M 1 - A 1) * (C 0 - A 0) →
    ∃ X ∈ line[ℝ, A, B], X 0 = M 0 ∧ X 1 = M 1

theorem c46_true : c46 := by
  intro A B C M _ hC hne hM
  obtain ⟨c, hc⟩ := memLineB.1 hC
  have c0 : C 0 = A 0 + c * (B 0 - A 0) := by
    rw [hc]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have c1 : C 1 = A 1 + c * (B 1 - A 1) := by
    rw [hc]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hc0 : c ≠ 0 := by
    rintro rfl; rcases hne with h | h
    · exact h (by rw [c0, zero_mul, add_zero])
    · exact h (by rw [c1, zero_mul, add_zero])
  rw [c0, c1] at hM
  have key : (M 0 - A 0) * (B 1 - A 1) = (M 1 - A 1) * (B 0 - A 0) := by
    have : c * ((M 0 - A 0) * (B 1 - A 1) - (M 1 - A 1) * (B 0 - A 0)) = 0 := by
      linear_combination hM
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hc0
    · linear_combination h'
  rcases hne with h | h
  · have hb : B 0 - A 0 ≠ 0 := by intro hb; apply h; rw [c0, hb, mul_zero, add_zero]
    refine ⟨A + ((M 0 - A 0) / (B 0 - A 0)) • (B - A), memLineB.2 ⟨_, rfl⟩, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hb]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, key, mul_div_assoc, div_self hb]; ring
  · have hb : B 1 - A 1 ≠ 0 := by intro hb; apply h; rw [c1, hb, mul_zero, add_zero]
    refine ⟨A + ((M 1 - A 1) / (B 1 - A 1)) • (B - A), memLineB.2 ⟨_, rfl⟩, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, ← key, mul_div_assoc, div_self hb]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hb]; ring

/-- **hero-dioptra-c17** (Hero, *Dioptra* 17). "To lay out a harbour on a given segment of a circle,
its ends being given": the arc is traced on the ground by sighting along the rim of the dioptra's
disc, on which an arc similar to the given segment CDE is marked.
Stated (a mechanical construction, R6: the points exist): on any given ends A, B there is a circle
(centre O through A and B) with a point T on it, distinct from A and B, whose angle ATB equals the
angle CDE of the given segment, so that the segment ATB is similar to it (Euclid III def. 11). -/
def c47 : Prop :=
  ∀ A B C D E : Pt, A ≠ B → ¬ Collinear ℝ {C, D, E} →
    ∃ O T : Pt, dist A O = dist B O ∧ dist T O = dist A O ∧ T ≠ A ∧ T ≠ B ∧ ∠ A T B = ∠ C D E

private lemma c47_cos {v w : Pt} (l : ℝ) (hvw : inner ℝ v w = 0) (nw : ‖w‖ ^ 2 = ‖v‖ ^ 2)
    (hv : v ≠ 0) :
    inner ℝ ((-1 / 2 : ℝ) • v + (-l) • w) ((1 / 2 : ℝ) • v + (-l) • w) /
        (‖(-1 / 2 : ℝ) • v + (-l) • w‖ * ‖(1 / 2 : ℝ) • v + (-l) • w‖) =
      (l ^ 2 - 1 / 4) / (l ^ 2 + 1 / 4) := by
  have hN : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have hX2 : ‖(-1 / 2 : ℝ) • v + (-l) • w‖ ^ 2 = (l ^ 2 + 1 / 4) * ‖v‖ ^ 2 := by
    rw [nsqB hvw, nw]; ring
  have hY2 : ‖(1 / 2 : ℝ) • v + (-l) • w‖ ^ 2 = (l ^ 2 + 1 / 4) * ‖v‖ ^ 2 := by
    rw [nsqB hvw, nw]; ring
  have hY : ‖(1 / 2 : ℝ) • v + (-l) • w‖ = ‖(-1 / 2 : ℝ) • v + (-l) • w‖ :=
    sqrt_eqB (by rw [hX2, hY2])
  have e := norm_sub_sq_real ((-1 / 2 : ℝ) • v + (-l) • w) ((1 / 2 : ℝ) • v + (-l) • w)
  rw [show (-1 / 2 : ℝ) • v + (-l) • w - ((1 / 2 : ℝ) • v + (-l) • w) = -v by module, norm_neg,
    hX2, hY2] at e
  have hin : inner ℝ ((-1 / 2 : ℝ) • v + (-l) • w) ((1 / 2 : ℝ) • v + (-l) • w) =
      (l ^ 2 - 1 / 4) * ‖v‖ ^ 2 := by linear_combination e / 2
  rw [hin, hY, ← sq, hX2, mul_div_mul_right _ _ hN.ne']

theorem c47_true : c47 := by
  intro A B C D E hAB hcol
  have h0 : 0 < ∠ C D E := angle_pos_of_not_collinear hcol
  have hπ : ∠ C D E < π := angle_lt_pi_of_not_collinear hcol
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = ∠ C D E := ⟨_, rfl⟩
  rw [← hθ] at h0 hπ ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos θ := ⟨_, rfl⟩
  have hc1 : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hπ.le h0
    rwa [Real.cos_zero, ← hc] at this
  have hc2 : -1 < c := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (le_refl π) hπ
    rwa [Real.cos_pi, ← hc] at this
  obtain ⟨v, rfl⟩ : ∃ v, B = A + v := ⟨B - A, by abel⟩
  have hv : v ≠ 0 := by rintro rfl; apply hAB; rw [add_zero]
  obtain ⟨w, hvw, nw⟩ : ∃ w : Pt, inner ℝ v w = 0 ∧ ‖w‖ ^ 2 = ‖v‖ ^ 2 :=
    ⟨!₂[-(v 1), v 0], by rw [inner2]; simp <;> ring,
      by rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner2, inner2]; simp <;> ring⟩
  have hN : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  obtain ⟨q, hq⟩ : ∃ q, q = (1 + c) / (4 * (1 - c)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; apply div_pos <;> linarith
  obtain ⟨l, hl⟩ : ∃ l, l = Real.sqrt q := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact Real.sqrt_pos.2 hq0
  have hl2 : l ^ 2 = q := by rw [hl]; exact Real.sq_sqrt hq0.le
  obtain ⟨k, hk⟩ : ∃ k, k = (l ^ 2 - 1 / 4) / (2 * l) := ⟨_, rfl⟩
  have hl0' : l ≠ 0 := hl0.ne'
  have hk' : 2 * l * k = l ^ 2 - 1 / 4 := by rw [hk]; field_simp
  refine ⟨A + (1 / 2 : ℝ) • v + k • w, A + (1 / 2 : ℝ) • v + l • w, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm,
      show A - (A + (1 / 2 : ℝ) • v + k • w) = (-1 / 2 : ℝ) • v + (-k) • w by module,
      show A + v - (A + (1 / 2 : ℝ) • v + k • w) = (1 / 2 : ℝ) • v + (-k) • w by module]
    apply sqrt_eqB
    rw [nsqB hvw, nsqB hvw]; ring
  · rw [dist_eq_norm, dist_eq_norm,
      show A + (1 / 2 : ℝ) • v + l • w - (A + (1 / 2 : ℝ) • v + k • w) = (0 : ℝ) • v + (l - k) • w by
        module,
      show A - (A + (1 / 2 : ℝ) • v + k • w) = (-1 / 2 : ℝ) • v + (-k) • w by module]
    apply sqrt_eqB
    rw [nsqB hvw, nsqB hvw, nw]
    linear_combination (-‖v‖ ^ 2) * hk'
  · intro h
    have h' : ‖(1 / 2 : ℝ) • v + l • w‖ ^ 2 = 0 := by
      rw [show (1 / 2 : ℝ) • v + l • w = A + (1 / 2 : ℝ) • v + l • w - A by abel, h]; simp
    rw [nsqB hvw, nw] at h'
    nlinarith [mul_nonneg (sq_nonneg l) hN.le]
  · intro h
    have h' : ‖(-1 / 2 : ℝ) • v + l • w‖ ^ 2 = 0 := by
      rw [show (-1 / 2 : ℝ) • v + l • w = A + (1 / 2 : ℝ) • v + l • w - (A + v) by module, h]
      simp
    rw [nsqB hvw, nw] at h'
    nlinarith [mul_nonneg (sq_nonneg l) hN.le]
  · unfold EuclideanGeometry.angle InnerProductGeometry.angle
    simp only [vsub_eq_sub]
    rw [show A - (A + (1 / 2 : ℝ) • v + l • w) = (-1 / 2 : ℝ) • v + (-l) • w by module,
      show A + v - (A + (1 / 2 : ℝ) • v + l • w) = (1 / 2 : ℝ) • v + (-l) • w by module]
    have h1c : (1 : ℝ) - c ≠ 0 := (sub_pos.2 hc1).ne'
    have hq' : q * (4 * (1 - c)) = 1 + c := by
      rw [hq, div_mul_cancel₀ _ (mul_ne_zero four_ne_zero h1c)]
    have hfrac : (q - 1 / 4) / (q + 1 / 4) = c := by
      rw [div_eq_iff (ne_of_gt (by linarith))]
      linear_combination hq' / 4
    rw [c47_cos l hvw nw hv, hl2, hfrac, hc]
    exact Real.arccos_cos h0.le hπ.le

/-- **hero-dioptra-c17-cone** (Hero, *Dioptra* 17). "That the line BΘA is an arc of a circle and
similar to ΓΔΕ is clear: for there arises a cone whose base is the circle ΓΔΕ, vertex the point Z,
and sides the lines falling from the point on the circumference ΓΔΕ; and it is cut by a plane
parallel to the base ... so the line BΘA is an arc of a circle and similar to ΓΔΕ."
Stated: the base plane is {X | ⟪X, n⟫ = h} and the cutting plane {X | ⟪X, n⟫ = h'} (h' ≠ h, the
vertex V on neither); the sides are the lines from V through the points of the arc. The section of
the sides through any arc of the base circle is the image of that arc under the homothety with
centre V and ratio k, and lies on the circle with centre the image of O and radius |k| r. -/
def c48 : Prop :=
  ∀ (V O n : Sp) (r h h' : ℝ), n ≠ 0 → 0 < r → inner ℝ O n = h → inner ℝ V n ≠ h →
    inner ℝ V n ≠ h' → h ≠ h' →
    ∀ arc ⊆ {P : Sp | inner ℝ P n = h ∧ dist P O = r},
      let k := (h' - inner ℝ V n) / (h - inner ℝ V n)
      {X : Sp | inner ℝ X n = h' ∧ ∃ P ∈ arc, ∃ t : ℝ, X = V + t • (P - V)} =
          AffineMap.homothety V k '' arc ∧
        ∀ P ∈ arc, dist (AffineMap.homothety V k P) (AffineMap.homothety V k O) = |k| * r

theorem c48_true : c48 := by
  intro V O n r h h' _ _ _ hV _ _ arc harc k
  have hd : h - inner ℝ V n ≠ 0 := sub_ne_zero.2 (Ne.symm hV)
  have hk : k * (h - inner ℝ V n) = h' - inner ℝ V n := by
    simp only [k]; field_simp
  have hom : ∀ P : Sp, AffineMap.homothety V k P = V + k • (P - V) := by
    intro P; rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  constructor
  · ext X
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hX, P, hP, t, rfl⟩
      have hPn := (harc hP).1
      rw [inner_add_left, real_inner_smul_left, inner_sub_left, hPn] at hX
      have ht : t = k := by
        have : (t - k) * (h - inner ℝ V n) = 0 := by linear_combination hX - hk
        rcases mul_eq_zero.1 this with h0 | h0
        · linarith
        · exact absurd h0 hd
      exact ⟨P, hP, by rw [hom, ht]⟩
    · rintro ⟨P, hP, rfl⟩
      refine ⟨?_, P, hP, k, hom P⟩
      rw [hom, inner_add_left, real_inner_smul_left, inner_sub_left, (harc hP).1]
      linear_combination hk
  · intro P hP
    rw [hom, hom, dist_eq_norm, show V + k • (P - V) - (V + k • (O - V)) = k • (P - O) by module,
      norm_smul, Real.norm_eq_abs, ← dist_eq_norm, (harc hP).2]

/-- **hero-dioptra-c19** (Hero, *Dioptra* 19). "To slope a piece of ground at a given angle so that
its slope points to one given point, the place being given as an equilateral parallelogram ABΓΔ":
at A, B, Δ stand at right angles AΘ, BK, ΔΛ, with AΘ to AΓ as the tangent of the given angle, and
BK = ΔΛ to ΓM likewise, M the foot of the perpendicular from B on AΓ. "The plane ΘKΓΛ will be
inclined to ABΓΔ at the angle ΘΓA, that is EZH."
Stated (the mathematics; the ground horizontal at height 0, `up` the upward unit vector): the
angle ΘΓA is the given angle α, and Θ, K, Γ, Λ lie in one plane of slope tan α, falling toward Γ
(its gradient points from Γ toward A). -/
def c49 : Prop :=
  ∀ (A B C D M : Sp) (α : ℝ), A 2 = 0 → B 2 = 0 → C 2 = 0 → D 2 = 0 → A + C = B + D →
    dist A B = dist B C → ¬ Collinear ℝ {A, B, C} → 0 < α → α < π / 2 →
    M ∈ line[ℝ, A, C] → inner ℝ (B - M) (C - A) = 0 →
    ∠ (A + (dist A C * Real.tan α) • up) C A = α ∧
    ∃ a b c : ℝ,
      (∀ X ∈ ({A + (dist A C * Real.tan α) • up, B + (dist C M * Real.tan α) • up, C,
          D + (dist C M * Real.tan α) • up} : Set Sp), X 2 = a * X 0 + b * X 1 + c) ∧
      Real.sqrt (a ^ 2 + b ^ 2) = Real.tan α ∧
        ∃ μ : ℝ, 0 < μ ∧ a = μ * (A 0 - C 0) ∧ b = μ * (A 1 - C 1)

/-- **hero-dioptra-c20** (Hero, *Dioptra* 20). Finding the point of the surface above a given point
M of a tunnel: plumb lines hang down the shafts; a straight line through the points O, N of the
surface is copied below as the line ΠΞΣ through the plumbed points Π, Ξ, and ΟΡ is made equal to
ΠΣ; then triangles are copied from the tunnel to the surface, equal and similarly placed.
Stated (the mathematics; the surface level lies `c` above the tunnel level): a length laid off
along the line through the plumbed points lands vertically above the corresponding point below;
and a triangle copied on the level above, equal and with the same orientation, on a side vertically
above the side below, has its third vertex vertically above the third vertex below. -/
def c50 : Prop :=
  (∀ (Q₁ Ξ S₁ O N R : Sp) (c t t' : ℝ), Q₁ ≠ Ξ → O = Q₁ + c • up → N = Ξ + c • up → 0 ≤ t →
    0 ≤ t' → S₁ = Q₁ + t • (Ξ - Q₁) → R = O + t' • (N - O) → dist O R = dist Q₁ S₁ →
    R = S₁ + c • up) ∧
  (∀ (X Y Z X' Y' Z' : Sp) (c : ℝ), X 2 = Y 2 → Z 2 = X 2 → X ≠ Y → X' = X + c • up →
    Y' = Y + c • up → Z' 2 = X' 2 → dist Z' X' = dist Z X → dist Z' Y' = dist Z Y →
    (0 < orient X Y Z ↔ 0 < orient X' Y' Z') → (orient X Y Z < 0 ↔ orient X' Y' Z' < 0) →
    Z' = Z + c • up)

private lemma dist3 (P Q : Sp) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 + (P 2 - Q 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

private lemma sign_sq {d d' : ℝ} (hsq : d' ^ 2 = d ^ 2) (hp : 0 < d ↔ 0 < d')
    (hn : d < 0 ↔ d' < 0) : d' = d := by
  rcases lt_trichotomy d 0 with h | h | h
  · have h' := hn.1 h
    have : (d' - d) * (d' + d) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 this with k | k <;> linarith
  · subst h
    have : d' ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · have h' := hp.1 h
    have : (d' - d) * (d' + d) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 this with k | k <;> linarith

private lemma shift (P : Sp) (c : ℝ) :
    (P + c • up) 0 = P 0 ∧ (P + c • up) 1 = P 1 ∧ (P + c • up) 2 = P 2 + c := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, up0, up1, up2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma c50_tri (X Y Z X' Y' Z' : Sp) (c : ℝ) (hXY : X 2 = Y 2) (hZX : Z 2 = X 2)
    (hne : X ≠ Y) (hX' : X' = X + c • up) (hY' : Y' = Y + c • up) (hZ' : Z' 2 = X' 2)
    (hd1 : dist Z' X' = dist Z X) (hd2 : dist Z' Y' = dist Z Y)
    (hpos : 0 < orient X Y Z ↔ 0 < orient X' Y' Z') (hneg : orient X Y Z < 0 ↔ orient X' Y' Z' < 0) :
    Z' = Z + c • up := by
  obtain ⟨x0, x1, x2⟩ := shift X c
  obtain ⟨y0, y1, y2⟩ := shift Y c
  rw [← hX'] at x0 x1 x2
  rw [← hY'] at y0 y1 y2
  rw [x2] at hZ'
  have e1 : dist Z' X' ^ 2 = dist Z X ^ 2 := by rw [hd1]
  have e2 : dist Z' Y' ^ 2 = dist Z Y ^ 2 := by rw [hd2]
  rw [dist3, dist3, x0, x1, x2, hZ', hZX] at e1
  rw [dist3, dist3, y0, y1, y2, hZ', hZX, hXY] at e2
  simp only [orient, x0, x1, y0, y1] at hpos hneg
  have hs : (Y 0 - X 0) * (Z' 0 - X 0) + (Y 1 - X 1) * (Z' 1 - X 1) =
      (Y 0 - X 0) * (Z 0 - X 0) + (Y 1 - X 1) * (Z 1 - X 1) := by
    linear_combination (e1 - e2) / 2
  have hsq : ((Y 0 - X 0) * (Z' 1 - X 1) - (Y 1 - X 1) * (Z' 0 - X 0)) ^ 2 =
      ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) ^ 2 := by
    linear_combination ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) * e1 -
      ((Y 0 - X 0) * (Z' 0 - X 0) + (Y 1 - X 1) * (Z' 1 - X 1) +
        ((Y 0 - X 0) * (Z 0 - X 0) + (Y 1 - X 1) * (Z 1 - X 1))) * hs
  have hdd := sign_sq hsq hpos hneg
  have hU : (Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2 ≠ 0 := by
    intro h
    have h0 : (Y 0 - X 0) ^ 2 = 0 := by linarith [sq_nonneg (Y 0 - X 0), sq_nonneg (Y 1 - X 1)]
    have h1 : (Y 1 - X 1) ^ 2 = 0 := by linarith [sq_nonneg (Y 0 - X 0), sq_nonneg (Y 1 - X 1)]
    have h0' := pow_eq_zero_iff two_ne_zero |>.1 h0
    have h1' := pow_eq_zero_iff two_ne_zero |>.1 h1
    apply hne
    ext i; fin_cases i <;> (try simp) <;> linarith
  have ha : ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) * (Z' 0 - Z 0) = 0 := by
    linear_combination (Y 0 - X 0) * hs - (Y 1 - X 1) * hdd
  have hb : ((Y 0 - X 0) ^ 2 + (Y 1 - X 1) ^ 2) * (Z' 1 - Z 1) = 0 := by
    linear_combination (Y 1 - X 1) * hs + (Y 0 - X 0) * hdd
  have ha' := (mul_eq_zero.1 ha).resolve_left hU
  have hb' := (mul_eq_zero.1 hb).resolve_left hU
  obtain ⟨z0, z1, z2⟩ := shift Z c
  ext i; fin_cases i
  · show Z' 0 = (Z + c • up) 0
    rw [z0]; linarith
  · show Z' 1 = (Z + c • up) 1
    rw [z1]; linarith
  · show Z' 2 = (Z + c • up) 2
    rw [z2, hZ', hZX]

private lemma inner3 (u v : Sp) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  try ring

theorem c49_true : c49 := by
  intro A B C D M α hA2 hB2 hC2 hD2 hpar hrh hcol hα0 hα1 hM hBM
  have hAC : A ≠ C := by
    rintro rfl; apply hcol; rw [Set.insert_comm, Set.pair_eq_singleton]; exact collinear_pair ℝ _ _
  have hL : 0 < dist A C := dist_pos.2 hAC
  have hL' : dist A C ≠ 0 := hL.ne'
  have hτ : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1
  have hμ : Real.tan α / dist A C * dist A C = Real.tan α := div_mul_cancel₀ _ hL'
  have hLsq : dist A C ^ 2 = (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := by rw [dist3, hA2, hC2]; ring
  have key1 : inner ℝ (A - C) (B - C) = dist A C ^ 2 / 2 := by
    have e := norm_sub_sq_real (A - C) (B - C)
    rw [show A - C - (B - C) = A - B by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
      hrh] at e
    linarith
  have hD : D = A + C - B := by rw [hpar]; abel
  have key2 : inner ℝ (A - C) (D - C) = dist A C ^ 2 / 2 := by
    rw [show D - C = (A - C) - (B - C) by rw [hD]; abel, inner_sub_right,
      real_inner_self_eq_norm_sq, ← dist_eq_norm, key1]
    ring
  obtain ⟨m, hm⟩ := memLineB.1 hM
  have hBC : inner ℝ (B - C) (C - A) = -(dist A C ^ 2 / 2) := by
    rw [show C - A = -(A - C) by abel, inner_neg_right, real_inner_comm, key1]
  rw [show B - M = (B - C) + (1 - m) • (C - A) by rw [hm]; module, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hBC, ← dist_eq_norm, dist_comm C A] at hBM
  have hm2 : m = 1 / 2 := by
    have h' : (1 / 2 - m) * dist A C ^ 2 = 0 := by linear_combination hBM
    rcases mul_eq_zero.1 h' with h | h
    · linarith
    · exact absurd h (pow_ne_zero 2 hL')
  have dCM : dist C M = dist A C / 2 := by
    rw [hm, hm2, dist_eq_norm, show C - (A + (1 / 2 : ℝ) • (C - A)) = (1 / 2 : ℝ) • (C - A) by module,
      norm_smul, ← dist_eq_norm, dist_comm C A, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have k1c := key1
  rw [inner3] at k1c
  simp only [PiLp.sub_apply, hA2, hB2, hC2, sub_self, mul_zero, add_zero] at k1c
  have k2c := key2
  rw [inner3] at k2c
  simp only [PiLp.sub_apply, hA2, hD2, hC2, sub_self, mul_zero, add_zero] at k2c
  have hup : inner ℝ (A - C) up = 0 := by
    rw [inner3]; simp only [PiLp.sub_apply, up0, up1, up2, hA2, hC2]; ring
  refine ⟨?_, Real.tan α / dist A C * (A 0 - C 0), Real.tan α / dist A C * (A 1 - C 1),
    -(Real.tan α / dist A C * (A 0 - C 0) * C 0 + Real.tan α / dist A C * (A 1 - C 1) * C 1),
    ?_, ?_, Real.tan α / dist A C, div_pos hτ hL, rfl, rfl⟩
  · unfold EuclideanGeometry.angle InnerProductGeometry.angle
    simp only [vsub_eq_sub]
    rw [show A + (dist A C * Real.tan α) • up - C = (A - C) + (dist A C * Real.tan α) • up by abel]
    have hi : inner ℝ ((A - C) + (dist A C * Real.tan α) • up) (A - C) = dist A C ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm (A - C) up, hup, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, ← dist_eq_norm]
    have hs : 0 < Real.sqrt (1 + Real.tan α ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hs' := hs.ne'
    have hn : ‖(A - C) + (dist A C * Real.tan α) • up‖ =
        dist A C * Real.sqrt (1 + Real.tan α ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, real_inner_smul_right, hup, norm_smul,
        up_norm, ← dist_eq_norm, Real.norm_eq_abs, mul_one, sq_abs,
        show dist A C ^ 2 + 2 * (dist A C * Real.tan α * 0) + (dist A C * Real.tan α) ^ 2 =
          dist A C ^ 2 * (1 + Real.tan α ^ 2) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hL.le]
    rw [hi, hn, ← dist_eq_norm,
      show dist A C ^ 2 / (dist A C * Real.sqrt (1 + Real.tan α ^ 2) * dist A C) =
        (Real.sqrt (1 + Real.tan α ^ 2))⁻¹ by field_simp,
      Real.inv_sqrt_one_add_tan_sq (Real.cos_pos_of_mem_Ioo ⟨by linarith, hα1⟩)]
    exact Real.arccos_cos hα0.le (by linarith)
  · intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · rw [(shift A _).1, (shift A _).2.1, (shift A _).2.2]
      linear_combination hA2 + (-dist A C) * hμ + (Real.tan α / dist A C) * hLsq
    · rw [(shift B _).1, (shift B _).2.1, (shift B _).2.2, dCM]
      linear_combination hB2 + (-dist A C / 2) * hμ - (Real.tan α / dist A C) * k1c
    · linear_combination hC2
    · rw [(shift D _).1, (shift D _).2.1, (shift D _).2.2, dCM]
      linear_combination hD2 + (-dist A C / 2) * hμ - (Real.tan α / dist A C) * k2c
  · rw [show (Real.tan α / dist A C * (A 0 - C 0)) ^ 2 + (Real.tan α / dist A C * (A 1 - C 1)) ^ 2 =
        (Real.tan α / dist A C * dist A C) ^ 2 by
          linear_combination (-(Real.tan α / dist A C) ^ 2) * hLsq,
      hμ, Real.sqrt_sq hτ.le]

theorem c50_true : c50 := by
  refine ⟨fun Q₁ Ξ S₁ O N R c t t' hQ hO hN ht ht' hS hR hd => ?_,
    fun X Y Z X' Y' Z' c hXY hZX hne hX' hY' hZ' hd1 hd2 hpos hneg =>
      c50_tri X Y Z X' Y' Z' c hXY hZX hne hX' hY' hZ' hd1 hd2 hpos hneg⟩
  · have hNO : N - O = Ξ - Q₁ := by rw [hN, hO]; abel
    have nq : ‖Ξ - Q₁‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hQ))
    have dOR : dist O R = t' * ‖Ξ - Q₁‖ := by
      rw [dist_comm, dist_eq_norm, hR, add_sub_cancel_left, hNO, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht']
    have dQS : dist Q₁ S₁ = t * ‖Ξ - Q₁‖ := by
      rw [dist_comm, dist_eq_norm, hS, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht]
    rw [dOR, dQS] at hd
    have htt : t' = t := mul_right_cancel₀ nq hd
    rw [hR, hNO, htt, hO, hS]; abel

end OldestOpen.Listed.r3u33

