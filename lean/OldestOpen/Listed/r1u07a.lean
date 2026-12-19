import Mathlib
import OldestOpen.Euclid.BookI

/-!
Aristotle, mathematical passages (unit r1u07, half a): Metaphysics, Meteorologica III.5 (rainbow),
De anima, Eudemian Ethics, De incessu animalium, De generatione et corruptione, Physics III.

Conventions.
* Plane geometry is in the plane `Pt` of `OldestOpen.Euclid.Basic`; `∠` is the unoriented angle.
* "On the same side of the line `HK`" (c02) is expressed by the sign of the coordinate cross product
  `(X - K) × (H - K)`; both points have it positive.
* The rotation of the semicircle about the axis `HK` (c06) is modelled in `EuclideanSpace ℝ (Fin 3)`:
  rotating about the axis keeps a point's distances to `H` and `K`, so the rotated positions of `M`
  are the points `X` with `XH = MH` and `XK = MK`.
* A line (magnitude) is ℝ; "number" in the Greek sense (c09) is a natural number `≥ 2`, the unit being `1`.
* "Adding parts in the same ratio" (c19, c21) is taking, each time, the same fraction `r` of what remains
  of the magnitude `M`; the parts are `r * M * (1 - r) ^ k`.
-/

namespace OldestOpen.Listed.r1u07

open EuclideanGeometry OldestOpen.Euclid OldestOpen.Euclid.BookI Real

private lemma dist_sq_pt (x y : Pt) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- aristotle-meteorologica-rainbow-geometry-m2 (Meteor. III.5, 375b30-376a2): "the lines drawn up
from H and K in this ratio will not be constructed to one point and then another of the semicircle A
... the same ratio is not constructed from the same points in the same plane to another point of the
circumference." With `K` the centre of the semicircle on which `M` lies: a point `X` of the same
semicircle (`XK = MK`, same side of `HK`) with `XH : XK = MH : MK` is `M` itself. -/
def c02 : Prop :=
  ∀ H K M X : Pt, H ≠ K →
    0 < (M 0 - K 0) * (H 1 - K 1) - (M 1 - K 1) * (H 0 - K 0) →
    0 < (X 0 - K 0) * (H 1 - K 1) - (X 1 - K 1) * (H 0 - K 0) →
    dist X K = dist M K → dist X H * dist M K = dist M H * dist X K → X = M

theorem c02_true : c02 := by
  intro H K M X _ hM hX hXK hXH
  have hMK : 0 < dist M K := by
    rw [dist_pos]; rintro rfl; simp at hM
  have hXH' : dist X H = dist M H := by
    rw [hXK] at hXH; exact mul_right_cancel₀ hMK.ne' hXH
  have q1 := dist_sq_pt X K
  have q2 := dist_sq_pt M K
  have q3 := dist_sq_pt X H
  have q4 := dist_sq_pt M H
  rw [hXK] at q1
  rw [hXH'] at q3
  have e1 : (X 0 - K 0) ^ 2 + (X 1 - K 1) ^ 2 = (M 0 - K 0) ^ 2 + (M 1 - K 1) ^ 2 := by linarith
  have e2 : (X 0 - H 0) ^ 2 + (X 1 - H 1) ^ 2 = (M 0 - H 0) ^ 2 + (M 1 - H 1) ^ 2 := by linarith
  have dot : (X 0 - K 0) * (H 0 - K 0) + (X 1 - K 1) * (H 1 - K 1) =
      (M 0 - K 0) * (H 0 - K 0) + (M 1 - K 1) * (H 1 - K 1) := by
    linear_combination (-1 / 2 : ℝ) * e2 + (1 / 2 : ℝ) * e1
  have csq : ((X 0 - K 0) * (H 1 - K 1) - (X 1 - K 1) * (H 0 - K 0)) ^ 2 =
      ((M 0 - K 0) * (H 1 - K 1) - (M 1 - K 1) * (H 0 - K 0)) ^ 2 := by
    linear_combination ((H 0 - K 0) ^ 2 + (H 1 - K 1) ^ 2) * e1 -
      ((X 0 - K 0) * (H 0 - K 0) + (X 1 - K 1) * (H 1 - K 1) +
        ((M 0 - K 0) * (H 0 - K 0) + (M 1 - K 1) * (H 1 - K 1))) * dot
  have cr := (pow_left_inj₀ hX.le hM.le two_ne_zero).1 csq
  have hh : 0 < (H 0 - K 0) ^ 2 + (H 1 - K 1) ^ 2 := by
    by_contra hc
    push_neg at hc
    have a0 : H 0 - K 0 = 0 := by nlinarith [sq_nonneg (H 0 - K 0), sq_nonneg (H 1 - K 1)]
    have a1 : H 1 - K 1 = 0 := by nlinarith [sq_nonneg (H 0 - K 0), sq_nonneg (H 1 - K 1)]
    rw [a0, a1] at hM; simp at hM
  have d0 : (X 0 - M 0) * ((H 0 - K 0) ^ 2 + (H 1 - K 1) ^ 2) = 0 := by
    linear_combination (H 0 - K 0) * dot + (H 1 - K 1) * cr
  have d1 : (X 1 - M 1) * ((H 0 - K 0) ^ 2 + (H 1 - K 1) ^ 2) = 0 := by
    linear_combination (H 1 - K 1) * dot - (H 0 - K 0) * cr
  have z0 := (mul_eq_zero.1 d0).resolve_right hh.ne'
  have z1 := (mul_eq_zero.1 d1).resolve_right hh.ne'
  ext i
  fin_cases i <;> simp <;> linarith

/-- aristotle-meteorologica-rainbow-geometry-m3 (Meteor. III.5, 376a3-6): "MH is greater than MK,
since the reflection of the cone is toward the greater angle; for it subtends the greater angle of the
triangle KMH." In triangle `KMH`, if the angle at `K` is greater than the angle at `H`, then `MH`
(opposite `K`) is greater than `MK` (opposite `H`). -/
def c03 : Prop :=
  ∀ K M H : Pt, AffineIndependent ℝ ![M, K, H] → ∠ M H K < ∠ M K H → dist M K < dist M H

theorem c03_true : c03 := fun K M H hT hA => by
  rw [angle_comm M H K] at hA
  exact Prop19_true M K H hT hA

private lemma apol (v w : Pt) (l s : ℝ) (hs : s * (l ^ 2 - 1) = 1)
    (h : ‖v + w‖ ^ 2 = l ^ 2 * ‖v‖ ^ 2) : ‖v - s • w‖ ^ 2 = l ^ 2 * s ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  linear_combination (-s) * h - (‖v‖ ^ 2 + s * ‖w‖ ^ 2) * hs

/-- aristotle-meteorologica-rainbow-geometry-m5 (Meteor. III.5, 376a10-b6): "P will be the pole of the
circle ... as F is to KH, so is B to KP and D to PM ... if a circle is drawn with P as pole and MP as
radius, it will touch all the angles which the lines reflected from H and K make." Here `D : B = MH : MK`
(with `MH > MK`), `D : B = (B + F) : D`, `F : KH = B : KP` with `P` on `HK` produced beyond `K`.
Then `F : KH = D : PM`, and every point `X` with `XH : XK = MH : MK` lies on the circle about `P`
through `M`. -/
def c05 : Prop :=
  ∀ (H K M P : Pt) (D B F : ℝ), 0 < B → H ≠ K → M ≠ K → dist M K < dist M H →
    D / B = dist M H / dist M K → D / B = (B + F) / D → F / dist K H = B / dist K P →
    Sbtw ℝ H K P →
    F / dist K H = D / dist P M ∧
      ∀ X : Pt, dist X H * dist M K = dist M H * dist X K → dist X P = dist M P

theorem c05_true : c05 := by
  intro H K M P D B F hB hHK hMK hlt hD hF hP hS
  have ha : 0 < dist K H := dist_pos.2 hHK.symm
  have hmk : 0 < dist M K := dist_pos.2 hMK
  obtain ⟨l, hl⟩ : ∃ l, l = dist M H / dist M K := ⟨_, rfl⟩
  rw [← hl] at hD
  have hl1 : 1 < l := by rw [hl, one_lt_div hmk]; exact hlt
  have hl0 : 0 < l := by linarith
  have hDl : D = l * B := by rw [← hD]; field_simp
  have hD0 : D ≠ 0 := by rw [hDl]; exact (mul_pos hl0 hB).ne'
  have hFl : F = B * (l ^ 2 - 1) := by
    have h2 := hF
    rw [hD, eq_div_iff hD0, hDl] at h2
    linear_combination -h2
  have hl2 : 0 < l ^ 2 - 1 := by nlinarith
  have hF0 : 0 < F := by rw [hFl]; exact mul_pos hB hl2
  obtain ⟨⟨t, ⟨ht0, ht1⟩, hK⟩, hKH, hKP⟩ := hS
  have ht0' : t ≠ 0 := by
    rintro rfl; rw [AffineMap.lineMap_apply_zero] at hK; exact hKH hK.symm
  have ht1' : t ≠ 1 := by
    rintro rfl; rw [AffineMap.lineMap_apply_one] at hK; exact hKP hK.symm
  have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  have htl : t < 1 := lt_of_le_of_ne ht1 ht1'
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (1 - t) / t := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; exact div_pos (by linarith) htp
  have hPK : P - K = σ • (K - H) := by
    rw [← hK, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [show t • (P - H) + H - H = t • (P - H) by abel, smul_smul,
      show σ * t = 1 - t by rw [hσdef]; field_simp]
    module
  have hKP' : dist K P = σ * dist K H := by
    rw [dist_comm, dist_eq_norm, hPK, norm_smul, Real.norm_of_nonneg hσ.le, dist_eq_norm]
  have hσl : σ * (l ^ 2 - 1) = 1 := by
    rw [hKP', hFl, div_eq_div_iff ha.ne' (mul_pos hσ ha).ne'] at hP
    have h3 : B * dist K H * (σ * (l ^ 2 - 1) - 1) = 0 := by linear_combination hP
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (mul_pos hB ha).ne'
    · linarith
  have key : ∀ X : Pt, dist X H * dist M K = dist M H * dist X K →
      dist X P = l * σ * dist K H := by
    intro X hX
    have h1 : dist X H = l * dist X K := by
      rw [hl, div_mul_eq_mul_div, eq_div_iff hmk.ne']; linarith [hX]
    have h2 : ‖(X - K) + (K - H)‖ ^ 2 = l ^ 2 * ‖X - K‖ ^ 2 := by
      rw [show (X - K) + (K - H) = X - H by abel, ← dist_eq_norm, ← dist_eq_norm, h1]; ring
    have h3 := apol (X - K) (K - H) l σ hσl h2
    rw [show (X - K) - σ • (K - H) = X - P by rw [← hPK]; abel, ← dist_eq_norm,
      ← dist_eq_norm, show l ^ 2 * σ ^ 2 * dist K H ^ 2 = (l * σ * dist K H) ^ 2 by ring] at h3
    exact (pow_left_inj₀ dist_nonneg (mul_pos (mul_pos hl0 hσ) ha).le two_ne_zero).1 h3
  have hM := key M (by ring)
  refine ⟨?_, fun X hX => by rw [key X hX, hM]⟩
  rw [dist_comm P M, hM, hFl, hDl,
    div_eq_div_iff ha.ne' (mul_pos (mul_pos hl0 hσ) ha).ne']
  linear_combination (l * B * dist K H) * hσl

/-- A point `B + μ (K - H)` of the line `HK` (with `B` on it) that is equidistant from two obtained points
`A ≠ B` is obtained: it lies on the perpendicular bisector of `AB` (I.10), which meets `HK`. -/
private lemma C_onLine {S : Set Pt} {H K A B : Pt} {ν μ : ℝ} (hH : Constructible S H)
    (hK : Constructible S K) (hA : Constructible S A) (hB : Constructible S B) (hAB : A ≠ B)
    (hBl : B = H + ν • (K - H))
    (heq : dist (B + μ • (K - H)) A = dist (B + μ • (K - H)) B) :
    Constructible S (B + μ • (K - H)) := by
  have h2 : dist (B + μ • (K - H)) A ^ 2 = dist (B + μ • (K - H)) B ^ 2 := by rw [heq]
  rw [Prop43to46Aux.dist_sq2, Prop43to46Aux.dist_sq2] at h2
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h2
  have hn := Prop43to46Aux.nsq_pos hAB
  have h3' : (-(Real.sqrt 3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq, Prop43to46Aux.sqrt3_sq]
  have hs : 0 < Real.sqrt 3 / 2 := by positivity
  refine Prop43to46Aux.C_inter (Prop43to46Aux.C_apex hA hB hAB Prop43to46Aux.sqrt3_sq)
    (Prop43to46Aux.C_apex hA hB hAB h3') hH hK ?_ ?_ ?_
  · have hin : (B 0 - A 0) * (K 0 - H 0) + (B 1 - A 1) * (K 1 - H 1) ≠ 0 := by
      intro h0
      have : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = 0 := by linear_combination h2 - 2 * μ * h0
      linarith
    have e : Prop43to46Aux.det2 (Prop43to46Aux.apex A B (-(Real.sqrt 3 / 2)) -
        Prop43to46Aux.apex A B (Real.sqrt 3 / 2)) (K - H) =
        2 * (Real.sqrt 3 / 2) * ((B 0 - A 0) * (K 0 - H 0) + (B 1 - A 1) * (K 1 - H 1)) := by
      simp [Prop43to46Aux.apex, Prop43to46Aux.det2]; ring
    rw [e]; exact mul_ne_zero (by positivity) hin
  · simp [Prop43to46Aux.apex, Prop43to46Aux.det2]
    linear_combination (Real.sqrt 3 / 2) * h2
  · rw [hBl]
    simp only [Prop43to46Aux.det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- aristotle-meteorologica-rainbow-geometry-m4 (Meteor. III.5, 376a3-10): "Let a line DB be set out and
cut so that as MH is to MK, so is D to B ... let F be added to B, so that as D is to B, so is BF to D.
Then let it be made that as F is to KH, so is B to another line KP, and let MP be joined." As a
construction: for every triangle `KMH` with `MH > MK` there are magnitudes `D, B, F` with
`D : B = MH : MK`, `D : B = (B + F) : D`, and a point `P` on `HK` produced beyond `K`, obtainable with
straightedge and compass from `H, K, M`, with `F : KH = B : KP`. -/
def c04 : Prop :=
  ∀ H K M : Pt, AffineIndependent ℝ ![M, K, H] → dist M K < dist M H →
    ∃ P : Pt, Constructible {H, K, M} P ∧ Sbtw ℝ H K P ∧
      ∃ D B F : ℝ, 0 < D ∧ 0 < B ∧ 0 < F ∧ D / B = dist M H / dist M K ∧
        D / B = (B + F) / D ∧ F / dist K H = B / dist K P

theorem c04_true : c04 := by
  intro H K M hT hlt
  have hdet := Prop43to46Aux.affInd_iff.1 hT
  have hMK : M ≠ K := by
    rintro rfl; apply hdet
    simp only [Prop43to46Aux.det2, PiLp.sub_apply]; ring
  have hMH : M ≠ H := by
    rintro rfl; apply hdet
    simp only [Prop43to46Aux.det2, PiLp.sub_apply]; ring
  have hHK : H ≠ K := by
    rintro rfl; apply hdet
    simp only [Prop43to46Aux.det2, PiLp.sub_apply]; ring
  obtain ⟨a, ha⟩ : ∃ a, a = dist M H := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = dist M K := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact dist_pos.2 hMK
  have hab : b < a := by rw [ha, hb]; exact hlt
  have ha0 : 0 < a := by linarith
  have hapb : a + b ≠ 0 := (by linarith : (0 : ℝ) < a + b).ne'
  have ha' : a ≠ 0 := ha0.ne'
  have hb' : b ≠ 0 := hb0.ne'
  have hd2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hh2 : (H 0 - M 0) ^ 2 + (H 1 - M 1) ^ 2 = a ^ 2 := by
    rw [ha, dist_comm, Prop43to46Aux.dist_sq2]
  have hk2 : (K 0 - M 0) ^ 2 + (K 1 - M 1) ^ 2 = b ^ 2 := by
    rw [hb, dist_comm, Prop43to46Aux.dist_sq2]
  have hSH : Constructible {H, K, M} H := .base (by simp)
  have hSK : Constructible {H, K, M} K := .base (by simp)
  have hSM : Constructible {H, K, M} M := .base (by simp)
  obtain ⟨r, hr⟩ : ∃ r, r = b / a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = b / (a + b) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos hb0 (by linarith)
  have hc1 : 0 < 1 - c := by
    rw [hc, sub_pos, div_lt_one (by linarith)]; linarith
  -- `K'` on `MH` with `MK' = MK`
  have hK' : Constructible {H, K, M} (M + r • (H - M)) := by
    refine Constructible.lineCircle hSM hSH hSM hSK hMH
      (Prop43to46Aux.mem_line_iff.2 ⟨r, rfl⟩) ?_
    apply Prop43to46Aux.dist_eq_of_sq
    rw [Prop43to46Aux.dist_sq2, Prop43to46Aux.dist_sq2]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have e : r ^ 2 * a ^ 2 = b ^ 2 := by
      rw [hr, div_pow, div_mul_cancel₀ _ (pow_pos ha0 2).ne']
    linear_combination r ^ 2 * hh2 + e - hk2
  have hKK' : M + r • (H - M) ≠ K := by
    intro h; apply hdet; rw [← h]
    simp only [Prop43to46Aux.det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  -- `I` on `HK` with `IH : IK = MH : MK` (bisector of the angle at `M`)
  have hIeq : dist (K + (-c) • (K - H)) (M + r • (H - M)) = dist (K + (-c) • (K - H)) K := by
    apply Prop43to46Aux.dist_eq_of_sq
    rw [Prop43to46Aux.dist_sq2, Prop43to46Aux.dist_sq2]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have k1 : ((1 - c) ^ 2 - c ^ 2) * b ^ 2 + ((c - r) ^ 2 - c ^ 2) * a ^ 2 = 0 := by
      rw [hc, hr]; field_simp <;> ring
    have k2 : (1 - c) * (c - r) + c ^ 2 = 0 := by
      rw [hc, hr]; field_simp <;> ring
    linear_combination ((1 - c) ^ 2 - c ^ 2) * hk2 + ((c - r) ^ 2 - c ^ 2) * hh2 + k1
      + 2 * ((H 0 - M 0) * (K 0 - M 0) + (H 1 - M 1) * (K 1 - M 1)) * k2
  have hSI : Constructible {H, K, M} (K + (-c) • (K - H)) :=
    C_onLine (ν := 1) hSH hSK hK' hSK hKK' (by rw [one_smul]; abel) hIeq
  -- `P` on `HK` produced, `KP = σ KH`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = b ^ 2 / (a ^ 2 - b ^ 2) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; exact div_pos (pow_pos hb0 2) hd2
  have hKH0 : 0 < dist K H := dist_pos.2 hHK.symm
  have hKP : dist K (K + σ • (K - H)) = σ * dist K H := by
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0.le,
      ← dist_eq_norm]
  have hsb : Sbtw ℝ H K (K + σ • (K - H)) := by
    have h1σ : (1 + σ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + σ).ne'
    refine ⟨⟨1 / (1 + σ), ⟨(div_pos one_pos (by linarith)).le, ?_⟩, ?_⟩, hHK.symm, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · apply Prop43to46Aux.ext2 <;> simp [AffineMap.lineMap_apply] <;> field_simp <;> ring
    · intro h
      rw [← h, dist_self] at hKP
      have := mul_pos hσ0 hKH0
      linarith
  have hF0 : 0 < (a ^ 2 - b ^ 2) / b := div_pos hd2 hb0
  have hDB : a / b = dist M H / dist M K := by rw [ha, hb]
  have hDBF : a / b = (b + (a ^ 2 - b ^ 2) / b) / a := by
    field_simp <;> ring
  have hFKP : (a ^ 2 - b ^ 2) / b / dist K H = b / dist K (K + σ • (K - H)) := by
    rw [hKP, div_eq_div_iff hKH0.ne' (mul_pos hσ0 hKH0).ne', hσ]
    field_simp <;> ring
  have h5 := c05_true H K M (K + σ • (K - H)) a b ((a ^ 2 - b ^ 2) / b) hb0 hHK hMK hlt
    hDB hDBF hFKP hsb
  have hI : dist (K + (-c) • (K - H)) H * dist M K = dist M H * dist (K + (-c) • (K - H)) K := by
    rw [← ha, ← hb, dist_eq_norm, dist_eq_norm,
      show K + (-c) • (K - H) - H = (1 - c) • (K - H) by module,
      show K + (-c) • (K - H) - K = (-c) • (K - H) by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hc1.le, Real.norm_eq_abs, abs_neg, abs_of_pos hc0, hc]
    field_simp <;> ring
  have hMI : M ≠ K + (-c) • (K - H) := by
    intro h; apply hdet; rw [h]
    simp only [Prop43to46Aux.det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hPeq : dist (K + (-c) • (K - H) + (σ + c) • (K - H)) M =
      dist (K + (-c) • (K - H) + (σ + c) • (K - H)) (K + (-c) • (K - H)) := by
    rw [show K + (-c) • (K - H) + (σ + c) • (K - H) = K + σ • (K - H) by module,
      dist_comm _ M, dist_comm _ (K + (-c) • (K - H))]
    exact (h5.2 _ hI).symm
  have hSP := C_onLine (ν := 1 - c) hSH hSK hSM hSI hMI (by module) hPeq
  rw [show K + (-c) • (K - H) + (σ + c) • (K - H) = K + σ • (K - H) by module] at hSP
  exact ⟨_, hSP, hsb, a, b, _, ha0, hb0, hF0, hDB, hDBF, hFKP⟩

/-- aristotle-meteorologica-rainbow-geometry-m6(Meteor. III.5, 376b6-17): "If you rotate the semicircle
about the diameter HKP, the lines reflected from H and K to M will be alike in all the planes and will
make the angle KMH equal ... the perpendiculars from them will fall on the same point of HP and will be
equal." In space: there is one point `O` of the line `HK` such that every rotated position `X` of `M`
(same distances to `H` and `K`) makes the angle `KXH` equal to `KMH`, has its perpendicular to the axis
falling at `O`, and is at the same distance from `O`. -/
def c06 : Prop :=
  ∀ H K M : EuclideanSpace ℝ (Fin 3), H ≠ K →
    ∃ O : EuclideanSpace ℝ (Fin 3), (∃ t : ℝ, O = H + t • (K - H)) ∧
      ∀ X : EuclideanSpace ℝ (Fin 3), dist X H = dist M H → dist X K = dist M K →
        ∠ K X H = ∠ K M H ∧ inner ℝ (X - O) (K - H) = 0 ∧ dist X O = dist M O

theorem c06_true : c06 := by
  intro H K M hHK
  have hw0 : K - H ≠ 0 := sub_ne_zero.2 hHK.symm
  have hw : 0 < ‖K - H‖ ^ 2 := by positivity
  refine ⟨H + (inner ℝ (M - H) (K - H) / ‖K - H‖ ^ 2) • (K - H), ⟨_, rfl⟩, ?_⟩
  intro X h1 h2
  have e : ∀ Y : EuclideanSpace ℝ (Fin 3),
      dist Y K ^ 2 = ‖Y - H‖ ^ 2 - 2 * inner ℝ (Y - H) (K - H) + ‖K - H‖ ^ 2 := by
    intro Y; rw [dist_eq_norm, ← norm_sub_sq_real]; congr 2; abel
  have hn : ‖X - H‖ = ‖M - H‖ := by rw [← dist_eq_norm, ← dist_eq_norm, h1]
  have hi : inner ℝ (X - H) (K - H) = inner ℝ (M - H) (K - H) := by
    have eX := e X
    have eM := e M
    rw [h2, hn] at eX
    linarith
  have g : ∀ Y : EuclideanSpace ℝ (Fin 3),
      inner ℝ (K - Y) (H - Y) = ‖Y - H‖ ^ 2 - inner ℝ (Y - H) (K - H) := by
    intro Y
    rw [show K - Y = (K - H) - (Y - H) by abel, show H - Y = -(Y - H) by abel, inner_neg_right,
      inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (K - H)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub]
    rw [g X, g M, hi, hn, ← dist_eq_norm K X, ← dist_eq_norm H X, ← dist_eq_norm K M,
      ← dist_eq_norm H M, dist_comm K X, dist_comm H X, dist_comm K M, dist_comm H M, h1, h2]
  · rw [show X - (H + (inner ℝ (M - H) (K - H) / ‖K - H‖ ^ 2) • (K - H)) =
        (X - H) - (inner ℝ (M - H) (K - H) / ‖K - H‖ ^ 2) • (K - H) by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hi]
    field_simp
    ring
  · rw [dist_eq_norm, dist_eq_norm,
      show X - (H + (inner ℝ (M - H) (K - H) / ‖K - H‖ ^ 2) • (K - H)) =
        (X - H) - (inner ℝ (M - H) (K - H) / ‖K - H‖ ^ 2) • (K - H) by abel,
      show M - (H + (inner ℝ (M - H) (K - H) / ‖K - H‖ ^ 2) • (K - H)) =
        (M - H) - (inner ℝ (M - H) (K - H) / ‖K - H‖ ^ 2) • (K - H) by abel]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_sq_real (X - H), norm_sub_sq_real (M - H), real_inner_smul_right,
      real_inner_smul_right, hi, hn]

/-- The rainbow seen from `K` (Meteor. III.5): the sun `H` has elevation `θ` above the horizon plane
through `K`; the circle of the rainbow has its centre `O` on the axis `HK` produced beyond `K`, at distance
`c` from `K`, and radius `ρ`. The point of the circle at angle `φ` (measured from the horizontal diameter)
has height `ρ sin φ cos θ - c sin θ`; `arcAbove c ρ θ` is the set of angles `φ ∈ [0, 2π)` of the points above
the horizon, and its measure is the size of the visible arc. -/
def arcAbove (c ρ θ : ℝ) : Set ℝ :=
  {φ | φ ∈ Set.Ico 0 (2 * Real.pi) ∧ 0 < ρ * Real.sin φ * Real.cos θ - c * Real.sin θ}

private lemma arc_lt {c ρ θ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    MeasureTheory.volume (arcAbove c ρ θ) < ENNReal.ofReal π := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hco : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsub : arcAbove c ρ θ ⊆ Set.Icc (c * Real.sin θ / ρ) π := by
    intro φ hφ
    simp only [arcAbove, Set.mem_setOf_eq, Set.mem_Ico] at hφ
    obtain ⟨⟨hφ0, hφ2⟩, hφ⟩ := hφ
    have hsφ : 0 < Real.sin φ := by
      by_contra hn; push_neg at hn
      nlinarith [mul_nonneg (mul_nonneg hρ.le (neg_nonneg.2 hn)) hco, mul_pos hc hs]
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hρ]
      nlinarith [Real.sin_le hφ0, mul_le_mul_of_nonneg_left (Real.sin_le hφ0) hρ.le,
        mul_le_mul_of_nonneg_left hc1 (mul_pos hρ hsφ).le]
    · by_contra hn; push_neg at hn
      have h' : 0 < Real.sin (φ - π) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h'
      linarith
  have hδ : 0 < c * Real.sin θ / ρ := div_pos (mul_pos hc hs) hρ
  calc MeasureTheory.volume (arcAbove c ρ θ)
      ≤ MeasureTheory.volume (Set.Icc (c * Real.sin θ / ρ) π) := MeasureTheory.measure_mono hsub
    _ = ENNReal.ofReal (π - c * Real.sin θ / ρ) := Real.volume_Icc
    _ < ENNReal.ofReal π := by
        rw [ENNReal.ofReal_lt_ofReal_iff Real.pi_pos]; linarith

/-- aristotle-meteorologica-rainbow-geometry-m7 (Meteor. III.5, 375b22-27): "if the reflection occurs at
the rising or setting of the sun, the horizon cuts off a semicircle of the circle, the part above the
earth; if the sun is above, always less than a semicircle." In the model of `arcAbove`: with the sun on the
horizon (`θ = 0`) the visible arc measures `π`; with the sun higher (`0 < θ ≤ π/2`) less than `π`. -/
def c07 : Prop :=
  ∀ c ρ : ℝ, 0 < c → 0 < ρ →
    MeasureTheory.volume (arcAbove c ρ 0) = ENNReal.ofReal Real.pi ∧
    ∀ θ, 0 < θ → θ ≤ Real.pi / 2 →
      MeasureTheory.volume (arcAbove c ρ θ) < ENNReal.ofReal Real.pi

theorem c07_true : c07 := by
  intro c ρ hc hρ
  refine ⟨?_, fun θ h0 h1 => arc_lt hc hρ h0 h1⟩
  have e : arcAbove c ρ 0 = Set.Ioo 0 π := by
    ext φ
    simp only [arcAbove, Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Ioo, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, sub_zero]
    constructor
    · rintro ⟨⟨h0, h2⟩, h⟩
      have hs : 0 < Real.sin φ := by
        by_contra hn; push_neg at hn; nlinarith
      refine ⟨lt_of_le_of_ne h0 ?_, ?_⟩
      · rintro rfl; simp at hs
      · by_contra hn; push_neg at hn
        rcases eq_or_lt_of_le hn with he | hlt
        · rw [← he, Real.sin_pi] at hs; exact lt_irrefl _ hs
        · have h' : 0 < Real.sin (φ - π) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at h'; linarith
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0.le, by linarith [Real.pi_pos]⟩, mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi h0 h1)⟩
  rw [e, Real.volume_Ioo, sub_zero]

/-- aristotle-meteorologica-rainbow-geometry-m8 (Meteor. III.5, 375b27-28, 376b28-377a11): "the pole of
the circle P will be below the horizon AC, the point H having risen ... and the centre below the horizon,
on the line KP ... so the upper segment will be less than a semicircle ... and least when [the sun is] at
the meridian: for the higher H is, the lower the pole and the centre of the circle." In the model of
`arcAbove`, with the pole `P` at distance `p` from `K` on the same axis: for `0 < θ ≤ π/2` pole and centre
have negative height and the visible arc is less than `π`, and the higher the sun the smaller the
visible arc. -/
def c08 : Prop :=
  ∀ c p ρ : ℝ, 0 < c → 0 < p → 0 < ρ →
    (∀ θ, 0 < θ → θ ≤ π / 2 →
      -p * Real.sin θ < 0 ∧ -c * Real.sin θ < 0 ∧
      MeasureTheory.volume (arcAbove c ρ θ) < ENNReal.ofReal π) ∧
    ∀ θ₁ θ₂, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ π / 2 →
      MeasureTheory.volume (arcAbove c ρ θ₂) ≤ MeasureTheory.volume (arcAbove c ρ θ₁)

theorem c08_true : c08 := by
  intro c p ρ hc hp hρ
  refine ⟨fun θ h0 h1 => ?_, fun θ₁ θ₂ h0 h12 h2 => MeasureTheory.measure_mono ?_⟩
  · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    exact ⟨by nlinarith [mul_pos hp hs], by nlinarith [mul_pos hc hs], arc_lt hc hρ h0 h1⟩
  · intro φ hφ
    simp only [arcAbove, Set.mem_setOf_eq] at hφ ⊢
    obtain ⟨hφI, hφ2⟩ := hφ
    refine ⟨hφI, ?_⟩
    have hs1 : 0 ≤ Real.sin θ₁ :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
    have hs12 : Real.sin θ₁ ≤ Real.sin θ₂ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 h12
    have hc12 : Real.cos θ₂ ≤ Real.cos θ₁ :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h12
    have hc2 : 0 ≤ Real.cos θ₂ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩
    have hsφ : 0 < Real.sin φ := by
      by_contra hn; push_neg at hn
      nlinarith [mul_nonneg (mul_nonneg hρ.le (neg_nonneg.2 hn)) hc2,
        mul_nonneg hc.le (le_trans hs1 hs12)]
    nlinarith [mul_le_mul_of_nonneg_left hc12 (mul_pos hρ hsφ).le,
      mul_le_mul_of_nonneg_left hs12 hc.le]

/-- aristotle-minor-works-mathematical-passages-da-2 (De anima I.4, 409a6-7): "if one subtracts from a
number a number or a unit, another number remains." Number in the Greek sense is `≥ 2`; subtracting a
smaller number or the unit from a number always leaves a number. -/
def c09 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → (2 ≤ m ∨ m = 1) → m < n → 2 ≤ n - m

theorem c09_false : ¬ c09 := by
  intro h
  have := h 3 2 (by norm_num) (Or.inl le_rfl) (by norm_num)
  omega

/-- aristotle-minor-works-mathematical-passages-da-4 (De anima II.2, 413a13-20): "What is squaring? The
making of an equilateral rectangle equal to an oblong one ... he who says that squaring is the finding of
a mean states the cause." The square on `s` equals the rectangle `a × b` exactly when `s` is the mean
proportional between `a` and `b`. -/
def c10 : Prop :=
  ∀ a b s : ℝ, 0 < a → 0 < b → 0 < s → (s ^ 2 = a * b ↔ a / s = s / b)

theorem c10_true : c10 := by
  intro a b s _ hb hs
  rw [div_eq_div_iff hs.ne' hb.ne']
  constructor <;> intro h <;> nlinarith

private lemma angle_split {A B C X : Pt} (hX : Wbtw ℝ A X C) (hXB : X ≠ B) :
    ∠ A B C = ∠ A B X + ∠ X B C := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hX
  unfold EuclideanGeometry.angle
  apply InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span
  · exact vsub_ne_zero.mpr hXB
  · rw [Submodule.mem_span_pair]
    refine ⟨(1 - t).toNNReal, t.toNNReal, ?_⟩
    rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal _ (by linarith),
      Real.coe_toNNReal _ ht0]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module

/-- aristotle-minor-works-mathematical-passages-ee-2 (Eudemian Ethics II.6, 1222b31-36): "if, the
triangle having two right angles, the quadrilateral must have four right angles, ... if the triangle
changes, the quadrilateral must change too, e.g. if three, six, if four, eight." If every triangle
(three points not on a line) has angle sum `S`, every (convex, non-degenerate) quadrilateral `ABCD`, whose
diagonals cross, has angle sum `2S`. -/
def c11 : Prop :=
  ∀ S : ℝ, (∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → ∠ B A C + ∠ A B C + ∠ B C A = S) →
    ∀ A B C D E : Pt, AffineIndependent ℝ ![A, B, C] → Sbtw ℝ A E C → Sbtw ℝ B E D →
      ∠ D A B + ∠ A B C + ∠ B C D + ∠ C D A = 2 * S

theorem c11_true : c11 := by
  intro S hS A B C D E hABC h1 h2
  have hAE : A ≠ E := h1.left_ne
  have hEC : E ≠ C := h1.ne_right
  have hAC : A ≠ C := h1.left_ne_right
  have hBE : B ≠ E := h2.left_ne
  have hED : E ≠ D := h2.ne_right
  have hAB : A ≠ B := by
    have := hABC.injective.ne (show (0 : Fin 3) ≠ 1 by decide); simpa using this
  have hSpi : S = π := by
    have := angle_add_angle_add_angle_eq_pi (p₁ := A) (p₂ := B) C hAB.symm
    linarith [hS A B C hABC, angle_comm C A B, angle_comm A B C, angle_comm B C A]
  have t1 := angle_add_angle_add_angle_eq_pi (p₁ := E) (p₂ := A) B hAE
  have t2 := angle_add_angle_add_angle_eq_pi (p₁ := E) (p₂ := B) C hBE
  have t3 := angle_add_angle_add_angle_eq_pi (p₁ := E) (p₂ := C) D hEC.symm
  have t4 := angle_add_angle_add_angle_eq_pi (p₁ := E) (p₂ := D) A hED.symm
  have sA := angle_split (A := D) (B := A) (C := B) h2.wbtw.symm hAE.symm
  have sB := angle_split (A := A) (B := B) (C := C) h1.wbtw hBE.symm
  have sC := angle_split (A := B) (B := C) (C := D) h2.wbtw hEC
  have sD := angle_split (A := C) (B := D) (C := A) h1.wbtw.symm hED
  have eE1 := angle_add_angle_eq_pi_of_angle_eq_pi B h1.angle₁₂₃_eq_pi
  have eE2 := angle_add_angle_eq_pi_of_angle_eq_pi D h1.angle₁₂₃_eq_pi
  rw [angle_comm C E B] at t2
  rw [angle_comm A E D] at t4
  rw [angle_comm D A E] at sA
  rw [hSpi]
  linarith [angle_comm E A B, angle_comm A B E, angle_comm E B C, angle_comm B C E,
    angle_comm E C D, angle_comm C D E, angle_comm E D A, angle_comm D A E]

/-- aristotle-minor-works-mathematical-passages-ia-1 (De incessu animalium 9, 708b33-709a4): "when it
advances it becomes the hypotenuse, and its square equals the square on the magnitude that stays and
that on the line between. Since the legs are equal, the one that stays must bend." With the standing leg
`AB` perpendicular to the ground `BC`: `AC² = AB² + BC²`, so a leg equal to `AB` cannot be `AC`
when the feet are apart. -/
def c12 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 →
    dist A C ^ 2 = dist A B ^ 2 + dist B C ^ 2 ∧ (B ≠ C → dist A C ≠ dist A B)

theorem c12_true : c12 := by
  intro A B C h
  have p := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two A B C).2 h
  rw [dist_comm C B] at p
  refine ⟨by nlinarith, fun hBC hAC => ?_⟩
  have : 0 < dist B C := dist_pos.2 hBC
  rw [hAC] at p
  nlinarith

/-- aristotle-minor-works-mathematical-passages-ia-3 (De incessu animalium 9, 709a16-23): "if one leg is
upright and the other has advanced, it will be greater though equal; for its square will equal both the
one at rest and the hypotenuse [base]." With `AB ⊥ BC` and `B ≠ C`, the hypotenuse `AC` is greater
than the upright `AB`. -/
def c13 : Prop :=
  ∀ A B C : Pt, ∠ A B C = π / 2 → B ≠ C → dist A B < dist A C

theorem c13_true : c13 := by
  intro A B C h hBC
  obtain ⟨p, _⟩ := c12_true A B C h
  have : 0 < dist B C := dist_pos.2 hBC
  by_contra hc
  push_neg at hc
  nlinarith [dist_nonneg (x := A) (y := C), dist_nonneg (x := A) (y := B)]

/-- aristotle-minor-works-mathematical-passages-ia-4 (De incessu animalium 9, 709a30-b2): "undulating
animals could not move unless two [sides] were greater than the one." In a triangle `ABC`, `AB + BC`
is greater than `AC`. -/
def c14 : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] → dist A C < dist A B + dist B C

theorem c14_true : c14 := fun A B C h => (Prop20_true A B C h).2.1

/-- aristotle-minor-works-mathematical-passages-gc-3 (De gen. et corr. I.2, 317a2-12): "there is no
point next to a point." On a line (ℝ), between two distinct points there is always another. -/
def c15 : Prop := ∀ a b : ℝ, a < b → ∃ c, a < c ∧ c < b

theorem c15_true : c15 := fun _ _ h => exists_between h

private lemma geom_part (M r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, r * M * (1 - r) ^ k = M - M * (1 - r) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- `aristotle-physics-mathematical-passages-iii-6-same-ratio`: For M > 0 and 0 < r < 1, the sum of the parts r·M·(1−r)^k for k < n is less than M, for every n. -/
def c19 : Prop :=
  ∀ M r : ℝ, 0 < M → 0 < r → r < 1 → ∀ n : ℕ, ∑ k ∈ Finset.range n, r * M * (1 - r) ^ k < M

theorem c19_true : c19 := by
  intro M r hM _ h1 n
  rw [geom_part]
  have : 0 < M * (1 - r) ^ n := mul_pos hM (pow_pos (by linarith) n)
  linarith

/-- `aristotle-physics-mathematical-passages-iii-6-same-amount`: For M > 0 and a > 0 there is a natural number n with M ≤ n·a. -/
def c20 : Prop := ∀ M a : ℝ, 0 < M → 0 < a → ∃ n : ℕ, M ≤ n * a

theorem c20_true : c20 := by
  intro M a _ ha
  obtain ⟨n, hn⟩ := exists_nat_ge (M / a)
  exact ⟨n, by rwa [div_le_iff₀ ha] at hn⟩

/-- `aristotle-physics-mathematical-passages-iii-6-addition-bounded`: Taking from M > 0 each time the fraction r in (0,1) of the remainder, the partial sums strictly increase, are bounded by some magnitude, and the parts eventually fall below any positive magnitude. -/
def c21 : Prop :=
  ∀ M r : ℝ, 0 < M → 0 < r → r < 1 →
    (∀ n : ℕ, ∑ k ∈ Finset.range n, r * M * (1 - r) ^ k <
      ∑ k ∈ Finset.range (n + 1), r * M * (1 - r) ^ k) ∧
    (∃ B : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, r * M * (1 - r) ^ k ≤ B) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, r * M * (1 - r) ^ n < ε)

theorem c21_true : c21 := by
  intro M r hM hr h1
  have h1r : 0 < 1 - r := by linarith
  refine ⟨fun n => ?_, ⟨M, fun n => (c19_true M r hM hr h1 n).le⟩, fun ε hε => ?_⟩
  · rw [Finset.sum_range_succ]
    have : 0 < r * M * (1 - r) ^ n := mul_pos (mul_pos hr hM) (pow_pos h1r n)
    linarith
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (mul_pos hr hM))
      (show 1 - r < 1 by linarith)
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ (mul_pos hr hM)] at hn
    linarith [mul_comm (r * M) ((1 - r) ^ n)]

/-- `aristotle-physics-mathematical-passages-iii-7-number-magnitude`: The positive integers have a least element and no greatest, and there is no least positive real magnitude. -/
def c22 : Prop :=
  (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ≤ n) ∧ (∀ n : ℕ, ∃ k : ℕ, n < k) ∧
    (∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ y < x)

theorem c22_true : c22 :=
  ⟨⟨1, one_pos, fun _ hn => Nat.succ_le_of_lt hn⟩, fun n => ⟨n + 1, Nat.lt_succ_self n⟩,
    fun x hx => ⟨x / 2, half_pos hx, half_lt_self hx⟩⟩

/-- `aristotle-physics-mathematical-passages-iii-7-bisections`: For every natural number n there is k with n < 2^k (bisections give ever more parts). -/
def c23 : Prop := ∀ n : ℕ, ∃ k : ℕ, n < 2 ^ k

theorem c23_true : c23 := fun n => ⟨n, Nat.lt_two_pow_self⟩

/-- `aristotle-physics-mathematical-passages-iii-7-same-ratio-cut`: For L, a, b > 0 there is x with 0 < x < L and x : (L − x) = a : b. -/
def c24 : Prop :=
  ∀ L a b : ℝ, 0 < L → 0 < a → 0 < b → ∃ x : ℝ, 0 < x ∧ x < L ∧ x / (L - x) = a / b

theorem c24_true : c24 := by
  intro L a b hL ha hb
  have hab : 0 < a + b := by linarith
  refine ⟨L * a / (a + b), by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ hab]; nlinarith
  · have : L - L * a / (a + b) = L * b / (a + b) := by field_simp; ring
    rw [this]
    field_simp

end OldestOpen.Listed.r1u07
