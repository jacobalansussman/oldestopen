import Mathlib
import OldestOpen.Euclid.BookI
import OldestOpen.Euclid.BookII

/-!
# r4u04, half a: Apollonius, *Cutting-off of a Ratio* II, Loci 7–10 (Halley's Latin, 1706)

Conventions (not fixed by the rules):
* The two lines given in position meet at `M`; they are `{M + a • u}` and `{M + b • v}` with `u, v` linearly
  independent (any two intersecting lines, in any position). The given point on the first is `Γ = M + u`, the given
  point on the second is `Z = M + v` (so `u, v` point from `M` toward `Γ`, `Z`; this is no restriction). A point of
  a line is named by its parameter: `A = M + a • u`, `B = M + b • v`; "`A` between `M` and `Γ`" is `0 < a < 1`,
  "`A` beyond `M`" (on the far side from `Γ`) is `a < 0`, and so on.
* The given point `H` lies within the angle `ΓMZ`: `H = M + s • u + t • v`, `s, t > 0`; the parallels through `H`
  meet the lines at `M + s • u` and `M + t • v`. Locus 7: `s = t = 1` (the parallels fall on `Γ`, `Z`). Loci 8, 9:
  `s = 1` (the parallel to `MZ` falls on `Γ`), the other parallel falls at `Λ = M + t • v` with `t < 1`
  ("short of `Z`", Locus 8) or `t > 1` ("beyond `Z`", Locus 9). Locus 10: `s > 1`, `t > 1`, `E = M + s • u`.
* A line through `H` cutting the lines at `A`, `B` is `H ∈ line[ℝ, A, B]`. The ratio cut off is the ratio of the
  lengths `ΓA : ZB` (Loci 7–9) or `ZB : ΓA` (Locus 10), in the order the text names them. The cases ("modes") are
  given by where `A`, `B` fall, read from the text's own analysis of each case (the figures are lost).
* A construction (R6): the given ratio is the ratio of two given segments `N₁N₂ : S₁S₂`; the data are
  `{M, Γ, Z, H, N₁, N₂, S₁, S₂}` and the points `A`, `B` of the required line are `Constructible` from them.
-/

namespace OldestOpen.Listed.r4u04

open OldestOpen.Euclid

namespace Ha

/-- The data of a problem: the two lines (through `M`, `M + u` and `M`, `M + v`), the point `H`, the ratio. -/
def data (M u v H N₁ N₂ S₁ S₂ : Pt) : Set Pt := {M, M + u, M + v, H, N₁, N₂, S₁, S₂}

theorem mem_line {P Q X : Pt} (c : ℝ) (h : X = P + c • (Q - P)) : X ∈ line[ℝ, P, Q] := by
  have e : P + c • (Q - P) = AffineMap.lineMap P Q c := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; abel
  rw [h, e]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

theorem refl_c {S : Set Pt} {m R : Pt} (hm : Constructible S m) (hR : Constructible S R) :
    Constructible S (m + (m - R)) := by
  by_cases h : R = m
  · subst h; simpa using hm
  · refine Constructible.lineCircle hR hm hm hR h (mem_line 2 (by module)) ?_
    rw [dist_eq_norm, dist_eq_norm]
    have : m + (m - R) - m = -(R - m) := by abel
    rw [this, norm_neg]

theorem transl {S : Set Pt} {P Q R : Pt} (hP : Constructible S P) (hQ : Constructible S Q)
    (hR : Constructible S R) : Constructible S (P + (Q - R)) := by
  by_cases h : P = Q
  · subst h; exact refl_c hP hR
  · have hm := BookI.Prop09to12Aux.constructible_midpoint hP hQ h
    have e : P + (Q - R) = midpoint ℝ P Q + (midpoint ℝ P Q - R) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]; module
    rw [e]; exact refl_c hm hR

/-- A frame on the line `OQ`: `F - O` is perpendicular to `Q - O` and of the same length. -/
def Frame (S : Set Pt) (O Q F : Pt) : Prop :=
  Constructible S O ∧ Constructible S Q ∧ Constructible S F ∧ O ≠ Q ∧
    inner ℝ (F - O) (Q - O) = 0 ∧ ‖F - O‖ = ‖Q - O‖

/-- The numbers `x` with `O + x (Q - O)` constructible. -/
def K (S : Set Pt) (O Q : Pt) (x : ℝ) : Prop := Constructible S (O + x • (Q - O))

theorem exists_frame {S : Set Pt} {O Q : Pt} (hO : Constructible S O) (hQ : Constructible S Q) (h : O ≠ Q) :
    ∃ F, Frame S O Q F := by
  obtain ⟨F₀, hF₀, hne, hin⟩ := BookI.Prop11_true O Q O h (left_mem_affineSpan_pair ℝ _ _)
  have hF₀' : Constructible S F₀ := BookII.constr_trans (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) hF₀
  simp only [vsub_eq_sub] at hin
  have hn0 : 0 < ‖F₀ - O‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hw0 : 0 < ‖Q - O‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  set c := ‖Q - O‖ / ‖F₀ - O‖ with hc
  have hc0 : 0 < c := div_pos hw0 hn0
  refine ⟨O + c • (F₀ - O), hO, hQ, ?_, h, ?_, ?_⟩
  · refine Constructible.lineCircle hO hF₀' hO hQ (Ne.symm hne) (mem_line c rfl) ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc,
      div_mul_cancel₀ _ hn0.ne']
  · rw [add_sub_cancel_left, real_inner_smul_left, hin, mul_zero]
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc, div_mul_cancel₀ _ hn0.ne']

section frame
variable {S : Set Pt} {O Q F : Pt} (hf : Frame S O Q F)
include hf

theorem frame_indep {a b : ℝ} (h : a • (Q - O) = b • (F - O)) : a = 0 ∧ b = 0 := by
  obtain ⟨_, _, _, hOQ, hp, hn⟩ := id hf
  have hw : ‖Q - O‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hOQ.symm)
  have h1 := congrArg (fun X => inner ℝ X (Q - O)) h
  have h2 := congrArg (fun X => inner ℝ X (F - O)) h
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hp, real_inner_comm (F - O) (Q - O)] at h1 h2
  rw [hn] at h2
  constructor
  · have : a * ‖Q - O‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hw
  · have : b * ‖Q - O‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) hw

theorem O_ne_F : O ≠ F := by
  obtain ⟨_, _, _, hOQ, _, hn⟩ := id hf
  intro h; apply hOQ
  have : ‖Q - O‖ = 0 := by rw [← hn, h, sub_self, norm_zero]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

theorem K_zero : K S O Q 0 := by
  unfold K; rw [zero_smul, add_zero]; exact hf.1

theorem K_one : K S O Q 1 := by
  unfold K; rw [one_smul, add_sub_cancel]; exact hf.2.1

theorem K_add {x y : ℝ} (hx : K S O Q x) (hy : K S O Q y) : K S O Q (x + y) := by
  unfold K at *
  have e : O + (x + y) • (Q - O) = O + x • (Q - O) + (O + y • (Q - O) - O) := by module
  rw [e]; exact transl hx hy hf.1

theorem K_neg {x : ℝ} (hx : K S O Q x) : K S O Q (-x) := by
  unfold K at *
  have e : O + (-x) • (Q - O) = O + (O - (O + x • (Q - O))) := by module
  rw [e]; exact transl hf.1 hf.1 hx

theorem K_sub {x y : ℝ} (hx : K S O Q x) (hy : K S O Q y) : K S O Q (x - y) := by
  rw [sub_eq_add_neg]; exact K_add hf hx (K_neg hf hy)

theorem toF {x : ℝ} (hx : K S O Q x) : Constructible S (O + x • (F - O)) := by
  obtain ⟨hO, _, hF, _, _, hn⟩ := id hf
  refine Constructible.lineCircle hO hF hO hx (O_ne_F hf) (mem_line x rfl) ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul, hn]

theorem K_div {x y : ℝ} (hx : K S O Q x) (hy : K S O Q y) (hy0 : y ≠ 0) : K S O Q (x / y) := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact K_zero hf
  have hX := toF hf hx
  have hY := toF hf hy
  have hD := transl hX hf.2.1 hY
  set c := x / y with hc
  have hcy : c * y = x := div_mul_cancel₀ x hy0
  refine Constructible.lineLine hf.1 hf.2.1 hX hD hf.2.2.2.1 ?_ ?_ (mem_line c rfl) (mem_line c ?_)
  · intro h
    have : O + y • (F - O) = Q := by
      have h' := congrArg (fun P => P - (O + x • (F - O))) h
      simp only [sub_self] at h'
      have : Q - (O + y • (F - O)) = 0 := by rw [h']; abel
      exact (sub_eq_zero.1 this).symm
    have h2 : (1 : ℝ) • (Q - O) = y • (F - O) := by rw [← this]; module
    exact one_ne_zero (frame_indep hf h2).1
  · intro h
    have hm : O + x • (F - O) ∈ line[ℝ, O, Q] := h ▸ left_mem_affineSpan_pair ℝ _ _
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm
    obtain ⟨r, hr⟩ := hm
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hr
    have h2 : r • (Q - O) = x • (F - O) := by
      have : r • (Q - O) + O - O = O + x • (F - O) - O := by rw [hr]
      simpa using this
    exact hx0 (frame_indep hf h2).2
  · rw [← hcy]; module

theorem K_mul {x y : ℝ} (hx : K S O Q x) (hy : K S O Q y) : K S O Q (x * y) := by
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact K_zero hf
  have h1 := K_div hf (K_one hf) hy (hy0)
  have := K_div hf hx h1 (one_div_ne_zero hy0)
  have e : x / (1 / y) = x * y := by field_simp
  rwa [e] at this

theorem K_sqrt {x : ℝ} (hx : K S O Q x) (hx0 : 0 ≤ x) : K S O Q (√x) := by
  obtain ⟨hO, hQ, hF, hOQ, hp, hn⟩ := id hf
  have h2 : K S O Q 2 := by have := K_add hf (K_one hf) (K_one hf); norm_num at this; exact this
  have hC : K S O Q ((x - 1) / 2) := K_div hf (K_sub hf hx (K_one hf)) h2 two_ne_zero
  have hP : Constructible S (O + √x • (F - O)) := by
    refine Constructible.lineCircle hO hF hC hx (O_ne_F hf) (mem_line _ rfl) ?_
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have e1 : O + √x • (F - O) - (O + ((x - 1) / 2) • (Q - O)) =
        √x • (F - O) - ((x - 1) / 2) • (Q - O) := by abel
    have e2 : O + x • (Q - O) - (O + ((x - 1) / 2) • (Q - O)) = ((x + 1) / 2) • (Q - O) := by module
    rw [e1, e2, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hp, hn, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs,
      sq_abs, Real.sq_sqrt hx0]
    ring
  unfold K
  refine Constructible.lineCircle hO hQ hO hP hOQ (mem_line _ rfl) ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul, hn]

theorem K_len {X Y : Pt} (hX : Constructible S X) (hY : Constructible S Y) :
    K S O Q (dist X Y / ‖Q - O‖) := by
  obtain ⟨hO, hQ, _, hOQ, _, _⟩ := id hf
  obtain ⟨L, hL, hOL⟩ := BookI.Prop20to23Aux.constructible_transfer hO hX hY
  have hw : 0 < ‖Q - O‖ := norm_pos_iff.2 (sub_ne_zero.2 hOQ.symm)
  refine Constructible.lineCircle hO hQ hO hL hOQ (mem_line _ rfl) ?_
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg dist_nonneg hw.le), div_mul_cancel₀ _ hw.ne', dist_comm L O, hOL]

/-- A number of the frame, times the ratio of the lengths, places a point on another line through `O`. -/
theorem K_other {Z : Pt} (hZ : Constructible S Z) (hOZ : O ≠ Z) {b : ℝ}
    (hb : K S O Q (b * (‖Z - O‖ / ‖Q - O‖))) : Constructible S (O + b • (Z - O)) := by
  obtain ⟨hO, _, _, hOQ, _, _⟩ := id hf
  have hw : 0 < ‖Q - O‖ := norm_pos_iff.2 (sub_ne_zero.2 hOQ.symm)
  refine Constructible.lineCircle hO hZ hO hb hOZ (mem_line b rfl) ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_norm, abs_norm, mul_assoc,
    div_mul_cancel₀ _ hw.ne']

end frame

/-! ### The two lines -/

theorem dl (M u : Pt) (x y : ℝ) : dist (M + x • u) (M + y • u) = |x - y| * ‖u‖ := by
  rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]

theorem dl1 (M u : Pt) (y : ℝ) : dist (M + u) (M + y • u) = |1 - y| * ‖u‖ := by
  have := dl M u 1 y; rwa [one_smul] at this

theorem dl0 (M u : Pt) (y : ℝ) : dist M (M + y • u) = |y| * ‖u‖ := by
  rw [dist_self_add_right, norm_smul, Real.norm_eq_abs]

/-- A line through `H = M + s u + t v` meets the lines at `M + a u`, `M + b v` exactly when `s b + t a = a b`. -/
theorem on_line {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t a b : ℝ} (ht : t ≠ 0) :
    M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] ↔ b ≠ 0 ∧ s * b + t * a = a * b := by
  have hp := LinearIndependent.pair_iff.1 hli
  constructor
  · intro h
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
    obtain ⟨c, hc⟩ := h
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hc
    have e : (a - c * a - s) • u + (c * b - t) • v =
        c • (M + b • v - (M + a • u)) + (M + a • u) - (M + s • u + t • v) := by module
    rw [hc, sub_self] at e
    obtain ⟨h1, h2⟩ := hp _ _ e
    refine ⟨fun hb => ht (by rw [hb] at h2; linarith), ?_⟩
    linear_combination (-b) * h1 - a * h2
  · rintro ⟨hb, h⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨t / b, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have h1 : a - t / b * a = s := by field_simp; linarith
    have h2 : t / b * b = t := div_mul_cancel₀ t hb
    calc (t / b) • (M + b • v - (M + a • u)) + (M + a • u)
        = M + (a - t / b * a) • u + (t / b * b) • v := by module
      _ = M + s • u + t • v := by rw [h1, h2]

theorem pos_u {u v : Pt} (hli : LinearIndependent ℝ ![u, v]) : 0 < ‖u‖ :=
  norm_pos_iff.2 (by simpa using hli.ne_zero 0)

theorem pos_v {u v : Pt} (hli : LinearIndependent ℝ ![u, v]) : 0 < ‖v‖ :=
  norm_pos_iff.2 (by simpa using hli.ne_zero 1)

theorem dl1' (M u : Pt) (y : ℝ) : dist (M + y • u) (M + u) = |y - 1| * ‖u‖ := by
  have := dl M u y 1; rwa [one_smul] at this

theorem dHL (M u v : Pt) (t : ℝ) : dist (M + u + t • v) (M + t • v) = ‖u‖ := by
  rw [add_right_comm, dist_self_add_left]

theorem dGH (M u v : Pt) {t : ℝ} (ht : 0 < t) : dist (M + u) (M + u + t • v) = t * ‖v‖ := by
  rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]

theorem mid_eq (M v : Pt) (x y : ℝ) : midpoint ℝ (M + x • v) (M + y • v) = M + ((x + y) / 2) • v := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]; module

theorem ptA {S : Set Pt} {M u : Pt} {a : ℝ} (h : K S M (M + u) a) : Constructible S (M + a • u) := by
  unfold K at h; rwa [add_sub_cancel_left] at h

section kit
variable {S : Set Pt} {M u v F : Pt} (hf : Frame S M (M + u) F)
include hf

theorem KVU_of (hM : Constructible S M) (hZ : Constructible S (M + v)) : K S M (M + u) (‖v‖ / ‖u‖) := by
  have := K_len hf hM hZ; rwa [dist_self_add_right, add_sub_cancel_left] at this

theorem Kr_of {N₁ N₂ S₁ S₂ : Pt} (h1 : Constructible S N₁) (h2 : Constructible S N₂) (h3 : Constructible S S₁)
    (h4 : Constructible S S₂) (hS : S₁ ≠ S₂) : K S M (M + u) (dist N₁ N₂ / dist S₁ S₂) := by
  have hu : ‖M + u - M‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hf.2.2.2.1.symm)
  have := K_div hf (K_len hf h1 h2) (K_len hf h3 h4) (div_ne_zero (dist_pos.2 hS).ne' hu)
  have e : dist N₁ N₂ / ‖M + u - M‖ / (dist S₁ S₂ / ‖M + u - M‖) = dist N₁ N₂ / dist S₁ S₂ := by
    field_simp
  rwa [e] at this

theorem Kt_of (hM : Constructible S M) (hZ : Constructible S (M + v)) (hv : 0 < ‖v‖) {t : ℝ}
    (hL : Constructible S (M + t • v)) (ht : 0 < t) : K S M (M + u) t := by
  have hu : 0 < ‖u‖ := by
    have := norm_ne_zero_iff.2 (sub_ne_zero.2 hf.2.2.2.1.symm)
    rw [add_sub_cancel_left] at this; exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm this)
  have h1 := K_len hf hM hL
  rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht, add_sub_cancel_left] at h1
  have h2 := K_div hf h1 (KVU_of hf hM hZ) (div_pos hv hu).ne'
  have e : t * ‖v‖ / ‖u‖ / (‖v‖ / ‖u‖) = t := by field_simp
  rwa [e] at h2

theorem ptB (hM : Constructible S M) (hZ : Constructible S (M + v)) (hv : v ≠ 0) {b : ℝ}
    (h : K S M (M + u) (b * (‖v‖ / ‖u‖))) : Constructible S (M + b • v) := by
  have hne : M ≠ M + v := by intro h'; apply hv; simpa using h'
  have := K_other hf hZ hne (b := b) (by rwa [add_sub_cancel_left, add_sub_cancel_left])
  rwa [add_sub_cancel_left] at this

theorem K_root {t k σ ε : ℝ} (Kt : K S M (M + u) t) (Kk : K S M (M + u) k) (Kσ : K S M (M + u) σ)
    (Kε : K S M (M + u) ε) (hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + ε * k) :
    K S M (M + u) ((1 + t) / 2 + σ * √((1 - t) / 2 * ((1 - t) / 2) + ε * k)) := by
  have K2 : K S M (M + u) 2 := by
    have := K_add hf (K_one hf) (K_one hf); norm_num at this; exact this
  have Kh := K_div hf (K_sub hf (K_one hf) Kt) K2 two_ne_zero
  have Kc := K_div hf (K_add hf (K_one hf) Kt) K2 two_ne_zero
  exact K_add hf Kc (K_mul hf Kσ (K_sqrt hf (K_add hf (K_mul hf Kh Kh) (K_mul hf Kε Kk)) hp))

end kit

/-- The foot on the second line of the parallel through `H` to the first line is constructible. -/
theorem foot {S : Set Pt} {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t : ℝ} (hs : s ≠ 0)
    (hM : Constructible S M) (hU : Constructible S (M + u)) (hV : Constructible S (M + v))
    (hH : Constructible S (M + s • u + t • v)) : Constructible S (M + t • v) := by
  have hp := LinearIndependent.pair_iff.1 hli
  have hD := transl hH hM hU
  have hv : v ≠ 0 := by simpa using hli.ne_zero 1
  refine Constructible.lineLine hM hV hH hD (by intro h; apply hv; simpa using h) ?_ ?_ (mem_line t (by module))
    (mem_line s (by module))
  · intro h
    have e : (1 : ℝ) • u + (0 : ℝ) • v =
        (M + s • u + t • v) - ((M + s • u + t • v) + (M - (M + u))) := by module
    rw [← h, sub_self] at e
    exact one_ne_zero (hp _ _ e).1
  · intro h
    have hm : M + s • u + t • v ∈ line[ℝ, M, M + v] := by rw [h]; exact left_mem_affineSpan_pair ℝ _ _
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hm
    obtain ⟨c, hc⟩ := hm
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hc
    have e : s • u + (t - c) • v = (M + s • u + t • v) - (c • (M + v - M) + M) := by module
    rw [hc, sub_self] at e
    exact hs (hp _ _ e).1

theorem kit89 {M u v N₁ N₂ S₁ S₂ : Pt} (hli : LinearIndependent ℝ ![u, v]) (hS : S₁ ≠ S₂) {t : ℝ}
    (ht : 0 < t) {F : Pt} (hf : Frame (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) F) :
    K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) t ∧
    K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) (dist N₁ N₂ / dist S₁ S₂) ∧
    K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) (‖v‖ / ‖u‖) := by
  have hM : Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M := .of_mem (by simp [data])
  have hU : Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + u) := .of_mem (by simp [data])
  have hZ : Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + v) := .of_mem (by simp [data])
  have hH : Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + u + t • v) := .of_mem (by simp [data])
  have hL := transl hH hM hU
  have e : M + u + t • v + (M - (M + u)) = M + t • v := by abel
  rw [e] at hL
  refine ⟨Kt_of hf hM hZ (pos_v hli) hL ht, Kr_of hf (.of_mem (by simp [data])) (.of_mem (by simp [data]))
    (.of_mem (by simp [data])) (.of_mem (by simp [data])) hS, KVU_of hf hM hZ⟩

theorem kit10 {M u v N₁ N₂ S₁ S₂ : Pt} (hli : LinearIndependent ℝ ![u, v]) (hS : S₁ ≠ S₂) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {F : Pt} (hf : Frame (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) F) :
    K (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) s ∧
    K (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) t ∧
    K (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) (dist N₁ N₂ / dist S₁ S₂) ∧
    K (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) (‖v‖ / ‖u‖) := by
  have hp := LinearIndependent.pair_iff.1 hli
  have hli' : LinearIndependent ℝ ![v, u] :=
    LinearIndependent.pair_iff.2 (fun a b h => by
      have := hp b a (by rw [add_comm]; exact h); exact ⟨this.2, this.1⟩)
  have hM : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M := .of_mem (by simp [data])
  have hU : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + u) := .of_mem (by simp [data])
  have hZ : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + v) := .of_mem (by simp [data])
  have hH : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + s • u + t • v) :=
    .of_mem (by simp [data])
  have hL := foot hli hs.ne' hM hU hZ hH
  have hH' : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + t • v + s • u) := by
    rw [show M + t • v + s • u = M + s • u + t • v by abel]; exact hH
  have hE := foot hli' ht.ne' hM hZ hU hH'
  refine ⟨?_, Kt_of hf hM hZ (pos_v hli) hL ht, Kr_of hf (.of_mem (by simp [data])) (.of_mem (by simp [data]))
    (.of_mem (by simp [data])) (.of_mem (by simp [data])) hS, KVU_of hf hM hZ⟩
  unfold K; rwa [add_sub_cancel_left]

/-- Loci 8, 9: the ratio cut off by a line through `H = M + u + t v`. -/
theorem rat89 {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {t a b : ℝ} (ht : 0 < t) (hb1 : b ≠ 1)
    (h : M + u + t • v ∈ line[ℝ, M + a • u, M + b • v]) :
    b ≠ t ∧ a * (b - t) = b ∧ |1 - a| * |b - t| = t ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = t * ‖u‖ / (|(b - t) * (b - 1)| * ‖v‖) := by
  have h' : M + (1 : ℝ) • u + t • v ∈ line[ℝ, M + a • u, M + b • v] := by rwa [one_smul]
  obtain ⟨hb0, hr⟩ := (on_line hli ht.ne').1 h'
  have e1 : a * (b - t) = b := by linear_combination (-1 : ℝ) * hr
  have hbt : b ≠ t := by
    intro hbt; rw [hbt, sub_self, mul_zero] at e1; linarith
  have e2 : (1 - a) * (b - t) = -t := by linear_combination (-1 : ℝ) * e1
  have e3 : |1 - a| * |b - t| = t := by rw [← abs_mul, e2, abs_neg, abs_of_pos ht]
  refine ⟨hbt, e1, e3, ?_⟩
  have hU := pos_u hli
  have hV := pos_v hli
  have h1 : 0 < |b - t| := abs_pos.2 (sub_ne_zero.2 hbt)
  have h2 : 0 < |1 - b| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hb1))
  rw [dl1, dl1, abs_mul, abs_sub_comm b 1, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (‖u‖ * |1 - b| * ‖v‖) * e3

/-- Locus 10: the ratio `ZB : ΓA` cut off by a line through `H = M + s u + t v`. -/
theorem rat10 {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha1 : a ≠ 1) (h : M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v]) :
    a ≠ s ∧ b * (a - s) = t * a ∧ |1 - b| * |a - s| = |(t - 1) * a + s| ∧
      dist (M + v) (M + b • v) / dist (M + u) (M + a • u) =
        |(t - 1) * a + s| * ‖v‖ / (|a - s| * |1 - a| * ‖u‖) := by
  obtain ⟨hb0, hr⟩ := (on_line hli ht.ne').1 h
  have e1 : b * (a - s) = t * a := by linear_combination (-1 : ℝ) * hr
  have has : a ≠ s := by
    intro has; rw [has, sub_self, mul_zero] at e1
    have : t * s ≠ 0 := by positivity
    exact this e1.symm
  have e2 : (1 - b) * (a - s) = -((t - 1) * a + s) := by linear_combination (-1 : ℝ) * e1
  have e3 : |1 - b| * |a - s| = |(t - 1) * a + s| := by rw [← abs_mul, e2, abs_neg]
  refine ⟨has, e1, e3, ?_⟩
  have hU := pos_u hli
  have hV := pos_v hli
  have h1 : 0 < |a - s| := abs_pos.2 (sub_ne_zero.2 has)
  have h2 : 0 < |1 - a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ha1))
  rw [dl1, dl1, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (‖v‖ * |1 - a| * ‖u‖) * e3

/-- Loci 8, 9: from a constructible `b` solving the problem, the line through `H`. -/
theorem L89 {M u v N₁ N₂ S₁ S₂ : Pt} (hli : LinearIndependent ℝ ![u, v]) (hN : N₁ ≠ N₂) (hS : S₁ ≠ S₂)
    {t b : ℝ} (ht : 0 < t) (hbt : b ≠ t) (hb0 : b ≠ 0)
    (hk : |(b - t) * (b - 1)| = t * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖))
    (hK : ∀ F, Frame (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) F →
      K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) b) :
    M + u + t • v ∈ line[ℝ, M + (b / (b - t)) • u, M + b • v] ∧
    dist (M + u) (M + (b / (b - t)) • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
    Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + (b / (b - t)) • u) ∧
    Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v) := by
  have hU := pos_u hli
  have hV := pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hbt' : b - t ≠ 0 := sub_ne_zero.2 hbt
  have hl : M + u + t • v ∈ line[ℝ, M + (b / (b - t)) • u, M + b • v] := by
    rw [show M + u + t • v = M + (1 : ℝ) • u + t • v by rw [one_smul]]
    refine (on_line hli ht.ne').2 ⟨hb0, ?_⟩
    field_simp; ring
  have hb1 : b ≠ 1 := by
    intro h; rw [h, sub_self, mul_zero, abs_zero] at hk
    have : 0 < t * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖) := by positivity
    linarith
  refine ⟨hl, ?_, ?_⟩
  · rw [(rat89 hli ht hb1 hl).2.2.2, hk]; field_simp
  · have hM : Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M := .of_mem (by simp [data])
    have hΓ : Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + u) := .of_mem (by simp [data])
    have hZ : Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + v) := .of_mem (by simp [data])
    have hu : M ≠ M + u := by intro h; apply hU.ne'; simpa using congrArg (fun X => ‖X - M‖) h.symm
    obtain ⟨F, hf⟩ := exists_frame hM hΓ hu
    have Kb := hK F hf
    obtain ⟨Kt, _, KVU⟩ := kit89 hli hS ht hf
    exact ⟨ptA (K_div hf Kb (K_sub hf Kb Kt) hbt'),
      ptB hf hM hZ (by simpa using hli.ne_zero 1) (K_mul hf Kb KVU)⟩

/-- Locus 10: from a constructible `a` solving the problem, the line through `H`. -/
theorem L10 {M u v N₁ N₂ S₁ S₂ : Pt} (hli : LinearIndependent ℝ ![u, v]) (hN : N₁ ≠ N₂) (hS : S₁ ≠ S₂)
    {s t a : ℝ} (hs : 0 < s) (ht : 0 < t) (has : a ≠ s) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hk : |(t - 1) * a + s| * ‖v‖ = dist N₁ N₂ / dist S₁ S₂ * |a - s| * |1 - a| * ‖u‖)
    (hK : ∀ F, Frame (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) F →
      K (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) a) :
    M + s • u + t • v ∈ line[ℝ, M + a • u, M + (t * a / (a - s)) • v] ∧
    dist (M + v) (M + (t * a / (a - s)) • v) / dist (M + u) (M + a • u) = dist N₁ N₂ / dist S₁ S₂ ∧
    Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
    Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + (t * a / (a - s)) • v) := by
  have hU := pos_u hli
  have hV := pos_v hli
  have has' : a - s ≠ 0 := sub_ne_zero.2 has
  have hl : M + s • u + t • v ∈ line[ℝ, M + a • u, M + (t * a / (a - s)) • v] := by
    refine (on_line hli ht.ne').2 ⟨div_ne_zero (mul_ne_zero ht.ne' ha0) has', ?_⟩
    field_simp; ring
  refine ⟨hl, ?_, ?_⟩
  · rw [(rat10 hli hs ht ha1 hl).2.2.2]
    have h1 : 0 < |a - s| := abs_pos.2 has'
    have h2 : 0 < |1 - a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ha1))
    rw [div_eq_iff (by positivity), hk]; ring
  · have hM : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M := .of_mem (by simp [data])
    have hΓ : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + u) := .of_mem (by simp [data])
    have hZ : Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + v) := .of_mem (by simp [data])
    have hu : M ≠ M + u := by intro h; apply hU.ne'; simpa using congrArg (fun X => ‖X - M‖) h.symm
    obtain ⟨F, hf⟩ := exists_frame hM hΓ hu
    have Ka := hK F hf
    obtain ⟨Ks, Kt, _, KVU⟩ := kit10 hli hS hs ht hf
    exact ⟨ptA Ka, ptB hf hM hZ (by simpa using hli.ne_zero 1)
      (K_mul hf (K_div hf (K_mul hf Kt Ka) (K_sub hf Ka Ks) has') KVU)⟩

/-! ### Quadratics -/

theorem quad_fac {α β γ d x : ℝ} (hα : α ≠ 0) (hd : d * d = β * β - 4 * α * γ) :
    α * x * x - β * x + γ = α * (x - (β - d) / (2 * α)) * (x - (β + d) / (2 * α)) := by
  have e : α * (x - (β - d) / (2 * α)) * (x - (β + d) / (2 * α)) =
      α * x * x - β * x + (β * β - d * d) / (4 * α) := by field_simp; ring
  rw [e, hd]; field_simp; ring

theorem quad_lo {α β γ x₀ x₁ : ℝ} (hα : 0 < α) (h01 : x₀ < x₁) (h0 : 0 < α * x₀ * x₀ - β * x₀ + γ)
    (h1 : α * x₁ * x₁ - β * x₁ + γ < 0) :
    0 ≤ β * β - 4 * α * γ ∧
    x₀ < (β - √(β * β - 4 * α * γ)) / (2 * α) ∧ (β - √(β * β - 4 * α * γ)) / (2 * α) < x₁ ∧
    α * ((β - √(β * β - 4 * α * γ)) / (2 * α)) * ((β - √(β * β - 4 * α * γ)) / (2 * α)) -
      β * ((β - √(β * β - 4 * α * γ)) / (2 * α)) + γ = 0 := by
  have hD : (2 * α * x₁ - β) ^ 2 < β * β - 4 * α * γ := by nlinarith
  have hD0 : 0 ≤ β * β - 4 * α * γ := le_trans (sq_nonneg _) hD.le
  set d := √(β * β - 4 * α * γ) with hd
  have hdd : d * d = β * β - 4 * α * γ := Real.mul_self_sqrt hD0
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hgt : β - 2 * α * x₁ < d := by nlinarith
  have hgt' : 2 * α * x₁ - β < d := by nlinarith
  have hlo : (β - d) / (2 * α) < x₁ := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hhi : x₁ < (β + d) / (2 * α) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have fac := quad_fac (x := x₀) hα.ne' hdd
  refine ⟨hD0, ?_, hlo, ?_⟩
  · by_contra hc; push Not at hc
    have : (x₀ - (β - d) / (2 * α)) * (x₀ - (β + d) / (2 * α)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  · rw [quad_fac hα.ne' hdd]; ring

theorem quad_hi {α β γ x₀ x₁ : ℝ} (hα : 0 < α) (h01 : x₀ < x₁) (h0 : α * x₀ * x₀ - β * x₀ + γ < 0)
    (h1 : 0 < α * x₁ * x₁ - β * x₁ + γ) :
    0 ≤ β * β - 4 * α * γ ∧
    x₀ < (β + √(β * β - 4 * α * γ)) / (2 * α) ∧ (β + √(β * β - 4 * α * γ)) / (2 * α) < x₁ ∧
    α * ((β + √(β * β - 4 * α * γ)) / (2 * α)) * ((β + √(β * β - 4 * α * γ)) / (2 * α)) -
      β * ((β + √(β * β - 4 * α * γ)) / (2 * α)) + γ = 0 := by
  have hD : (2 * α * x₀ - β) ^ 2 < β * β - 4 * α * γ := by nlinarith
  have hD0 : 0 ≤ β * β - 4 * α * γ := le_trans (sq_nonneg _) hD.le
  set d := √(β * β - 4 * α * γ) with hd
  have hdd : d * d = β * β - 4 * α * γ := Real.mul_self_sqrt hD0
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hgt : β - 2 * α * x₀ < d := by nlinarith
  have hgt' : 2 * α * x₀ - β < d := by nlinarith
  have hlo : (β - d) / (2 * α) < x₀ := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hhi : x₀ < (β + d) / (2 * α) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have fac := quad_fac (x := x₁) hα.ne' hdd
  refine ⟨hD0, hhi, ?_, ?_⟩
  · by_contra hc; push Not at hc
    have : (x₁ - (β - d) / (2 * α)) * (x₁ - (β + d) / (2 * α)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  · rw [quad_fac hα.ne' hdd]; ring

/-- Loci 8, 9, a segment `B` strictly between `Λ` and `Z`: the ratio is least at the midpoint. -/
theorem min89 {t b U V : ℝ} (ht : 0 < t) (hU : 0 < U) (hV : 0 < V) (hneg : (b - t) * (b - 1) < 0) :
    t * U / ((1 - t) / 2 * ((1 - t) / 2) * V) ≤ t * U / (|(b - t) * (b - 1)| * V) ∧
    (b ≠ (1 + t) / 2 → t * U / ((1 - t) / 2 * ((1 - t) / 2) * V) < t * U / (|(b - t) * (b - 1)| * V)) := by
  rw [abs_of_neg hneg]
  have e : -((b - t) * (b - 1)) = (1 - t) / 2 * ((1 - t) / 2) - (b - (1 + t) / 2) ^ 2 := by ring
  have hp : 0 < -((b - t) * (b - 1)) := by linarith
  rw [e] at hp ⊢
  have hh : 0 < (1 - t) / 2 * ((1 - t) / 2) := by nlinarith [sq_nonneg (b - (1 + t) / 2)]
  constructor
  · rw [div_le_div_iff₀ (mul_pos hh hV) (mul_pos hp hV)]
    have : 0 ≤ (b - (1 + t) / 2) ^ 2 := sq_nonneg _
    have : 0 < t * U * V := by positivity
    nlinarith
  · intro hb
    rw [div_lt_div_iff₀ (mul_pos hh hV) (mul_pos hp hV)]
    have : 0 < (b - (1 + t) / 2) ^ 2 := by have := sub_ne_zero.2 hb; positivity
    have : 0 < t * U * V := by positivity
    nlinarith

theorem midL (M v : Pt) (t : ℝ) : midpoint ℝ (M + t • v) (M + v) = M + ((1 + t) / 2) • v := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]; module

theorem midZ (M v : Pt) (t : ℝ) : midpoint ℝ (M + v) (M + t • v) = M + ((1 + t) / 2) • v := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]; module

theorem k_lt {t U V r : ℝ} (ht : 0 < t) (hU : 0 < U) (hV : 0 < V) (hr : 0 < r) (h : U / V < r) :
    t / (r * (V / U)) < t := by
  have h1 : 1 < r * (V / U) := by
    rw [div_lt_iff₀ hV] at h; rw [← mul_div_assoc, one_lt_div hU]; linarith
  rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem k_gt {t U V r : ℝ} (ht : 0 < t) (hU : 0 < U) (hV : 0 < V) (hr : 0 < r) (h : r < U / V) :
    t < t / (r * (V / U)) := by
  have h1 : r * (V / U) < 1 := by
    rw [lt_div_iff₀ hV] at h; rw [← mul_div_assoc, div_lt_one hU]; linarith
  rw [lt_div_iff₀ (by positivity)]; nlinarith

theorem habs (t : ℝ) (ht : t ≠ 1) :
    |((1 + t) / 2 - t) * ((1 + t) / 2 - 1)| = (1 - t) / 2 * ((1 - t) / 2) := by
  rw [show ((1 + t) / 2 - t) * ((1 + t) / 2 - 1) = -((1 - t) / 2 * ((1 - t) / 2)) by ring, abs_neg,
    abs_of_pos (mul_self_pos.2 (by intro h; apply ht; linarith))]

theorem rect_lt {t b V : ℝ} (hV : 0 < V) (hneg : (b - t) * (b - 1) < 0) (hbc : b ≠ (1 + t) / 2) :
    |b - 1| * V * (|b - t| * V) < |(1 + t) / 2 - 1| * V * (|(1 + t) / 2 - t| * V) := by
  have e1 : |b - 1| * V * (|b - t| * V) = |(b - t) * (b - 1)| * (V * V) := by rw [abs_mul]; ring
  have e2 : |(1 + t) / 2 - 1| * V * (|(1 + t) / 2 - t| * V) =
      |((1 + t) / 2 - t) * ((1 + t) / 2 - 1)| * (V * V) := by rw [abs_mul]; ring
  rw [e1, e2, abs_of_neg hneg,
    show ((1 + t) / 2 - t) * ((1 + t) / 2 - 1) = -((1 - t) / 2 * ((1 - t) / 2)) by ring, abs_neg,
    abs_of_nonneg (mul_self_nonneg _)]
  have h1 : 0 < (b - (1 + t) / 2) ^ 2 := by have := sub_ne_zero.2 hbc; positivity
  have h2 : 0 < V * V := by positivity
  have e3 : (1 - t) / 2 * ((1 - t) / 2) - -((b - t) * (b - 1)) = (b - (1 + t) / 2) ^ 2 := by ring
  nlinarith [mul_pos h1 h2]

theorem prod89 {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {t a b r : ℝ} (ht : 0 < t) (hb1 : b ≠ 1)
    (h : M + u + t • v ∈ line[ℝ, M + a • u, M + b • v])
    (hr : dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = r) :
    dist (M + u) (M + a • u) * dist (M + t • v) (M + b • v) =
        dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) ∧
    dist (M + t • v) (M + b • v) * dist (M + b • v) (M + v) =
        dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) / r := by
  obtain ⟨hbt, _, h3, hrat⟩ := rat89 hli ht hb1 h
  have hU := pos_u hli
  have hV := pos_v hli
  have h1 : |b - t| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hbt)
  have h2 : |b - 1| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hb1)
  rw [← hr, hrat, dl1, dl, dl1', dGH M u v ht, dHL, abs_sub_comm t b, abs_mul]
  constructor
  · linear_combination (‖u‖ * ‖v‖) * h3
  · field_simp

/-- Locus 10, Case 2: the line through `Λ` with `ΘΛ² = ΘE · ΘΓ` cuts the least ratio. -/
theorem min10 {θ s t l a U V : ℝ} (hU : 0 < U) (hV : 0 < V) (ht : 1 < t) (hθs : θ * (t - 1) = -s)
    (hθ : θ < 0) (hX : (l - θ) * (l - θ) = (s - θ) * (1 - θ)) (hl1 : 1 < l) (hls : l < s)
    (ha1 : 1 < a) (has : a < s) (hal : a ≠ l) :
    |(t - 1) * l + s| * V / (|l - s| * |1 - l| * U) < |(t - 1) * a + s| * V / (|a - s| * |1 - a| * U) := by
  have hsl : (t - 1) * l + s = (t - 1) * (l - θ) := by linear_combination hθs
  have hsa : (t - 1) * a + s = (t - 1) * (a - θ) := by linear_combination hθs
  have p1 : 0 < (t - 1) * (l - θ) := mul_pos (by linarith) (by linarith)
  have p2 : 0 < (t - 1) * (a - θ) := mul_pos (by linarith) (by linarith)
  rw [hsl, hsa, abs_of_pos p1, abs_of_pos p2, abs_of_neg (by linarith : l - s < 0),
    abs_of_neg (by linarith : 1 - l < 0), abs_of_neg (by linarith : a - s < 0),
    abs_of_neg (by linarith : 1 - a < 0)]
  have hD : (a - θ) * (s - l) * (l - 1) - (l - θ) * (s - a) * (a - 1) = (l - θ) * (a - l) ^ 2 := by
    linear_combination (a - l) * hX
  have hp : 0 < (l - θ) * (a - l) ^ 2 := by
    have := sub_ne_zero.2 hal
    have : 0 < l - θ := by linarith
    positivity
  have hk : (l - θ) * (s - a) * (a - 1) < (a - θ) * (s - l) * (l - 1) := by linarith
  have hq : 0 < (t - 1) * V * U := by have : 0 < t - 1 := by linarith
                                      positivity
  have h1 : 0 < -(l - s) * -(1 - l) * U := by
    have : 0 < s - l := by linarith
    have : 0 < l - 1 := by linarith
    nlinarith [mul_pos (mul_pos this ‹0 < s - l›) hU]
  have h2 : 0 < -(a - s) * -(1 - a) * U := by
    have : 0 < s - a := by linarith
    have : 0 < a - 1 := by linarith
    nlinarith [mul_pos (mul_pos this ‹0 < s - a›) hU]
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [mul_lt_mul_of_pos_left hk hq]

theorem less_shape {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : b < 0) :
    dist (M + u) (M + a • u) < dist M (M + u) ∧ dist M (M + v) < dist (M + v) (M + b • v) ∧
    dist M (M + v) / dist (M + v) (M + b • v) < dist M (M + u) / dist (M + u) (M + a • u) ∧
    dist (M + u) (M + a • u) / dist (M + v) (M + b • v) < dist (M + u) M / dist M (M + v) := by
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  simp only [Ha.dl1, dist_self_add_right, dist_self_add_left]
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < 1 - b := by linarith
  rw [abs_of_pos h1, abs_of_pos h2]
  have hUV := mul_pos hU hV
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (mul_pos h2 hV) (mul_pos h1 hU)]; nlinarith [mul_pos hUV (by linarith : 0 < a - b)]
  · rw [div_lt_div_iff₀ (mul_pos h2 hV) hV]; nlinarith [mul_pos hUV (by linarith : 0 < a - b)]

theorem more_shape {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {a b : ℝ} (ha : a < 0) (hb0 : 0 < b)
    (hb1 : b < 1) :
    dist (M + u) M < dist (M + u) (M + a • u) ∧ dist (M + v) (M + b • v) < dist (M + v) M ∧
    dist (M + v) (M + b • v) / dist (M + v) M < dist (M + u) (M + a • u) / dist (M + u) M ∧
    dist (M + u) M / dist M (M + v) < dist (M + u) (M + a • u) / dist (M + v) (M + b • v) := by
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  simp only [Ha.dl1, dist_self_add_right, dist_self_add_left]
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < 1 - b := by linarith
  rw [abs_of_pos h1, abs_of_pos h2]
  have hUV := mul_pos hU hV
  refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hV hU]; nlinarith [mul_pos hUV (by linarith : 0 < b - a)]
  · rw [div_lt_div_iff₀ hV (mul_pos h2 hV)]; nlinarith [mul_pos hUV (by linarith : 0 < b - a)]

/-- The root `(1 + t)/2 ± √(((1 - t)/2)² ± k)`, `k = t U / (r V)`, of the application of areas in Loci 8, 9. -/
noncomputable def bb (t r U V σ ε : ℝ) : ℝ := (1 + t) / 2 + σ * √((1 - t) / 2 * ((1 - t) / 2) + ε * (t / (r * (V / U))))

theorem solve89 {M u v N₁ N₂ S₁ S₂ : Pt} (hli : LinearIndependent ℝ ![u, v]) (hN : N₁ ≠ N₂) (hS : S₁ ≠ S₂)
    {t σ ε b : ℝ} (ht0 : 0 < t) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1)
    (hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + ε * (t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖))))
    (hb : b = bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ σ ε) (hbt : b ≠ t) (hb0 : b ≠ 0) :
    M + u + t • v ∈ line[ℝ, M + (b / (b - t)) • u, M + b • v] ∧
    dist (M + u) (M + (b / (b - t)) • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
    Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + (b / (b - t)) • u) ∧
    Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v) := by
  have hU := pos_u hli
  have hV := pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hx0 : 0 < dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖) := mul_pos hr0 (div_pos hV hU)
  have hk0 : 0 < t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos ht0 hx0
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hεa : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  set δ := √((1 - t) / 2 * ((1 - t) / 2) + ε * (t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)))) with hδ
  have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + ε * (t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖))) :=
    Real.mul_self_sqrt hp
  have hbk : (b - t) * (b - 1) = ε * (t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖))) := by
    rw [hb]; unfold bb; rw [← hδ]; linear_combination (δ * δ) * hσ2 + hδ2
  refine L89 hli hN hS ht0 hbt hb0 (by rw [hbk, abs_mul, hεa, one_mul, abs_of_pos hk0]; field_simp) ?_
  intro F hf
  obtain ⟨Kt, Kr, KVU⟩ := kit89 hli hS ht0 hf
  have Kσ : K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) σ := by
    rcases hσ with h | h <;> rw [h]
    · exact K_one hf
    · exact K_neg hf (K_one hf)
  have Kε : K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) ε := by
    rcases hε with h | h <;> rw [h]
    · exact K_one hf
    · exact K_neg hf (K_one hf)
  rw [hb]; unfold bb
  exact K_root hf Kt (K_div hf Kt (K_mul hf Kr KVU) hx0.ne') Kσ Kε hp

theorem K_two {S : Set Pt} {O Q F : Pt} (hf : Frame S O Q F) : K S O Q 2 := by
  have := K_add hf (K_one hf) (K_one hf); norm_num at this; exact this

theorem K_four {S : Set Pt} {O Q F : Pt} (hf : Frame S O Q F) : K S O Q 4 := by
  have := K_add hf (K_two hf) (K_two hf); norm_num at this; exact this

/-- Locus 10: the point `Θ` where `HZ` meets the first line. -/
theorem theta10 {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t θ : ℝ} (hs : 1 < s) (ht : 1 < t)
    (he : M + s • u + t • v ∈ line[ℝ, M + θ • u, M + v]) : θ * (t - 1) = -s ∧ θ < 0 := by
  have he' : M + s • u + t • v ∈ line[ℝ, M + θ • u, M + (1 : ℝ) • v] := by rwa [one_smul]
  obtain ⟨_, h⟩ := (on_line hli (by linarith : t ≠ 0)).1 he'
  have h1 : θ * (t - 1) = -s := by linear_combination h
  exact ⟨h1, by nlinarith⟩

/-- Locus 10: the point `Λ` with `ΘΛ² = ΘE · ΘΓ` lies between `Γ` and `E`. -/
theorem setup10 {M u v : Pt} (hli : LinearIndependent ℝ ![u, v]) {s t θ l : ℝ} (hs : 1 < s) (ht : 1 < t)
    (he : M + s • u + t • v ∈ line[ℝ, M + θ • u, M + v]) (hθl : θ < l)
    (hl2 : dist (M + θ • u) (M + l • u) ^ 2 = dist (M + θ • u) (M + s • u) * dist (M + θ • u) (M + u)) :
    θ * (t - 1) = -s ∧ θ < 0 ∧ (l - θ) * (l - θ) = (s - θ) * (1 - θ) ∧ 1 < l ∧ l < s := by
  obtain ⟨hθs, hθ⟩ := theta10 hli hs ht he
  have hU := pos_u hli
  rw [dl, dl, dl1', abs_of_neg (by linarith : θ - l < 0), abs_of_neg (by linarith : θ - s < 0),
    abs_of_neg (by linarith : θ - 1 < 0)] at hl2
  have h2 : ((l - θ) * (l - θ)) * (‖u‖ * ‖u‖) = ((s - θ) * (1 - θ)) * (‖u‖ * ‖u‖) := by
    linear_combination hl2
  have hX := mul_right_cancel₀ (by positivity) h2
  refine ⟨hθs, hθ, hX, ?_, ?_⟩
  · nlinarith
  · nlinarith

end Ha

/-! ## The parts of a case

Some cases are stated by their parts. The given point is `H = M + s u + t v` (`Ha.Hp`): Locus 7 has `s = t = 1`, Loci
8 and 9 have `s = 1`. A case (`Ha.m7c3`, ...) is a condition on `s, t` and on the parameters `a, b` of `A = M + a u`,
`B = M + b v`; the ratio is `ΓA : ZB` (`Ha.rGZ`, Loci 7–9) or `ZB : ΓA` (`Ha.rZG`, Locus 10). A condition on the
given ratio (`Ha.ltGZ`, ...) may depend on the configuration.
* `Ha.Ana`, the analysis: every line of the case through `H` cutting off a given ratio has its points `A`, `B`
  constructible from the data ("the line is given in position").
* `Ha.Nec`, the determination: every line of the case through `H` cuts off a ratio satisfying the condition.
* `Ha.Comp`, the composition: for every given ratio satisfying the condition there is a line of the case through `H`
  cutting it off, its points constructible from the data.
* `Ha.Uniq`: two lines of the case cutting off the same ratio (satisfying the condition) are the same line. -/

namespace Ha

/-- The given point `H = M + s u + t v`. -/
def Hp (M u v : Pt) (s t : ℝ) : Pt := M + s • u + t • v

/-- The line through `A = M + a u` and `B = M + b v` passes through `H`. -/
def thr (M u v : Pt) (s t a b : ℝ) : Prop := Hp M u v s t ∈ line[ℝ, M + a • u, M + b • v]

/-- The ratio `ΓA : ZB` cut off. -/
noncomputable def rGZ (M u v : Pt) (a b : ℝ) : ℝ := dist (M + u) (M + a • u) / dist (M + v) (M + b • v)

/-- The ratio `ZB : ΓA` cut off. -/
noncomputable def rZG (M u v : Pt) (a b : ℝ) : ℝ := dist (M + v) (M + b • v) / dist (M + u) (M + a • u)

/-- Locus 7: `H = M + u + v`. -/
def Loc7 (s t : ℝ) : Prop := s = 1 ∧ t = 1
/-- Locus 8: `H = M + u + t v`, `0 < t < 1`. -/
def Loc8 (s t : ℝ) : Prop := s = 1 ∧ 0 < t ∧ t < 1
/-- Locus 9: `H = M + u + t v`, `t > 1`. -/
def Loc9 (s t : ℝ) : Prop := s = 1 ∧ 1 < t
/-- Locus 10: `H = M + s u + t v`, `s, t > 1`. -/
def Loc10 (s t : ℝ) : Prop := 1 < s ∧ 1 < t

/-- Locus 7, Case 3: `A` beyond `M` from `Γ`, `B` strictly between `M` and `Z`. -/
def m7c3 (_s _t a b : ℝ) : Prop := a < 0 ∧ 0 < b ∧ b < 1
/-- Locus 8, Case 1: `A` beyond `Γ`, `B` beyond `Z`. -/
def m8c1 (_s _t a b : ℝ) : Prop := 1 < a ∧ 1 < b
/-- Locus 8, Case 2: `B` strictly between `Λ = M + t v` and `Z`. -/
def m8c2 (_s t _a b : ℝ) : Prop := t < b ∧ b < 1
/-- Locus 8, Case 3: `A` strictly between `M` and `Γ`, `B` beyond `M` from `Z`. -/
def m8c3 (_s _t a b : ℝ) : Prop := 0 < a ∧ a < 1 ∧ b < 0
/-- Locus 8, Case 4: `A` beyond `M` from `Γ`, `B` strictly between `M` and `Λ`. -/
def m8c4 (_s t a b : ℝ) : Prop := a < 0 ∧ 0 < b ∧ b < t
/-- Locus 9, Case 1: `A` beyond `Γ`, `B` beyond `Λ`. -/
def m9c1 (_s t a b : ℝ) : Prop := 1 < a ∧ t < b
/-- Locus 9, Case 2: `A` strictly between `M` and `Γ`, `B` beyond `M` from `Z`. -/
def m9c2 (_s _t a b : ℝ) : Prop := 0 < a ∧ a < 1 ∧ b < 0
/-- Locus 9, Case 3: `A` beyond `M` from `Γ`, `B` strictly between `M` and `Z`. -/
def m9c3 (_s _t a b : ℝ) : Prop := a < 0 ∧ 0 < b ∧ b < 1
/-- Locus 9, Case 4: `B` strictly between `Z` and `Λ`. -/
def m9c4 (_s t _a b : ℝ) : Prop := 1 < b ∧ b < t
/-- Locus 10, Case 1: `A` beyond `E = M + s u`, `B` beyond `Λ = M + t v`. -/
def m10c1 (s t a b : ℝ) : Prop := s < a ∧ t < b
/-- Locus 10, Case 2: `A` strictly between `Γ` and `E`. -/
def m10c2 (s _t a _b : ℝ) : Prop := 1 < a ∧ a < s
/-- Locus 10, Case 3: `A` strictly between `M` and `Γ`, `B` beyond `M` from `Z`. -/
def m10c3 (_s _t a b : ℝ) : Prop := 0 < a ∧ a < 1 ∧ b < 0

/-- No condition on the given ratio. -/
def anyK (_M _u _v : Pt) (_s _t _r : ℝ) : Prop := True
/-- The given ratio is less than `ΓM : MZ`. -/
def ltGZ (M u v : Pt) (_s _t r : ℝ) : Prop := r < dist (M + u) M / dist M (M + v)
/-- The given ratio is greater than `ΓM : MZ`. -/
def gtGZ (M u v : Pt) (_s _t r : ℝ) : Prop := dist (M + u) M / dist M (M + v) < r
/-- The given ratio is greater than `ZM : MΓ`. -/
def gtZG (M u v : Pt) (_s _t r : ℝ) : Prop := dist (M + v) M / dist M (M + u) < r

/-- The analysis: every line of case `R` through `H` cutting off a given ratio has its points constructible. -/
def Ana (Lm : ℝ → ℝ → Prop) (R : ℝ → ℝ → ℝ → ℝ → Prop) (q : Pt → Pt → Pt → ℝ → ℝ → ℝ) : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ s t : ℝ, Lm s t →
    ∀ a b : ℝ, R s t a b → thr M u v s t a b → q M u v a b = dist N₁ N₂ / dist S₁ S₂ →
      Constructible (data M u v (Hp M u v s t) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (data M u v (Hp M u v s t) N₁ N₂ S₁ S₂) (M + b • v)

/-- The determination: every line of case `R` through `H` cuts off a ratio satisfying `k`. -/
def Nec (Lm : ℝ → ℝ → Prop) (R : ℝ → ℝ → ℝ → ℝ → Prop) (q : Pt → Pt → Pt → ℝ → ℝ → ℝ)
    (k : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ s t : ℝ, Lm s t →
    ∀ a b : ℝ, R s t a b → thr M u v s t a b → k M u v s t (q M u v a b)

/-- The composition: every given ratio satisfying `k` is cut off by a line of case `R` through `H`, its points
constructible from the data. -/
def Comp (Lm : ℝ → ℝ → Prop) (R : ℝ → ℝ → ℝ → ℝ → Prop) (q : Pt → Pt → Pt → ℝ → ℝ → ℝ)
    (k : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ s t : ℝ, Lm s t →
    k M u v s t (dist N₁ N₂ / dist S₁ S₂) →
    ∃ a b : ℝ, R s t a b ∧ thr M u v s t a b ∧ q M u v a b = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (data M u v (Hp M u v s t) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (data M u v (Hp M u v s t) N₁ N₂ S₁ S₂) (M + b • v)

/-- Uniqueness: two lines of case `R` through `H` cutting off the same ratio satisfying `k` are the same. -/
def Uniq (Lm : ℝ → ℝ → Prop) (R : ℝ → ℝ → ℝ → ℝ → Prop) (q : Pt → Pt → Pt → ℝ → ℝ → ℝ)
    (k : Pt → Pt → Pt → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ s t : ℝ, Lm s t → ∀ r : ℝ, k M u v s t r →
    ∀ a b a' b' : ℝ, R s t a b → thr M u v s t a b → q M u v a b = r →
      R s t a' b' → thr M u v s t a' b' → q M u v a' b' = r → a = a' ∧ b = b'

private theorem K_quad {S : Set Pt} {O Q F : Pt} (hf : Frame S O Q F) {α β γ x : ℝ}
    (Kα : K S O Q α) (Kβ : K S O Q β) (Kγ : K S O Q γ) (hα : α ≠ 0)
    (h : α * x * x + β * x + γ = 0) : K S O Q x := by
  have hD : (2 * α * x + β) * (2 * α * x + β) = β * β - 4 * α * γ := by linear_combination (4 * α) * h
  have KD : K S O Q (β * β - 4 * α * γ) :=
    K_sub hf (K_mul hf Kβ Kβ) (K_mul hf (K_mul hf (K_four hf) Kα) Kγ)
  have Ks := K_sqrt hf KD (by rw [← hD]; exact mul_self_nonneg _)
  rw [← hD, Real.sqrt_mul_self_eq_abs] at Ks
  have Kd : K S O Q (2 * α * x + β) := by
    rcases abs_cases (2 * α * x + β) with ⟨e, -⟩ | ⟨e, -⟩
    · rwa [e] at Ks
    · rw [e] at Ks
      have := K_neg hf Ks
      rwa [neg_neg] at this
  have e : x = (2 * α * x + β - β) / (2 * α) := by
    rw [add_sub_cancel_right, mul_div_cancel_left₀ x (mul_ne_zero two_ne_zero hα)]
  rw [e]
  exact K_div hf (K_sub hf Kd Kβ) (K_mul hf (K_two hf) Kα) (mul_ne_zero two_ne_zero hα)

/-- Loci 7–9, the analysis: a line through `H = M + u + t v` cutting off a given ratio has its points
constructible from the data. -/
private theorem ana89 {M u v N₁ N₂ S₁ S₂ : Pt} (hli : LinearIndependent ℝ ![u, v]) (hN : N₁ ≠ N₂)
    (hS : S₁ ≠ S₂) {t a b : ℝ} (ht : 0 < t) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (h : M + u + t • v ∈ line[ℝ, M + a • u, M + b • v])
    (hr : dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂) :
    Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
    Constructible (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v) := by
  obtain ⟨hbt, e1, -, hrat⟩ := rat89 hli ht hb1 h
  have hU := pos_u hli
  have hV := pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hP : 0 < |(b - t) * (b - 1)| := abs_pos.2 (mul_ne_zero (sub_ne_zero.2 hbt) (sub_ne_zero.2 hb1))
  have hk : |(b - t) * (b - 1)| = t * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖) := by
    rw [hrat, div_eq_iff (mul_pos hP hV).ne'] at hr
    rw [eq_div_iff (mul_pos hr0 hV).ne']
    linear_combination (-1 : ℝ) * hr
  have hK : ∀ F, Frame (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) F →
      K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) b := by
    intro F hf
    obtain ⟨Kt, Kr, KVU⟩ := kit89 hli hS ht hf
    have hx0 : 0 < dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖) := mul_pos hr0 (div_pos hV hU)
    have Kk := K_div hf Kt (K_mul hf Kr KVU) hx0.ne'
    have hkk : t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) =
        t * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖) := by
      field_simp
    rw [hkk, ← hk] at Kk
    have KP : K (data M u v (M + u + t • v) N₁ N₂ S₁ S₂) M (M + u) ((b - t) * (b - 1)) := by
      rcases abs_cases ((b - t) * (b - 1)) with ⟨e, -⟩ | ⟨e, -⟩
      · rwa [e] at Kk
      · rw [e] at Kk
        have := K_neg hf Kk
        rwa [neg_neg] at this
    have K1 := K_one hf
    exact K_quad hf K1 (K_neg hf (K_add hf K1 Kt)) (K_sub hf Kt KP) one_ne_zero (by ring)
  obtain ⟨-, -, hA, hB⟩ := L89 hli hN hS ht hbt hb0 hk hK
  have ha : a = b / (b - t) := by rw [eq_div_iff (sub_ne_zero.2 hbt)]; exact e1
  rw [ha]
  exact ⟨hA, hB⟩

/-- Locus 10, the analysis: a line through `H = M + s u + t v` cutting off a given ratio `ZB : ΓA` has its points
constructible from the data. -/
private theorem ana10 {M u v N₁ N₂ S₁ S₂ : Pt} (hli : LinearIndependent ℝ ![u, v]) (hN : N₁ ≠ N₂)
    (hS : S₁ ≠ S₂) {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (h : M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v])
    (hr : dist (M + v) (M + b • v) / dist (M + u) (M + a • u) = dist N₁ N₂ / dist S₁ S₂) :
    Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
    Constructible (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + b • v) := by
  obtain ⟨has, e1, -, hrat⟩ := rat10 hli hs ht ha1 h
  have hU := pos_u hli
  have hV := pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have h1 : 0 < |a - s| := abs_pos.2 (sub_ne_zero.2 has)
  have h2 : 0 < |1 - a| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ha1))
  have hk : |(t - 1) * a + s| * ‖v‖ = dist N₁ N₂ / dist S₁ S₂ * |a - s| * |1 - a| * ‖u‖ := by
    rw [hrat, div_eq_iff (mul_pos (mul_pos h1 h2) hU).ne'] at hr
    linear_combination hr
  have hK : ∀ F, Frame (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) F →
      K (data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) a := by
    intro F hf
    obtain ⟨Ks, Kt, Kr, KVU⟩ := kit10 hli hS hs ht hf
    have hVU : 0 < ‖v‖ / ‖u‖ := div_pos hV hU
    have KR := K_div hf Kr KVU hVU.ne'
    set R := dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) with hR
    have hR0 : 0 < R := div_pos hr0 hVU
    have hRe : R = dist N₁ N₂ / dist S₁ S₂ * ‖u‖ / ‖v‖ := by rw [hR, div_div_eq_mul_div]
    have hQ : |(t - 1) * a + s| = |R * ((a - s) * (1 - a))| := by
      rw [abs_mul, abs_of_pos hR0, abs_mul, hRe, div_mul_eq_mul_div, eq_div_iff hV.ne']
      linear_combination hk
    have K1 := K_one hf
    rcases abs_eq_abs.1 hQ with e | e
    · exact K_quad hf (K_neg hf KR) (K_sub hf (K_mul hf KR (K_add hf K1 Ks)) (K_sub hf Kt K1))
        (K_sub hf (K_neg hf (K_mul hf KR Ks)) Ks) (neg_ne_zero.2 hR0.ne') (by linear_combination (-1 : ℝ) * e)
    · exact K_quad hf KR (K_sub hf (K_neg hf (K_mul hf KR (K_add hf K1 Ks))) (K_sub hf Kt K1))
        (K_sub hf (K_mul hf KR Ks) Ks) hR0.ne' (by linear_combination (-1 : ℝ) * e)
  obtain ⟨-, -, hA, hB⟩ := L10 hli hN hS hs ht has ha0 ha1 hk hK
  have hb : b = t * a / (a - s) := by rw [eq_div_iff (sub_ne_zero.2 has)]; exact e1
  rw [hb]
  exact ⟨hA, hB⟩

/-- The analysis of a case of Loci 7–9. -/
private theorem anaA {Lm : ℝ → ℝ → Prop} {R : ℝ → ℝ → ℝ → ℝ → Prop}
    (hL : ∀ s t, Lm s t → s = 1 ∧ 0 < t) (hR : ∀ s t a b, Lm s t → R s t a b → b ≠ 0 ∧ b ≠ 1) :
    Ana Lm R rGZ := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS s t hl a b hm hT hr
  obtain ⟨hb0, hb1⟩ := hR s t a b hl hm
  obtain ⟨rfl, ht⟩ := hL s t hl
  have e : Hp M u v 1 t = M + u + t • v := by simp only [Hp, one_smul]
  unfold thr at hT
  rw [e] at hT ⊢
  exact ana89 hli hN hS ht hb0 hb1 hT hr

/-- The analysis of a case of Locus 10. -/
private theorem anaB {Lm : ℝ → ℝ → Prop} {R : ℝ → ℝ → ℝ → ℝ → Prop}
    (hL : ∀ s t, Lm s t → 0 < s ∧ 0 < t) (hR : ∀ s t a b, Lm s t → R s t a b → a ≠ 0 ∧ a ≠ 1) :
    Ana Lm R rZG := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS s t hl a b hm hT hr
  obtain ⟨ha0, ha1⟩ := hR s t a b hl hm
  obtain ⟨hs, ht⟩ := hL s t hl
  exact ana10 hli hN hS hs ht ha0 ha1 hT hr

private theorem loc7 : ∀ s t, Loc7 s t → s = 1 ∧ 0 < t := fun _ _ h => by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, by rw [h2]; exact one_pos⟩
private theorem loc8 : ∀ s t, Loc8 s t → s = 1 ∧ 0 < t := fun _ _ h => by
  obtain ⟨h1, h2, -⟩ := h
  exact ⟨h1, h2⟩
private theorem loc9 : ∀ s t, Loc9 s t → s = 1 ∧ 0 < t := fun _ _ h => by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, zero_lt_one.trans h2⟩
private theorem loc10 : ∀ s t, Loc10 s t → 0 < s ∧ 0 < t := fun _ _ h => by
  obtain ⟨h1, h2⟩ := h
  exact ⟨zero_lt_one.trans h1, zero_lt_one.trans h2⟩

end Ha

/-! ## Locus 7: the parallels through `H` fall on the given points (`H = M + u + v`) -/

/-- **apollonius-cutting-off-of-a-ratio-ii-7-2d** (II, Locus 7, Case 2). "Since `MΓ` is greater than `ΓΛ` and `MZ`
less than `KZ`, the ratio `MΓ : ΓΛ` will be greater than `MZ : ZK`; and permuting, `MΓ : MZ` greater than
`ΓΛ : ZK`. But `ΓΛ : ZK` is the given ratio; so the ratio to be constructed must be less than `ΓM : MZ`."
Case 2: `Λ = A` strictly between `M` and `Γ`, `K = B` beyond `M` from `Z`. -/
def c01 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ a b : ℝ,
    M + u + v ∈ line[ℝ, M + a • u, M + b • v] → 0 < a → a < 1 → b < 0 →
    dist (M + u) (M + a • u) < dist M (M + u) ∧ dist M (M + v) < dist (M + v) (M + b • v) ∧
    dist M (M + v) / dist (M + v) (M + b • v) < dist M (M + u) / dist (M + u) (M + a • u) ∧
    dist (M + u) (M + a • u) / dist (M + v) (M + b • v) < dist (M + u) M / dist M (M + v)

theorem c01_true : c01 := fun _ _ _ hli _ _ _ ha0 ha1 hb => Ha.less_shape hli ha0 ha1 hb

/-- The composition of `c02` as first stated (used in its proof). -/
private def c02c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ →
    dist (M + u) M / dist M (M + v) < dist N₁ N₂ / dist S₁ S₂ →
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < 1 ∧ M + u + v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + u + v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + u + v) N₁ N₂ S₁ S₂) (M + b • v) ∧
      ∀ a' b' : ℝ, a' < 0 → 0 < b' → b' < 1 → M + u + v ∈ line[ℝ, M + a' • u, M + b' • v] →
        dist (M + u) (M + a' • u) / dist (M + v) (M + b' • v) = dist N₁ N₂ / dist S₁ S₂ → a' = a ∧ b' = b

private theorem c02c_true : c02c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS hlt
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  simp only [dist_self_add_left, dist_self_add_right] at hlt
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hx0 : 0 < dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖) := mul_pos hr0 (div_pos hV hU)
  have hk0 : 0 < 1 / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos one_pos hx0
  have hk1 := Ha.k_lt one_pos hU hV hr0 hlt
  have hkk : 1 / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) = 1 * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖) := by
    field_simp
  set k := 1 / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
  have hp : 0 ≤ (1 - 1) / 2 * ((1 - 1) / 2) + 1 * k := by norm_num; linarith
  set δ := √((1 - 1) / 2 * ((1 - 1) / 2) + 1 * k) with hδ
  have hδ2 : δ * δ = (1 - 1) / 2 * ((1 - 1) / 2) + 1 * k := Real.mul_self_sqrt hp
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ1 : δ < 1 := by nlinarith
  have hδp : 0 < δ := by
    rcases hδ0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hδ2; nlinarith
  set b := (1 + 1) / 2 + (-1) * δ with hb
  have hbk : (b - 1) * (b - 1) = k := by rw [hb]; linear_combination hδ2
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.L89 (M := M) (t := 1) (b := b) hli hN hS one_pos hb1.ne hb0.ne'
    (by rw [hbk, abs_of_pos hk0, hkk]) (fun F hf => by
      obtain ⟨Kt, Kr, KVU⟩ := Ha.kit89 hli hS one_pos hf
      exact Ha.K_root hf Kt (Ha.K_div hf (Ha.K_one hf) (Ha.K_mul hf Kr KVU) hx0.ne')
        (Ha.K_neg hf (Ha.K_one hf)) (Ha.K_one hf) hp)
  simp only [one_smul] at hl hA hB
  refine ⟨b / (b - 1), b, div_neg_of_pos_of_neg hb0 (by linarith), hb0, hb1, hl, hrat, hA, hB, ?_⟩
  intro a' b' ha' hb0' hb1' hl' hrat'
  have hl1 : M + u + (1 : ℝ) • v ∈ line[ℝ, M + a' • u, M + b' • v] := by rwa [one_smul]
  obtain ⟨_, e1, _, hratf⟩ := Ha.rat89 hli one_pos hb1'.ne hl1
  rw [hratf] at hrat'
  have hP : 0 < |(b' - 1) * (b' - 1)| := abs_pos.2 (mul_ne_zero (by linarith) (by linarith))
  rw [div_eq_iff (by positivity)] at hrat'
  have hP2 : |(b' - 1) * (b' - 1)| = k := by
    rw [hkk, eq_div_iff (by positivity)]; linear_combination (-1 : ℝ) * hrat'
  rw [abs_of_pos (mul_self_pos.2 (by linarith))] at hP2
  have hbb : b' = b := by nlinarith
  refine ⟨?_, hbb⟩
  rw [hbb] at e1
  rw [eq_div_iff (by linarith)]; exact e1

/-- **apollonius-cutting-off-of-a-ratio-ii-7-3d** (II, Locus 7, Case 3). "Since `ΓΛ` is greater than `ΓM`, and
`KZ` less than `ZM`, the ratio `ΓΛ : ΓM` will be greater than `KZ : ZM`; and permuting, `ΓΛ : KZ` greater than
`ΓM : ZM`. ... the ratio proposed for the composition must be greater than `ΓM : MZ`." Case 3: `A` beyond `M`,
`B` strictly between `M` and `Z`. -/
def c03 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ a b : ℝ,
    M + u + v ∈ line[ℝ, M + a • u, M + b • v] → a < 0 → 0 < b → b < 1 →
    dist (M + u) M < dist (M + u) (M + a • u) ∧ dist (M + v) (M + b • v) < dist (M + v) M ∧
    dist (M + v) (M + b • v) / dist (M + v) M < dist (M + u) (M + a • u) / dist (M + u) M ∧
    dist (M + u) M / dist M (M + v) < dist (M + u) (M + a • u) / dist (M + v) (M + b • v)

theorem c03_true : c03 := fun _ _ _ hli _ _ _ ha hb0 hb1 => Ha.more_shape hli ha hb0 hb1

/-- **apollonius-cutting-off-of-a-ratio-ii-7-3** (II, Locus 7, Case 3). "Let the line `HKΛ` be drawn in the third
mode, cutting off the given ratio `ΓΛ : KZ`. ... Let the given ratio be as `N : Σ`, greater than `ΓM : MZ` ...
let it be equal to the square on `KZ`; and `HK` joined be produced to `Λ`. I say that `HΛ` solves the problem
... and it alone." Case 3: `Λ = A` beyond `M` from `Γ`, `K = B` strictly between `M` and `Z`. For every given
ratio greater than `ΓM : MZ` there is a line of this case cutting it off, its points constructible from the data,
and no other line of this case cuts it off.
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the line `KHΛ` is given in position"), the determination
(`Ha.Nec`: every line of the case cuts off a ratio greater than `ΓM : MZ`), the composition (`Ha.Comp`) and the
uniqueness (`Ha.Uniq`: "it alone"). -/
def c02 : Prop :=
  Ha.Ana Ha.Loc7 Ha.m7c3 Ha.rGZ ∧ Ha.Nec Ha.Loc7 Ha.m7c3 Ha.rGZ Ha.gtGZ ∧
    Ha.Comp Ha.Loc7 Ha.m7c3 Ha.rGZ Ha.gtGZ ∧ Ha.Uniq Ha.Loc7 Ha.m7c3 Ha.rGZ Ha.gtGZ

theorem c02_true : c02 := by
  have e : ∀ M u v : Pt, Ha.Hp M u v 1 1 = M + u + v := fun M u v => by simp only [Ha.Hp, one_smul]
  refine ⟨Ha.anaA Ha.loc7 (fun _ _ _ _ _ h => by obtain ⟨-, h1, h2⟩ := h; exact ⟨h1.ne', h2.ne⟩), ?_, ?_, ?_⟩
  · rintro M u v hli s t ⟨rfl, rfl⟩ a b ⟨ha, hb0, hb1⟩ hT
    rw [Ha.thr, e] at hT
    exact (c03_true M u v hli a b hT ha hb0 hb1).2.2.2
  · rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨rfl, rfl⟩ hk
    obtain ⟨a, b, ha, hb0, hb1, hl, hr, hA, hB, -⟩ := c02c_true M u v N₁ N₂ S₁ S₂ hli hN hS hk
    exact ⟨a, b, ⟨ha, hb0, hb1⟩, by rw [Ha.thr, e]; exact hl, hr, by rw [e]; exact hA, by rw [e]; exact hB⟩
  · rintro M u v hli s t ⟨rfl, rfl⟩ r - a b a' b' ⟨-, hb0, hb1⟩ hT hr ⟨-, hb0', hb1'⟩ hT' hr'
    have e1 : Ha.Hp M u v 1 1 = M + u + (1 : ℝ) • v := by simp only [Ha.Hp, one_smul]
    rw [Ha.thr, e1] at hT hT'
    obtain ⟨-, f1, -, hrat⟩ := Ha.rat89 hli one_pos hb1.ne hT
    obtain ⟨-, f1', -, hrat'⟩ := Ha.rat89 hli one_pos hb1'.ne hT'
    unfold Ha.rGZ at hr hr'
    rw [hrat, ← hr', hrat'] at hr
    have hU := Ha.pos_u hli
    have hV := Ha.pos_v hli
    rw [abs_of_pos (mul_pos_of_neg_of_neg (by linarith : b - 1 < 0) (by linarith : b - 1 < 0)),
      abs_of_pos (mul_pos_of_neg_of_neg (by linarith : b' - 1 < 0) (by linarith : b' - 1 < 0))] at hr
    have hX : 0 < (b - 1) * (b - 1) * ‖v‖ := mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hV
    have hY : 0 < (b' - 1) * (b' - 1) * ‖v‖ := mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hV
    rw [div_eq_div_iff hX.ne' hY.ne'] at hr
    have h2 := mul_left_cancel₀ (show (1 : ℝ) * ‖u‖ ≠ 0 by positivity) hr
    have h3 := mul_right_cancel₀ hV.ne' h2
    have h4 : (b - b') * (b + b' - 2) = 0 := by linear_combination (-1 : ℝ) * h3
    have hbb : b = b' := by
      rcases mul_eq_zero.1 h4 with h | h
      · linarith
      · linarith
    subst hbb
    exact ⟨mul_right_cancel₀ (sub_ne_zero.2 hb1.ne) (f1.trans f1'.symm), rfl⟩

/-! ## Locus 8: `H = M + u + t v`, `0 < t < 1` (the parallel to `MZ` falls on `Γ`, the other at `Λ` short of `Z`) -/

/-- The composition of `c04` as first stated (used in its proof). -/
private def c04c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 0 < t → t < 1 →
    ∃ a b : ℝ, 1 < a ∧ 1 < b ∧ M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c04c_true : c04c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht0 ht1
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hx0 : 0 < dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖) := mul_pos hr0 (div_pos hV hU)
  have hk0 : 0 < t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos ht0 hx0
  have hkk : t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) = t * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖) := by
    field_simp
  set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
  have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + 1 * k := by nlinarith [mul_self_nonneg ((1 - t) / 2)]
  set δ := √((1 - t) / 2 * ((1 - t) / 2) + 1 * k) with hδ
  have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + 1 * k := Real.mul_self_sqrt hp
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδh : (1 - t) / 2 < δ := by nlinarith
  set b := (1 + t) / 2 + 1 * δ with hb
  have hbk : (b - t) * (b - 1) = k := by rw [hb]; linear_combination hδ2
  have hb1 : 1 < b := by rw [hb]; linarith
  have hbt : t < b := by linarith
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.L89 (M := M) (b := b) hli hN hS ht0 hbt.ne' (by linarith)
    (by rw [hbk, abs_of_pos hk0, hkk]) (fun F hf => by
      obtain ⟨Kt, Kr, KVU⟩ := Ha.kit89 hli hS ht0 hf
      exact Ha.K_root hf Kt (Ha.K_div hf Kt (Ha.K_mul hf Kr KVU) hx0.ne') (Ha.K_one hf) (Ha.K_one hf) hp)
  refine ⟨b / (b - t), b, ?_, hb1, hl, hrat, hA, hB⟩
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- **apollonius-cutting-off-of-a-ratio-ii-8-1** (II, Locus 8, Case 1). "Let the line `AHB` be drawn in the first
mode, cutting off the ratio `ΓA : ZB` equal to the given ratio ... the rectangle `ΛB·BZ` is given, to be applied
to the given line `ΛZ` exceeding by a square ... Let the given ratio be as `K : Λ` ... I say that `AB` solves the
problem." Case 1: `A` beyond `Γ`, `B` beyond `Z`. For every given ratio there is such a line, its points
constructible from the data.
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the rectangle `ΛB·BZ` is given, to be applied to the given line `ΛZ`
exceeding by a square") and the composition for every
given ratio (`Ha.Comp`). -/
def c04 : Prop := Ha.Ana Ha.Loc8 Ha.m8c1 Ha.rGZ ∧ Ha.Comp Ha.Loc8 Ha.m8c1 Ha.rGZ Ha.anyK

theorem c04_true : c04 := by
  refine ⟨Ha.anaA Ha.loc8 (fun _ _ _ _ _ h => by
    obtain ⟨-, h2⟩ := h; exact ⟨(one_pos.trans h2).ne', h2.ne'⟩), ?_⟩
  rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨rfl, ht0, ht1⟩ -
  obtain ⟨a, b, h1, h2, hl, hr, hA, hB⟩ := c04c_true M u v N₁ N₂ S₁ S₂ hli hN hS t ht0 ht1
  have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
  exact ⟨a, b, ⟨h1, h2⟩, by rw [Ha.thr, e]; exact hl, hr, by rw [e]; exact hA, by rw [e]; exact hB⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-8-2** (II, Locus 8, Case 2). "Let the line `AB` be drawn in the second
mode, cutting off the given ratio `AΓ : BZ`. ... the rectangle `AΓ·BΛ` is given, since it is equal to the
rectangle `ΓH·HΛ`; so the rectangle `BZ·BΛ` is given. Applying it to the line `ΛZ` deficient by a square, `ΛB`
will be had." Case 2: `B` strictly between `Λ` and `Z`. For a line of this case cutting off the ratio `r`:
`ΓA·ΛB = ΓH·HΛ` and `ΛB·BZ = ΓH·HΛ / r`.
And the analysis (`Ha.Ana`, R10, R14): every line of the case cutting off a given ratio has its points
constructible from the data ("applying it to the line `ΛZ` deficient by a square, `ΛB` will be had"). -/
def c05 : Prop :=
  (∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 0 < t → t < 1 → ∀ a b r : ℝ,
      M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → t < b → b < 1 →
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = r →
      dist (M + u) (M + a • u) * dist (M + t • v) (M + b • v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) ∧
      dist (M + t • v) (M + b • v) * dist (M + b • v) (M + v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) / r) ∧
  Ha.Ana Ha.Loc8 Ha.m8c2 Ha.rGZ

theorem c05_true : c05 :=
  ⟨fun _ _ _ hli _ ht0 _ _ _ _ h _ hb1 hr => Ha.prod89 hli ht0 hb1.ne h hr,
    Ha.anaA Ha.loc8 (fun _ _ _ _ hl h => by
      obtain ⟨-, ht0, -⟩ := hl; obtain ⟨h1, h2⟩ := h; exact ⟨(ht0.trans h1).ne', h2.ne⟩)⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-8-2d** (II, Locus 8, Case 2). "It cannot be that a given rectangle be
applied to any given line deficient by a square. It is therefore impossible to draw a line to the point `H`
which cuts off from the two lines segments in any given ratio whatever." Both the general fact (for every line
there is a rectangle that cannot be applied to it deficient by a square) and its consequence (in Case 2 there is a
ratio that no line cuts off). -/
def c06 : Prop :=
  (∀ l : ℝ, 0 < l → ∃ k : ℝ, 0 < k ∧ ∀ x : ℝ, 0 < x → x < l → x * (l - x) ≠ k) ∧
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 0 < t → t < 1 →
    ∃ r : ℝ, 0 < r ∧ ∀ a b : ℝ, M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → t < b → b < 1 →
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) ≠ r

theorem c06_true : c06 := by
  refine ⟨fun l hl => ⟨l * l, by positivity, fun x hx hxl h => by nlinarith⟩, ?_⟩
  intro M u v hli t ht0 ht1
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hh : 0 < (1 - t) / 2 * ((1 - t) / 2) := mul_self_pos.2 (by intro h; linarith)
  have hm : 0 < t * ‖u‖ / ((1 - t) / 2 * ((1 - t) / 2) * ‖v‖) := by positivity
  refine ⟨t * ‖u‖ / ((1 - t) / 2 * ((1 - t) / 2) * ‖v‖) / 2, by positivity, fun a b h hb hb1 heq => ?_⟩
  rw [(Ha.rat89 hli ht0 hb1.ne h).2.2.2] at heq
  have := (Ha.min89 (b := b) ht0 hU hV (mul_neg_of_pos_of_neg (by linarith) (by linarith))).1
  linarith

/-- **apollonius-cutting-off-of-a-ratio-ii-8-2min** (II, Locus 8, Case 2). "Let `ΛZ` be bisected at `Θ`, and `ΘH`
be joined and produced to `E`. I say that `EΘ` cuts off the ratio `ΓE : ΘZ`, less than any ratio cut off by any
other line drawn through `H` and meeting the whole `ΛZ`. ... Since `ΛΘ` is equal to `ΘZ`, the rectangle `ΘΛ·ΘZ`
is greater than `ZB·BΛ`. And the rectangle `EΓ·ΛΘ` is equal to `AΓ·BΛ`, because each is equal to `ΓH·HΛ`."
The other line meets `ΛZ` strictly between `Λ` and `Z` at `B ≠ Θ`. -/
def c07 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 0 < t → t < 1 → ∀ e : ℝ,
    M + u + t • v ∈ line[ℝ, M + e • u, midpoint ℝ (M + t • v) (M + v)] →
    ∀ a b : ℝ, M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → t < b → b < 1 →
      M + b • v ≠ midpoint ℝ (M + t • v) (M + v) →
      dist (M + b • v) (M + v) * dist (M + b • v) (M + t • v) <
          dist (midpoint ℝ (M + t • v) (M + v)) (M + v) * dist (midpoint ℝ (M + t • v) (M + v)) (M + t • v) ∧
      dist (M + u) (M + e • u) * dist (midpoint ℝ (M + t • v) (M + v)) (M + t • v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) ∧
      dist (M + u) (M + a • u) * dist (M + b • v) (M + t • v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) ∧
      dist (M + u) (M + e • u) / dist (midpoint ℝ (M + t • v) (M + v)) (M + v) <
          dist (M + u) (M + a • u) / dist (M + v) (M + b • v)

theorem c07_true : c07 := by
  intro M u v hli t ht0 ht1 e he a b hab hbt hb1 hne
  rw [Ha.midL] at he hne ⊢
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hc1 : (1 + t) / 2 ≠ 1 := by intro h; linarith
  obtain ⟨_, _, he3, herat⟩ := Ha.rat89 hli ht0 hc1 he
  obtain ⟨_, _, hb3, hbrat⟩ := Ha.rat89 hli ht0 hb1.ne hab
  have hbc : b ≠ (1 + t) / 2 := fun h => hne (by rw [h])
  have hneg : (b - t) * (b - 1) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Ha.dl1', Ha.dl]; exact Ha.rect_lt hV hneg hbc
  · rw [Ha.dl1, Ha.dl, Ha.dGH M u v ht0, Ha.dHL]; linear_combination (‖u‖ * ‖v‖) * he3
  · rw [Ha.dl1, Ha.dl, Ha.dGH M u v ht0, Ha.dHL]; linear_combination (‖u‖ * ‖v‖) * hb3
  · rw [dist_comm (M + ((1 + t) / 2) • v) (M + v), herat, hbrat, Ha.habs t (by intro h; linarith)]
    exact (Ha.min89 ht0 hU hV hneg).2 hbc

/-- **apollonius-cutting-off-of-a-ratio-ii-8-2c** (II, Locus 8, Case 2). "The line `ΘE` will cut off the ratio
`ΓE : ΘZ`, less than any ratio another line through `H` meeting the whole `ΛZ` can cut off. Now if the ratio given
for the composition is equal to `ΓE : ΘZ`, the line `EΘ` alone solves the problem. If the ratio is less, it cannot
be composed. But if the proposed ratio is greater than `ΓE : ΘZ` ... the application will be made in two ways, so
that the points of application are `B` and `K`. ... Both lines solve the problem. It is clear therefore that the
problem can be composed in two ways." -/
def c08 : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 0 < t → t < 1 →
    ∀ e : ℝ, M + u + t • v ∈ line[ℝ, M + e • u, midpoint ℝ (M + t • v) (M + v)] →
    (dist N₁ N₂ / dist S₁ S₂ = dist (M + u) (M + e • u) / dist (midpoint ℝ (M + t • v) (M + v)) (M + v) →
      ∀ a b : ℝ, M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → t < b → b < 1 →
        dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ →
        M + b • v = midpoint ℝ (M + t • v) (M + v)) ∧
    (dist N₁ N₂ / dist S₁ S₂ < dist (M + u) (M + e • u) / dist (midpoint ℝ (M + t • v) (M + v)) (M + v) →
      ∀ a b : ℝ, M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → t < b → b < 1 →
        dist (M + u) (M + a • u) / dist (M + v) (M + b • v) ≠ dist N₁ N₂ / dist S₁ S₂) ∧
    (dist (M + u) (M + e • u) / dist (midpoint ℝ (M + t • v) (M + v)) (M + v) < dist N₁ N₂ / dist S₁ S₂ →
      ∃ a₁ b₁ a₂ b₂ : ℝ, t < b₁ ∧ b₁ < 1 ∧ t < b₂ ∧ b₂ < 1 ∧ b₁ ≠ b₂ ∧
        M + u + t • v ∈ line[ℝ, M + a₁ • u, M + b₁ • v] ∧ M + u + t • v ∈ line[ℝ, M + a₂ • u, M + b₂ • v] ∧
        dist (M + u) (M + a₁ • u) / dist (M + v) (M + b₁ • v) = dist N₁ N₂ / dist S₁ S₂ ∧
        dist (M + u) (M + a₂ • u) / dist (M + v) (M + b₂ • v) = dist N₁ N₂ / dist S₁ S₂ ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a₁ • u) ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b₁ • v) ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a₂ • u) ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b₂ • v))

theorem c08_true : c08 := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht0 ht1 e he
  rw [Ha.midL] at he ⊢
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hc1 : (1 + t) / 2 ≠ 1 := by intro h; linarith
  obtain ⟨_, _, _, herat⟩ := Ha.rat89 hli ht0 hc1 he
  have hm : dist (M + u) (M + e • u) / dist (M + ((1 + t) / 2) • v) (M + v) =
      t * ‖u‖ / ((1 - t) / 2 * ((1 - t) / 2) * ‖v‖) := by
    rw [dist_comm (M + ((1 + t) / 2) • v) (M + v), herat, Ha.habs t (by intro h; linarith)]
  rw [hm]
  refine ⟨?_, ?_, ?_⟩
  · intro heq a b hab hb hb1 hr
    by_contra hne
    have hbc : b ≠ (1 + t) / 2 := fun h => hne (by rw [h])
    rw [(Ha.rat89 hli ht0 hb1.ne hab).2.2.2] at hr
    have := (Ha.min89 (b := b) ht0 hU hV (mul_neg_of_pos_of_neg (by linarith) (by linarith))).2 hbc
    linarith
  · intro hlt a b hab hb hb1 hr
    rw [(Ha.rat89 hli ht0 hb1.ne hab).2.2.2] at hr
    have := (Ha.min89 (b := b) ht0 hU hV (mul_neg_of_pos_of_neg (by linarith) (by linarith))).1
    linarith
  · intro hgt
    have hh : 0 < (1 - t) / 2 * ((1 - t) / 2) := mul_self_pos.2 (by intro h; linarith)
    have hx0 : 0 < dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖) := mul_pos hr0 (div_pos hV hU)
    have hkh : t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) < (1 - t) / 2 * ((1 - t) / 2) := by
      rw [div_lt_iff₀ (by positivity)] at hgt
      have e : t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) = t * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖) := by
        field_simp
      rw [e, div_lt_iff₀ (mul_pos hr0 hV)]
      nlinarith
    have hk0 : 0 < t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos ht0 hx0
    set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
    have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + -1 * k := by linarith
    set δ := √((1 - t) / 2 * ((1 - t) / 2) + -1 * k) with hδ
    have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + -1 * k := Real.mul_self_sqrt hp
    have hδp : 0 < δ := Real.sqrt_pos.2 (by linarith)
    have hδh : δ < (1 - t) / 2 := by nlinarith
    set b₁ := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ (-1) (-1) with hb₁
    set b₂ := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ 1 (-1) with hb₂
    have e₁ : b₁ = (1 + t) / 2 + -1 * δ := rfl
    have e₂ : b₂ = (1 + t) / 2 + 1 * δ := rfl
    obtain ⟨hl₁, hr₁, hA₁, hB₁⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inr rfl) (Or.inr rfl) hp hb₁
      (by rw [e₁]; intro h; linarith) (by rw [e₁]; intro h; linarith)
    obtain ⟨hl₂, hr₂, hA₂, hB₂⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inl rfl) (Or.inr rfl) hp hb₂
      (by rw [e₂]; intro h; linarith) (by rw [e₂]; intro h; linarith)
    refine ⟨_, b₁, _, b₂, by rw [e₁]; linarith, by rw [e₁]; linarith, by rw [e₂]; linarith,
      by rw [e₂]; linarith, by rw [e₁, e₂]; intro h; linarith, hl₁, hl₂, hr₁, hr₂, hA₁, hB₁, hA₂, hB₂⟩

/-- The composition of `c09` as first stated (used in its proof). -/
private def c09c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 0 < t → t < 1 →
    dist N₁ N₂ / dist S₁ S₂ < dist (M + u) M / dist M (M + v) →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ b < 0 ∧ M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c09c_true : c09c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht0 _ hlt
  simp only [dist_self_add_left, dist_self_add_right] at hlt
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hkt := Ha.k_gt ht0 hU hV hr0 hlt
  set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
  have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + 1 * k := by nlinarith [mul_self_nonneg ((1 - t) / 2)]
  set δ := √((1 - t) / 2 * ((1 - t) / 2) + 1 * k) with hδ
  have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + 1 * k := Real.mul_self_sqrt hp
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδc : (1 + t) / 2 < δ := by nlinarith
  set b := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ (-1) 1 with hb
  have e : b = (1 + t) / 2 + -1 * δ := rfl
  have hb0 : b < 0 := by rw [e]; linarith
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inr rfl) (Or.inl rfl) hp hb
    (by intro h; linarith) hb0.ne
  refine ⟨b / (b - t), b, div_pos_of_neg_of_neg hb0 (by linarith), ?_, hb0, hl, hrat, hA, hB⟩
  rw [div_lt_one_of_neg (by linarith)]; linarith

/-- **apollonius-cutting-off-of-a-ratio-ii-8-3d** (II, Locus 8, Case 3). "For the construction it is required that
the proposed ratio be less than `ΓM : MZ`. For `MΓ` is greater than `ΓA`, and `MZ` less than `BZ`, so that the ratio
`ΓM : ΓA` will be greater than `MZ : BZ`; and permuting, `ΓM : MZ` greater than `ΓA : BZ`." Case 3: `A` strictly
between `M` and `Γ`, `B` beyond `M`. -/
def c10 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 0 < t → t < 1 → ∀ a b : ℝ,
    M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 0 < a → a < 1 → b < 0 →
    dist (M + u) (M + a • u) < dist M (M + u) ∧ dist M (M + v) < dist (M + v) (M + b • v) ∧
    dist M (M + v) / dist (M + v) (M + b • v) < dist M (M + u) / dist (M + u) (M + a • u) ∧
    dist (M + u) (M + a • u) / dist (M + v) (M + b • v) < dist (M + u) M / dist M (M + v)

theorem c10_true : c10 := fun _ _ _ hli _ _ _ _ _ _ ha0 ha1 hb => Ha.less_shape hli ha0 ha1 hb

/-- **apollonius-cutting-off-of-a-ratio-ii-8-3** (II, Locus 8, Case 3). "Let the line `HB` be drawn according to
the third case, cutting off the given ratio `ΓA : BZ`. ... Let the given ratio, which is less than `ΓM : MZ`, be as
`N : Σ` ... If then there be applied to `ZΛ` a rectangle equal to `O` exceeding by a square, the point `B` will
fall on the other side of the point `M` ... I say that `HB` solves the problem." Case 3: `A` strictly between `M`
and `Γ`, `B` beyond `M` from `Z`.
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the rectangle is given ... applied exceeding by a square, the point `B` will fall
on the other side of `M`"), the determination
(`Ha.Nec`: every line of the case cuts off a ratio less than `ΓM : MZ`) and the composition (`Ha.Comp`). -/
def c09 : Prop :=
  Ha.Ana Ha.Loc8 Ha.m8c3 Ha.rGZ ∧ Ha.Nec Ha.Loc8 Ha.m8c3 Ha.rGZ Ha.ltGZ ∧
    Ha.Comp Ha.Loc8 Ha.m8c3 Ha.rGZ Ha.ltGZ

theorem c09_true : c09 := by
  refine ⟨Ha.anaA Ha.loc8 (fun _ _ _ _ _ h => by obtain ⟨-, -, h3⟩ := h; exact ⟨h3.ne, (h3.trans one_pos).ne⟩), ?_, ?_⟩
  · rintro M u v hli s t ⟨rfl, ht0, ht1⟩ a b ⟨ha0, ha1, hb⟩ hT
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    rw [Ha.thr, e] at hT
    exact (c10_true M u v hli t ht0 ht1 a b hT ha0 ha1 hb).2.2.2
  · rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨rfl, ht0, ht1⟩ hk
    obtain ⟨a, b, ha0, ha1, hb, hl, hr, hA, hB⟩ := c09c_true M u v N₁ N₂ S₁ S₂ hli hN hS t ht0 ht1 hk
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    exact ⟨a, b, ⟨ha0, ha1, hb⟩, by rw [Ha.thr, e]; exact hl, hr, by rw [e]; exact hA, by rw [e]; exact hB⟩

/-- The composition of `c11` as first stated (used in its proof). -/
private def c11c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 0 < t → t < 1 →
    dist (M + u) M / dist M (M + v) < dist N₁ N₂ / dist S₁ S₂ →
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < t ∧ M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c11c_true : c11c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht0 ht1 hlt
  simp only [dist_self_add_left, dist_self_add_right] at hlt
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hkt := Ha.k_lt ht0 hU hV hr0 hlt
  have hk0 : 0 < t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos ht0 (mul_pos hr0 (div_pos hV hU))
  set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
  have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + 1 * k := by nlinarith [mul_self_nonneg ((1 - t) / 2)]
  set δ := √((1 - t) / 2 * ((1 - t) / 2) + 1 * k) with hδ
  have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + 1 * k := Real.mul_self_sqrt hp
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδc : δ < (1 + t) / 2 := by nlinarith
  have hδh : (1 - t) / 2 < δ := by nlinarith
  set b := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ (-1) 1 with hb
  have e : b = (1 + t) / 2 + -1 * δ := rfl
  have hb0 : 0 < b := by rw [e]; linarith
  have hbt : b < t := by rw [e]; linarith
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inr rfl) (Or.inl rfl) hp hb
    hbt.ne hb0.ne'
  exact ⟨b / (b - t), b, div_neg_of_pos_of_neg hb0 (by linarith), hb0, hbt, hl, hrat, hA, hB⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-8-4d** (II, Locus 8, Case 4). "The ratio proposed for the construction
must be greater than `ΓM : MZ`. For `ΓA` is greater than `ΓM`, and `BZ` less than `MZ`; so that the ratio `ΓA : ΓM`
will be greater than `BZ : MZ`. And permuting, `ΓA : BZ` greater than `ΓM : MZ`." Case 4: `A` beyond `M`, `B`
strictly between `M` and `Λ`. -/
def c12 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 0 < t → t < 1 → ∀ a b : ℝ,
    M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → a < 0 → 0 < b → b < t →
    dist (M + u) M < dist (M + u) (M + a • u) ∧ dist (M + v) (M + b • v) < dist (M + v) M ∧
    dist (M + v) (M + b • v) / dist (M + v) M < dist (M + u) (M + a • u) / dist (M + u) M ∧
    dist (M + u) M / dist M (M + v) < dist (M + u) (M + a • u) / dist (M + v) (M + b • v)

theorem c12_true : c12 := fun _ _ _ hli _ _ ht1 _ _ _ ha hb0 hbt =>
  Ha.more_shape hli ha hb0 (by linarith)

/-- **apollonius-cutting-off-of-a-ratio-ii-8-4** (II, Locus 8, Case 4). "Let the line `HA` be drawn according to
the fourth case, cutting off the given ratio `ΓA : ZB`. ... the rectangle `ZB·BΛ` is given, to be applied to the
given line `ZΛ` exceeding by a square ... Let the given ratio be as `N : Σ`, greater than `ΓM : MZ` ... the point of
application `B` will fall short of the point `M` ... I say that `HA` solves the problem." Case 4: `A` beyond `M`
from `Γ`, `B` strictly between `M` and `Λ`.
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the rectangle `ZB·BΛ` is given, to be applied to the given line `ZΛ` exceeding by a
square"), the determination
(`Ha.Nec`: every line of the case cuts off a ratio greater than `ΓM : MZ`) and the composition (`Ha.Comp`). -/
def c11 : Prop :=
  Ha.Ana Ha.Loc8 Ha.m8c4 Ha.rGZ ∧ Ha.Nec Ha.Loc8 Ha.m8c4 Ha.rGZ Ha.gtGZ ∧
    Ha.Comp Ha.Loc8 Ha.m8c4 Ha.rGZ Ha.gtGZ

theorem c11_true : c11 := by
  refine ⟨Ha.anaA Ha.loc8 (fun _ _ _ _ hl h => by obtain ⟨-, -, hl1⟩ := hl; obtain ⟨-, h2, h3⟩ := h; exact ⟨h2.ne', (h3.trans hl1).ne⟩), ?_, ?_⟩
  · rintro M u v hli s t ⟨rfl, ht0, ht1⟩ a b ⟨ha, hb0, hbt⟩ hT
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    rw [Ha.thr, e] at hT
    exact (c12_true M u v hli t ht0 ht1 a b hT ha hb0 hbt).2.2.2
  · rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨rfl, ht0, ht1⟩ hk
    obtain ⟨a, b, ha, hb0, hbt, hl, hr, hA, hB⟩ := c11c_true M u v N₁ N₂ S₁ S₂ hli hN hS t ht0 ht1 hk
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    exact ⟨a, b, ⟨ha, hb0, hbt⟩, by rw [Ha.thr, e]; exact hl, hr, by rw [e]; exact hA, by rw [e]; exact hB⟩

/-! ## Locus 9: `H = M + u + t v`, `t > 1` (the parallel to `MZ` falls on `Γ`, the other at `Λ` beyond `Z`) -/

/-- The composition of `c13` as first stated (used in its proof). -/
private def c13c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 1 < t →
    ∃ a b : ℝ, 1 < a ∧ t < b ∧ M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c13c_true : c13c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht1
  have ht0 : 0 < t := by linarith
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hk0 : 0 < t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos ht0 (mul_pos hr0 (div_pos hV hU))
  set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
  have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + 1 * k := by nlinarith [mul_self_nonneg ((1 - t) / 2)]
  set δ := √((1 - t) / 2 * ((1 - t) / 2) + 1 * k) with hδ
  have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + 1 * k := Real.mul_self_sqrt hp
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδh : (t - 1) / 2 < δ := by nlinarith
  set b := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ 1 1 with hb
  have e : b = (1 + t) / 2 + 1 * δ := rfl
  have hbt : t < b := by rw [e]; linarith
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inl rfl) (Or.inl rfl) hp hb
    hbt.ne' (by linarith)
  refine ⟨b / (b - t), b, ?_, hbt, hl, hrat, hA, hB⟩
  rw [lt_div_iff₀ (by linarith)]; linarith

/-- **apollonius-cutting-off-of-a-ratio-ii-9-1** (II, Locus 9, Case 1). "Let one of the two parallels fall outside
the point `Z`, like the line `HΛ` ... Let the line `BA` be drawn in the first case, cutting off the given ratio
`AΓ : BZ`. Since the rectangle `AΓ·BΛ` is given, the rectangle `ZB·BΛ` is also given, to be applied to the given line
`ZΛ` exceeding by a square ... the construction of the problem is plain from what precedes." Case 1: `A` beyond
`Γ`, `B` beyond `Λ`; for every given ratio there is such a line, constructible from the data.
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the rectangle `ZB·BΛ` is also given, to be applied to the given line
`ZΛ` exceeding by a square") and the composition for every
given ratio (`Ha.Comp`). -/
def c13 : Prop := Ha.Ana Ha.Loc9 Ha.m9c1 Ha.rGZ ∧ Ha.Comp Ha.Loc9 Ha.m9c1 Ha.rGZ Ha.anyK

theorem c13_true : c13 := by
  refine ⟨Ha.anaA Ha.loc9 (fun _ _ _ _ hl h => by
    obtain ⟨-, hl1⟩ := hl; obtain ⟨-, h2⟩ := h
    exact ⟨(zero_lt_one.trans (hl1.trans h2)).ne', (hl1.trans h2).ne'⟩), ?_⟩
  rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨rfl, ht1⟩ -
  obtain ⟨a, b, h1, h2, hl, hr, hA, hB⟩ := c13c_true M u v N₁ N₂ S₁ S₂ hli hN hS t ht1
  have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
  exact ⟨a, b, ⟨h1, h2⟩, by rw [Ha.thr, e]; exact hl, hr, by rw [e]; exact hA, by rw [e]; exact hB⟩

/-- The composition of `c14` as first stated (used in its proof). -/
private def c14c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 1 < t →
    dist N₁ N₂ / dist S₁ S₂ < dist (M + u) M / dist M (M + v) →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ b < 0 ∧ M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c14c_true : c14c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht1 hlt
  have ht0 : 0 < t := by linarith
  simp only [dist_self_add_left, dist_self_add_right] at hlt
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hkt := Ha.k_gt ht0 hU hV hr0 hlt
  set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
  have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + 1 * k := by nlinarith [mul_self_nonneg ((1 - t) / 2)]
  set δ := √((1 - t) / 2 * ((1 - t) / 2) + 1 * k) with hδ
  have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + 1 * k := Real.mul_self_sqrt hp
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδc : (1 + t) / 2 < δ := by nlinarith
  set b := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ (-1) 1 with hb
  have e : b = (1 + t) / 2 + -1 * δ := rfl
  have hb0 : b < 0 := by rw [e]; linarith
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inr rfl) (Or.inl rfl) hp hb
    (by intro h; linarith) hb0.ne
  refine ⟨b / (b - t), b, div_pos_of_neg_of_neg hb0 (by linarith), ?_, hb0, hl, hrat, hA, hB⟩
  rw [div_lt_one_of_neg (by linarith)]; linarith

/-- **apollonius-cutting-off-of-a-ratio-ii-9-2d** (II, Locus 9, Case 2). "The ratio given for the composition must
be less than `ΓM : MZ`. For since `ΓM` is greater than `ΓA`, and `MZ` less than `ZB`, the ratio `ΓM : ΓA` will be
greater than `MZ : ZB`, and permuting, `ΓA : ZB` less than `ΓM : MZ`." Case 2: `A` strictly between `M` and `Γ`,
`B` beyond `M`. -/
def c15 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 1 < t → ∀ a b : ℝ,
    M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 0 < a → a < 1 → b < 0 →
    dist (M + u) (M + a • u) < dist M (M + u) ∧ dist M (M + v) < dist (M + v) (M + b • v) ∧
    dist M (M + v) / dist (M + v) (M + b • v) < dist M (M + u) / dist (M + u) (M + a • u) ∧
    dist (M + u) (M + a • u) / dist (M + v) (M + b • v) < dist (M + u) M / dist M (M + v)

theorem c15_true : c15 := fun _ _ _ hli _ _ _ _ _ ha0 ha1 hb => Ha.less_shape hli ha0 ha1 hb

/-- **apollonius-cutting-off-of-a-ratio-ii-9-2** (II, Locus 9, Case 2). "Let the line `HB` be drawn according to the
second case, cutting off the given ratio `ΓA : BZ`. ... Let the given ratio be as `N : Σ`, which is less than
`ΓM : MZ` ... the point `B` will fall beyond the point `M`. And it is plain that the line `HB` satisfies the
problem." Case 2: `A` strictly between `M` and `Γ`, `B` beyond `M` from `Z`.
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "by an application exceeding by a square, the point `B` will fall beyond the point
`M`"), the determination
(`Ha.Nec`: every line of the case cuts off a ratio less than `ΓM : MZ`) and the composition (`Ha.Comp`). -/
def c14 : Prop :=
  Ha.Ana Ha.Loc9 Ha.m9c2 Ha.rGZ ∧ Ha.Nec Ha.Loc9 Ha.m9c2 Ha.rGZ Ha.ltGZ ∧
    Ha.Comp Ha.Loc9 Ha.m9c2 Ha.rGZ Ha.ltGZ

theorem c14_true : c14 := by
  refine ⟨Ha.anaA Ha.loc9 (fun _ _ _ _ _ h => by obtain ⟨-, -, h3⟩ := h; exact ⟨h3.ne, (h3.trans one_pos).ne⟩), ?_, ?_⟩
  · rintro M u v hli s t ⟨rfl, ht1⟩ a b ⟨ha0, ha1, hb⟩ hT
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    rw [Ha.thr, e] at hT
    exact (c15_true M u v hli t ht1 a b hT ha0 ha1 hb).2.2.2
  · rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨rfl, ht1⟩ hk
    obtain ⟨a, b, ha0, ha1, hb, hl, hr, hA, hB⟩ := c14c_true M u v N₁ N₂ S₁ S₂ hli hN hS t ht1 hk
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    exact ⟨a, b, ⟨ha0, ha1, hb⟩, by rw [Ha.thr, e]; exact hl, hr, by rw [e]; exact hA, by rw [e]; exact hB⟩

/-- The composition of `c16` as first stated (used in its proof). -/
private def c16c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 1 < t →
    dist (M + u) M / dist M (M + v) < dist N₁ N₂ / dist S₁ S₂ →
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ b < 1 ∧ M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c16c_true : c16c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht1 hlt
  have ht0 : 0 < t := by linarith
  simp only [dist_self_add_left, dist_self_add_right] at hlt
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hkt := Ha.k_lt ht0 hU hV hr0 hlt
  have hk0 : 0 < t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos ht0 (mul_pos hr0 (div_pos hV hU))
  set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
  have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + 1 * k := by nlinarith [mul_self_nonneg ((1 - t) / 2)]
  set δ := √((1 - t) / 2 * ((1 - t) / 2) + 1 * k) with hδ
  have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + 1 * k := Real.mul_self_sqrt hp
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδc : δ < (1 + t) / 2 := by nlinarith
  have hδh : (t - 1) / 2 < δ := by nlinarith
  set b := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ (-1) 1 with hb
  have e : b = (1 + t) / 2 + -1 * δ := rfl
  have hb0 : 0 < b := by rw [e]; linarith
  have hb1 : b < 1 := by rw [e]; linarith
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inr rfl) (Or.inl rfl) hp hb
    (by intro h; linarith) hb0.ne'
  exact ⟨b / (b - t), b, div_neg_of_pos_of_neg hb0 (by linarith), hb0, hb1, hl, hrat, hA, hB⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-9-3d** (II, Locus 9, Case 3). "The ratio given for the composition must
be greater than `ΓM : MZ`. For since the ratio `AΓ : ΓM` is greater than `BZ : ZM`, permuting, `AΓ : BZ` will be
greater than `ΓM : MZ`." Case 3: `A` beyond `M`, `B` strictly between `M` and `Z`. -/
def c17 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 1 < t → ∀ a b : ℝ,
    M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → a < 0 → 0 < b → b < 1 →
    dist (M + v) (M + b • v) / dist (M + v) M < dist (M + u) (M + a • u) / dist (M + u) M ∧
    dist (M + u) M / dist M (M + v) < dist (M + u) (M + a • u) / dist (M + v) (M + b • v)

theorem c17_true : c17 := fun _ _ _ hli _ _ _ _ _ ha hb0 hb1 =>
  (Ha.more_shape hli ha hb0 hb1).2.2

/-- **apollonius-cutting-off-of-a-ratio-ii-9-3** (II, Locus 9, Case 3). "Let the line `HA` be drawn according to the
third case, cutting off the given ratio `ΓA : BZ`. ... the rectangle `BZ·BΛ` is given, to be applied to the line
`ZΛ` exceeding by a square ... It is plain from what precedes how the construction can be made." Case 3: `A`
beyond `M` from `Γ`, `B` strictly between `M` and `Z`; the composition for a given ratio greater than
`ΓM : MZ` (c17).
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the rectangle `BZ·BΛ` is given, to be applied to the line `ZΛ` exceeding by a
square"), the determination
(`Ha.Nec`: every line of the case cuts off a ratio greater than `ΓM : MZ`) and the composition (`Ha.Comp`). -/
def c16 : Prop :=
  Ha.Ana Ha.Loc9 Ha.m9c3 Ha.rGZ ∧ Ha.Nec Ha.Loc9 Ha.m9c3 Ha.rGZ Ha.gtGZ ∧
    Ha.Comp Ha.Loc9 Ha.m9c3 Ha.rGZ Ha.gtGZ

theorem c16_true : c16 := by
  refine ⟨Ha.anaA Ha.loc9 (fun _ _ _ _ _ h => by obtain ⟨-, h2, h3⟩ := h; exact ⟨h2.ne', h3.ne⟩), ?_, ?_⟩
  · rintro M u v hli s t ⟨rfl, ht1⟩ a b ⟨ha, hb0, hb1⟩ hT
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    rw [Ha.thr, e] at hT
    exact (c17_true M u v hli t ht1 a b hT ha hb0 hb1).2
  · rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨rfl, ht1⟩ hk
    obtain ⟨a, b, ha, hb0, hb1, hl, hr, hA, hB⟩ := c16c_true M u v N₁ N₂ S₁ S₂ hli hN hS t ht1 hk
    have e : Ha.Hp M u v 1 t = M + u + t • v := by simp only [Ha.Hp, one_smul]
    exact ⟨a, b, ⟨ha, hb0, hb1⟩, by rw [Ha.thr, e]; exact hl, hr, by rw [e]; exact hA, by rw [e]; exact hB⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-9-4** (II, Locus 9, Case 4). "Let the line `HA` be drawn according to the
fourth case, cutting off the given ratio `ΓA : BZ`. Since the ratio of the rectangle `ΓA·BΛ` to the rectangle
`ZB·BΛ` is given, and the rectangle `ΓA·BΛ` is given, the rectangle `ZB·BΛ` is given. Applying that rectangle to
the line `ZΛ` deficient by a square, the point `B` will be given." Case 4: `B` strictly between `Z` and `Λ`. For a
line of this case cutting off the ratio `r`: `ΓA·ΛB = ΓH·HΛ` and `ΛB·BZ = ΓH·HΛ / r`.
And the analysis (`Ha.Ana`, R10, R14): every line of the case cutting off a given ratio has its points
constructible from the data ("the point `B` will be given"). -/
def c18 : Prop :=
  (∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ t : ℝ, 1 < t → ∀ a b r : ℝ,
      M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < b → b < t →
      dist (M + u) (M + a • u) / dist (M + v) (M + b • v) = r →
      dist (M + u) (M + a • u) * dist (M + t • v) (M + b • v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) ∧
      dist (M + t • v) (M + b • v) * dist (M + b • v) (M + v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) / r) ∧
  Ha.Ana Ha.Loc9 Ha.m9c4 Ha.rGZ

theorem c18_true : c18 :=
  ⟨fun _ _ _ hli _ ht1 _ _ _ h hb1 _ hr => Ha.prod89 hli (by linarith) hb1.ne' h hr,
    Ha.anaA Ha.loc9 (fun _ _ _ _ _ h => by obtain ⟨h1, -⟩ := h; exact ⟨(one_pos.trans h1).ne', h1.ne'⟩)⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-9-4min** (II, Locus 9, Case 4). "Let `ZΛ` be bisected at the point `B`,
and `HB` joined be produced to `A`: I say that `HA` cuts off the ratio `ΓA : ZB`, less than any ratio cut off by any
other line through `H` meeting the whole `ZΛ`. Let another be drawn, like `HEK`. Since `ZB` is equal to `BΛ`, the
rectangle `ZB·BΛ` is greater than `ZE·EΛ`. But the rectangle `ΓA·BΛ` is equal to `ΓK·EΛ` (because each is equal to
the rectangle `ΓH·HΛ`) ... and so the limits are had. It is plain from what has been delivered that the composition
can be made in two ways, on either side of the line `HA`, namely by lines meeting `BZ` and `BΛ`." -/
def c19 : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ t : ℝ, 1 < t →
    ∀ a₀ : ℝ, M + u + t • v ∈ line[ℝ, M + a₀ • u, midpoint ℝ (M + v) (M + t • v)] →
    (∀ a b : ℝ, M + u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < b → b < t →
      M + b • v ≠ midpoint ℝ (M + v) (M + t • v) →
      dist (M + b • v) (M + v) * dist (M + b • v) (M + t • v) <
          dist (midpoint ℝ (M + v) (M + t • v)) (M + v) * dist (midpoint ℝ (M + v) (M + t • v)) (M + t • v) ∧
      dist (M + u) (M + a₀ • u) * dist (midpoint ℝ (M + v) (M + t • v)) (M + t • v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) ∧
      dist (M + u) (M + a • u) * dist (M + b • v) (M + t • v) =
          dist (M + u) (M + u + t • v) * dist (M + u + t • v) (M + t • v) ∧
      dist (M + u) (M + a₀ • u) / dist (M + v) (midpoint ℝ (M + v) (M + t • v)) <
          dist (M + u) (M + a • u) / dist (M + v) (M + b • v)) ∧
    (dist (M + u) (M + a₀ • u) / dist (M + v) (midpoint ℝ (M + v) (M + t • v)) < dist N₁ N₂ / dist S₁ S₂ →
      ∃ a₁ b₁ a₂ b₂ : ℝ, 1 < b₁ ∧ b₁ < (1 + t) / 2 ∧ (1 + t) / 2 < b₂ ∧ b₂ < t ∧
        M + u + t • v ∈ line[ℝ, M + a₁ • u, M + b₁ • v] ∧ M + u + t • v ∈ line[ℝ, M + a₂ • u, M + b₂ • v] ∧
        dist (M + u) (M + a₁ • u) / dist (M + v) (M + b₁ • v) = dist N₁ N₂ / dist S₁ S₂ ∧
        dist (M + u) (M + a₂ • u) / dist (M + v) (M + b₂ • v) = dist N₁ N₂ / dist S₁ S₂ ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a₁ • u) ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b₁ • v) ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + a₂ • u) ∧
        Constructible (Ha.data M u v (M + u + t • v) N₁ N₂ S₁ S₂) (M + b₂ • v))

theorem c19_true : c19 := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS t ht1 a₀ he
  have ht0 : 0 < t := by linarith
  rw [Ha.midZ] at he ⊢
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hc1 : (1 + t) / 2 ≠ 1 := by intro h; linarith
  obtain ⟨_, _, he3, herat⟩ := Ha.rat89 hli ht0 hc1 he
  rw [herat, Ha.habs t (by intro h; linarith)]
  refine ⟨?_, ?_⟩
  · intro a b hab hb1 hbt hne
    obtain ⟨_, _, hb3, hbrat⟩ := Ha.rat89 hli ht0 hb1.ne' hab
    have hbc : b ≠ (1 + t) / 2 := fun h => hne (by rw [h])
    have hneg : (b - t) * (b - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Ha.dl1', Ha.dl]; exact Ha.rect_lt hV hneg hbc
    · rw [Ha.dl1, Ha.dl, Ha.dGH M u v ht0, Ha.dHL]; linear_combination (‖u‖ * ‖v‖) * he3
    · rw [Ha.dl1, Ha.dl, Ha.dGH M u v ht0, Ha.dHL]; linear_combination (‖u‖ * ‖v‖) * hb3
    · rw [hbrat]; exact (Ha.min89 ht0 hU hV hneg).2 hbc
  · intro hgt
    have hh : 0 < (1 - t) / 2 * ((1 - t) / 2) := mul_self_pos.2 (by intro h; linarith)
    have hx0 : 0 < dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖) := mul_pos hr0 (div_pos hV hU)
    have hkh : t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) < (1 - t) / 2 * ((1 - t) / 2) := by
      rw [div_lt_iff₀ (by positivity)] at hgt
      have e : t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) = t * ‖u‖ / (dist N₁ N₂ / dist S₁ S₂ * ‖v‖) := by
        field_simp
      rw [e, div_lt_iff₀ (mul_pos hr0 hV)]
      nlinarith
    have hk0 : 0 < t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) := div_pos ht0 hx0
    set k := t / (dist N₁ N₂ / dist S₁ S₂ * (‖v‖ / ‖u‖)) with hk
    have hp : 0 ≤ (1 - t) / 2 * ((1 - t) / 2) + -1 * k := by linarith
    set δ := √((1 - t) / 2 * ((1 - t) / 2) + -1 * k) with hδ
    have hδ2 : δ * δ = (1 - t) / 2 * ((1 - t) / 2) + -1 * k := Real.mul_self_sqrt hp
    have hδp : 0 < δ := Real.sqrt_pos.2 (by linarith)
    have hδh : δ < (t - 1) / 2 := by nlinarith
    set b₁ := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ (-1) (-1) with hb₁
    set b₂ := Ha.bb t (dist N₁ N₂ / dist S₁ S₂) ‖u‖ ‖v‖ 1 (-1) with hb₂
    have e₁ : b₁ = (1 + t) / 2 + -1 * δ := rfl
    have e₂ : b₂ = (1 + t) / 2 + 1 * δ := rfl
    obtain ⟨hl₁, hr₁, hA₁, hB₁⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inr rfl) (Or.inr rfl) hp hb₁
      (by rw [e₁]; intro h; linarith) (by rw [e₁]; intro h; linarith)
    obtain ⟨hl₂, hr₂, hA₂, hB₂⟩ := Ha.solve89 (M := M) hli hN hS ht0 (Or.inl rfl) (Or.inr rfl) hp hb₂
      (by rw [e₂]; intro h; linarith) (by rw [e₂]; intro h; linarith)
    exact ⟨_, b₁, _, b₂, by rw [e₁]; linarith, by rw [e₁]; linarith, by rw [e₂]; linarith,
      by rw [e₂]; linarith, hl₁, hl₂, hr₁, hr₂, hA₁, hB₁, hA₂, hB₂⟩

/-! ## Locus 10: `H = M + s u + t v`, `s, t > 1` (both parallels fall beyond `Γ` and `Z`); the ratio is `ZB : ΓA` -/

/-- The composition of `c20` as first stated (used in its proof). -/
private def c20c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ s t : ℝ, 1 < s → 1 < t →
    ∃ a b : ℝ, s < a ∧ t < b ∧ M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + v) (M + b • v) / dist (M + u) (M + a • u) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c20c_true : c20c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS s t hs1 ht1
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hVU : 0 < ‖v‖ / ‖u‖ := div_pos hV hU
  have hR0 : 0 < dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) := div_pos hr0 hVU
  have hrU : dist N₁ N₂ / dist S₁ S₂ * ‖u‖ = dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) * ‖v‖ := by field_simp
  set R := dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) with hR
  set β := (t - 1) - R * (s - 1) with hβ
  set γ := -(t * s) with hγ
  have hdisc : 0 ≤ β * β - 4 * R * γ := by
    rw [hγ]; nlinarith [mul_self_nonneg β, mul_pos hR0 (mul_pos ht0 hs0)]
  set d := √(β * β - 4 * R * γ) with hd
  have hdd : d * d = β * β - 4 * R * γ := Real.mul_self_sqrt hdisc
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdβ : β < d := by rw [hγ] at hdd; nlinarith [mul_pos hR0 (mul_pos ht0 hs0)]
  have hdβ' : -β < d := by rw [hγ] at hdd; nlinarith [mul_pos hR0 (mul_pos ht0 hs0)]
  set x := (β + d) / (2 * R) with hx
  have hx0 : 0 < x := div_pos (by linarith) (by positivity)
  have hq : R * x * x - β * x + γ = 0 := by
    rw [Ha.quad_fac hR0.ne' hdd]
    have : x - (β + d) / (2 * R) = 0 := sub_eq_zero.2 rfl
    rw [this, mul_zero]
  have hq' : R * x * x - ((t - 1) - R * (s - 1)) * x + -(t * s) = 0 := hq
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.L10 (M := M) (a := s + x) hli hN hS hs0 ht0 (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by
      rw [abs_of_pos (by nlinarith : 0 < (t - 1) * (s + x) + s), abs_of_pos (by linarith : 0 < s + x - s),
        abs_of_neg (by linarith : 1 - (s + x) < 0)]
      linear_combination (-‖v‖) * hq' - x * (s + x - 1) * hrU) (fun F hf => by
      obtain ⟨Ks, Kt, Kr, KVU⟩ := Ha.kit10 hli hS hs0 ht0 hf
      have K1 := Ha.K_one hf
      have KR : Ha.K _ M (M + u) R := Ha.K_div hf Kr KVU hVU.ne'
      have Kβ : Ha.K _ M (M + u) β := Ha.K_sub hf (Ha.K_sub hf Kt K1) (Ha.K_mul hf KR (Ha.K_sub hf Ks K1))
      have Kγ : Ha.K _ M (M + u) γ := Ha.K_neg hf (Ha.K_mul hf Kt Ks)
      have Kdisc := Ha.K_sub hf (Ha.K_mul hf Kβ Kβ) (Ha.K_mul hf (Ha.K_mul hf (Ha.K_four hf) KR) Kγ)
      exact Ha.K_add hf Ks (Ha.K_div hf (Ha.K_add hf Kβ (Ha.K_sqrt hf Kdisc hdisc))
        (Ha.K_mul hf (Ha.K_two hf) KR) (by positivity)))
  refine ⟨s + x, _, by linarith, ?_, hl, hrat, hA, hB⟩
  rw [lt_div_iff₀ (by linarith)]; nlinarith

/-- **apollonius-cutting-off-of-a-ratio-ii-10-1** (II, Locus 10, Case 1). "Let the two lines drawn through `H`
parallel to `AM`, `MK` fall beyond the given points `Z` and `Γ` ... First let the line `AK` be drawn in the first
mode, cutting off the given ratio `KZ : AΓ` ... the line `AB` is given in position by the rules of that case, which
has no diorism. The problem will be composed thus. Let the given ratio be as `N : O` ... and it is plain that the
line `AB` solves the problem." Case 1: `A` beyond `E` (the foot `M + s u`), `K` beyond `Λ` (the foot `M + t v`);
for every given ratio there is such a line, constructible from the data.
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the line `AB` is given in position by the rules of that case") and the composition for every
given ratio (`Ha.Comp`). -/
def c20 : Prop := Ha.Ana Ha.Loc10 Ha.m10c1 Ha.rZG ∧ Ha.Comp Ha.Loc10 Ha.m10c1 Ha.rZG Ha.anyK

theorem c20_true : c20 := by
  refine ⟨Ha.anaB Ha.loc10 (fun _ _ _ _ hl h => by
    obtain ⟨hl1, -⟩ := hl; obtain ⟨h1, -⟩ := h
    exact ⟨(zero_lt_one.trans (hl1.trans h1)).ne', (hl1.trans h1).ne'⟩), ?_⟩
  rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨hs1, ht1⟩ -
  obtain ⟨a, b, h1, h2, hl, hr, hA, hB⟩ := c20c_true M u v N₁ N₂ S₁ S₂ hli hN hS s t hs1 ht1
  exact ⟨a, b, ⟨h1, h2⟩, hl, hr, hA, hB⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-10-2** (II, Locus 10, Case 2). "Let the line `HK` be drawn in the second
case, cutting off the given ratio `KZ : AΓ`. Let `ZH` be produced to `Θ`, and through `Θ` let a line be drawn
parallel to `KM`, meeting `HK` at `B`. Since the ratio `KZ : AΓ` is given, and also the ratio `KZ : BΘ`, the ratio
`BΘ : AΓ` is also given; and so the line `HB` is given in position by the second case of the sixth locus, which has a
determination." Case 2: `A` strictly between `Γ` and `E`. Stated: `KZ : ΘB = ZH : HΘ` for every line of the case,
and there is a ratio that no line of the case cuts off.
And the analysis (`Ha.Ana`, R10, R14): every line of the case cutting off a given ratio has its points
constructible from the data ("the line `HB` is given in position"). -/
def c21 : Prop :=
  (∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ s t : ℝ, 1 < s → 1 < t → ∀ θ : ℝ,
      M + s • u + t • v ∈ line[ℝ, M + θ • u, M + v] →
      (∀ a b c : ℝ, M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < a → a < s →
        M + s • u + t • v ∈ line[ℝ, M + b • v, M + θ • u + c • v] →
        dist (M + v) (M + b • v) / dist (M + θ • u) (M + θ • u + c • v) =
          dist (M + v) (M + s • u + t • v) / dist (M + s • u + t • v) (M + θ • u)) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ a b : ℝ, M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < a → a < s →
        dist (M + v) (M + b • v) / dist (M + u) (M + a • u) ≠ r) ∧
  Ha.Ana Ha.Loc10 Ha.m10c2 Ha.rZG

theorem c21_true : c21 := by
  refine ⟨?_, Ha.anaB Ha.loc10 (fun _ _ _ _ _ h => by
    obtain ⟨h1, -⟩ := h; exact ⟨(zero_lt_one.trans h1).ne', h1.ne'⟩)⟩
  intro M u v hli s t hs1 ht1 θ he
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hp := LinearIndependent.pair_iff.1 hli
  obtain ⟨hθs, hθ⟩ := Ha.theta10 hli hs1 ht1 he
  refine ⟨?_, ?_⟩
  · intro a b c hab ha1 has hl2
    obtain ⟨_, e1, _, _⟩ := Ha.rat10 hli hs0 ht0 ha1.ne' hab
    have hb : b < 0 := by
      have : b = t * a / (a - s) := by rw [eq_div_iff (by linarith)]; exact e1
      rw [this]; exact div_neg_of_pos_of_neg (by positivity) (by linarith)
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hl2
    obtain ⟨μ, hμ⟩ := hl2
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hμ
    have e : (μ * θ - s) • u + (b + μ * (c - b) - t) • v =
        μ • (M + θ • u + c • v - (M + b • v)) + (M + b • v) - (M + s • u + t • v) := by module
    rw [hμ, sub_self] at e
    obtain ⟨h1, h2⟩ := hp _ _ e
    have hμ1 : μ = 1 - t := by
      have : θ * (μ - (1 - t)) = 0 := by linear_combination h1 + hθs
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hθ.ne)
    have hc : c * (1 - t) = t * (1 - b) := by rw [hμ1] at h2; linear_combination h2
    have hsθ : s = θ * (1 - t) := by linear_combination hθs
    have eH : M + s • u + t • v = M + θ • u + t • (M + v - (M + θ • u)) := by rw [hsθ]; module
    have hN : 0 < ‖M + v - (M + θ • u)‖ := by
      refine norm_pos_iff.2 (fun h0 => ?_)
      have : (-θ) • u + (1 : ℝ) • v = 0 := by rw [← h0]; module
      exact one_ne_zero (hp _ _ this).2
    rw [eH, Ha.dl1, dist_self_add_right, norm_smul, Real.norm_eq_abs, dist_eq_norm, dist_eq_norm,
      show M + v - (M + θ • u + t • (M + v - (M + θ • u))) = (1 - t) • (M + v - (M + θ • u)) by module,
      show M + θ • u + t • (M + v - (M + θ • u)) - (M + θ • u) = t • (M + v - (M + θ • u)) by module,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hc' : |c| * |1 - t| = |t| * |1 - b| := by rw [← abs_mul, ← abs_mul, hc]
    have hc0 : 0 < |c| := abs_pos.2 (by
      intro h0; rw [h0, zero_mul] at hc
      have : t * (1 - b) ≠ 0 := mul_ne_zero ht0.ne' (by linarith)
      exact this hc.symm)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(‖v‖ * ‖M + v - (M + θ • u)‖)) * hc'
  · refine ⟨‖v‖ / ((s - 1) * ‖u‖), div_pos hV (mul_pos (by linarith) hU), fun a b hab ha1 has h => ?_⟩
    rw [(Ha.rat10 hli hs0 ht0 ha1.ne' hab).2.2.2, abs_of_pos (by nlinarith : 0 < (t - 1) * a + s),
      abs_of_neg (by linarith : a - s < 0), abs_of_neg (by linarith : 1 - a < 0)] at h
    have h1 : 0 < s - a := by linarith
    have h2 : 0 < a - 1 := by linarith
    rw [div_eq_div_iff (by nlinarith [mul_pos (mul_pos h1 h2) hU]) (by nlinarith)] at h
    have h4 : (s - a) * (a - 1) < s * (s - 1) := by
      nlinarith [mul_pos h1 hs0, mul_pos (by linarith : (0:ℝ) < a) h2]
    have h5 : s * (s - 1) < ((t - 1) * a + s) * (s - 1) := by
      nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < t - 1) (by linarith : (0:ℝ) < a)) (by linarith : (0:ℝ) < s - 1)]
    have h3 : (s - a) * (a - 1) < ((t - 1) * a + s) * (s - 1) := by linarith
    nlinarith [mul_lt_mul_of_pos_left h3 (mul_pos hU hV)]

/-- **apollonius-cutting-off-of-a-ratio-ii-10-2min** (II, Locus 10, Case 2). "Let `ΘΛ` be taken a mean proportional
between `ΘE` and `ΘΓ`, and the line `HΛ` joined be produced to `B`. I say that the line `HB` cuts off the ratio
`KZ : ΓΛ`, less than any ratio cut off by lines through `H` meeting the whole `ΓA`." `Θ` is where `HZ` meets the
first line, `Λ` is taken on the side of `Θ` toward `Γ`, and `K` is where `HΛ` meets the second line; the other
lines are those of Case 2, meeting the first line strictly between `Γ` and `E`. -/
def c22 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ s t : ℝ, 1 < s → 1 < t → ∀ θ : ℝ,
    M + s • u + t • v ∈ line[ℝ, M + θ • u, M + v] → ∀ l : ℝ, θ < l →
    dist (M + θ • u) (M + l • u) ^ 2 = dist (M + θ • u) (M + s • u) * dist (M + θ • u) (M + u) →
    ∀ k₀ : ℝ, M + s • u + t • v ∈ line[ℝ, M + l • u, M + k₀ • v] →
    ∀ a b : ℝ, M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < a → a < s → a ≠ l →
      dist (M + v) (M + k₀ • v) / dist (M + u) (M + l • u) < dist (M + v) (M + b • v) / dist (M + u) (M + a • u)

theorem c22_true : c22 := by
  intro M u v hli s t hs1 ht1 θ he l hθl hl2 k₀ hk₀ a b hab ha1 has hal
  obtain ⟨hθs, hθ, hX, hl1, hls⟩ := Ha.setup10 hli hs1 ht1 he hθl hl2
  rw [(Ha.rat10 hli (by linarith) (by linarith) hl1.ne' hk₀).2.2.2,
    (Ha.rat10 hli (by linarith) (by linarith) ha1.ne' hab).2.2.2]
  exact Ha.min10 (Ha.pos_u hli) (Ha.pos_v hli) ht1 hθs hθ hX hl1 hls ha1 has hal

/-- **apollonius-cutting-off-of-a-ratio-ii-10-2c** (II, Locus 10, Case 2). "The line `HKB` will cut off the ratio
`KZ : ΓΛ`, less than any to be cut off by lines through `H` meeting the whole `ΓA`. Now if the ratio proposed for
the composition is equal to `KZ : ΓA`, the line `HKB` alone satisfies the problem. If it is less, it will not be
constructed. But if the ratio is greater, it is plain from what precedes that the problem can be composed in two
ways, on either side of the line `HK`." -/
def c23 : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ s t : ℝ, 1 < s → 1 < t →
    ∀ θ : ℝ, M + s • u + t • v ∈ line[ℝ, M + θ • u, M + v] → ∀ l : ℝ, θ < l →
    dist (M + θ • u) (M + l • u) ^ 2 = dist (M + θ • u) (M + s • u) * dist (M + θ • u) (M + u) →
    ∀ k₀ : ℝ, M + s • u + t • v ∈ line[ℝ, M + l • u, M + k₀ • v] →
    (dist N₁ N₂ / dist S₁ S₂ = dist (M + v) (M + k₀ • v) / dist (M + u) (M + l • u) →
      ∀ a b : ℝ, M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < a → a < s →
        dist (M + v) (M + b • v) / dist (M + u) (M + a • u) = dist N₁ N₂ / dist S₁ S₂ → a = l) ∧
    (dist N₁ N₂ / dist S₁ S₂ < dist (M + v) (M + k₀ • v) / dist (M + u) (M + l • u) →
      ∀ a b : ℝ, M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < a → a < s →
        dist (M + v) (M + b • v) / dist (M + u) (M + a • u) ≠ dist N₁ N₂ / dist S₁ S₂) ∧
    (dist (M + v) (M + k₀ • v) / dist (M + u) (M + l • u) < dist N₁ N₂ / dist S₁ S₂ →
      ∃ a₁ b₁ a₂ b₂ : ℝ, 1 < a₁ ∧ a₁ < l ∧ l < a₂ ∧ a₂ < s ∧
        M + s • u + t • v ∈ line[ℝ, M + a₁ • u, M + b₁ • v] ∧ M + s • u + t • v ∈ line[ℝ, M + a₂ • u, M + b₂ • v] ∧
        dist (M + v) (M + b₁ • v) / dist (M + u) (M + a₁ • u) = dist N₁ N₂ / dist S₁ S₂ ∧
        dist (M + v) (M + b₂ • v) / dist (M + u) (M + a₂ • u) = dist N₁ N₂ / dist S₁ S₂ ∧
        Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + a₁ • u) ∧
        Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + b₁ • v) ∧
        Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + a₂ • u) ∧
        Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + b₂ • v))

theorem c23_true : c23 := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS s t hs1 ht1 θ he l hθl hl2 k₀ hk₀
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  obtain ⟨hθs, hθ, hX, hl1, hls⟩ := Ha.setup10 hli hs1 ht1 he hθl hl2
  have hm := (Ha.rat10 hli hs0 ht0 hl1.ne' hk₀).2.2.2
  rw [hm]
  have hmin : ∀ a b : ℝ, M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < a → a < s → a ≠ l →
      |(t - 1) * l + s| * ‖v‖ / (|l - s| * |1 - l| * ‖u‖) <
        dist (M + v) (M + b • v) / dist (M + u) (M + a • u) := fun a b hab ha1 has hal => by
    rw [(Ha.rat10 hli hs0 ht0 ha1.ne' hab).2.2.2]
    exact Ha.min10 hU hV ht1 hθs hθ hX hl1 hls ha1 has hal
  have hle : ∀ a b : ℝ, M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 1 < a → a < s →
      |(t - 1) * l + s| * ‖v‖ / (|l - s| * |1 - l| * ‖u‖) ≤
        dist (M + v) (M + b • v) / dist (M + u) (M + a • u) := fun a b hab ha1 has => by
    by_cases hal : a = l
    · subst hal
      obtain ⟨_, e1, _, _⟩ := Ha.rat10 hli hs0 ht0 ha1.ne' hab
      obtain ⟨_, e2, _, _⟩ := Ha.rat10 hli hs0 ht0 ha1.ne' hk₀
      have : b = k₀ := mul_right_cancel₀ (sub_ne_zero.2 (by linarith : a ≠ s)) (e1.trans e2.symm)
      rw [this, ← hm]
    · exact (hmin a b hab ha1 has hal).le
  refine ⟨fun heq a b hab ha1 has hr => ?_, fun hlt a b hab ha1 has hr => ?_, fun hgt => ?_⟩
  · by_contra hal
    have := hmin a b hab ha1 has hal
    linarith
  · have := hle a b hab ha1 has
    linarith
  · have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
    have hVU : 0 < ‖v‖ / ‖u‖ := div_pos hV hU
    have hR0 : 0 < dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) := div_pos hr0 hVU
    have hrU : dist N₁ N₂ / dist S₁ S₂ * ‖u‖ = dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) * ‖v‖ := by field_simp
    set R := dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) with hR
    rw [abs_of_pos (by nlinarith : 0 < (t - 1) * l + s), abs_of_neg (by linarith : l - s < 0),
      abs_of_neg (by linarith : 1 - l < 0), div_lt_iff₀ (by nlinarith [mul_pos (mul_pos
        (by linarith : 0 < s - l) (by linarith : 0 < l - 1)) hU])] at hgt
    have e : dist N₁ N₂ / dist S₁ S₂ * (-(l - s) * -(1 - l) * ‖u‖) = R * ‖v‖ * ((s - l) * (l - 1)) := by
      linear_combination ((s - l) * (l - 1)) * hrU
    have h2 : ((t - 1) * l + s) * ‖v‖ < R * ‖v‖ * ((s - l) * (l - 1)) := by rw [e] at hgt; exact hgt
    have h3 : (t - 1) * l + s < R * ((s - l) * (l - 1)) := by nlinarith
    set β := R * (s + 1) - (t - 1) with hβ
    set γ := R * s + s with hγ
    have q1 : 0 < R * 1 * 1 - β * 1 + γ := by rw [hβ, hγ]; nlinarith
    have ql : R * l * l - β * l + γ < 0 := by rw [hβ, hγ]; nlinarith
    have qs : 0 < R * s * s - β * s + γ := by rw [hβ, hγ]; nlinarith
    obtain ⟨hD0, ha₁, ha₁', hq₁⟩ := Ha.quad_lo hR0 hl1 q1 ql
    obtain ⟨_, ha₂, ha₂', hq₂⟩ := Ha.quad_hi hR0 hls ql qs
    set a₁ := (β - √(β * β - 4 * R * γ)) / (2 * R) with h₁
    set a₂ := (β + √(β * β - 4 * R * γ)) / (2 * R) with h₂
    have hq₁' : R * a₁ * a₁ - (R * (s + 1) - (t - 1)) * a₁ + (R * s + s) = 0 := hq₁
    have hq₂' : R * a₂ * a₂ - (R * (s + 1) - (t - 1)) * a₂ + (R * s + s) = 0 := hq₂
    have KK : ∀ F, Ha.Frame (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) F →
        Ha.K (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) a₁ ∧
        Ha.K (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) M (M + u) a₂ := fun F hf => by
      obtain ⟨Ks, Kt, Kr, KVU⟩ := Ha.kit10 hli hS hs0 ht0 hf
      have K1 := Ha.K_one hf
      have KR : Ha.K _ M (M + u) R := Ha.K_div hf Kr KVU hVU.ne'
      have Kβ : Ha.K _ M (M + u) β := Ha.K_sub hf (Ha.K_mul hf KR (Ha.K_add hf Ks K1)) (Ha.K_sub hf Kt K1)
      have Kγ : Ha.K _ M (M + u) γ := Ha.K_add hf (Ha.K_mul hf KR Ks) Ks
      have Kd := Ha.K_sqrt hf (Ha.K_sub hf (Ha.K_mul hf Kβ Kβ)
        (Ha.K_mul hf (Ha.K_mul hf (Ha.K_four hf) KR) Kγ)) hD0
      have K2R := Ha.K_mul hf (Ha.K_two hf) KR
      exact ⟨Ha.K_div hf (Ha.K_sub hf Kβ Kd) K2R (by positivity),
        Ha.K_div hf (Ha.K_add hf Kβ Kd) K2R (by positivity)⟩
    clear_value a₁ a₂
    obtain ⟨hl₁, hr₁, hA₁, hB₁⟩ := Ha.L10 (M := M) (a := a₁) hli hN hS hs0 ht0 (by intro h; linarith)
      (by intro h; linarith) (by intro h; linarith) (by
        rw [abs_of_pos (by have := mul_pos (by linarith : (0:ℝ) < t - 1) (by linarith : (0:ℝ) < a₁); linarith : 0 < (t - 1) * a₁ + s), abs_of_neg (by linarith : a₁ - s < 0),
          abs_of_neg (by linarith : 1 - a₁ < 0)]
        linear_combination ‖v‖ * hq₁' - (s - a₁) * (a₁ - 1) * hrU) (fun F hf => (KK F hf).1)
    obtain ⟨hl₂, hr₂, hA₂, hB₂⟩ := Ha.L10 (M := M) (a := a₂) hli hN hS hs0 ht0 (by intro h; linarith)
      (by intro h; linarith) (by intro h; linarith) (by
        rw [abs_of_pos (by have := mul_pos (by linarith : (0:ℝ) < t - 1) (by linarith : (0:ℝ) < a₂); linarith : 0 < (t - 1) * a₂ + s), abs_of_neg (by linarith : a₂ - s < 0),
          abs_of_neg (by linarith : 1 - a₂ < 0)]
        linear_combination ‖v‖ * hq₂' - (s - a₂) * (a₂ - 1) * hrU) (fun F hf => (KK F hf).2)
    exact ⟨a₁, _, a₂, _, ha₁, ha₁', ha₂, ha₂', hl₁, hl₂, hr₁, hr₂, hA₁, hB₁, hA₂, hB₂⟩

/-- The composition of `c24` as first stated (used in its proof). -/
private def c24c : Prop :=
  ∀ (M u v N₁ N₂ S₁ S₂ : Pt), LinearIndependent ℝ ![u, v] → N₁ ≠ N₂ → S₁ ≠ S₂ → ∀ s t : ℝ, 1 < s → 1 < t →
    dist (M + v) M / dist M (M + u) < dist N₁ N₂ / dist S₁ S₂ →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ b < 0 ∧ M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] ∧
      dist (M + v) (M + b • v) / dist (M + u) (M + a • u) = dist N₁ N₂ / dist S₁ S₂ ∧
      Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + a • u) ∧
      Constructible (Ha.data M u v (M + s • u + t • v) N₁ N₂ S₁ S₂) (M + b • v)

private theorem c24c_true : c24c := by
  intro M u v N₁ N₂ S₁ S₂ hli hN hS s t hs1 ht1 hlt
  simp only [dist_self_add_left, dist_self_add_right] at hlt
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  have hr0 : 0 < dist N₁ N₂ / dist S₁ S₂ := div_pos (dist_pos.2 hN) (dist_pos.2 hS)
  have hVU : 0 < ‖v‖ / ‖u‖ := div_pos hV hU
  have hR0 : 0 < dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) := div_pos hr0 hVU
  have hR1 : 1 < dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) := (one_lt_div hVU).2 hlt
  have hrU : dist N₁ N₂ / dist S₁ S₂ * ‖u‖ = dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) * ‖v‖ := by field_simp
  set R := dist N₁ N₂ / dist S₁ S₂ / (‖v‖ / ‖u‖) with hR
  set β := R * (s + 1) + (t - 1) with hβ
  set γ := R * s - s with hγ
  have q0 : 0 < R * 0 * 0 - β * 0 + γ := by rw [hγ]; nlinarith
  have q1 : R * 1 * 1 - β * 1 + γ < 0 := by rw [hβ, hγ]; nlinarith
  obtain ⟨hD0, ha0, ha1, hq⟩ := Ha.quad_lo hR0 zero_lt_one q0 q1
  set a := (β - √(β * β - 4 * R * γ)) / (2 * R) with ha
  have hq' : R * a * a - (R * (s + 1) + (t - 1)) * a + (R * s - s) = 0 := hq
  obtain ⟨hl, hrat, hA, hB⟩ := Ha.L10 (M := M) (a := a) hli hN hS hs0 ht0 (by intro h; linarith)
    ha0.ne' ha1.ne (by
      rw [abs_of_pos (by nlinarith : 0 < (t - 1) * a + s), abs_of_neg (by linarith : a - s < 0),
        abs_of_pos (by linarith : 0 < 1 - a)]
      linear_combination (-‖v‖) * hq' - (s - a) * (1 - a) * hrU) (fun F hf => by
      obtain ⟨Ks, Kt, Kr, KVU⟩ := Ha.kit10 hli hS hs0 ht0 hf
      have K1 := Ha.K_one hf
      have KR : Ha.K _ M (M + u) R := Ha.K_div hf Kr KVU hVU.ne'
      have Kβ : Ha.K _ M (M + u) β := Ha.K_add hf (Ha.K_mul hf KR (Ha.K_add hf Ks K1)) (Ha.K_sub hf Kt K1)
      have Kγ : Ha.K _ M (M + u) γ := Ha.K_sub hf (Ha.K_mul hf KR Ks) Ks
      have Kd := Ha.K_sqrt hf (Ha.K_sub hf (Ha.K_mul hf Kβ Kβ)
        (Ha.K_mul hf (Ha.K_mul hf (Ha.K_four hf) KR) Kγ)) hD0
      exact Ha.K_div hf (Ha.K_sub hf Kβ Kd) (Ha.K_mul hf (Ha.K_two hf) KR) (by positivity))
  exact ⟨a, _, ha0, ha1, div_neg_of_pos_of_neg (by positivity) (by linarith), hl, hrat, hA, hB⟩

/-- **apollonius-cutting-off-of-a-ratio-ii-10-3d** (II, Locus 10, Case 3). "Let `HM` be joined and produced to `B`;
and it is plain that the ratio `ZM : MΓ` must be less than the ratio proposed for the construction, that is, than
`KZ : ΓA`." Case 3: `A` strictly between `M` and `Γ`, `K` beyond `M`. -/
def c25 : Prop :=
  ∀ (M u v : Pt), LinearIndependent ℝ ![u, v] → ∀ s t : ℝ, 1 < s → 1 < t → ∀ a b : ℝ,
    M + s • u + t • v ∈ line[ℝ, M + a • u, M + b • v] → 0 < a → a < 1 → b < 0 →
    dist (M + v) M / dist M (M + u) < dist (M + v) (M + b • v) / dist (M + u) (M + a • u)

theorem c25_true : c25 := by
  intro M u v hli s t hs1 ht1 a b hab ha0 ha1 _
  have hU := Ha.pos_u hli
  have hV := Ha.pos_v hli
  rw [(Ha.rat10 hli (by linarith) (by linarith) ha1.ne hab).2.2.2, dist_self_add_left, dist_self_add_right,
    abs_of_pos (by nlinarith : 0 < (t - 1) * a + s), abs_of_neg (by linarith : a - s < 0),
    abs_of_pos (by linarith : 0 < 1 - a)]
  have h1 : 0 < s - a := by linarith
  have h2 : 0 < 1 - a := by linarith
  rw [div_lt_div_iff₀ hU (by nlinarith [mul_pos (mul_pos h1 h2) hU])]
  have h3 : (s - a) * (1 - a) < (t - 1) * a + s := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h3 (mul_pos hU hV)]

/-- **apollonius-cutting-off-of-a-ratio-ii-10-3** (II, Locus 10, Case 3). "Let the line `HAK` be drawn in the third
mode, cutting off the given ratio `KZ : ΓA` ... Given any ratio greater than `ZM : MΓ`, it will be composed thus
... the line drawn through `H` cutting off from `PΘ`, `ΘΓ` segments in the ratio `Π : N` meets `ΓM` ... it is
clear that that line solves the problem." Case 3: `A` strictly between `M` and `Γ`, `K` beyond `M` from `Z`. (The
remark used in the proof, that lines nearer `Θ` cut off smaller ratios, concerns the auxiliary figure of Locus 6 and
is not stated.)
Stated by its parts (R10, R14): the analysis (`Ha.Ana`: "the line drawn through `H` ... meets `ΓM`"; every such line is
given in position), the determination
(`Ha.Nec`: every line of the case cuts off a ratio greater than `ZM : MΓ`) and the composition (`Ha.Comp`). -/
def c24 : Prop :=
  Ha.Ana Ha.Loc10 Ha.m10c3 Ha.rZG ∧ Ha.Nec Ha.Loc10 Ha.m10c3 Ha.rZG Ha.gtZG ∧
    Ha.Comp Ha.Loc10 Ha.m10c3 Ha.rZG Ha.gtZG

theorem c24_true : c24 := by
  refine ⟨Ha.anaB Ha.loc10 (fun _ _ _ _ _ h => by obtain ⟨h1, h2, -⟩ := h; exact ⟨h1.ne', h2.ne⟩), ?_, ?_⟩
  · rintro M u v hli s t ⟨hs1, ht1⟩ a b ⟨ha0, ha1, hb⟩ hT
    exact c25_true M u v hli s t hs1 ht1 a b hT ha0 ha1 hb
  · rintro M u v N₁ N₂ S₁ S₂ hli hN hS s t ⟨hs1, ht1⟩ hk
    obtain ⟨a, b, h1, h2, h3, hl, hr, hA, hB⟩ := c24c_true M u v N₁ N₂ S₁ S₂ hli hN hS s t hs1 ht1 hk
    exact ⟨a, b, ⟨h1, h2, h3⟩, hl, hr, hA, hB⟩

end OldestOpen.Listed.r4u04
