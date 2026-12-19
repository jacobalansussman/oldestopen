import Mathlib
import OldestOpen.Euclid.BookI

/-!
# r4u05, half a: Apollonius, *De sectione rationis* II, Loci 13–14 and the recapitulation (Halley's Latin,
1706); *Ars Eudoxi* (Papyrus Letronne 1)

Conventions (not fixed by the rules):
* The plane is `Pt`. The two lines given in position meet at `M`; `Γ` is the given point on one of them, `Z` the
  given point on the other, `M, Γ, Z` not on a line (R1). The point of the line `MX` with coordinate `t` is
  `Ha.P M X t = M + t • (X - M)` (`M` at `0`, `X` at `1`; between `M` and `X` iff `0 < t < 1`, beyond `X` iff `t > 1`,
  on the far side of `M` iff `t < 0`). The given point `H` is `M + e • (Γ - M) + θ • (Z - M)`: the parallels through
  `H` to `MZ` and `MΓ` meet `MΓ`, `MZ` at `E = P M Γ e` and `Θ = P M Z θ`.
* Locus 13 (`Ha.Loc13`): `H` within the angle, both parallels falling short of the given points (`0 < e < 1`,
  `0 < θ < 1`), and `HZ` produced meeting `MΓ` short of `Γ` (at coordinate `e / (1 - θ) < 1`).
  Locus 14 (`Ha.Loc14`): the parallel `HE` falls short of `Γ` (`0 < e < 1`), the parallel `HΘ` beyond `Z` (`θ > 1`).
  The recapitulation (c12–c14) treats the same configuration with other letters (its point `N`, where `HZ` meets the
  line of `E`, its vertex `Σ`, its foot `M` of the parallel); its five cases and their limits are those of Locus 14.
* A line through `H` meets `MΓ` at `A = P M Γ a` and `MZ` at `B = P M Z b` (`Ha.Cut`: `A ≠ B` and `H` on `AB`) and
  cuts off the ratio `ZB : ΓA` (`Ha.ratio`). Halley's letters change from case to case; here `A` is always on `MΓ`,
  `B` on `MZ`.
* The five cases of Locus 14, by where the line falls: 1. `A` beyond `Γ`; 2. `A` between `E` and `Γ`; 3. `A` between
  `M` and `E`; 4. `B` between `M` and `Z`; 5. `B` between `Z` and `Θ`. Case 5 of Locus 13: `A` on the far side of
  `M` from `Γ`. (The case order is fixed by the limits the text gives: case 2 has a least ratio, case 3 needs a ratio
  greater and case 4 one less than `ZM : MΓ`, case 5 has a greatest ratio; in Locus 13 case 5 needs one less.)
* The given ratio is `P₁P₂ : P₃P₄`; the data `S` contain `M, Γ, Z, H, P₁, P₂, P₃, P₄` (R14). "The line is given in
  position" (an analysis) is stated as: `A` and `B` are constructible from `S`; a composition as: constructible `A`,
  `B` exist (R6).
* The least and greatest ratios: the text proves them for the ratio `ΘK : ΓA` of the reduced problem (`K` on the
  parallel to `MZ` through the point `Θ` where `HZ` meets `MΓ`), which is a fixed multiple of `ZB : ΓA`, and concludes
  them for `ZB : ΓA`; they are stated for `ZB : ΓA`. That point is `P M Γ t` (on the line `HZ`).
* *Ars Eudoxi*: only the arithmetic of col. XVII (365 parts of the zodiac, one lost each day) is stated.
-/

namespace OldestOpen.Listed.r4u05

open EuclideanGeometry Real
open OldestOpen.Euclid (Pt Constructible)
open OldestOpen.Euclid.BookI.Prop43to46Aux

namespace Ha

/-- The point of the line `MX` with coordinate `t`. -/
noncomputable def P (M X : Pt) (t : ℝ) : Pt := M + t • (X - M)

/-- Locus 14 of Book II. -/
def Loc14 (M Γ Z H : Pt) (e θ : ℝ) : Prop :=
  AffineIndependent ℝ ![M, Γ, Z] ∧ H = M + e • (Γ - M) + θ • (Z - M) ∧ 0 < e ∧ e < 1 ∧ 1 < θ

/-- Locus 13 of Book II. -/
def Loc13 (M Γ Z H : Pt) (e θ : ℝ) : Prop :=
  AffineIndependent ℝ ![M, Γ, Z] ∧ H = M + e • (Γ - M) + θ • (Z - M) ∧ 0 < e ∧ e < 1 ∧ 0 < θ ∧ θ < 1 ∧
    e / (1 - θ) < 1

/-- The line `AB` (`A = P M Γ a`, `B = P M Z b`) passes through `H`. -/
def Cut (M Γ Z H : Pt) (a b : ℝ) : Prop := P M Γ a ≠ P M Z b ∧ H ∈ line[ℝ, P M Γ a, P M Z b]

/-- The ratio `ZB : ΓA` cut off. -/
noncomputable def ratio (M Γ Z : Pt) (a b : ℝ) : ℝ := dist Z (P M Z b) / dist Γ (P M Γ a)

/-- The number `x` is laid off constructibly on the line `OU`. -/
def CN (S : Set Pt) (O U : Pt) (x : ℝ) : Prop := Constructible S (P O U x)

/-- A constructible frame. -/
def Frame (S : Set Pt) (O U W : Pt) : Prop :=
  Constructible S O ∧ Constructible S U ∧ Constructible S W ∧ det2 (U - O) (W - O) ≠ 0

macro "r4u05a_cs" : tactic => `(tactic| simp only [det2, P, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
  smul_eq_mul, PiLp.neg_apply])
macro "r4u05a_fs" : tactic => `(tactic| first | (field_simp; ring) | field_simp | ring)
macro "r4u05a_ne" : tactic => `(tactic| first | exact ne_of_gt (by linarith) | exact ne_of_lt (by linarith))

section tk
variable {S : Set Pt} {O U W : Pt}

lemma Frame.ne (F : Frame S O U W) : O ≠ U := by
  intro h; apply F.2.2.2; subst h; simp [det2]

lemma Frame.swap (F : Frame S O U W) : Frame S O W U :=
  ⟨F.1, F.2.2.1, F.2.1, by
    have : det2 (W - O) (U - O) = - det2 (U - O) (W - O) := by simp only [det2]; ring
    rw [this]; exact neg_ne_zero.2 F.2.2.2⟩

lemma cn_congr {x y : ℝ} (h : CN S O U x) (e : x = y) : CN S O U y := e ▸ h

lemma cn_one (F : Frame S O U W) : CN S O U 1 := by
  unfold CN; simpa [P] using F.2.1

lemma cn_add (F : Frame S O U W) {x y : ℝ} (hx : CN S O U x) (hy : CN S O U y) : CN S O U (x + y) := by
  have h := C_trans F.1 hx hy
  unfold CN
  convert h using 1
  apply ext2 <;> r4u05a_cs <;> ring

lemma cn_neg (F : Frame S O U W) {x : ℝ} (hx : CN S O U x) : CN S O U (-x) := by
  have h := C_reflect hx F.1
  unfold CN
  convert h using 1
  apply ext2 <;> r4u05a_cs <;> ring

lemma cn_sub (F : Frame S O U W) {x y : ℝ} (hx : CN S O U x) (hy : CN S O U y) : CN S O U (x - y) :=
  cn_congr (cn_add F hx (cn_neg F hy)) (by ring)

lemma cn_swap (F : Frame S O U W) {x : ℝ} (hx : CN S O U x) : CN S O W x := by
  have hb := C_trans F.2.1 F.2.2.1 hx
  show Constructible S (P O W x)
  refine C_inter hx hb F.1 F.2.2.1 ?_ ?_ ?_
  · have hdet : det2 (P O U x + (W - U) - P O U x) (W - O) = - det2 (U - O) (W - O) := by r4u05a_cs; ring
    rw [hdet]; exact neg_ne_zero.2 F.2.2.2
  · r4u05a_cs; ring
  · r4u05a_cs; ring

lemma cn_mul (F : Frame S O U W) {x y : ℝ} (hx : CN S O U x) (hy : CN S O U y) : CN S O U (x * y) := by
  have hy' := cn_swap F hy
  have hb := C_trans F.2.1 hy' hx
  have hxy : CN S O W (x * y) := by
    show Constructible S (P O W (x * y))
    refine C_inter hx hb F.1 F.2.2.1 ?_ ?_ ?_
    · have hdet : det2 (P O U x + (P O W y - U) - P O U x) (W - O) = - det2 (U - O) (W - O) := by
        r4u05a_cs; ring
      rw [hdet]; exact neg_ne_zero.2 F.2.2.2
    · r4u05a_cs; ring
    · r4u05a_cs; ring
  exact cn_swap F.swap hxy

lemma cn_inv (F : Frame S O U W) {x : ℝ} (hx : CN S O U x) : CN S O U x⁻¹ := by
  by_cases h0 : x = 0
  · rw [h0, inv_zero]; unfold CN; simpa [P] using F.1
  have hb := C_trans hx F.2.2.1 F.2.1
  have hxi : CN S O W x⁻¹ := by
    show Constructible S (P O W x⁻¹)
    refine C_inter F.2.1 hb F.1 F.2.2.1 ?_ ?_ ?_
    · have hdet : det2 (U + (W - P O U x) - U) (W - O) = - x * det2 (U - O) (W - O) := by r4u05a_cs; ring
      rw [hdet]; exact mul_ne_zero (neg_ne_zero.2 h0) F.2.2.2
    · r4u05a_cs
      linear_combination (-((U 0 - O 0) * (W 1 - O 1) - (U 1 - O 1) * (W 0 - O 0))) * (mul_inv_cancel₀ h0)
    · r4u05a_cs; ring
  exact cn_swap F.swap hxi

lemma cn_div (F : Frame S O U W) {x y : ℝ} (hx : CN S O U x) (hy : CN S O U y) : CN S O U (x / y) :=
  cn_congr (cn_mul F hx (cn_inv F hy)) (div_eq_mul_inv x y).symm

lemma cn_sqrt (F : Frame S O U W) {x : ℝ} (hx : CN S O U x) (hx0 : 0 ≤ x) : CN S O U (√x) := by
  have hOU := F.ne
  have hm1 : CN S O U (-1) := cn_neg F (cn_one F)
  have hne : P O U (-1) ≠ U := by
    intro h; apply hOU
    have h0 := congrArg (fun p : Pt => p 0) h
    have h1 := congrArg (fun p : Pt => p 1) h
    simp only [P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    exact ext2 (by linarith) (by linarith)
  obtain ⟨R, hRd⟩ : ∃ R : Pt, R = apex (P O U (-1)) U (√3 / 2) := ⟨_, rfl⟩
  have hR : Constructible S R := by rw [hRd]; exact C_apex hm1 F.2.1 hne sqrt3_sq
  have hR0 : R 0 = O 0 - √3 * (U 1 - O 1) := by rw [hRd]; simp [apex, P] <;> ring
  have hR1 : R 1 = O 1 + √3 * (U 0 - O 0) := by rw [hRd]; simp [apex, P] <;> ring
  have h3 : (0 : ℝ) < √3 := by positivity
  have hOR : O ≠ R := by
    intro h
    apply hOU
    have h0 : R 0 = O 0 := by rw [h]
    have h1 : R 1 = O 1 := by rw [h]
    rw [hR0] at h0; rw [hR1] at h1
    have a0 : √3 * (U 1 - O 1) = 0 := by linarith
    have a1 : √3 * (U 0 - O 0) = 0 := by linarith
    rcases mul_eq_zero.1 a0 with h | h
    · linarith
    rcases mul_eq_zero.1 a1 with h' | h'
    · linarith
    exact ext2 (by linarith) (by linarith)
  obtain ⟨Y, hYd⟩ : ∃ Y : Pt, Y = !₂[O 0 - √x * (U 1 - O 1), O 1 + √x * (U 0 - O 0)] := ⟨_, rfl⟩
  have hY0 : Y 0 = O 0 - √x * (U 1 - O 1) := by rw [hYd]; simp
  have hY1 : Y 1 = O 1 + √x * (U 0 - O 0) := by rw [hYd]; simp
  have hcen := C_mid hm1 hx
  have hsx : √x ^ 2 = x := Real.sq_sqrt hx0
  have hYc : Constructible S Y := by
    refine Constructible.lineCircle F.1 hR hcen hx hOR ?_ ?_
    · rw [mem_line_det hOR]
      simp only [det2, PiLp.sub_apply]; rw [hR0, hR1, hY0, hY1]; ring
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2, hY0, hY1]
      simp only [P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination ((U 0 - O 0) ^ 2 + (U 1 - O 1) ^ 2) * hsx
  show Constructible S (P O U √x)
  refine Constructible.lineCircle F.1 F.2.1 F.1 hYc hOU ?_ ?_
  · rw [mem_line_iff]; exact ⟨√x, rfl⟩
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2, hY0, hY1]
    simp only [P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

lemma cn_root (F : Frame S O U W) {c2 c1 c0 a : ℝ} (h2 : CN S O U c2) (h1 : CN S O U c1)
    (h0 : CN S O U c0) (hc2 : c2 ≠ 0) (ha : c2 * a ^ 2 + c1 * a + c0 = 0) : CN S O U a := by
  have hDisc : (2 * c2 * a + c1) ^ 2 = c1 ^ 2 - 4 * c2 * c0 := by linear_combination 4 * c2 * ha
  have one := cn_one F
  have two : CN S O U 2 := cn_congr (cn_add F one one) (by norm_num)
  have four : CN S O U 4 := cn_congr (cn_add F two two) (by norm_num)
  have hD : CN S O U (c1 ^ 2 - 4 * c2 * c0) :=
    cn_congr (cn_sub F (cn_mul F h1 h1) (cn_mul F (cn_mul F four h2) h0)) (by ring)
  have hs := cn_sqrt F hD (by rw [← hDisc]; positivity)
  have hy : CN S O U (2 * c2 * a + c1) := by
    rcases abs_choice (2 * c2 * a + c1) with h | h
    · refine cn_congr hs ?_; rw [← hDisc, Real.sqrt_sq_eq_abs, h]
    · refine cn_congr (cn_neg F hs) ?_; rw [← hDisc, Real.sqrt_sq_eq_abs, h, neg_neg]
  have e : a = (2 * c2 * a + c1 - c1) / (2 * c2) :=
    (eq_div_iff (mul_ne_zero two_ne_zero hc2)).2 (by ring)
  exact cn_congr (cn_div F (cn_sub F hy h1) (cn_mul F two h2)) e.symm

lemma cn_len (F : Frame S O U W) {X Y : Pt} (hX : Constructible S X) (hY : Constructible S Y) :
    CN S O U (dist X Y / dist U O) := by
  have hOU := F.ne
  have hL : 0 < dist U O := dist_pos.2 hOU.symm
  have hP' := C_trans hX hY F.1
  show Constructible S (P O U _)
  refine Constructible.lineCircle F.1 F.2.1 F.1 hP' hOU ?_ ?_
  · rw [mem_line_iff]; exact ⟨_, rfl⟩
  · have h1 : P O U (dist X Y / dist U O) - O = (dist X Y / dist U O) • (U - O) := by simp only [P]; abel
    have h2 : dist (O + (Y - X)) O = dist X Y := by
      rw [dist_eq_norm (O + (Y - X)) O, show O + (Y - X) - O = Y - X by abel, ← dist_eq_norm, dist_comm]
    rw [h2, dist_eq_norm (P O U _) O, h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ← dist_eq_norm U O]
    have := hL.ne'
    field_simp

lemma cn_coords (F : Frame S O U W) {H : Pt} {e θ : ℝ} (hH : Constructible S H)
    (he : H = O + e • (U - O) + θ • (W - O)) : CN S O U e ∧ CN S O U θ := by
  have hb1 := C_trans F.1 F.2.2.1 hH
  have hb2 := C_trans F.1 F.2.1 hH
  subst he
  constructor
  · show Constructible S (P O U e)
    refine C_inter hH hb1 F.1 F.2.1 ?_ ?_ ?_
    · have hdet : det2 (O + e • (U - O) + θ • (W - O) + (W - O) - (O + e • (U - O) + θ • (W - O))) (U - O) =
          - det2 (U - O) (W - O) := by r4u05a_cs; ring
      rw [hdet]; exact neg_ne_zero.2 F.2.2.2
    · r4u05a_cs; ring
    · r4u05a_cs; ring
  · have : CN S O W θ := by
      show Constructible S (P O W θ)
      refine C_inter hH hb2 F.1 F.2.2.1 ?_ ?_ ?_
      · have hdet : det2 (O + e • (U - O) + θ • (W - O) + (U - O) - (O + e • (U - O) + θ • (W - O))) (W - O) =
            det2 (U - O) (W - O) := by r4u05a_cs; ring
        rw [hdet]; exact F.2.2.2
      · r4u05a_cs; ring
      · r4u05a_cs; ring
    exact cn_swap F.swap this

end tk

/-! ### The figure in coordinates -/

lemma P_one (M X : Pt) : P M X 1 = X := by simp [P]

lemma dist_P (M X : Pt) (s t : ℝ) : dist (P M X s) (P M X t) = |s - t| * dist X M := by
  rw [dist_eq_norm, dist_eq_norm, show P M X s - P M X t = (s - t) • (X - M) by simp only [P]; module,
    norm_smul, Real.norm_eq_abs]

lemma dist_PX (M X : Pt) (s : ℝ) : dist (P M X s) X = |s - 1| * dist X M := by
  have := dist_P M X s 1; rwa [P_one] at this

lemma ratio_eq (M Γ Z : Pt) (a b : ℝ) :
    ratio M Γ Z a b = dist Z M / dist Γ M * (|b - 1| / |a - 1|) := by
  unfold ratio
  rw [dist_comm Z (P M Z b), dist_comm Γ (P M Γ a), dist_PX, dist_PX]; ring

lemma k_pos {M Γ Z : Pt} (hD : det2 (Γ - M) (Z - M) ≠ 0) : 0 < dist Z M / dist Γ M := by
  have h1 : Γ ≠ M := by intro h; apply hD; subst h; simp [det2]
  have h2 : Z ≠ M := by intro h; apply hD; subst h; simp [det2]
  exact div_pos (dist_pos.2 h2) (dist_pos.2 h1)

lemma cut_rel {M Γ Z H : Pt} {e θ a b : ℝ} (hD : det2 (Γ - M) (Z - M) ≠ 0)
    (hH : H = M + e • (Γ - M) + θ • (Z - M)) (hne : P M Γ a ≠ P M Z b) :
    H ∈ line[ℝ, P M Γ a, P M Z b] ↔ a * b = a * θ + b * e := by
  rw [mem_line_det hne]
  have key : det2 (P M Z b - P M Γ a) (H - P M Γ a) = (a * b - a * θ - b * e) * det2 (Γ - M) (Z - M) := by
    subst hH; r4u05a_cs; ring
  rw [key, mul_eq_zero, or_iff_left hD]
  constructor <;> intro h <;> linarith

lemma ne_P {M Γ Z : Pt} {a b : ℝ} (hD : det2 (Γ - M) (Z - M) ≠ 0) (ha : a ≠ 0) : P M Γ a ≠ P M Z b := by
  intro h
  have h0 := congrArg (fun p : Pt => p 0) h
  have h1 := congrArg (fun p : Pt => p 1) h
  simp only [P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  have : a * det2 (Γ - M) (Z - M) = 0 := by
    simp only [det2, PiLp.sub_apply]; linear_combination (Z 1 - M 1) * h0 - (Z 0 - M 0) * h1
  rcases mul_eq_zero.1 this with h | h
  · exact ha h
  · exact hD h

lemma rel_of_cut {M Γ Z H : Pt} {e θ a b : ℝ} (hfr : AffineIndependent ℝ ![M, Γ, Z])
    (hH : H = M + e • (Γ - M) + θ • (Z - M)) (hc : Cut M Γ Z H a b) : a * b = a * θ + b * e :=
  (cut_rel (affInd_iff.1 hfr) hH hc.1).1 hc.2

lemma sol_of_root {k r e θ a : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hae : a ≠ e) (ha1 : a ≠ 1)
    (hq : r * (a - 1) * (a - e) - k * ((θ - 1) * a + e) = 0 ∨
      r * (a - 1) * (a - e) + k * ((θ - 1) * a + e) = 0) :
    a * (a * θ / (a - e)) = a * θ + a * θ / (a - e) * e ∧ k * (|a * θ / (a - e) - 1| / |a - 1|) = r := by
  have hae' : a - e ≠ 0 := sub_ne_zero.2 hae
  have ha1' : |a - 1| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 ha1)
  refine ⟨by r4u05a_fs, ?_⟩
  have hb : a * θ / (a - e) - 1 = ((θ - 1) * a + e) / (a - e) := by r4u05a_fs
  rw [← mul_div_assoc, div_eq_iff ha1', ← abs_of_nonneg hk, ← abs_of_nonneg hr, ← abs_mul, ← abs_mul, hb,
    ← mul_div_assoc]
  rcases hq with h | h
  · rw [(div_eq_iff hae').mpr
      (by linear_combination -h : k * ((θ - 1) * a + e) = r * (a - 1) * (a - e))]
  · rw [(div_eq_iff hae').mpr
      (by linear_combination h : k * ((θ - 1) * a + e) = -(r * (a - 1)) * (a - e)), abs_neg]

/-- Analysis: a line through `H` cutting off the given ratio is given in position. -/
lemma given {S : Set Pt} {M Γ Z H P₁ P₂ P₃ P₄ : Pt} {e θ a b : ℝ}
    (hfr : AffineIndependent ℝ ![M, Γ, Z]) (hH : H = M + e • (Γ - M) + θ • (Z - M))
    (he : e ≠ 0) (hθ : θ ≠ 0) (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄)
    (hS : ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S)
    (hrel : a * b = a * θ + b * e) (hr : ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄) :
    Constructible S (P M Γ a) ∧ Constructible S (P M Z b) := by
  have hD := affInd_iff.1 hfr
  have c : ∀ X, X ∈ ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) → Constructible S X :=
    fun X hX => Constructible.base (hS hX)
  have F : Frame S M Γ Z := ⟨c M (by simp), c Γ (by simp), c Z (by simp), hD⟩
  have hL : 0 < dist Γ M := dist_pos.2 F.ne.symm
  have hd12 : 0 < dist P₁ P₂ := dist_pos.2 h12
  have hd34 : 0 < dist P₃ P₄ := dist_pos.2 h34
  have hk0 := k_pos hD
  have hLne := hL.ne'
  have h34ne := hd34.ne'
  obtain ⟨r, hrd⟩ : ∃ r, r = dist P₁ P₂ / dist P₃ P₄ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = dist Z M / dist Γ M := ⟨_, rfl⟩
  rw [← hrd] at hr
  rw [← hkd] at hk0
  have hr0 : 0 < r := by rw [hrd]; exact div_pos hd12 hd34
  have cr : CN S M Γ r := cn_congr (cn_div F (cn_len F (c P₁ (by simp)) (c P₂ (by simp)))
    (cn_len F (c P₃ (by simp)) (c P₄ (by simp)))) (by rw [hrd]; r4u05a_fs)
  have ck : CN S M Γ k := by rw [hkd]; exact cn_len F (c Z (by simp)) (c M (by simp))
  obtain ⟨ce, cθ⟩ := cn_coords F (c H (by simp)) hH
  have one := cn_one F
  rw [ratio_eq, ← hkd] at hr
  have ha1 : a ≠ 1 := by
    intro h; rw [h, sub_self, abs_zero, div_zero, mul_zero] at hr; linarith
  have hae : a ≠ e := by
    intro h; rw [h] at hrel
    have : e * θ = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact he h'
    · exact hθ h'
  have ha1' : |a - 1| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 ha1)
  have habs : |k * (b - 1)| = |r * (a - 1)| := by
    rw [abs_mul, abs_mul, abs_of_pos hk0, abs_of_pos hr0, ← hr]; r4u05a_fs
  have ca : CN S M Γ a := by
    rcases abs_eq_abs.1 habs with h | h
    · have hq : r * a ^ 2 + (-(r * (1 + e)) - k * (θ - 1)) * a + (r * e - k * e) = 0 := by
        linear_combination (-(a - e)) * h + k * hrel
      exact cn_root F cr (cn_sub F (cn_neg F (cn_mul F cr (cn_add F one ce))) (cn_mul F ck (cn_sub F cθ one)))
        (cn_sub F (cn_mul F cr ce) (cn_mul F ck ce)) hr0.ne' hq
    · have hq : r * a ^ 2 + (-(r * (1 + e)) + k * (θ - 1)) * a + (r * e + k * e) = 0 := by
        linear_combination (a - e) * h - k * hrel
      exact cn_root F cr (cn_add F (cn_neg F (cn_mul F cr (cn_add F one ce))) (cn_mul F ck (cn_sub F cθ one)))
        (cn_add F (cn_mul F cr ce) (cn_mul F ck ce)) hr0.ne' hq
  have hb : b = a * θ / (a - e) := by
    rw [eq_div_iff (sub_ne_zero.2 hae)]; linear_combination hrel
  have cb : CN S M Γ b := cn_congr (cn_div F (cn_mul F ca cθ) (cn_sub F ca ce)) hb.symm
  exact ⟨ca, cn_swap F cb⟩

/-- Composition: a root of the quadratic of the problem gives a constructible line. -/
lemma finish {S : Set Pt} {M Γ Z H P₁ P₂ P₃ P₄ : Pt} {e θ a k r : ℝ}
    (hfr : AffineIndependent ℝ ![M, Γ, Z]) (hH : H = M + e • (Γ - M) + θ • (Z - M))
    (he : 0 < e) (hθ : 0 < θ) (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄)
    (hS : ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S)
    (hkd : k = dist Z M / dist Γ M) (hrd : r = dist P₁ P₂ / dist P₃ P₄)
    (ha0 : a ≠ 0) (hae : a ≠ e) (ha1 : a ≠ 1)
    (hq : r * (a - 1) * (a - e) - k * ((θ - 1) * a + e) = 0 ∨
      r * (a - 1) * (a - e) + k * ((θ - 1) * a + e) = 0) :
    Cut M Γ Z H a (a * θ / (a - e)) ∧ ratio M Γ Z a (a * θ / (a - e)) = r ∧
      Constructible S (P M Γ a) ∧ Constructible S (P M Z (a * θ / (a - e))) := by
  have hD := affInd_iff.1 hfr
  have hk : 0 ≤ k := by rw [hkd]; positivity
  have hr : 0 ≤ r := by rw [hrd]; positivity
  obtain ⟨hrel, hrat⟩ := sol_of_root hk hr hae ha1 hq
  have hne := ne_P (b := a * θ / (a - e)) hD ha0
  have hcut : Cut M Γ Z H a (a * θ / (a - e)) := ⟨hne, (cut_rel hD hH hne).2 hrel⟩
  have hra : ratio M Γ Z a (a * θ / (a - e)) = r := by rw [ratio_eq, ← hkd]; exact hrat
  exact ⟨hcut, hra, given hfr hH he.ne' hθ.ne' h12 h34 hS hrel (hra.trans hrd)⟩

lemma quad_roots {c2 c1 c0 x0 : ℝ} (h2 : 0 < c2) (h : c2 * x0 ^ 2 + c1 * x0 + c0 < 0) :
    ∃ a1 a2 : ℝ, a1 < x0 ∧ x0 < a2 ∧ c2 * a1 ^ 2 + c1 * a1 + c0 = 0 ∧ c2 * a2 ^ 2 + c1 * a2 + c0 = 0 ∧
      ∀ x, 0 < c2 * x ^ 2 + c1 * x + c0 → x < a1 ∨ a2 < x := by
  have hid : ∀ y, (2 * c2 * y + c1) ^ 2 - (c1 ^ 2 - 4 * c2 * c0) = 4 * (c2 * (c2 * y ^ 2 + c1 * y + c0)) := by
    intro y; ring
  have hlt : (2 * c2 * x0 + c1) ^ 2 < c1 ^ 2 - 4 * c2 * c0 := by
    have := hid x0; nlinarith [mul_neg_of_pos_of_neg h2 h]
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = c1 ^ 2 - 4 * c2 * c0 :=
    ⟨√(c1 ^ 2 - 4 * c2 * c0), Real.sqrt_nonneg _, Real.sq_sqrt (le_trans (sq_nonneg _) hlt.le)⟩
  have h2' : 0 < 2 * c2 := by linarith
  have hc2 := h2.ne'
  have hlt' : (2 * c2 * x0 + c1) ^ 2 < s ^ 2 := by rw [hs]; exact hlt
  have hab := abs_lt_of_sq_lt_sq' hlt' hs0
  have root : ∀ y, (2 * c2 * y + c1) ^ 2 = s ^ 2 → c2 * y ^ 2 + c1 * y + c0 = 0 := by
    intro y hy
    have := hid y
    rw [hy, hs, sub_self] at this
    have h4 : c2 * (c2 * y ^ 2 + c1 * y + c0) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left h2.ne'
  refine ⟨(-c1 - s) / (2 * c2), (-c1 + s) / (2 * c2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ h2']; linarith [hab.1]
  · rw [lt_div_iff₀ h2']; linarith [hab.2]
  · apply root; r4u05a_fs
  · apply root; r4u05a_fs
  · intro x hx
    have hgt : s ^ 2 < (2 * c2 * x + c1) ^ 2 := by have := hid x; nlinarith [mul_pos h2 hx]
    by_contra hcon
    push Not at hcon
    obtain ⟨hx1, hx2⟩ := hcon
    rw [div_le_iff₀ h2'] at hx1
    rw [le_div_iff₀ h2'] at hx2
    nlinarith [mul_nonneg (by linarith : 0 ≤ s - (2 * c2 * x + c1)) (by linarith : 0 ≤ s + (2 * c2 * x + c1))]

/-- Where the line `HZ` meets `MΓ`. -/
lemma t_of_line {M Γ Z H : Pt} {e θ t : ℝ} (hD : det2 (Γ - M) (Z - M) ≠ 0)
    (hH : H = M + e • (Γ - M) + θ • (Z - M)) (hN : P M Γ t ∈ line[ℝ, H, Z]) : (θ - 1) * t + e = 0 := by
  rw [mem_line_iff] at hN
  obtain ⟨s, hs⟩ := hN
  subst hH
  have h0 := congrArg (fun p : Pt => p 0) hs
  have h1 := congrArg (fun p : Pt => p 1) hs
  simp only [P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  simp only [det2, PiLp.sub_apply] at hD
  have hx : (t - e * (1 - s)) * ((Γ 0 - M 0) * (Z 1 - M 1) - (Γ 1 - M 1) * (Z 0 - M 0)) = 0 := by
    linear_combination (Z 1 - M 1) * h0 - (Z 0 - M 0) * h1
  have hy : (-(θ + s * (1 - θ))) * ((Γ 0 - M 0) * (Z 1 - M 1) - (Γ 1 - M 1) * (Z 0 - M 0)) = 0 := by
    linear_combination (Γ 0 - M 0) * h1 - (Γ 1 - M 1) * h0
  have hx' := (mul_eq_zero.1 hx).resolve_right hD
  have hy' := (mul_eq_zero.1 hy).resolve_right hD
  linear_combination (θ - 1) * hx' - e * hy'

/-- The mean proportional, in coordinates. -/
lemma mean_prop {M Γ : Pt} {e t a₀ : ℝ} (hΓ : Γ ≠ M) (ht : t < 0) (he : 0 < e)
    (hm : dist (P M Γ t) (P M Γ a₀) ^ 2 = dist (P M Γ t) Γ * dist (P M Γ t) (P M Γ e)) :
    (a₀ - t) ^ 2 = (1 - t) * (e - t) := by
  have hL : 0 < dist Γ M := dist_pos.2 hΓ
  rw [dist_P, dist_PX, dist_P, mul_pow, sq_abs, abs_of_neg (by linarith : t - 1 < 0),
    abs_of_neg (by linarith : t - e < 0)] at hm
  have : ((a₀ - t) ^ 2 - (1 - t) * (e - t)) * dist Γ M ^ 2 = 0 := by linear_combination hm
  have h2 := (mul_eq_zero.1 this).resolve_right (pow_pos hL 2).ne'
  linarith

lemma b_unique {a b b' e θ : ℝ} (hae : a ≠ e) (h : a * b = a * θ + b * e) (h' : a * b' = a * θ + b' * e) :
    b = b' := by
  have : (b - b') * (a - e) = 0 := by linear_combination h - h'
  have := (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hae)
  linarith

/-- The ratio cut off in case 2 of Locus 14 (`A` between `E` and `Γ`). -/
lemma ratio2 {M Γ Z : Pt} {e θ a b : ℝ} (he : 0 < e) (hθ : 1 < θ) (hea : e < a) (ha1 : a < 1)
    (hrel : a * b = a * θ + b * e) :
    ratio M Γ Z a b = dist Z M / dist Γ M * (((θ - 1) * a + e) / ((a - e) * (1 - a))) := by
  have hb1 : b - 1 = ((θ - 1) * a + e) / (a - e) := by
    rw [eq_div_iff (by linarith : a - e ≠ 0)]; linear_combination hrel
  have hX : 0 < (θ - 1) * a + e := by nlinarith
  rw [ratio_eq, hb1, abs_of_pos (div_pos hX (by linarith)), abs_of_neg (by linarith : a - 1 < 0), neg_sub,
    div_div]

/-- The ratio cut off by a line with `A` short of `E` and `(θ - 1) a + e < 0` (case 5 of Locus 14). -/
lemma ratio5 {M Γ Z : Pt} {e θ a b : ℝ} (hae : a < e) (he1 : e < 1) (hX : (θ - 1) * a + e < 0)
    (hrel : a * b = a * θ + b * e) :
    ratio M Γ Z a b = dist Z M / dist Γ M * (-((θ - 1) * a + e) / ((e - a) * (1 - a))) := by
  have hb1 : b - 1 = -((θ - 1) * a + e) / (e - a) := by
    rw [eq_div_iff (by linarith : e - a ≠ 0)]; linear_combination (-1 : ℝ) * hrel
  rw [ratio_eq, hb1, abs_of_pos (div_pos (by linarith) (by linarith)), abs_of_neg (by linarith : a - 1 < 0),
    neg_sub, div_div]

/-- Locus 14, case 5: a line meeting `ZΘ` has `A` beyond the point where `HZ` meets `MΓ`. -/
lemma mode5 {e θ a b : ℝ} (he : 0 < e) (hθ : 1 < θ) (hb1 : 1 < b) (hbθ : b < θ)
    (hrel : a * b = a * θ + b * e) : a < e ∧ (θ - 1) * a + e < 0 := by
  have h1 : (b - θ) * (a - e) = θ * e := by linear_combination hrel
  have h2 : (b - 1) * (a - e) = (θ - 1) * a + e := by linear_combination hrel
  have hae : a < e := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : 0 ≤ θ - b) (by linarith : 0 ≤ a - e),
      mul_pos (by linarith : (0:ℝ) < θ) he]
  refine ⟨hae, ?_⟩
  rw [← h2]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

section L14
variable {M Γ Z H : Pt} {e θ : ℝ}

/-- Case 1 of Locus 14: composition for every ratio. -/
lemma comp1 {S : Set Pt} {P₁ P₂ P₃ P₄ : Pt} (hL : Loc14 M Γ Z H e θ) (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄)
    (hS : ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S) :
    ∃ a b : ℝ, 1 < a ∧ Cut M Γ Z H a b ∧ ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (P M Γ a) ∧ Constructible S (P M Z b) := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hk := k_pos (affInd_iff.1 hfr)
  obtain ⟨r, hrd⟩ : ∃ r, r = dist P₁ P₂ / dist P₃ P₄ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = dist Z M / dist Γ M := ⟨_, rfl⟩
  rw [← hkd] at hk
  have hr : 0 < r := by rw [hrd]; exact div_pos (dist_pos.2 h12) (dist_pos.2 h34)
  obtain ⟨a1, a2, -, h2, -, q2, -⟩ := quad_roots (c2 := r) (c1 := -(r * (1 + e)) - k * (θ - 1))
    (c0 := r * e - k * e) (x0 := 1) hr (by nlinarith [mul_pos hk (by linarith : 0 < θ - 1 + e)])
  rw [← hrd]
  exact ⟨a2, _, h2, finish hfr hH he (by linarith) h12 h34 hS hkd hrd (by r4u05a_ne) (by r4u05a_ne)
    (by r4u05a_ne) (Or.inl (by linear_combination q2))⟩

/-- Case 3 of Locus 14: the ratio exceeds `ZM : MΓ`. -/
lemma d3 {a b : ℝ} (hL : Loc14 M Γ Z H e θ) (ha : 0 < a) (hae : a < e) (hc : Cut M Γ Z H a b) :
    dist Z M / dist Γ M < ratio M Γ Z a b := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hrel := rel_of_cut hfr hH hc
  have hk := k_pos (affInd_iff.1 hfr)
  have h0 : b * (a - e) = a * θ := by linear_combination hrel
  have hb : b < 0 := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg hcon (by linarith : 0 ≤ e - a), mul_pos ha (by linarith : 0 < θ)]
  rw [ratio_eq, abs_of_neg (by linarith : b - 1 < 0), abs_of_neg (by linarith : a - 1 < 0)]
  exact lt_mul_of_one_lt_right hk ((one_lt_div (by linarith)).2 (by linarith))

/-- Case 4 of Locus 14: the ratio is less than `ZM : MΓ`. -/
lemma d4 {a b : ℝ} (hL : Loc14 M Γ Z H e θ) (hb0 : 0 < b) (hb1 : b < 1) (hc : Cut M Γ Z H a b) :
    ratio M Γ Z a b < dist Z M / dist Γ M := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hrel := rel_of_cut hfr hH hc
  have hk := k_pos (affInd_iff.1 hfr)
  have h0 : b * (a - e) = a * θ := by linear_combination hrel
  have h1 : (b - θ) * (a - e) = θ * e := by linear_combination hrel
  have hae : a - e < 0 := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (by linarith : 0 ≤ θ - b) hcon, mul_pos (by linarith : (0:ℝ) < θ) he]
  have ha : a < 0 := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_neg_of_pos_of_neg hb0 hae, mul_nonneg hcon (by linarith : (0:ℝ) ≤ θ)]
  rw [ratio_eq, abs_of_neg (by linarith : b - 1 < 0), abs_of_neg (by linarith : a - 1 < 0)]
  exact mul_lt_of_lt_one_right hk ((div_lt_one (by linarith)).2 (by linarith))

/-- Case 3 of Locus 14: composition when the ratio exceeds `ZM : MΓ`. -/
lemma comp3 {S : Set Pt} {P₁ P₂ P₃ P₄ : Pt} (hL : Loc14 M Γ Z H e θ) (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄)
    (hS : ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S)
    (hgt : dist Z M / dist Γ M < dist P₁ P₂ / dist P₃ P₄) :
    ∃ a b : ℝ, 0 < a ∧ a < e ∧ Cut M Γ Z H a b ∧ ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (P M Γ a) ∧ Constructible S (P M Z b) := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hk := k_pos (affInd_iff.1 hfr)
  obtain ⟨r, hrd⟩ : ∃ r, r = dist P₁ P₂ / dist P₃ P₄ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = dist Z M / dist Γ M := ⟨_, rfl⟩
  rw [← hkd] at hk; rw [← hkd, ← hrd] at hgt
  have hr : 0 < r := by linarith
  obtain ⟨a1, a2, h1, h2, q1, -, hout⟩ := quad_roots (c2 := r) (c1 := -(r * (1 + e)) - k * (θ - 1))
    (c0 := r * e - k * e) (x0 := e) hr (by nlinarith [mul_pos (mul_pos hk (by linarith : (0:ℝ) < θ)) he])
  have ha1 : 0 < a1 := by
    rcases hout 0 (by nlinarith [mul_pos he (sub_pos.2 hgt)]) with h | h
    · exact h
    · linarith
  rw [← hrd]
  exact ⟨a1, _, ha1, h1, finish hfr hH he (by linarith) h12 h34 hS hkd hrd (by r4u05a_ne) (by r4u05a_ne)
    (by r4u05a_ne) (Or.inl (by linear_combination q1))⟩

/-- Case 4 of Locus 14: composition when the ratio is less than `ZM : MΓ`. -/
lemma comp4 {S : Set Pt} {P₁ P₂ P₃ P₄ : Pt} (hL : Loc14 M Γ Z H e θ) (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄)
    (hS : ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S)
    (hlt : dist P₁ P₂ / dist P₃ P₄ < dist Z M / dist Γ M) :
    ∃ a b : ℝ, 0 < b ∧ b < 1 ∧ Cut M Γ Z H a b ∧ ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (P M Γ a) ∧ Constructible S (P M Z b) := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  obtain ⟨r, hrd⟩ : ∃ r, r = dist P₁ P₂ / dist P₃ P₄ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = dist Z M / dist Γ M := ⟨_, rfl⟩
  rw [← hkd, ← hrd] at hlt
  have hr : 0 < r := by rw [hrd]; exact div_pos (dist_pos.2 h12) (dist_pos.2 h34)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (θ - 1) * t + e = 0 := ⟨-e / (θ - 1), by have : θ - 1 ≠ 0 := (by linarith); r4u05a_fs⟩
  have ht0 : t < 0 := by nlinarith
  obtain ⟨a1, a2, h1, h2, q1, -, hout⟩ := quad_roots (c2 := r) (c1 := -(r * (1 + e)) - k * (θ - 1))
    (c0 := r * e - k * e) (x0 := 0) hr (by nlinarith [mul_pos he (sub_pos.2 hlt)])
  have hqt : r * t ^ 2 + (-(r * (1 + e)) - k * (θ - 1)) * t + (r * e - k * e) = r * ((1 - t) * (e - t)) := by
    linear_combination (-k) * ht
  have hta : t < a1 := by
    rcases hout t (by rw [hqt]; exact mul_pos hr (mul_pos (by linarith) (by linarith))) with h | h
    · exact h
    · linarith
  have hX : 0 < (θ - 1) * a1 + e := by nlinarith [mul_pos (by linarith : (0:ℝ) < θ - 1) (sub_pos.2 hta)]
  have hae : a1 - e < 0 := by linarith
  have hb0 : 0 < a1 * θ / (a1 - e) := div_pos_of_neg_of_neg (by nlinarith) hae
  have hb1 : a1 * θ / (a1 - e) < 1 := by
    rw [div_lt_one_of_neg hae]; nlinarith
  rw [← hrd]
  exact ⟨a1, _, hb0, hb1, finish hfr hH he (by linarith) h12 h34 hS hkd hrd (by r4u05a_ne) (by r4u05a_ne)
    (by r4u05a_ne) (Or.inl (by linear_combination q1))⟩

/-- Case 2 of Locus 14: the least ratio. -/
lemma min2 {t a₀ b₀ : ℝ} (hL : Loc14 M Γ Z H e θ) (hN : P M Γ t ∈ line[ℝ, H, Z]) (h0 : e < a₀)
    (h1 : a₀ < 1)
    (hm : dist (P M Γ t) (P M Γ a₀) ^ 2 = dist (P M Γ t) Γ * dist (P M Γ t) (P M Γ e))
    (hc0 : Cut M Γ Z H a₀ b₀) :
    ∀ a b : ℝ, e < a → a < 1 → Cut M Γ Z H a b → a ≠ a₀ → ratio M Γ Z a₀ b₀ < ratio M Γ Z a b := by
  intro a b hea ha1 hc hne
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hD := affInd_iff.1 hfr
  have hk := k_pos hD
  have ht := t_of_line hD hH hN
  have ht0 : t < 0 := by nlinarith
  have hΓ : Γ ≠ M := by intro h; apply hD; subst h; simp [det2]
  have hmp := mean_prop hΓ ht0 he hm
  rw [ratio2 he hθ h0 h1 (rel_of_cut hfr hH hc0), ratio2 he hθ hea ha1 (rel_of_cut hfr hH hc)]
  refine mul_lt_mul_of_pos_left ?_ hk
  rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  have key : ((θ - 1) * a + e) * ((a₀ - e) * (1 - a₀)) - ((θ - 1) * a₀ + e) * ((a - e) * (1 - a)) =
      (θ - 1) * (a₀ - t) * (a - a₀) ^ 2 := by
    have he' : e = -((θ - 1) * t) := by linear_combination ht
    subst he'
    linear_combination (θ - 1) * (a - a₀) * hmp
  have hsq : 0 < (a - a₀) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < θ - 1) (by linarith : 0 < a₀ - t)) hsq]

/-- Case 2 of Locus 14: composition in two ways when the ratio exceeds the least. -/
lemma comp2 {t a₀ b₀ : ℝ} {S : Set Pt} {P₁ P₂ P₃ P₄ : Pt} (hL : Loc14 M Γ Z H e θ)
    (hN : P M Γ t ∈ line[ℝ, H, Z]) (h0 : e < a₀) (h1 : a₀ < 1) (hc0 : Cut M Γ Z H a₀ b₀)
    (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄) (hS : ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S)
    (hgt : ratio M Γ Z a₀ b₀ < dist P₁ P₂ / dist P₃ P₄) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, e < a₁ ∧ a₁ < a₀ ∧ a₀ < a₂ ∧ a₂ < 1 ∧ Cut M Γ Z H a₁ b₁ ∧ Cut M Γ Z H a₂ b₂ ∧
      ratio M Γ Z a₁ b₁ = dist P₁ P₂ / dist P₃ P₄ ∧ ratio M Γ Z a₂ b₂ = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (P M Γ a₁) ∧ Constructible S (P M Z b₁) ∧
      Constructible S (P M Γ a₂) ∧ Constructible S (P M Z b₂) := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hD := affInd_iff.1 hfr
  have hk := k_pos hD
  have ht := t_of_line hD hH hN
  obtain ⟨r, hrd⟩ : ∃ r, r = dist P₁ P₂ / dist P₃ P₄ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = dist Z M / dist Γ M := ⟨_, rfl⟩
  rw [ratio2 he hθ h0 h1 (rel_of_cut hfr hH hc0), ← hkd, ← hrd] at hgt
  rw [← hkd] at hk
  have hr : 0 < r := by rw [hrd]; exact div_pos (dist_pos.2 h12) (dist_pos.2 h34)
  have hD0 : 0 < (a₀ - e) * (1 - a₀) := mul_pos (by linarith) (by linarith)
  have hgt' : k * ((θ - 1) * a₀ + e) < r * ((a₀ - e) * (1 - a₀)) := by
    rw [← mul_div_assoc, div_lt_iff₀ hD0] at hgt; exact hgt
  obtain ⟨a1, a2, h1', h2', q1, q2, hout⟩ := quad_roots (c2 := r) (c1 := -(r * (1 + e)) + k * (θ - 1))
    (c0 := r * e + k * e) (x0 := a₀) hr (by nlinarith)
  have hea1 : e < a1 := by
    rcases hout e (by nlinarith [mul_pos (mul_pos hk (by linarith : (0:ℝ) < θ)) he]) with h | h
    · exact h
    · linarith
  have ha21 : a2 < 1 := by
    rcases hout 1 (by nlinarith [mul_pos hk (by linarith : 0 < θ - 1 + e)]) with h | h
    · linarith
    · exact h
  obtain ⟨c1a, c1b, c1c, c1d⟩ := finish hfr hH he (by linarith) h12 h34 hS hkd hrd (a := a1) (by r4u05a_ne)
    (by r4u05a_ne) (by r4u05a_ne) (Or.inr (by linear_combination q1))
  obtain ⟨c2a, c2b, c2c, c2d⟩ := finish hfr hH he (by linarith) h12 h34 hS hkd hrd (a := a2) (by r4u05a_ne)
    (by r4u05a_ne) (by r4u05a_ne) (Or.inr (by linear_combination q2))
  rw [← hrd]
  exact ⟨a1, _, a2, _, hea1, h1', h2', ha21, c1a, c2a, c1b, c2b, c1c, c1d, c2c, c2d⟩

/-- Case 5 of Locus 14: the greatest ratio. -/
lemma max5 {t a₀ b₀ : ℝ} (hL : Loc14 M Γ Z H e θ) (hN : P M Γ t ∈ line[ℝ, H, Z]) (h0 : a₀ < t)
    (hm : dist (P M Γ t) (P M Γ a₀) ^ 2 = dist (P M Γ t) Γ * dist (P M Γ t) (P M Γ e))
    (hc0 : Cut M Γ Z H a₀ b₀) :
    ∀ a b : ℝ, 1 < b → b < θ → Cut M Γ Z H a b → a ≠ a₀ → ratio M Γ Z a b < ratio M Γ Z a₀ b₀ := by
  intro a b hb1 hbθ hc hne
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hD := affInd_iff.1 hfr
  have hk := k_pos hD
  have ht := t_of_line hD hH hN
  have ht0 : t < 0 := by nlinarith
  have hΓ : Γ ≠ M := by intro h; apply hD; subst h; simp [det2]
  have hmp := mean_prop hΓ ht0 he hm
  obtain ⟨hae, hX⟩ := mode5 he hθ hb1 hbθ (rel_of_cut hfr hH hc)
  have hX0 : (θ - 1) * a₀ + e < 0 := by nlinarith [mul_pos (by linarith : (0:ℝ) < θ - 1) (sub_pos.2 h0)]
  have hat : a < t := by
    by_contra hc'; push Not at hc'
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ θ - 1) (sub_nonneg.2 hc')]
  rw [ratio5 (by linarith) he1 hX0 (rel_of_cut hfr hH hc0), ratio5 hae he1 hX (rel_of_cut hfr hH hc)]
  refine mul_lt_mul_of_pos_left ?_ hk
  rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  have key : -((θ - 1) * a₀ + e) * ((e - a) * (1 - a)) - -((θ - 1) * a + e) * ((e - a₀) * (1 - a₀)) =
      (θ - 1) * (t - a₀) * (a - a₀) ^ 2 := by
    have he' : e = -((θ - 1) * t) := by linear_combination ht
    subst he'
    linear_combination (θ - 1) * (a₀ - a) * hmp
  have hsq : 0 < (a - a₀) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))
  nlinarith [mul_pos (mul_pos (by linarith : (0:ℝ) < θ - 1) (by linarith : 0 < t - a₀)) hsq]

/-- Case 5 of Locus 14: composition in two ways when the ratio is less than the greatest. -/
lemma comp5 {t a₀ b₀ : ℝ} {S : Set Pt} {P₁ P₂ P₃ P₄ : Pt} (hL : Loc14 M Γ Z H e θ)
    (hN : P M Γ t ∈ line[ℝ, H, Z]) (h0 : a₀ < t) (hc0 : Cut M Γ Z H a₀ b₀)
    (h12 : P₁ ≠ P₂) (h34 : P₃ ≠ P₄) (hS : ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S)
    (hlt : dist P₁ P₂ / dist P₃ P₄ < ratio M Γ Z a₀ b₀) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < a₀ ∧ a₀ < a₂ ∧ 1 < b₁ ∧ b₁ < θ ∧ 1 < b₂ ∧ b₂ < θ ∧
      Cut M Γ Z H a₁ b₁ ∧ Cut M Γ Z H a₂ b₂ ∧
      ratio M Γ Z a₁ b₁ = dist P₁ P₂ / dist P₃ P₄ ∧ ratio M Γ Z a₂ b₂ = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (P M Γ a₁) ∧ Constructible S (P M Z b₁) ∧
      Constructible S (P M Γ a₂) ∧ Constructible S (P M Z b₂) := by
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  have hD := affInd_iff.1 hfr
  have hk := k_pos hD
  have ht := t_of_line hD hH hN
  have ht0 : t < 0 := by nlinarith
  have hX0 : (θ - 1) * a₀ + e < 0 := by nlinarith [mul_pos (by linarith : (0:ℝ) < θ - 1) (sub_pos.2 h0)]
  obtain ⟨r, hrd⟩ : ∃ r, r = dist P₁ P₂ / dist P₃ P₄ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = dist Z M / dist Γ M := ⟨_, rfl⟩
  rw [ratio5 (by linarith) he1 hX0 (rel_of_cut hfr hH hc0), ← hkd, ← hrd] at hlt
  rw [← hkd] at hk
  have hr : 0 < r := by rw [hrd]; exact div_pos (dist_pos.2 h12) (dist_pos.2 h34)
  have hD0 : 0 < (e - a₀) * (1 - a₀) := mul_pos (by linarith) (by linarith)
  have hlt' : r * ((e - a₀) * (1 - a₀)) < k * -((θ - 1) * a₀ + e) := by
    rw [← mul_div_assoc, lt_div_iff₀ hD0] at hlt; exact hlt
  obtain ⟨a1, a2, h1', h2', q1, q2, hout⟩ := quad_roots (c2 := r) (c1 := -(r * (1 + e)) + k * (θ - 1))
    (c0 := r * e + k * e) (x0 := a₀) hr (by nlinarith)
  have hqt : r * t ^ 2 + (-(r * (1 + e)) + k * (θ - 1)) * t + (r * e + k * e) = r * ((1 - t) * (e - t)) := by
    linear_combination k * ht
  have ha2t : a2 < t := by
    rcases hout t (by rw [hqt]; exact mul_pos hr (mul_pos (by linarith) (by linarith))) with h | h
    · linarith
    · exact h
  have hb : ∀ a, a < t → 1 < a * θ / (a - e) ∧ a * θ / (a - e) < θ := by
    intro a hat
    have hae : a - e < 0 := by linarith
    constructor
    · rw [lt_div_iff_of_neg hae]; nlinarith [mul_pos (by linarith : (0:ℝ) < θ - 1) (sub_pos.2 hat)]
    · rw [div_lt_iff_of_neg hae]; nlinarith [mul_pos (by linarith : (0:ℝ) < θ) he]
  obtain ⟨c1a, c1b, c1c, c1d⟩ := finish hfr hH he (by linarith) h12 h34 hS hkd hrd (a := a1) (by r4u05a_ne)
    (by r4u05a_ne) (by r4u05a_ne) (Or.inr (by linear_combination q1))
  obtain ⟨c2a, c2b, c2c, c2d⟩ := finish hfr hH he (by linarith) h12 h34 hS hkd hrd (a := a2) (by r4u05a_ne)
    (by r4u05a_ne) (by r4u05a_ne) (Or.inr (by linear_combination q2))
  rw [← hrd]
  exact ⟨a1, _, a2, _, h1', h2', (hb a1 (by linarith)).1, (hb a1 (by linarith)).2, (hb a2 ha2t).1,
    (hb a2 ha2t).2, c1a, c2a, c1b, c2b, c1c, c1d, c2c, c2d⟩

end L14

end Ha

/-! ### The records -/

/-- `apollonius-cutting-off-of-a-ratio-ii-13-5` (Book II, Locus 13, case 5). "Now let the line AB be drawn in the
fifth mode, cutting off the given ratio ZK to ΓB … the line AB is given in position in the same way as we solved the
fourth case. But the ratio to be composed must be less than ZM to MΓ … the composition is manifest from what has
gone before." Composition: for a given ratio less than `ZM : MΓ` there is a constructible line through `H` with `A`
on the far side of `M` cutting it off. -/
def c01 : Prop :=
  ∀ (S : Set Pt) (M Γ Z H P₁ P₂ P₃ P₄ : Pt) (e θ : ℝ), Ha.Loc13 M Γ Z H e θ → P₁ ≠ P₂ → P₃ ≠ P₄ →
    ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S → dist P₁ P₂ / dist P₃ P₄ < dist Z M / dist Γ M →
    ∃ a b : ℝ, a < 0 ∧ Ha.Cut M Γ Z H a b ∧ Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)

theorem c01_true : c01 := by
  intro S M Γ Z H P₁ P₂ P₃ P₄ e θ hL h12 h34 hS hlt
  obtain ⟨hfr, hH, he, he1, hθ, hθ1, -⟩ := hL
  obtain ⟨r, hrd⟩ : ∃ r, r = dist P₁ P₂ / dist P₃ P₄ := ⟨_, rfl⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = dist Z M / dist Γ M := ⟨_, rfl⟩
  rw [← hkd, ← hrd] at hlt
  have hr : 0 < r := by rw [hrd]; exact div_pos (dist_pos.2 h12) (dist_pos.2 h34)
  obtain ⟨a1, a2, h1, -, q1, -, -⟩ := Ha.quad_roots (c2 := r) (c1 := -(r * (1 + e)) - k * (θ - 1))
    (c0 := r * e - k * e) (x0 := 0) hr (by nlinarith [mul_pos he (sub_pos.2 hlt)])
  rw [← hrd]
  exact ⟨a1, _, h1, Ha.finish hfr hH he hθ h12 h34 hS hkd hrd (by r4u05a_ne) (by r4u05a_ne) (by r4u05a_ne)
    (Or.inl (by linear_combination q1))⟩

/-- `apollonius-cutting-off-of-a-ratio-ii-13-5d` (Book II, Locus 13, case 5). "But the ratio to be composed must be
less than ZM to MΓ, as is clear from what was shown in the case above." Every line through `H` with `A` on the far
side of `M` cuts off a ratio `ZB : ΓA` less than `ZM : MΓ`. -/
def c02 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ a b : ℝ), Ha.Loc13 M Γ Z H e θ → a < 0 → Ha.Cut M Γ Z H a b →
    Ha.ratio M Γ Z a b < dist Z M / dist Γ M

theorem c02_true : c02 := by
  intro M Γ Z H e θ a b hL ha hc
  obtain ⟨hfr, hH, he, he1, hθ, hθ1, -⟩ := hL
  have hrel := Ha.rel_of_cut hfr hH hc
  have hk := Ha.k_pos (affInd_iff.1 hfr)
  have h0 : b * (a - e) = a * θ := by linear_combination hrel
  have h1 : (b - θ) * (a - e) = θ * e := by linear_combination hrel
  have hb0 : 0 < b := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (by linarith : 0 ≤ -b) (by linarith : 0 ≤ e - a), mul_neg_of_neg_of_pos ha hθ]
  have hbθ : b < θ := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg (by linarith : 0 ≤ b - θ) (by linarith : 0 ≤ e - a),
      mul_pos hθ he]
  rw [Ha.ratio_eq, abs_of_neg (by linarith : b - 1 < 0), abs_of_neg (by linarith : a - 1 < 0)]
  exact mul_lt_of_lt_one_right hk ((div_lt_one (by linarith)).2 (by linarith))

/-- `apollonius-cutting-off-of-a-ratio-ii-14-1` (Book II, Locus 14, case 1). "Now let the two lines parallel to ΓM,
MZ fall so that one of them, HE, is short of the point Γ, the other, HΘ, beyond the point Z … Case I. Let AB be
drawn in the first case, cutting off the given ratio ZB to AΓ … this line AK is given in position by the first case
of Locus 7 of Book I, which has no limits. The problem will be composed thus … and it is manifest that the line ABK
solves the problem." For every given ratio there is a constructible line through `H` with `A` beyond `Γ`. -/
def c03 : Prop :=
  ∀ (S : Set Pt) (M Γ Z H P₁ P₂ P₃ P₄ : Pt) (e θ : ℝ), Ha.Loc14 M Γ Z H e θ → P₁ ≠ P₂ → P₃ ≠ P₄ →
    ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
    ∃ a b : ℝ, 1 < a ∧ Ha.Cut M Γ Z H a b ∧ Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)

theorem c03_true : c03 := fun _ _ _ _ _ _ _ _ _ _ _ hL h12 h34 hS => Ha.comp1 hL h12 h34 hS

/-- `apollonius-cutting-off-of-a-ratio-ii-14-2` (Book II, Locus 14, case 2). "Now let AB be drawn in the second
case, cutting off the given ratio ZB to AΓ. Let AB be produced to K; since the ratio ZB to ΘK is given, the ratio ΘK
to ΓA is also given, and so the line AHK is given in position, by the second case of Locus 7." A line through `H`
with `A` between `E` and `Γ` cutting off the given ratio is given in position: `A` and `B` are constructible. -/
def c04 : Prop :=
  ∀ (S : Set Pt) (M Γ Z H P₁ P₂ P₃ P₄ : Pt) (e θ a b : ℝ), Ha.Loc14 M Γ Z H e θ → P₁ ≠ P₂ → P₃ ≠ P₄ →
    ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S → e < a → a < 1 → Ha.Cut M Γ Z H a b →
    Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ → Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)

theorem c04_true : c04 := by
  intro S M Γ Z H P₁ P₂ P₃ P₄ e θ a b hL h12 h34 hS _ _ hc hr
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  exact Ha.given hfr hH he.ne' (by linarith : (0:ℝ) < θ).ne' h12 h34 hS (Ha.rel_of_cut hfr hH hc) hr

/-- `apollonius-cutting-off-of-a-ratio-ii-14-2min` (Book II, Locus 14, case 2). "It has a limit, determined thus.
Let ΘA be taken a mean proportional between ΘΓ, ΘE, and let HA be joined and produced to K. I say that the line AK
cuts off the ratio ΘK to AΓ less than the ratio cut off by any other line through H meeting the whole of ΓE. Hence
it is clear how the problem may be composed, and that the construction is made in two ways, on either side of AK,
by lines meeting ΓA, AE." With `Θ = P M Γ t` the point where `HZ` meets `MΓ` and `A₀` between `E` and `Γ` with
`ΘA₀² = ΘΓ · ΘE`: the line `HA₀` cuts off a smaller ratio `ZB : ΓA` than any other line through `H` meeting `EΓ`;
and a given ratio greater than it is cut off by two constructible lines, one on each side of `HA₀`. -/
def c05 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ t a₀ b₀ : ℝ), Ha.Loc14 M Γ Z H e θ → Ha.P M Γ t ∈ line[ℝ, H, Z] →
    e < a₀ → a₀ < 1 →
    dist (Ha.P M Γ t) (Ha.P M Γ a₀) ^ 2 = dist (Ha.P M Γ t) Γ * dist (Ha.P M Γ t) (Ha.P M Γ e) →
    Ha.Cut M Γ Z H a₀ b₀ →
    (∀ a b : ℝ, e < a → a < 1 → Ha.Cut M Γ Z H a b → a ≠ a₀ → Ha.ratio M Γ Z a₀ b₀ < Ha.ratio M Γ Z a b) ∧
    (∀ (S : Set Pt) (P₁ P₂ P₃ P₄ : Pt), P₁ ≠ P₂ → P₃ ≠ P₄ → ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
      Ha.ratio M Γ Z a₀ b₀ < dist P₁ P₂ / dist P₃ P₄ →
      ∃ a₁ b₁ a₂ b₂ : ℝ, e < a₁ ∧ a₁ < a₀ ∧ a₀ < a₂ ∧ a₂ < 1 ∧ Ha.Cut M Γ Z H a₁ b₁ ∧ Ha.Cut M Γ Z H a₂ b₂ ∧
        Ha.ratio M Γ Z a₁ b₁ = dist P₁ P₂ / dist P₃ P₄ ∧ Ha.ratio M Γ Z a₂ b₂ = dist P₁ P₂ / dist P₃ P₄ ∧
        Constructible S (Ha.P M Γ a₁) ∧ Constructible S (Ha.P M Z b₁) ∧
        Constructible S (Ha.P M Γ a₂) ∧ Constructible S (Ha.P M Z b₂))

theorem c05_true : c05 := fun _ _ _ _ _ _ _ _ _ hL hN h0 h1 hm hc0 =>
  ⟨Ha.min2 hL hN h0 h1 hm hc0, fun _ _ _ _ _ h12 h34 hS hgt => Ha.comp2 hL hN h0 h1 hc0 h12 h34 hS hgt⟩

/-- `apollonius-cutting-off-of-a-ratio-ii-14-3` (Book II, Locus 14, case 3). "Let the line HB be drawn in the third
case, cutting off the given ratio ZB to ΓA … the line HK is given in position by the third case of Locus 7 … The
problem will be composed thus. Let the given ratio N to O be greater than the ratio ZM to MΓ … the line HK cutting
off the ratio KΘ to ΓA equal to Ξ to O will necessarily meet the line EM … and so the line HK solves the problem."
For a given ratio greater than `ZM : MΓ` there is a constructible line through `H` with `A` between `M` and `E`
cutting it off. -/
def c06 : Prop :=
  ∀ (S : Set Pt) (M Γ Z H P₁ P₂ P₃ P₄ : Pt) (e θ : ℝ), Ha.Loc14 M Γ Z H e θ → P₁ ≠ P₂ → P₃ ≠ P₄ →
    ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S → dist Z M / dist Γ M < dist P₁ P₂ / dist P₃ P₄ →
    ∃ a b : ℝ, 0 < a ∧ a < e ∧ Ha.Cut M Γ Z H a b ∧ Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)

theorem c06_true : c06 := fun _ _ _ _ _ _ _ _ _ _ _ hL h12 h34 hS hgt => Ha.comp3 hL h12 h34 hS hgt

/-- `apollonius-cutting-off-of-a-ratio-ii-14-3d` (Book II, Locus 14, case 3). "And it is clear that the ratio to be
composed must be greater than the ratio ZM to MΓ." Every line through `H` with `A` between `M` and `E` cuts off a
ratio `ZB : ΓA` greater than `ZM : MΓ`. -/
def c07 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ a b : ℝ), Ha.Loc14 M Γ Z H e θ → 0 < a → a < e → Ha.Cut M Γ Z H a b →
    dist Z M / dist Γ M < Ha.ratio M Γ Z a b

theorem c07_true : c07 := fun _ _ _ _ _ _ _ _ hL ha hae hc => Ha.d3 hL ha hae hc

/-- `apollonius-cutting-off-of-a-ratio-ii-14-4` (Book II, Locus 14, case 4). "Now let HB be drawn in the fourth
mode, cutting off the given ratio AZ to ΕΓ [ZB to ΓA], and let it be produced to K … the line HK is given in
position by the solution of the preceding case. The ratio to be composed must be less than ZM to MΓ. The problem
will be composed thus: … let the given ratio N to O be less than ZM to MΓ. Join HM as in the case next before."
For a given ratio less than `ZM : MΓ` there is a constructible line through `H` with `B` between `M` and `Z`
cutting it off. -/
def c08 : Prop :=
  ∀ (S : Set Pt) (M Γ Z H P₁ P₂ P₃ P₄ : Pt) (e θ : ℝ), Ha.Loc14 M Γ Z H e θ → P₁ ≠ P₂ → P₃ ≠ P₄ →
    ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S → dist P₁ P₂ / dist P₃ P₄ < dist Z M / dist Γ M →
    ∃ a b : ℝ, 0 < b ∧ b < 1 ∧ Ha.Cut M Γ Z H a b ∧ Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
      Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)

theorem c08_true : c08 := fun _ _ _ _ _ _ _ _ _ _ _ hL h12 h34 hS hlt => Ha.comp4 hL h12 h34 hS hlt

/-- `apollonius-cutting-off-of-a-ratio-ii-14-4d` (Book II, Locus 14, case 4). "But the ratio to be composed must be
less than the ratio ZM to MΓ." Every line through `H` with `B` between `M` and `Z` cuts off a ratio `ZB : ΓA` less
than `ZM : MΓ`. -/
def c09 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ a b : ℝ), Ha.Loc14 M Γ Z H e θ → 0 < b → b < 1 → Ha.Cut M Γ Z H a b →
    Ha.ratio M Γ Z a b < dist Z M / dist Γ M

theorem c09_true : c09 := fun _ _ _ _ _ _ _ _ hL hb0 hb1 hc => Ha.d4 hL hb0 hb1 hc

/-- `apollonius-cutting-off-of-a-ratio-ii-14-5` (Book II, Locus 14, case 5). "Finally let HB be drawn in the fifth
case, cutting off the given ratio AZ to BΓ. Since the ratio ZA to BΓ is given, and also the ratio ZA to ΘK, the ratio
ΘK to BΓ is given too; whence the line HB is given in position, by the fourth case of Locus 7, which is determinate."
A line through `H` with `B` between `Z` and `Θ` cutting off the given ratio is given in position: `A` and `B` are
constructible. -/
def c10 : Prop :=
  ∀ (S : Set Pt) (M Γ Z H P₁ P₂ P₃ P₄ : Pt) (e θ a b : ℝ), Ha.Loc14 M Γ Z H e θ → P₁ ≠ P₂ → P₃ ≠ P₄ →
    ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S → 1 < b → b < θ → Ha.Cut M Γ Z H a b →
    Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ → Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)

theorem c10_true : c10 := by
  intro S M Γ Z H P₁ P₂ P₃ P₄ e θ a b hL h12 h34 hS _ _ hc hr
  obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
  exact Ha.given hfr hH he.ne' (by linarith : (0:ℝ) < θ).ne' h12 h34 hS (Ha.rel_of_cut hfr hH hc) hr

/-- `apollonius-cutting-off-of-a-ratio-ii-14-5max` (Book II, Locus 14, case 5). "It is limited thus. The same being
drawn, let ΘB be taken a mean proportional between ΘΓ, ΘE, and let HB be joined. This line HB will cut off the ratio
ΘK to BΓ greater than any ratio cut off by lines drawn through H and meeting the whole line BΘ; and so … the same
line cuts off the ratio ZA to BΓ greater than any other line drawn through H and meeting ZΘ. If the problem is to
be composed, it is manifest that it can be done in two ways, on either side of the line HB." With `Θ = P M Γ t` the
point where `HZ` meets `MΓ` and `A₀` beyond `Θ` (on the far side from `E`) with `ΘA₀² = ΘΓ · ΘE`: the line `HA₀`
cuts off a greater ratio `ZB : ΓA` than any other line through `H` meeting `ZΘ`; a given ratio less than it is cut
off by two constructible lines meeting `ZΘ`, one on each side of `HA₀`. -/
def c11 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ t a₀ b₀ : ℝ), Ha.Loc14 M Γ Z H e θ → Ha.P M Γ t ∈ line[ℝ, H, Z] → a₀ < t →
    dist (Ha.P M Γ t) (Ha.P M Γ a₀) ^ 2 = dist (Ha.P M Γ t) Γ * dist (Ha.P M Γ t) (Ha.P M Γ e) →
    Ha.Cut M Γ Z H a₀ b₀ →
    (∀ a b : ℝ, 1 < b → b < θ → Ha.Cut M Γ Z H a b → a ≠ a₀ → Ha.ratio M Γ Z a b < Ha.ratio M Γ Z a₀ b₀) ∧
    (∀ (S : Set Pt) (P₁ P₂ P₃ P₄ : Pt), P₁ ≠ P₂ → P₃ ≠ P₄ → ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
      dist P₁ P₂ / dist P₃ P₄ < Ha.ratio M Γ Z a₀ b₀ →
      ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < a₀ ∧ a₀ < a₂ ∧ 1 < b₁ ∧ b₁ < θ ∧ 1 < b₂ ∧ b₂ < θ ∧
        Ha.Cut M Γ Z H a₁ b₁ ∧ Ha.Cut M Γ Z H a₂ b₂ ∧
        Ha.ratio M Γ Z a₁ b₁ = dist P₁ P₂ / dist P₃ P₄ ∧ Ha.ratio M Γ Z a₂ b₂ = dist P₁ P₂ / dist P₃ P₄ ∧
        Constructible S (Ha.P M Γ a₁) ∧ Constructible S (Ha.P M Z b₁) ∧
        Constructible S (Ha.P M Γ a₂) ∧ Constructible S (Ha.P M Z b₂))

theorem c11_true : c11 := fun _ _ _ _ _ _ _ _ _ hL hN h0 hm hc0 =>
  ⟨Ha.max5 hL hN h0 hm hc0, fun _ _ _ _ _ h12 h34 hS hlt => Ha.comp5 hL hN h0 hc0 h12 h34 hS hlt⟩

/-- `apollonius-cutting-off-of-a-ratio-ii-rec-12` (Book II, recapitulation, cases 1–2). "Let the two parallels
HM, HΛ meet the two lines AB, AΓ given in position outside the given points E and Z; the lines through H can be
disposed in five cases. Let the lines ΘK cut off, in the first and second forms, ratios KZ to EΘ equal to given
ratios … the solution is manifest. The first case is without limits, but not the second. The second case is
determined by taking NΘ a mean proportional between NM, NE and joining HΘ … the ratio KZ to EΘ in the lines AB, EM
is the least. … If the given ratio is equal to KZ to EΘ, the line HΠ alone solves the problem; if it is less, the
problem is impossible; if greater, it can be constructed in two ways." In the frame of Locus 14: (case 1) every
given ratio is cut off by a constructible line with `A` beyond `Γ`; (case 2) with `A₀` as in c05, `HA₀` cuts off the
least ratio among lines meeting `EΓ`; a line meeting `EΓ` that cuts off that least ratio is `HA₀` itself; no such line
cuts off a smaller ratio; a greater ratio is cut off by two constructible lines, one on each side of `HA₀`. -/
def c12 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ t a₀ b₀ : ℝ), Ha.Loc14 M Γ Z H e θ → Ha.P M Γ t ∈ line[ℝ, H, Z] →
    e < a₀ → a₀ < 1 →
    dist (Ha.P M Γ t) (Ha.P M Γ a₀) ^ 2 = dist (Ha.P M Γ t) Γ * dist (Ha.P M Γ t) (Ha.P M Γ e) →
    Ha.Cut M Γ Z H a₀ b₀ →
    (∀ (S : Set Pt) (P₁ P₂ P₃ P₄ : Pt), P₁ ≠ P₂ → P₃ ≠ P₄ → ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
      ∃ a b : ℝ, 1 < a ∧ Ha.Cut M Γ Z H a b ∧ Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
        Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)) ∧
    (∀ a b : ℝ, e < a → a < 1 → Ha.Cut M Γ Z H a b → a ≠ a₀ → Ha.ratio M Γ Z a₀ b₀ < Ha.ratio M Γ Z a b) ∧
    (∀ a b : ℝ, e < a → a < 1 → Ha.Cut M Γ Z H a b → Ha.ratio M Γ Z a b = Ha.ratio M Γ Z a₀ b₀ → a = a₀) ∧
    (∀ ρ : ℝ, ρ < Ha.ratio M Γ Z a₀ b₀ → ∀ a b : ℝ, e < a → a < 1 → Ha.Cut M Γ Z H a b →
      Ha.ratio M Γ Z a b ≠ ρ) ∧
    (∀ (S : Set Pt) (P₁ P₂ P₃ P₄ : Pt), P₁ ≠ P₂ → P₃ ≠ P₄ → ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
      Ha.ratio M Γ Z a₀ b₀ < dist P₁ P₂ / dist P₃ P₄ →
      ∃ a₁ b₁ a₂ b₂ : ℝ, e < a₁ ∧ a₁ < a₀ ∧ a₀ < a₂ ∧ a₂ < 1 ∧ Ha.Cut M Γ Z H a₁ b₁ ∧ Ha.Cut M Γ Z H a₂ b₂ ∧
        Ha.ratio M Γ Z a₁ b₁ = dist P₁ P₂ / dist P₃ P₄ ∧ Ha.ratio M Γ Z a₂ b₂ = dist P₁ P₂ / dist P₃ P₄ ∧
        Constructible S (Ha.P M Γ a₁) ∧ Constructible S (Ha.P M Z b₁) ∧
        Constructible S (Ha.P M Γ a₂) ∧ Constructible S (Ha.P M Z b₂))

theorem c12_true : c12 := by
  intro M Γ Z H e θ t a₀ b₀ hL hN h0 h1 hm hc0
  have hmin := Ha.min2 hL hN h0 h1 hm hc0
  refine ⟨fun _ _ _ _ _ h12 h34 hS => Ha.comp1 hL h12 h34 hS, hmin, ?_, ?_,
    fun _ _ _ _ _ h12 h34 hS hgt => Ha.comp2 hL hN h0 h1 hc0 h12 h34 hS hgt⟩
  · intro a b hea ha1 hc heq
    by_contra hne
    exact absurd heq (hmin a b hea ha1 hc hne).ne'
  · intro ρ hρ a b hea ha1 hc heq
    obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
    by_cases hne : a = a₀
    · subst hne
      have := Ha.b_unique (by r4u05a_ne) (Ha.rel_of_cut hfr hH hc) (Ha.rel_of_cut hfr hH hc0)
      subst this; linarith
    · linarith [hmin a b hea ha1 hc hne]

/-- `apollonius-cutting-off-of-a-ratio-ii-rec-34` (Book II, recapitulation, cases 3–4). "Now let the line HΘK cut
off, in the third and fourth cases, ratios KZ to EΘ equal to given ratios … It is manifest that in the third case
the ratio KZ to ZΣ is greater than ΘE to EΣ, and in the fourth less … so the given ratio must be greater in the third
case, less in the fourth, than the ratio ZΣ to ΣE. The problem will be composed thus …" In the frame of Locus 14:
every line with `A` between `M` and `E` cuts off a ratio greater than `ZM : MΓ`, every line with `B` between `M` and
`Z` one less; a given ratio greater (less) than `ZM : MΓ` is cut off by a constructible line of the third (fourth)
case. -/
def c13 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ : ℝ), Ha.Loc14 M Γ Z H e θ →
    (∀ a b : ℝ, 0 < a → a < e → Ha.Cut M Γ Z H a b → dist Z M / dist Γ M < Ha.ratio M Γ Z a b) ∧
    (∀ a b : ℝ, 0 < b → b < 1 → Ha.Cut M Γ Z H a b → Ha.ratio M Γ Z a b < dist Z M / dist Γ M) ∧
    (∀ (S : Set Pt) (P₁ P₂ P₃ P₄ : Pt), P₁ ≠ P₂ → P₃ ≠ P₄ → ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
      dist Z M / dist Γ M < dist P₁ P₂ / dist P₃ P₄ →
      ∃ a b : ℝ, 0 < a ∧ a < e ∧ Ha.Cut M Γ Z H a b ∧ Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
        Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b)) ∧
    (∀ (S : Set Pt) (P₁ P₂ P₃ P₄ : Pt), P₁ ≠ P₂ → P₃ ≠ P₄ → ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
      dist P₁ P₂ / dist P₃ P₄ < dist Z M / dist Γ M →
      ∃ a b : ℝ, 0 < b ∧ b < 1 ∧ Ha.Cut M Γ Z H a b ∧ Ha.ratio M Γ Z a b = dist P₁ P₂ / dist P₃ P₄ ∧
        Constructible S (Ha.P M Γ a) ∧ Constructible S (Ha.P M Z b))

theorem c13_true : c13 := fun _ _ _ _ _ _ hL =>
  ⟨fun _ _ ha hae hc => Ha.d3 hL ha hae hc, fun _ _ hb0 hb1 hc => Ha.d4 hL hb0 hb1 hc,
    fun _ _ _ _ _ h12 h34 hS hgt => Ha.comp3 hL h12 h34 hS hgt,
    fun _ _ _ _ _ h12 h34 hS hlt => Ha.comp4 hL h12 h34 hS hlt⟩

/-- `apollonius-cutting-off-of-a-ratio-ii-rec-5` (Book II, recapitulation, case 5). "Let the line HKΘ cut off, in the
fifth mode, the ratio KZ to EΘ equal to a given ratio … It is determined by making NΘ a mean proportional between
MN, NE and joining the line HΘ, which cuts off … the greatest ratio … If the given ratio is equal to KZ to EΘ, the
line HΘ alone will solve the problem; if greater, the problem is impossible; if less, it will be composed in two
ways." In the frame of Locus 14, with `A₀` as in c11: `HA₀` cuts off the greatest ratio among lines meeting `ZΘ`; a
line meeting `ZΘ` that cuts off that greatest ratio is `HA₀` itself; no such line cuts off a greater ratio; a less
ratio is cut off by two constructible lines meeting `ZΘ`, one on each side of `HA₀`. -/
def c14 : Prop :=
  ∀ (M Γ Z H : Pt) (e θ t a₀ b₀ : ℝ), Ha.Loc14 M Γ Z H e θ → Ha.P M Γ t ∈ line[ℝ, H, Z] → a₀ < t →
    dist (Ha.P M Γ t) (Ha.P M Γ a₀) ^ 2 = dist (Ha.P M Γ t) Γ * dist (Ha.P M Γ t) (Ha.P M Γ e) →
    Ha.Cut M Γ Z H a₀ b₀ →
    (∀ a b : ℝ, 1 < b → b < θ → Ha.Cut M Γ Z H a b → a ≠ a₀ → Ha.ratio M Γ Z a b < Ha.ratio M Γ Z a₀ b₀) ∧
    (∀ a b : ℝ, 1 < b → b < θ → Ha.Cut M Γ Z H a b → Ha.ratio M Γ Z a b = Ha.ratio M Γ Z a₀ b₀ → a = a₀) ∧
    (∀ ρ : ℝ, Ha.ratio M Γ Z a₀ b₀ < ρ → ∀ a b : ℝ, 1 < b → b < θ → Ha.Cut M Γ Z H a b →
      Ha.ratio M Γ Z a b ≠ ρ) ∧
    (∀ (S : Set Pt) (P₁ P₂ P₃ P₄ : Pt), P₁ ≠ P₂ → P₃ ≠ P₄ → ({M, Γ, Z, H, P₁, P₂, P₃, P₄} : Set Pt) ⊆ S →
      dist P₁ P₂ / dist P₃ P₄ < Ha.ratio M Γ Z a₀ b₀ →
      ∃ a₁ b₁ a₂ b₂ : ℝ, a₁ < a₀ ∧ a₀ < a₂ ∧ 1 < b₁ ∧ b₁ < θ ∧ 1 < b₂ ∧ b₂ < θ ∧
        Ha.Cut M Γ Z H a₁ b₁ ∧ Ha.Cut M Γ Z H a₂ b₂ ∧
        Ha.ratio M Γ Z a₁ b₁ = dist P₁ P₂ / dist P₃ P₄ ∧ Ha.ratio M Γ Z a₂ b₂ = dist P₁ P₂ / dist P₃ P₄ ∧
        Constructible S (Ha.P M Γ a₁) ∧ Constructible S (Ha.P M Z b₁) ∧
        Constructible S (Ha.P M Γ a₂) ∧ Constructible S (Ha.P M Z b₂))

theorem c14_true : c14 := by
  intro M Γ Z H e θ t a₀ b₀ hL hN h0 hm hc0
  have hmax := Ha.max5 hL hN h0 hm hc0
  refine ⟨hmax, ?_, ?_, fun _ _ _ _ _ h12 h34 hS hlt => Ha.comp5 hL hN h0 hc0 h12 h34 hS hlt⟩
  · intro a b hb1 hbθ hc heq
    by_contra hne
    exact absurd heq (hmax a b hb1 hbθ hc hne).ne
  · intro ρ hρ a b hb1 hbθ hc heq
    obtain ⟨hfr, hH, he, he1, hθ⟩ := hL
    have ht := Ha.t_of_line (affInd_iff.1 hfr) hH hN
    have ht0 : t < 0 := by nlinarith
    by_cases hne : a = a₀
    · subst hne
      have := Ha.b_unique (by r4u05a_ne) (Ha.rel_of_cut hfr hH hc) (Ha.rel_of_cut hfr hH hc0)
      subst this; linarith
    · linarith [hmax a b hb1 hbθ hc hne]

/-- `ars-eudoxi-papyrus-sun-lags` (col. XVII.7–25). "The sun falls behind the revolution of the fixed stars in the
cosmos … Proof: let the circle of the zodiac be thought of as divided into 365 parts. If each day and night the sun
falls behind the revolution of the cosmos by the same part, in the year it will spend a time beyond it of one day
and night." The arithmetic: 365 days each losing one 365th part of the circle lose the whole circle (one revolution,
a day and night). -/
def c25 : Prop := ∀ c : ℝ, 0 < c → (365 : ℝ) * (c / 365) = c

theorem c25_true : c25 := fun c _ => by ring

end OldestOpen.Listed.r4u05
