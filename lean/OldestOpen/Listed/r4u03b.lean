import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI
import OldestOpen.Listed.r4u03a

/-!
# r4u03, half b: Apollonius, *Cutting off of a Ratio* (Halley 1706), Book II, Loci 4–7

Conventions (not fixed by the rules):
* The plane is `Pt`. The two given lines `AB`, `ΔE` meet at `M`; `b`, `e` are unit vectors along the rays `MB`,
  `ME`, linearly independent (`Hb.fr b e`). A point of `AB` is `M + n • b` (`n > 0` towards `B`, `n < 0`
  towards `A`); a point of `ΔE` is `M + p • e` (`p > 0` towards `E`, `p < 0` towards `Δ`). Every configuration
  of two meeting lines arises so.
* Loci 4–6: the given point `Γ = M + (-g) • b` (`g > 0`) is on `MA`, the given point `Z = M + z • e` (`z > 0`)
  on `ME`, the given point `H = M + s • b + t • e` (`s, t > 0`) is in the angle `EMB`, and the parallel through
  `H` to `AB` meets `ME` beyond `Z` (`z < t`). The line `HZ` meets `AB` at `Θ = M + θ • b`: beyond `Γ`
  (Locus 4: `θ < -g`), between `Γ` and `M` (Locus 5: `-g < θ`), or at `Γ` itself (Locus 6).
  `Σ = M + s • b` is where the parallel through `H` to `ΔE` meets `AB`; `K = M + t • e`.
* A line through `H` is given by the points `N = M + n • b`, `P = M + p • e` where it meets `AB`, `ΔE` (`H`, `N`,
  `P` collinear); the line `HM` is `N = P = M`. `Hb.solG … reg n r` says: the line through `H` and `N` meets the
  lines in a position allowed by `reg n p` and cuts off `ΓN : ZP = r`; `Hb.solZ` the same with `ZP : ΓN = r`.
* The figures are not in the text, so the cases are identified by the segments each analysis uses:
  Locus 4: 1 `ΓB, ZE`; 2 `MB, MΔ`; 3 `ΓM, ZM` (`Hb.rMM`); 4 `ΓA, ZM` (`Hb.rAM`); 5 `ΓA, ZE` (`Hb.rAE`).
  Locus 5: 1 `ΓB, ZE` (`Hb.rBE`); 2 `ΓA, ZE`; 3 `ΓM, ZM`; 4 `MB, MΔ` (`Hb.rBD`); 5 `ΓM, ZE` (`Hb.rME`).
  Locus 6: 1 `ΓA, ZE`; 2 `ΓM, ZM`; 3 `MB, MΔ`; 4 `ΓB, ZE`. The line `HM` belongs to the cases that end at `M`.
* Locus 7: `Γ = M + s • b`, `Z = M + t • e` are where the parallels through `H = M + s • b + t • e` to `ΔE` and
  `AB` meet `AB` and `ΔE`. Case 1: `N` beyond `Γ`, `P` beyond `Z`; Case 2: `N` between `Γ` and `M`, `P` (the
  text's `K`) on `MΔ`.
* "The line is given in position" in the analysis of a case: for each ratio the case's lines cutting it off are
  determined (at most one; at most two in Locus 4, Case 5, whose reduced problem has two solutions). "No limits":
  every ratio is cut off by exactly one line of the case.
-/

namespace OldestOpen.Listed.r4u03

open OldestOpen.Euclid
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2 affInd_iff)

namespace Hb

/-- The frame: unit vectors along `MB`, `ME`, not parallel. -/
def fr (b e : Pt) : Prop := ‖b‖ = 1 ∧ ‖e‖ = 1 ∧ det2 b e ≠ 0

/-- `N` on `ΓM` (or at `M`), `P` on `ZM` (or at `M`). -/
abbrev rMM (g z n p : ℝ) : Prop := -g < n ∧ n ≤ 0 ∧ 0 ≤ p ∧ p < z
/-- `N` on `ΓA` beyond `Γ`, `P` on `ZE` beyond `Z`. -/
abbrev rAE (g z n p : ℝ) : Prop := n < -g ∧ z < p
/-- `N` on `ΓA` beyond `Γ`, `P` on `ZM`. -/
abbrev rAM (g z n p : ℝ) : Prop := n < -g ∧ 0 ≤ p ∧ p < z
/-- `N` on `MB`, `P` on `MΔ` (both may be `M`). -/
abbrev rBD (n p : ℝ) : Prop := 0 ≤ n ∧ p ≤ 0
/-- `N` on `MB` (on `ΓB` beyond `M`), `P` on `ZE` beyond `Z`. -/
abbrev rBE (z n p : ℝ) : Prop := 0 < n ∧ z < p
/-- `N` on `ΓM`, `P` on `ZE` beyond `Z`. -/
abbrev rME (g z n p : ℝ) : Prop := -g < n ∧ n ≤ 0 ∧ z < p

/-- The line through `H` and `N = M + n • b` meets `ΔE` at `P` with `reg n p` and cuts off `ΓN : ZP = r`. -/
def solG (M b e : Pt) (g z s t : ℝ) (reg : ℝ → ℝ → Prop) (n r : ℝ) : Prop :=
  ∃ p : ℝ, reg n p ∧ Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} ∧
    dist (M + (-g) • b) (M + n • b) / dist (M + z • e) (M + p • e) = r

/-- The same, cutting off `ZP : ΓN = r`. -/
def solZ (M b e : Pt) (g z s t : ℝ) (reg : ℝ → ℝ → Prop) (n r : ℝ) : Prop :=
  ∃ p : ℝ, reg n p ∧ Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} ∧
    dist (M + z • e) (M + p • e) / dist (M + (-g) • b) (M + n • b) = r

/-- The mean proportional between `ΘΣ` and `ΘΓ`. -/
noncomputable def mp (M b : Pt) (g s θ : ℝ) : ℝ :=
  Real.sqrt (dist (M + θ • b) (M + s • b) * dist (M + θ • b) (M + (-g) • b))

lemma col_iff {M b e : Pt} (hD : det2 b e ≠ 0) (s t n p : ℝ) :
    Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} ↔ n * p = n * t + s * p := by
  have key : det2 ((M + n • b) - (M + s • b + t • e)) ((M + p • e) - (M + s • b + t • e)) =
      (n * p - n * t - s * p) * det2 b e := by
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [← not_iff_not, ← affineIndependent_iff_not_collinear_set, affInd_iff, key]
  constructor
  · intro h h'; apply h; rw [show n * p - n * t - s * p = 0 by linarith]; ring
  · intro h h'
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact h (by linarith)
    · exact hD h1

lemma dl {M v : Pt} (hv : ‖v‖ = 1) (x y : ℝ) : dist (M + x • v) (M + y • v) = |x - y| := by
  rw [dist_eq_norm, show M + x • v - (M + y • v) = (x - y) • v by module, norm_smul, hv, mul_one,
    Real.norm_eq_abs]

lemma dM1 {M v : Pt} (hv : ‖v‖ = 1) (x : ℝ) : dist (M + x • v) M = |x| := by
  rw [dist_eq_norm, show M + x • v - M = x • v by abel, norm_smul, hv, mul_one, Real.norm_eq_abs]

lemma dM2 {M v : Pt} (hv : ‖v‖ = 1) (x : ℝ) : dist M (M + x • v) = |x| := by
  rw [dist_comm, dM1 hv]

lemma pre {M b e : Pt} {z s t θ : ℝ} (hfr : fr b e) (hs : 0 < s) (hz : 0 < z) (hzt : z < t)
    (hΘ : Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e}) :
    θ * z = θ * t + s * z ∧ θ < 0 := by
  rw [col_iff hfr.2.2] at hΘ
  refine ⟨hΘ, ?_⟩
  nlinarith [mul_pos hs hz]

lemma dkey {M b e : Pt} {g z s t θ n p : ℝ} (hb : ‖b‖ = 1) (he : ‖e‖ = 1) (hzt : z < t)
    (hθ : θ * z = θ * t + s * z) (hns : n - s ≠ 0) (hp : p * (n - s) = n * t) :
    dist (M + (-g) • b) (M + n • b) / dist (M + z • e) (M + p • e) =
      |n + g| * |n - s| / ((t - z) * |n - θ|) := by
  have hz : z - p = -((t - z) * (n - θ)) / (n - s) := by
    rw [eq_div_iff hns]; linear_combination -1 * hp + hθ
  rw [dl hb, dl he, hz, abs_div, abs_neg, abs_mul, abs_of_pos (sub_pos.2 hzt),
    div_div_eq_mul_div, show (-g - n) = -(n + g) by ring, abs_neg]

lemma hns_of {s t n p : ℝ} (hs : 0 < s) (ht : 0 < t) (hp : p * (n - s) = n * t) : n - s ≠ 0 := by
  intro h
  rw [h, mul_zero] at hp
  have : n = s := by linarith
  subst this
  nlinarith [mul_pos hs ht]

lemma solG_iff {M b e : Pt} {g z s t θ : ℝ} {reg : ℝ → ℝ → Prop} {n r : ℝ} (hfr : fr b e)
    (hs : 0 < s) (ht : 0 < t) (hzt : z < t) (hθ : θ * z = θ * t + s * z) :
    solG M b e g z s t reg n r ↔ ∃ p, reg n p ∧ p * (n - s) = n * t ∧
      |n + g| * |n - s| / ((t - z) * |n - θ|) = r := by
  obtain ⟨hb, he, hD⟩ := hfr
  constructor
  · rintro ⟨p, hreg, hcol, hr⟩
    rw [col_iff hD] at hcol
    have hp : p * (n - s) = n * t := by linarith
    exact ⟨p, hreg, hp, (dkey hb he hzt hθ (hns_of hs ht hp) hp).symm.trans hr⟩
  · rintro ⟨p, hreg, hp, hr⟩
    exact ⟨p, hreg, (col_iff hD _ _ _ _).2 (by linarith),
      (dkey hb he hzt hθ (hns_of hs ht hp) hp).trans hr⟩

lemma solZ_iff {M b e : Pt} {g z s t θ : ℝ} {reg : ℝ → ℝ → Prop} {n r : ℝ} (hfr : fr b e)
    (hs : 0 < s) (ht : 0 < t) (hzt : z < t) (hθ : θ * z = θ * t + s * z) :
    solZ M b e g z s t reg n r ↔ ∃ p, reg n p ∧ p * (n - s) = n * t ∧
      (t - z) * |n - θ| / (|n + g| * |n - s|) = r := by
  obtain ⟨hb, he, hD⟩ := hfr
  have k : ∀ p, p * (n - s) = n * t →
      dist (M + z • e) (M + p • e) / dist (M + (-g) • b) (M + n • b) =
        (t - z) * |n - θ| / (|n + g| * |n - s|) := by
    intro p hp
    rw [← inv_div, dkey hb he hzt hθ (hns_of hs ht hp) hp, inv_div]
  constructor
  · rintro ⟨p, hreg, hcol, hr⟩
    rw [col_iff hD] at hcol
    have hp : p * (n - s) = n * t := by linarith
    exact ⟨p, hreg, hp, (k p hp).symm.trans hr⟩
  · rintro ⟨p, hreg, hp, hr⟩
    exact ⟨p, hreg, (col_iff hD _ _ _ _).2 (by linarith), (k p hp).trans hr⟩

lemma pex {s t n : ℝ} (h : n - s ≠ 0) : ∃ p, p * (n - s) = n * t := ⟨n * t / (n - s), div_mul_cancel₀ _ h⟩

/-! ### Quadratics -/

lemma fac {α β γ x1 x2 : ℝ} (h1 : α * x1 ^ 2 + β * x1 + γ = 0) (h2 : α * x2 ^ 2 + β * x2 + γ = 0)
    (hne : x1 ≠ x2) (y : ℝ) : α * y ^ 2 + β * y + γ = α * (y - x1) * (y - x2) := by
  have hs : α * (x1 + x2) + β = 0 := by
    have : (x1 - x2) * (α * (x1 + x2) + β) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact h
  linear_combination h1 + (y - x1) * hs

lemma one_root {α β γ a b : ℝ} (hab : a < b)
    (h : (α * a ^ 2 + β * a + γ) * (α * b ^ 2 + β * b + γ) < 0) :
    ∃! x, a < x ∧ x < b ∧ α * x ^ 2 + β * x + γ = 0 := by
  have hc : ContinuousOn (fun x => α * x ^ 2 + β * x + γ) (Set.Icc a b) := by fun_prop
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.Ioo a b, α * x ^ 2 + β * x + γ = 0 := by
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Ioo' hab.le hc ⟨h2, h1⟩
    · exact intermediate_value_Ioo hab.le hc ⟨h1, h2⟩
  refine ⟨x, ⟨hx.1, hx.2, hx0⟩, ?_⟩
  rintro y ⟨hy1, hy2, hy0⟩
  by_contra hne
  have hf := fac hy0 hx0 hne
  rw [hf a, hf b] at h
  have h3 : (a - y) * (b - y) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have h4 : (a - x) * (b - x) < 0 := mul_neg_of_neg_of_pos (by linarith [hx.1]) (by linarith [hx.2])
  have h5 := mul_pos_of_neg_of_neg h3 h4
  have h6 : 0 ≤ α ^ 2 * ((a - y) * (b - y) * ((a - x) * (b - x))) := mul_nonneg (sq_nonneg _) h5.le
  nlinarith

lemma pos_root {α β γ : ℝ} (hα : 0 < α) (hγ : γ < 0) :
    ∃! x, 0 < x ∧ α * x ^ 2 + β * x + γ = 0 := by
  have hd : 0 ≤ β ^ 2 - 4 * α * γ := by nlinarith [sq_nonneg β, mul_pos hα (neg_pos.2 hγ)]
  set S := Real.sqrt (β ^ 2 - 4 * α * γ) with hS
  have hS2 : S ^ 2 = β ^ 2 - 4 * α * γ := Real.sq_sqrt hd
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSb : β < S := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (add_nonneg hS0 (le_trans hS0 hc)), mul_pos hα (neg_pos.2 hγ)]
  refine ⟨(-β + S) / (2 * α), ⟨div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
  · have : α * ((-β + S) / (2 * α)) ^ 2 + β * ((-β + S) / (2 * α)) + γ =
        (S ^ 2 - (β ^ 2 - 4 * α * γ)) / (4 * α) := by field_simp; ring
    rw [this, hS2, sub_self, zero_div]
  · rintro y ⟨hy, hy0⟩
    by_contra hne
    have hx0 : α * ((-β + S) / (2 * α)) ^ 2 + β * ((-β + S) / (2 * α)) + γ = 0 := by
      have : α * ((-β + S) / (2 * α)) ^ 2 + β * ((-β + S) / (2 * α)) + γ =
          (S ^ 2 - (β ^ 2 - 4 * α * γ)) / (4 * α) := by field_simp; ring
      rw [this, hS2, sub_self, zero_div]
    have := fac hy0 hx0 hne 0
    have hxp : 0 < (-β + S) / (2 * α) := div_pos (by linarith) (by linarith)
    nlinarith [mul_pos (mul_pos hα hy) hxp]

/-! ### The regions in coordinates -/

section regions
variable {M b e : Pt} {g z s t θ : ℝ} (hfr : fr b e) (hs : 0 < s) (ht : 0 < t) (hzt : z < t)
  (hθ : θ * z = θ * t + s * z) (hg : 0 < g)
include hfr hs ht hzt hθ hg

lemma l4MM (hθg : θ < -g) {n r : ℝ} :
    solG M b e g z s t (rMM g z) n r ↔ -g < n ∧ n ≤ 0 ∧ (n + g) * (s - n) / ((t - z) * (n - θ)) = r := by
  rw [solG_iff hfr hs ht hzt hθ]
  constructor
  · rintro ⟨p, ⟨h1, h2, h3, h4⟩, hp, hr⟩
    refine ⟨h1, h2, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ)] at hr
    rw [← hr]; ring
  · rintro ⟨h1, h2, hr⟩
    obtain ⟨p, hp⟩ := pex (t := t) (show n - s ≠ 0 by linarith)
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    refine ⟨p, ⟨h1, h2, by nlinarith, by nlinarith [mul_pos (sub_pos.2 hzt) (by linarith : (0:ℝ) < n - θ)]⟩,
      hp, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ), ← hr]; ring

lemma l4AM (hθg : θ < -g) {n r : ℝ} :
    solG M b e g z s t (rAM g z) n r ↔ θ < n ∧ n < -g ∧ -(n + g) * (s - n) / ((t - z) * (n - θ)) = r := by
  rw [solG_iff hfr hs ht hzt hθ]
  constructor
  · rintro ⟨p, ⟨h1, h3, h4⟩, hp, hr⟩
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    have hnθ : θ < n := by
      nlinarith [mul_pos (sub_pos.2 h4) (by linarith : (0:ℝ) < s - n), sub_pos.2 hzt]
    refine ⟨hnθ, h1, ?_⟩
    rw [abs_of_neg (by linarith : n + g < 0), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ)] at hr
    rw [← hr]; ring
  · rintro ⟨h0, h1, hr⟩
    obtain ⟨p, hp⟩ := pex (t := t) (show n - s ≠ 0 by linarith)
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    refine ⟨p, ⟨h1, by nlinarith, by nlinarith [mul_pos (sub_pos.2 hzt) (by linarith : (0:ℝ) < n - θ)]⟩,
      hp, ?_⟩
    rw [abs_of_neg (by linarith : n + g < 0), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ), ← hr]; ring

lemma lAE (hθg : θ < 0) {n r : ℝ} :
    solZ M b e g z s t (rAE g z) n r ↔ n < -g ∧ n < θ ∧ (t - z) * (θ - n) / (-(n + g) * (s - n)) = r := by
  rw [solZ_iff hfr hs ht hzt hθ]
  constructor
  · rintro ⟨p, ⟨h1, h4⟩, hp, hr⟩
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    have hnθ : n < θ := by
      nlinarith [mul_pos (sub_pos.2 h4) (by linarith : (0:ℝ) < s - n), sub_pos.2 hzt]
    refine ⟨h1, hnθ, ?_⟩
    rw [abs_of_neg (by linarith : n + g < 0), abs_of_neg (by linarith : n - s < 0),
      abs_of_neg (by linarith : n - θ < 0)] at hr
    rw [← hr]; ring
  · rintro ⟨h1, h0, hr⟩
    obtain ⟨p, hp⟩ := pex (t := t) (show n - s ≠ 0 by linarith)
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    refine ⟨p, ⟨h1, by nlinarith [mul_pos (sub_pos.2 hzt) (by linarith : (0:ℝ) < θ - n)]⟩, hp, ?_⟩
    rw [abs_of_neg (by linarith : n + g < 0), abs_of_neg (by linarith : n - s < 0),
      abs_of_neg (by linarith : n - θ < 0), ← hr]; ring

lemma lBE (hθ0 : θ < 0) {n r : ℝ} :
    solZ M b e g z s t (rBE z) n r ↔ s < n ∧ (t - z) * (n - θ) / ((n + g) * (n - s)) = r := by
  rw [solZ_iff hfr hs ht hzt hθ]
  have hz : 0 < z := by nlinarith
  constructor
  · rintro ⟨p, ⟨h1, h4⟩, hp, hr⟩
    have hns := hns_of hs ht hp
    have hsn : s < n := by
      by_contra hc
      push Not at hc
      have : n - s < 0 := lt_of_le_of_ne (by linarith) hns
      nlinarith [mul_pos h1 ht]
    refine ⟨hsn, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_pos (by linarith : 0 < n - s),
      abs_of_pos (by linarith : 0 < n - θ)] at hr
    exact hr
  · rintro ⟨h1, hr⟩
    obtain ⟨p, hp⟩ := pex (t := t) (show n - s ≠ 0 by linarith)
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    refine ⟨p, ⟨by linarith, by nlinarith [mul_pos (sub_pos.2 hzt) (by linarith : (0:ℝ) < n - θ)]⟩, hp, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_pos (by linarith : 0 < n - s),
      abs_of_pos (by linarith : 0 < n - θ), ← hr]

lemma l5MM (hgθ : -g ≤ θ) {n r : ℝ} :
    solZ M b e g z s t (rMM g z) n r ↔ θ < n ∧ n ≤ 0 ∧ (t - z) * (n - θ) / ((n + g) * (s - n)) = r := by
  rw [solZ_iff hfr hs ht hzt hθ]
  constructor
  · rintro ⟨p, ⟨h1, h2, h3, h4⟩, hp, hr⟩
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    have hnθ : θ < n := by
      nlinarith [mul_pos (sub_pos.2 h4) (by linarith : (0:ℝ) < s - n), sub_pos.2 hzt]
    refine ⟨hnθ, h2, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ)] at hr
    rw [← hr]; ring
  · rintro ⟨h1, h2, hr⟩
    obtain ⟨p, hp⟩ := pex (t := t) (show n - s ≠ 0 by linarith)
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    refine ⟨p, ⟨by linarith, h2, by nlinarith,
      by nlinarith [mul_pos (sub_pos.2 hzt) (by linarith : (0:ℝ) < n - θ)]⟩, hp, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ), ← hr]; ring

lemma lBD (hgθ : -g ≤ θ) (hθ0 : θ < 0) {n r : ℝ} :
    solZ M b e g z s t (rBD) n r ↔ 0 ≤ n ∧ n < s ∧ (t - z) * (n - θ) / ((n + g) * (s - n)) = r := by
  rw [solZ_iff hfr hs ht hzt hθ]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, hp, hr⟩
    have hns := hns_of hs ht hp
    have hsn : n < s := by
      by_contra hc
      push Not at hc
      have : 0 < n - s := lt_of_le_of_ne (by linarith) (Ne.symm hns)
      nlinarith [mul_pos (by linarith : (0:ℝ) < n) ht]
    refine ⟨h1, hsn, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ)] at hr
    rw [← hr]; ring
  · rintro ⟨h1, h2, hr⟩
    obtain ⟨p, hp⟩ := pex (t := t) (show n - s ≠ 0 by linarith)
    refine ⟨p, ⟨h1, by nlinarith⟩, hp, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_pos (by linarith : 0 < n - θ), ← hr]; ring

lemma lME (hgθ : -g < θ) (hθ0 : θ < 0) {n r : ℝ} :
    solZ M b e g z s t (rME g z) n r ↔ -g < n ∧ n < θ ∧ (t - z) * (θ - n) / ((n + g) * (s - n)) = r := by
  rw [solZ_iff hfr hs ht hzt hθ]
  constructor
  · rintro ⟨p, ⟨h1, h2, h4⟩, hp, hr⟩
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    have hnθ : n < θ := by
      nlinarith [mul_pos (sub_pos.2 h4) (by linarith : (0:ℝ) < s - n), sub_pos.2 hzt]
    refine ⟨h1, hnθ, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_neg (by linarith : n - θ < 0)] at hr
    rw [← hr]; ring
  · rintro ⟨h1, h0, hr⟩
    obtain ⟨p, hp⟩ := pex (t := t) (show n - s ≠ 0 by linarith)
    have hpz : (p - z) * (n - s) = (t - z) * (n - θ) := by linear_combination hp - hθ
    refine ⟨p, ⟨h1, by linarith, by nlinarith [mul_pos (sub_pos.2 hzt) (by linarith : (0:ℝ) < θ - n)]⟩,
      hp, ?_⟩
    rw [abs_of_pos (by linarith : 0 < n + g), abs_of_neg (by linarith : n - s < 0),
      abs_of_neg (by linarith : n - θ < 0), ← hr]; ring

end regions

/-! ### Monotonicity -/

/-- Locus 5 (and 6): `ZP : ΓN` increases as `N` moves from `Θ` towards `Σ`. -/
lemma mono5 {g s T θ n1 n2 : ℝ} (hT : 0 < T) (hgθ : -g ≤ θ) (h1 : θ < n1) (h12 : n1 < n2) (h2 : n2 < s) :
    T * (n1 - θ) / ((n1 + g) * (s - n1)) < T * (n2 - θ) / ((n2 + g) * (s - n2)) := by
  rw [div_lt_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  have key : T * (n2 - θ) * ((n1 + g) * (s - n1)) - T * (n1 - θ) * ((n2 + g) * (s - n2)) =
      T * (n2 - n1) * ((s - θ) * (θ + g) + (n1 - θ) * (n2 - θ)) := by ring
  have : 0 < T * (n2 - n1) * ((s - θ) * (θ + g) + (n1 - θ) * (n2 - θ)) :=
    mul_pos (mul_pos hT (by linarith))
      (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith)))
  linarith

/-- Locus 4, Case 3: `ΓN : ZP` as `N` moves from `Θ`. -/
lemma cmp26 {g s T θ n1 n2 : ℝ} (hT : 0 < T) (h1 : θ < n1) (h12 : n1 < n2) :
    (n2 + g) * (s - n2) / (T * (n2 - θ)) - (n1 + g) * (s - n1) / (T * (n1 - θ)) =
      (n2 - n1) * ((s - θ) * (-g - θ) - (n1 - θ) * (n2 - θ)) / (T * (n1 - θ) * (n2 - θ)) := by
  have a : n1 - θ ≠ 0 := by linarith
  have b : n2 - θ ≠ 0 := by linarith
  field_simp
  ring

/-- Locus 4, Case 5: `ZP : ΓN` as `N` moves from `Θ` towards `A`. -/
lemma cmp30 {g s T θ n1 n2 : ℝ} (hg : θ < -g) (hsθ : θ < s) (h1 : n1 < θ) (h2 : n2 < θ) :
    T * (θ - n2) / (-(n2 + g) * (s - n2)) - T * (θ - n1) / (-(n1 + g) * (s - n1)) =
      T * (n1 - n2) * ((s - θ) * (-g - θ) - (θ - n1) * (θ - n2)) /
        ((-(n1 + g) * (s - n1)) * (-(n2 + g) * (s - n2))) := by
  have a : -(n1 + g) * (s - n1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  have b : -(n2 + g) * (s - n2) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  rw [div_sub_div _ _ b a, div_eq_div_iff (mul_ne_zero b a) (mul_ne_zero a b)]
  ring


/-- `ΓN : ZP` in Locus 4, Case 3. -/
noncomputable def R26 (g s T θ n : ℝ) : ℝ := (n + g) * (s - n) / (T * (n - θ))

/-- `ZP : ΓN` in Locus 4, Case 5. -/
noncomputable def R30 (g s T θ n : ℝ) : ℝ := T * (θ - n) / (-(n + g) * (s - n))

lemma l4MM' {M b e : Pt} {g z s t θ : ℝ} (hfr : fr b e) (hs : 0 < s) (ht : 0 < t) (hzt : z < t)
    (hθ : θ * z = θ * t + s * z) (hg : 0 < g) (hθg : θ < -g) {n r : ℝ} :
    solG M b e g z s t (rMM g z) n r ↔ -g < n ∧ n ≤ 0 ∧ R26 g s (t - z) θ n = r :=
  l4MM hfr hs ht hzt hθ hg hθg

lemma lAE' {M b e : Pt} {g z s t θ : ℝ} (hfr : fr b e) (hs : 0 < s) (ht : 0 < t) (hzt : z < t)
    (hθ : θ * z = θ * t + s * z) (hg : 0 < g) (hθg : θ < 0) {n r : ℝ} :
    solZ M b e g z s t (rAE g z) n r ↔ n < -g ∧ n < θ ∧ R30 g s (t - z) θ n = r :=
  lAE hfr hs ht hzt hθ hg hθg

lemma c6 {g s T n : ℝ} (h : n + g ≠ 0) : T * (n - -g) / ((n + g) * (s - n)) = T / (s - n) := by
  rw [sub_neg_eq_add, mul_comm (n + g) (s - n), mul_div_mul_right _ _ h]

lemma l6MM {M b e : Pt} {g z s t : ℝ} (hfr : fr b e) (hs : 0 < s) (ht : 0 < t) (hzt : z < t)
    (hθ : -g * z = -g * t + s * z) (hg : 0 < g) {n r : ℝ} :
    solZ M b e g z s t (rMM g z) n r ↔ -g < n ∧ n ≤ 0 ∧ (t - z) / (s - n) = r := by
  rw [l5MM hfr hs ht hzt hθ hg le_rfl]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [c6 (by linarith)] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [c6 (by linarith)]⟩

lemma l6BD {M b e : Pt} {g z s t : ℝ} (hfr : fr b e) (hs : 0 < s) (ht : 0 < t) (hzt : z < t)
    (hθ : -g * z = -g * t + s * z) (hg : 0 < g) {n r : ℝ} :
    solZ M b e g z s t rBD n r ↔ 0 ≤ n ∧ n < s ∧ (t - z) / (s - n) = r := by
  rw [lBD hfr hs ht hzt hθ hg le_rfl (by linarith)]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [c6 (by linarith)] at h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [c6 (by linarith)]⟩

lemma l6AE {M b e : Pt} {g z s t : ℝ} (hfr : fr b e) (hs : 0 < s) (ht : 0 < t) (hzt : z < t)
    (hθ : -g * z = -g * t + s * z) (hg : 0 < g) {n r : ℝ} :
    solZ M b e g z s t (rAE g z) n r ↔ n < -g ∧ (t - z) / (s - n) = r := by
  rw [lAE hfr hs ht hzt hθ hg (by linarith)]
  have e : ∀ n, n + g ≠ 0 → (t - z) * (-g - n) / (-(n + g) * (s - n)) = (t - z) / (s - n) := by
    intro n h
    rw [show -g - n = -(n + g) by ring, mul_neg, neg_mul, neg_div_neg_eq, mul_comm (n + g) (s - n),
      mul_div_mul_right _ _ h]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, by rwa [e n (by linarith)] at h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, h1, by rwa [e n (by linarith)]⟩

lemma l6BE {M b e : Pt} {g z s t : ℝ} (hfr : fr b e) (hs : 0 < s) (ht : 0 < t) (hzt : z < t)
    (hθ : -g * z = -g * t + s * z) (hg : 0 < g) {n r : ℝ} :
    solZ M b e g z s t (rBE z) n r ↔ s < n ∧ (t - z) / (n - s) = r := by
  rw [lBE hfr hs ht hzt hθ hg (by linarith)]
  constructor
  · rintro ⟨h1, h3⟩
    refine ⟨h1, ?_⟩
    rwa [sub_neg_eq_add, mul_comm (n + g) (n - s), mul_div_mul_right _ _ (by linarith)] at h3
  · rintro ⟨h1, h3⟩
    refine ⟨h1, ?_⟩
    rwa [sub_neg_eq_add, mul_comm (n + g) (n - s), mul_div_mul_right _ _ (by linarith)]

lemma inj5 {g s T θ n1 n2 : ℝ} (hT : 0 < T) (hgθ : -g ≤ θ) (h1 : θ < n1) (h2 : θ < n2) (h1s : n1 < s)
    (h2s : n2 < s) (h : T * (n1 - θ) / ((n1 + g) * (s - n1)) = T * (n2 - θ) / ((n2 + g) * (s - n2))) :
    n1 = n2 := by
  rcases lt_trichotomy n1 n2 with h' | h' | h'
  · exact absurd h (mono5 hT hgθ h1 h' h2s).ne
  · exact h'
  · exact absurd h (mono5 hT hgθ h2 h' h1s).ne'

end Hb

/-! ### The analyses in the frame of half a (`Ha`) -/

private lemma data_swap (M u v Γ Z H a₁ a₂ b₁ b₂ : Pt) :
    Ha.data M u v Γ Z H b₁ b₂ a₁ a₂ = Ha.data M u v Γ Z H a₁ a₂ b₁ b₂ := by
  ext x; simp only [Ha.data, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- A line through `H` cutting off `ΓN : ZP` equal to a given ratio has `N`, `P` constructible. -/
private lemma anal_ptG {M u v a₁ a₂ b₁ b₂ : Pt} {g z h k n p : ℝ} (hD : det2 u v ≠ 0) (hk : k ≠ 0)
    (hh : h ≠ 0) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hL : Ha.Ln M u v (M + h • u + k • v) n p)
    (hR : Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂) :
    Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p := by
  have hpos : 0 < dist a₁ a₂ / dist b₁ b₂ := div_pos (dist_pos.2 ha) (dist_pos.2 hb)
  have hpz : p ≠ z := by
    rintro rfl; unfold Ha.R at hR; rw [dist_self, div_zero] at hR; linarith
  exact Ha.anal_pt hD hk hh hb hpz hL hR

/-- A line through `H` cutting off `ZP : ΓN` equal to a given ratio has `N`, `P` constructible. -/
private lemma anal_ptZ {M u v a₁ a₂ b₁ b₂ : Pt} {g z h k n p : ℝ} (hD : det2 u v ≠ 0) (hk : k ≠ 0)
    (hh : h ≠ 0) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hL : Ha.Ln M u v (M + h • u + k • v) n p)
    (hR : dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂) :
    Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p := by
  have hpos : 0 < dist a₁ a₂ / dist b₁ b₂ := div_pos (dist_pos.2 ha) (dist_pos.2 hb)
  have hpz : p ≠ z := by
    rintro rfl; rw [dist_self, zero_div] at hR; linarith
  have hR' : Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist b₁ b₂ / dist a₁ a₂ := by
    unfold Ha.R; rw [← inv_div, hR, inv_div]
  have := Ha.anal_pt hD hk hh ha hpz hL hR'
  unfold Ha.Con at this ⊢
  rwa [data_swap] at this

/-! ## Locus 4: `HZ` meets `AB` beyond `Γ` -/

/-- apollonius-cutting-off-of-a-ratio-ii-4-3c (Lib. II, Loc. 4, Cas. 3): "Let the mean proportional between `ΘΣ`
and `ΘΓ` be taken. This will be less than `ΘM`, or not less. And first let it be not less. Join `HM`, produced to
`P`; and `HMP` will cut off the ratio `ΓM` to `MZ`, greater than any ratio cut off by lines through `H` meeting
`ΓM`. If then the ratio proposed is equal to `ΓM` to `MZ`, the line `HM` alone satisfies the problem; if greater,
it cannot be constructed; if less, … in one way only, by a line meeting `ΓM`. But if the mean proportional between
`ΣΘ`, `ΘΓ` is less than `ΘM`, as `ΘN`: … `HN` cuts off the ratio `ΓN` to `ΛZ` greater than any other line through
`H` meeting `ΓM`, … and `HM` cuts off `ΓM` to `MZ` less than any line meeting `MN` only. If the ratio is equal to
`ΓN` to `ΛZ`, `HN` satisfies the problem; if greater, it cannot be constructed. If less than `ΓN` to `ΛZ` but
greater than `ΓM` to `MZ`, in two ways, on either side of `HN`, by lines meeting `ΓN` and `NM`. If less than `ΓM`
to `MZ`, one line only, meeting `ΓN`. If equal to `ΓM` to `MZ`, in two ways: `HM`, and another meeting `ΓN`." -/
def c26 : Prop :=
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → θ < -g →
    (dist (M + θ • b) M ≤ Hb.mp M b g s θ →
      (∀ n r : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r → n ≠ 0 → r < dist (M + (-g) • b) M / dist M (M + z • e)) ∧
      (∃! n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n (dist (M + (-g) • b) M / dist M (M + z • e))) ∧
      (∀ r : ℝ, dist (M + (-g) • b) M / dist M (M + z • e) < r → ¬ ∃ n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r) ∧
      (∀ r : ℝ, 0 < r → r < dist (M + (-g) • b) M / dist M (M + z • e) → ∃! n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r)) ∧
    (Hb.mp M b g s θ < dist (M + θ • b) M →
      ∃ rmax : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) (θ + Hb.mp M b g s θ) rmax ∧
        (∀ n r : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r → n ≠ θ + Hb.mp M b g s θ → r < rmax) ∧
        (∀ n r : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r → θ + Hb.mp M b g s θ < n → n ≠ 0 → dist (M + (-g) • b) M / dist M (M + z • e) < r) ∧
        (∃! n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n rmax) ∧
        (∀ r : ℝ, rmax < r → ¬ ∃ n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r) ∧
        (∀ r : ℝ, dist (M + (-g) • b) M / dist M (M + z • e) < r → r < rmax → ∃ n₁ n₂ : ℝ, n₁ < θ + Hb.mp M b g s θ ∧
          θ + Hb.mp M b g s θ < n₂ ∧ Hb.solG M b e g z s t (Hb.rMM g z) n₁ r ∧ Hb.solG M b e g z s t (Hb.rMM g z) n₂ r ∧
          ∀ n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r → n = n₁ ∨ n = n₂) ∧
        (∀ r : ℝ, 0 < r → r < dist (M + (-g) • b) M / dist M (M + z • e) → ∃ n₁ : ℝ, n₁ < θ + Hb.mp M b g s θ ∧ Hb.solG M b e g z s t (Hb.rMM g z) n₁ r ∧
          ∀ n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n r → n = n₁) ∧
        (∃ n₁ : ℝ, n₁ < θ + Hb.mp M b g s θ ∧ Hb.solG M b e g z s t (Hb.rMM g z) n₁ (dist (M + (-g) • b) M / dist M (M + z • e)) ∧
          Hb.solG M b e g z s t (Hb.rMM g z) 0 (dist (M + (-g) • b) M / dist M (M + z • e)) ∧
          ∀ n : ℝ, Hb.solG M b e g z s t (Hb.rMM g z) n (dist (M + (-g) • b) M / dist M (M + z • e)) → n = n₁ ∨ n = 0))

theorem c26_true : c26 := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hθg
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have em : Hb.mp M b g s θ = Real.sqrt ((s - θ) * (-g - θ)) := by
    rw [Hb.mp, Hb.dl hb, Hb.dl hb, abs_of_neg (by linarith : θ - s < 0),
      abs_of_neg (by linarith : θ - -g < 0)]
    congr 1; ring
  have eρ : dist (M + (-g) • b) M / dist M (M + z • e) = g / z := by
    rw [Hb.dM1 hb, Hb.dM2 he, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have eΘ : dist (M + θ • b) M = -θ := by rw [Hb.dM1 hb, abs_of_neg hθ0]
  rw [eρ, eΘ, em]
  simp only [Hb.l4MM' hfr hs ht hzt hθ hg hθg]
  have hd : 0 < -g - θ := by linarith
  have hDd : -g - θ < s - θ := by linarith
  set m := Real.sqrt ((s - θ) * (-g - θ)) with hm
  have hm2 : m ^ 2 = (s - θ) * (-g - θ) := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have hmd : -g - θ < m := by nlinarith
  set R := Hb.R26 g s (t - z) θ with hR
  have R0 : R 0 = g / z := by
    simp only [hR, Hb.R26]
    rw [div_eq_div_iff (mul_pos hT (by linarith)).ne' hz.ne']; linear_combination g * hTθ
  have Rg : R (-g) = 0 := by simp [hR, Hb.R26]
  have cmp : ∀ n1 n2, θ < n1 → n1 < n2 →
      R n2 - R n1 = (n2 - n1) * (m ^ 2 - (n1 - θ) * (n2 - θ)) / ((t - z) * (n1 - θ) * (n2 - θ)) := by
    intro n1 n2 h1 h12; rw [hm2]; exact Hb.cmp26 hT h1 h12
  have inc : ∀ n1 n2, θ < n1 → n1 < n2 → (n1 - θ) * (n2 - θ) < m ^ 2 → R n1 < R n2 := by
    intro n1 n2 h1 h12 hp
    have := cmp n1 n2 h1 h12
    have h0 : 0 < R n2 - R n1 := by
      rw [this]
      exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (mul_pos hT (by linarith)) (by linarith))
    linarith
  have dec : ∀ n1 n2, θ < n1 → n1 < n2 → m ^ 2 < (n1 - θ) * (n2 - θ) → R n2 < R n1 := by
    intro n1 n2 h1 h12 hp
    have := cmp n1 n2 h1 h12
    have h0 : R n2 - R n1 < 0 := by
      rw [this]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (mul_pos (mul_pos hT (by linarith)) (by linarith))
    linarith
  have ex : ∀ r a c, θ < a → a < c → (R a - r) * (R c - r) < 0 → ∃ x, a < x ∧ x < c ∧ R x = r := by
    intro r a c ha hac hprod
    have qR : ∀ x, θ < x → (-1) * x ^ 2 + (s - g - r * (t - z)) * x + (g * s + r * (t - z) * θ) =
        (t - z) * (x - θ) * (R x - r) := by
      intro x hx
      have : x - θ ≠ 0 := by linarith
      have : t - z ≠ 0 := hT.ne'
      simp only [hR, Hb.R26]; field_simp; ring
    obtain ⟨x, ⟨hx1, hx2, hx0⟩, -⟩ := Hb.one_root (α := -1) (β := s - g - r * (t - z))
      (γ := g * s + r * (t - z) * θ) hac (by
        rw [qR a ha, qR c (by linarith)]
        have e : (t - z) * (a - θ) * (R a - r) * ((t - z) * (c - θ) * (R c - r)) =
            ((t - z) * (a - θ) * ((t - z) * (c - θ))) * ((R a - r) * (R c - r)) := by ring
        rw [e]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hT (by linarith)) (mul_pos hT (by linarith))) hprod)
    refine ⟨x, hx1, hx2, ?_⟩
    rw [qR x (by linarith)] at hx0
    rcases mul_eq_zero.1 hx0 with h | h
    · exact absurd h (mul_pos hT (by linarith)).ne'
    · linarith
  constructor
  · intro hA
    have hinc : ∀ n1 n2, -g < n1 → n1 < n2 → n2 ≤ 0 → R n1 < R n2 := by
      intro n1 n2 h1 h12 h2
      refine inc n1 n2 (by linarith) h12 ?_
      have e1 : (n1 - θ) * (n2 - θ) ≤ (n1 - θ) * (-θ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e2 : (n1 - θ) * (-θ) < (-θ) * (-θ) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      have e3 : (-θ) * (-θ) ≤ m * m := mul_le_mul hA hA (by linarith) hm0.le
      linarith [sq m]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro n r ⟨h1, h2, h3⟩ hn
      rw [← h3, ← R0]; exact hinc n 0 h1 (lt_of_le_of_ne h2 hn) le_rfl
    · refine ⟨0, ⟨by linarith, le_rfl, R0⟩, ?_⟩
      rintro n ⟨h1, h2, h3⟩
      by_contra hn
      have := hinc n 0 h1 (lt_of_le_of_ne h2 hn) le_rfl
      rw [h3, R0] at this; exact lt_irrefl _ this
    · rintro r hr ⟨n, h1, h2, h3⟩
      rcases eq_or_lt_of_le h2 with h | h
      · rw [h, R0] at h3; linarith
      · have := hinc n 0 h1 h le_rfl; rw [h3, R0] at this; linarith
    · intro r hr hr2
      obtain ⟨x, hx1, hx2, hx3⟩ := ex r (-g) 0 hθg (by linarith) (by
        rw [Rg, R0]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith))
      refine ⟨x, ⟨hx1, hx2.le, hx3⟩, ?_⟩
      rintro n ⟨h1, h2, h3⟩
      rcases lt_trichotomy n x with h | h | h
      · have := hinc n x h1 h hx2.le; rw [h3, hx3] at this; exact absurd this (lt_irrefl _)
      · exact h
      · have := hinc x n hx1 h h2; rw [h3, hx3] at this; exact absurd this (lt_irrefl _)
  · intro hB
    have hns1 : -g < θ + m := by linarith
    have hns2 : θ + m < 0 := by linarith
    have incL : ∀ n1 n2, θ < n1 → n1 < n2 → n2 ≤ θ + m → R n1 < R n2 := by
      intro n1 n2 h1 h12 h2
      refine inc n1 n2 h1 h12 ?_
      have e1 : (n1 - θ) * (n2 - θ) ≤ (n1 - θ) * m := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have e2 : (n1 - θ) * m < m * m := mul_lt_mul_of_pos_right (by linarith) hm0
      linarith [sq m]
    have decR : ∀ n1 n2, θ + m ≤ n1 → n1 < n2 → R n2 < R n1 := by
      intro n1 n2 h1 h12
      refine dec n1 n2 (by linarith) h12 ?_
      have e1 : m * m ≤ (n1 - θ) * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
      have e2 : (n1 - θ) * m < (n1 - θ) * (n2 - θ) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      linarith [sq m]
    have injL : ∀ a c, -g < a → a < θ + m → -g < c → c < θ + m → R a = R c → a = c := by
      intro a c h1 h2 h3 h4 h5
      rcases lt_trichotomy a c with h | h | h
      · exact absurd h5 (incL a c (by linarith) h h4.le).ne
      · exact h
      · exact absurd h5 (incL c a (by linarith) h h2.le).ne'
    have injR : ∀ a c, θ + m < a → θ + m < c → R a = R c → a = c := by
      intro a c h1 h2 h5
      rcases lt_trichotomy a c with h | h | h
      · exact absurd h5 (decR a c h1.le h).ne'
      · exact h
      · exact absurd h5 (decR c a h2.le h).ne
    have Rmax : ∀ n, -g < n → n ≠ θ + m → R n < R (θ + m) := by
      intro n h1 hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact incL n (θ + m) (by linarith) h le_rfl
      · exact decR (θ + m) n le_rfl h
    have R0lt : R 0 < R (θ + m) := decR (θ + m) 0 le_rfl hns2
    rw [R0] at R0lt
    refine ⟨R (θ + m), ⟨hns1, hns2.le, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro n r ⟨h1, h2, h3⟩ hn; rw [← h3]; exact Rmax n h1 hn
    · rintro n r ⟨h1, h2, h3⟩ hn hn0
      rw [← h3, ← R0]; exact decR n 0 hn.le (lt_of_le_of_ne h2 hn0)
    · refine ⟨θ + m, ⟨hns1, hns2.le, rfl⟩, ?_⟩
      rintro n ⟨h1, h2, h3⟩
      by_contra hn
      have := Rmax n h1 hn; rw [h3] at this; exact lt_irrefl _ this
    · rintro r hr ⟨n, h1, h2, h3⟩
      rcases eq_or_ne n (θ + m) with h | h
      · rw [h] at h3; linarith
      · have := Rmax n h1 h; linarith
    · intro r hr1 hr2
      have hr0 : 0 < r := lt_trans (div_pos hg hz) hr1
      obtain ⟨x1, a1, a2, a3⟩ := ex r (-g) (θ + m) hθg hns1 (by
        rw [Rg]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith))
      obtain ⟨x2, b1, b2, b3⟩ := ex r (θ + m) 0 (by linarith) hns2 (by
        rw [R0]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith))
      refine ⟨x1, x2, a2, b1, ⟨a1, by linarith, a3⟩, ⟨by linarith, b2.le, b3⟩, ?_⟩
      rintro n ⟨h1, h2, h3⟩
      rcases lt_trichotomy n (θ + m) with h | h | h
      · left; exact injL n x1 h1 h a1 a2 (h3.trans a3.symm)
      · exfalso; rw [h] at h3; linarith
      · right; exact injR n x2 h b1 (h3.trans b3.symm)
    · intro r hr0 hr
      obtain ⟨x1, a1, a2, a3⟩ := ex r (-g) (θ + m) hθg hns1 (by
        rw [Rg]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith))
      refine ⟨x1, a2, ⟨a1, by linarith, a3⟩, ?_⟩
      rintro n ⟨h1, h2, h3⟩
      rcases lt_or_ge n (θ + m) with h | h
      · exact injL n x1 h1 h a1 a2 (h3.trans a3.symm)
      · exfalso
        have : R 0 ≤ R n := by
          rcases eq_or_lt_of_le h2 with h' | h'
          · rw [h']
          · rcases eq_or_lt_of_le h with h'' | h''
            · rw [← h'']; exact (decR (θ + m) 0 le_rfl hns2).le
            · exact (decR n 0 h h').le
        rw [R0, h3] at this; linarith
    · obtain ⟨x1, a1, a2, a3⟩ := ex (g / z) (-g) (θ + m) hθg hns1 (by
        rw [Rg]; exact mul_neg_of_neg_of_pos (by linarith [div_pos hg hz]) (by linarith))
      refine ⟨x1, a2, ⟨a1, by linarith, a3⟩, ⟨by linarith, le_rfl, R0⟩, ?_⟩
      rintro n ⟨h1, h2, h3⟩
      rcases lt_trichotomy n (θ + m) with h | h | h
      · left; exact injL n x1 h1 h a1 a2 (h3.trans a3.symm)
      · exfalso; rw [h] at h3; linarith
      · right
        rcases eq_or_lt_of_le h2 with h' | h'
        · exact h'
        · exfalso; have := decR n 0 h.le h'; rw [h3, R0] at this; exact lt_irrefl _ this

/-- apollonius-cutting-off-of-a-ratio-ii-4-4 (Lib. II, Loc. 4, Cas. 4): "Let `HΛN` be drawn according to the fourth
case, cutting off the given ratio `ΓN` to `ΛZ` … the line `HΛN` is given in position, by what is shown in the third
case of the sixth locus, which has no limits. The construction is plain." The line meets `ΓA` and `ZM`: for every ratio such a line cuts it off as `ΓN : ZP` (no limits). Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c27 : Prop :=
  (∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
      Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → θ < -g →
      ∀ r : ℝ, 0 < r → ∃ n : ℝ, Hb.solG M b e g z s t (Hb.rAM g z) n r) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
      M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, n < g → 0 ≤ p → p < z → Ha.Ln M u v (M + h • u + k • v) n p →
        Ha.R (M + g • u) (M + z • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c27_uniq :
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → θ < -g →
    ∀ r : ℝ, 0 < r → ∃! n : ℝ, Hb.solG M b e g z s t (Hb.rAM g z) n r := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hθg
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have em : Hb.mp M b g s θ = Real.sqrt ((s - θ) * (-g - θ)) := by
    rw [Hb.mp, Hb.dl hb, Hb.dl hb, abs_of_neg (by linarith : θ - s < 0),
      abs_of_neg (by linarith : θ - -g < 0)]
    congr 1; ring
  intro r hr
  simp only [Hb.l4AM hfr hs ht hzt hθ hg hθg]
  obtain ⟨x, ⟨hx1, hx2, hx0⟩, hu⟩ := Hb.one_root (α := 1) (β := g - s - r * (t - z))
    (γ := r * (t - z) * θ - g * s) hθg
    (lt_of_eq_of_lt (b := (θ + g) * (θ - s) * (r * (t - z) * (g + θ))) (by ring)
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (mul_neg_of_pos_of_neg (mul_pos hr hT) (by linarith))))
  refine ⟨x, ⟨hx1, hx2, ?_⟩, ?_⟩
  · rw [div_eq_iff (mul_pos hT (by linarith)).ne']; linear_combination hx0
  · rintro n ⟨h1, h2, h3⟩
    rw [div_eq_iff (mul_pos hT (by linarith)).ne'] at h3
    exact hu n ⟨h1, h2, by linear_combination h3⟩

theorem c27_true : c27 := by
  refine ⟨fun M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr =>
    (c27_uniq M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr).exists, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hzk _ _ ha hb n p _ _ _ hL hR
  exact anal_ptG hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-4-5 (Lib. II, Loc. 4, Cas. 5): "Let `HΛN` be drawn in the fifth manner,
cutting off the given ratio `ΛZ` to `ΓN`. Since the ratio `ΛZ` to `BΘ` is given, the ratio `ΘB` to `NΓ` is given
too; whence the line `HΛN` is given in position: it is reduced to the fourth case of the sixth locus." The lines of the case are those meeting `AB` beyond `Θ` (`HZ ∩ AB`, `n < s`), i.e. `ΓA` and `ZE`; ratio `ZP : ΓN`. Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c28 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → s < g → a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, n < s → Ha.Ln M u v (M + h • u + k • v) n p →
      dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
      Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c28_true : c28 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hzk _ _ ha hb n p _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-4-5max (Lib. II, Loc. 4, Cas. 5): "Let `ΘN` be a mean proportional between
`ΘΣ`, `ΘΓ`. Join `HN`: I say that this line `HΛN` cuts off the ratio `ZΛ` to `NΓ`, greater than any ratio which any
line drawn through `H` and meeting the whole line `ΘA` can cut off." (`N` on `ΘA`.) -/
def c29 : Prop :=
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → θ < -g →
    ∃ rmax : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) (θ - Hb.mp M b g s θ) rmax ∧
      ∀ n r : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r → n ≠ θ - Hb.mp M b g s θ → r < rmax

/-- apollonius-cutting-off-of-a-ratio-ii-4-5c (Lib. II, Loc. 4, Cas. 5): "Let `ΘN` be made a mean proportional
between `ΣΘ`, `ΘΓ`. Join `HN`, and `HN` will cut off the ratio `ZΛ` to `ΓN`, greater than any other ratio cut off by
any line drawn through `H` and meeting the whole line `ΘA`. If then the ratio proposed for composition is equal to
`ΛZ` to `ΓN`, the line `HΛN` alone solves the problem. If the given ratio is greater, the problem cannot be
constructed. If less, two lines can be drawn which solve the problem, namely meeting `ΛN`, `NΘ`." -/
def c30 : Prop :=
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → θ < -g →
    ∃ rmax : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) (θ - Hb.mp M b g s θ) rmax ∧
      (∀ n r : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r → n ≠ θ - Hb.mp M b g s θ → r < rmax) ∧
      (∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n rmax) ∧
      (∀ r : ℝ, rmax < r → ¬ ∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r) ∧
      ∀ r : ℝ, 0 < r → r < rmax → ∃ n₁ n₂ : ℝ, n₁ < θ - Hb.mp M b g s θ ∧ θ - Hb.mp M b g s θ < n₂ ∧
        Hb.solZ M b e g z s t (Hb.rAE g z) n₁ r ∧ Hb.solZ M b e g z s t (Hb.rAE g z) n₂ r ∧ ∀ n : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r → n = n₁ ∨ n = n₂

theorem c30_true : c30 := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hθg
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have em : Hb.mp M b g s θ = Real.sqrt ((s - θ) * (-g - θ)) := by
    rw [Hb.mp, Hb.dl hb, Hb.dl hb, abs_of_neg (by linarith : θ - s < 0),
      abs_of_neg (by linarith : θ - -g < 0)]
    congr 1; ring
  rw [em]
  simp only [Hb.lAE' hfr hs ht hzt hθ hg hθ0]
  have hd : 0 < -g - θ := by linarith
  have hDd : -g - θ < s - θ := by linarith
  set m := Real.sqrt ((s - θ) * (-g - θ)) with hm
  have hm2 : m ^ 2 = (s - θ) * (-g - θ) := Real.sq_sqrt (by nlinarith)
  have hm0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have hmd : -g - θ < m := by nlinarith
  have hns : θ - m < -g := by linarith
  set R := Hb.R30 g s (t - z) θ with hR
  have cmp : ∀ n1 n2, n1 < θ → n2 < θ → R n2 - R n1 = (t - z) * (n1 - n2) * (m ^ 2 - (θ - n1) * (θ - n2)) /
      ((-(n1 + g) * (s - n1)) * (-(n2 + g) * (s - n2))) := by
    intro n1 n2 h1 h2; rw [hm2]; exact Hb.cmp30 hθg (by linarith) h1 h2
  have den : ∀ n, n < θ → 0 < -(n + g) * (s - n) := fun n h => mul_pos (by linarith) (by linarith)
  have inj : ∀ a c, a < θ → c < θ → R a = R c → a = c ∨ (θ - a) * (θ - c) = m ^ 2 := by
    intro a c ha hc h
    have := cmp a c ha hc
    rw [h, sub_self, eq_comm, div_eq_zero_iff] at this
    rcases this with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · rcases mul_eq_zero.1 h'' with h3 | h3
        · exact absurd h3 hT.ne'
        · left; linarith
      · right; linarith
    · exact absurd h' (mul_pos (den a ha) (den c hc)).ne'
  have Rmax : ∀ n, n < θ → n ≠ θ - m → R n < R (θ - m) := by
    intro n hn hne
    have := cmp n (θ - m) hn (by linarith)
    have hnum : (t - z) * (n - (θ - m)) * (m ^ 2 - (θ - n) * (θ - (θ - m))) =
        (t - z) * m * (n - (θ - m)) ^ 2 := by ring
    rw [hnum] at this
    have : 0 < R (θ - m) - R n := by
      rw [this]
      exact div_pos (mul_pos (mul_pos hT hm0) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 hne)))))
        (mul_pos (den n hn) (den _ (by linarith)))
    linarith
  have ex : ∀ r a c, a < c → c ≤ θ → (R a - r) * (R c - r) < 0 → ∃ x, a < x ∧ x < c ∧ R x = r := by
    intro r a c hac hc hprod
    have qR : ∀ x, x ≤ θ → -r * x ^ 2 + (-(t - z) + r * s - r * g) * x + ((t - z) * θ + r * g * s) =
        (-(x + g) * (s - x)) * (R x - r) := by
      intro x hx
      have hx0 : -(x + g) * (s - x) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
      have hq : -(x + g) * (s - x) * ((t - z) * (θ - x) / (-(x + g) * (s - x))) = (t - z) * (θ - x) := by
        rw [mul_comm]; exact div_mul_cancel₀ _ hx0
      simp only [hR, Hb.R30]; rw [mul_sub, hq]; ring
    obtain ⟨x, ⟨hx1, hx2, hx0⟩, -⟩ := Hb.one_root (α := -r) (β := -(t - z) + r * s - r * g)
      (γ := (t - z) * θ + r * g * s) hac (by
        rw [qR a (by linarith), qR c hc]
        have e : (-(a + g) * (s - a)) * (R a - r) * ((-(c + g) * (s - c)) * (R c - r)) =
            ((-(a + g) * (s - a)) * (-(c + g) * (s - c))) * ((R a - r) * (R c - r)) := by ring
        rw [e]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (by linarith) (by linarith))
          (mul_pos (by linarith) (by linarith))) hprod)
    refine ⟨x, hx1, hx2, ?_⟩
    rw [qR x (by linarith)] at hx0
    rcases mul_eq_zero.1 hx0 with h | h
    · exact absurd h (mul_pos (by linarith) (by linarith)).ne'
    · linarith
  have Rθ : R θ = 0 := by simp [hR, Hb.R30]
  have sym : ∀ y, 0 < y → R (θ - (s - θ) * (-g - θ) / y) = R (θ - y) := by
    intro y hy
    have hX : 0 < (s - θ) * (-g - θ) / y := div_pos (mul_pos (by linarith) hd) hy
    simp only [hR, Hb.R30]
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' (mul_pos (by linarith) (by linarith)).ne']
    field_simp
    ring
  refine ⟨R (θ - m), ⟨hns, by linarith, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro n r ⟨-, h1, h2⟩ hn; rw [← h2]; exact Rmax n h1 hn
  · refine ⟨θ - m, ⟨hns, by linarith, rfl⟩, ?_⟩
    rintro n ⟨-, h1, h2⟩
    by_contra hn
    have := Rmax n h1 hn; rw [h2] at this; exact lt_irrefl _ this
  · rintro r hr ⟨n, -, h1, h2⟩
    rcases eq_or_ne n (θ - m) with h | h
    · rw [h] at h2; linarith
    · have := Rmax n h1 h; linarith
  · intro r hr hr2
    obtain ⟨xa, a1, a2, a3⟩ := ex r (θ - m) θ (by linarith) le_rfl (by
      rw [Rθ]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith))
    have hya : 0 < θ - xa := by linarith
    have hyam : θ - xa < m := by linarith
    set xb := θ - (s - θ) * (-g - θ) / (θ - xa) with hxb
    have hb3 : R xb = r := by rw [hxb, sym (θ - xa) hya, sub_sub_cancel, a3]
    have hbm : xb < θ - m := by
      have : m < (s - θ) * (-g - θ) / (θ - xa) := by
        rw [lt_div_iff₀ hya, ← hm2]; nlinarith
      linarith
    refine ⟨xb, xa, hbm, a1, ⟨by linarith, by linarith, hb3⟩, ⟨by linarith, a2, a3⟩, ?_⟩
    rintro n ⟨-, h1, h2⟩
    rcases lt_trichotomy n (θ - m) with h | h | h
    · left
      rcases inj n xb h1 (by linarith) (h2.trans hb3.symm) with h' | h'
      · exact h'
      · exfalso
        have e1 : m * m ≤ (θ - n) * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
        have e2 : (θ - n) * m < (θ - n) * (θ - xb) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
        linarith [sq m]
    · exfalso; rw [h] at h2; linarith
    · right
      rcases inj n xa h1 a2 (h2.trans a3.symm) with h' | h'
      · exact h'
      · exfalso
        have e1 : (θ - n) * (θ - xa) < (θ - n) * m := mul_lt_mul_of_pos_left hyam (by linarith)
        have e2 : (θ - n) * m < m * m := mul_lt_mul_of_pos_right (by linarith) hm0
        linarith [sq m]

theorem c29_true : c29 := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hθg
  obtain ⟨rmax, h1, h2, -⟩ := c30_true M b e g z s t θ hfr hg hz hs hzt hΘ hθg
  exact ⟨rmax, h1, h2⟩

/-! ## Locus 5: `HZ` meets `AB` between `Γ` and `M` -/

/-- apollonius-cutting-off-of-a-ratio-ii-5-1 (Lib. II, Loc. 5, Cas. 1): "Let the line `HΘ` drawn from `H` through
`Z` fall short of `Γ`, between it and `M` … First let lines be drawn in the manner of the first and second cases,
cutting off the given ratios `ZΛ` to `ΓN` … these cases have no limits." First case: the line meets `ΓB` beyond `M` and `ZE`; for every ratio such a line cuts it off as `ZP : ΓN` (no limits). Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c31 : Prop :=
  (∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
      Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
      ∀ r : ℝ, 0 < r → ∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rBE z) n r) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
      M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → g < s → s < 0 → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, 0 < n → z < p → Ha.Ln M u v (M + h • u + k • v) n p →
        dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c31_uniq :
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
    ∀ r : ℝ, 0 < r → ∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rBE z) n r := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hgθ
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) * (0 - θ) / ((0 + g) * (s - 0)) = z / g := by
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hg.ne']; linear_combination (-g) * hTθ
  intro r hr
  simp only [Hb.lBE hfr hs ht hzt hθ hg hθ0]
  obtain ⟨x, ⟨hx, hx0⟩, hu⟩ := Hb.pos_root (α := r) (β := r * (s + g) - (t - z))
    (γ := -((t - z) * (s - θ))) hr (by nlinarith)
  refine ⟨x + s, ⟨by linarith, ?_⟩, ?_⟩
  · rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne']; linear_combination -1 * hx0
  · rintro n ⟨hn1, hn2⟩
    rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne'] at hn2
    have := hu (n - s) ⟨by linarith, by linear_combination -1 * hn2⟩
    linarith

theorem c31_true : c31 := by
  refine ⟨fun M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr =>
    (c31_uniq M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr).exists, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hzk _ _ _ ha hb n p _ _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-5-2 (Lib. II, Loc. 5, Cas. 2): the second case is reduced in the same way as the first and has no limits. The line meets `ΓA` and `ZE`; for every ratio such a line cuts it off as `ZP : ΓN` (no limits). Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c32 : Prop :=
  (∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
      Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
      ∀ r : ℝ, 0 < r → ∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
      M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → g < s → s < 0 → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, n < g → z < p → Ha.Ln M u v (M + h • u + k • v) n p →
        dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c32_uniq :
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
    ∀ r : ℝ, 0 < r → ∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hgθ
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) * (0 - θ) / ((0 + g) * (s - 0)) = z / g := by
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hg.ne']; linear_combination (-g) * hTθ
  intro r hr
  simp only [Hb.lAE hfr hs ht hzt hθ hg hθ0]
  obtain ⟨x, ⟨hx, hx0⟩, hu⟩ := Hb.pos_root (α := r) (β := r * (s + g) - (t - z))
    (γ := -((t - z) * (θ + g))) hr (by nlinarith)
  refine ⟨-g - x, ⟨by linarith, by linarith, ?_⟩, ?_⟩
  · rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne']; linear_combination -1 * hx0
  · rintro n ⟨hn1, -, hn2⟩
    rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne'] at hn2
    have := hu (-g - n) ⟨by linarith, by linear_combination -1 * hn2⟩
    linarith

theorem c32_true : c32 := by
  refine ⟨fun M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr =>
    (c32_uniq M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr).exists, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hzk _ _ _ ha hb n p _ _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-5-3 (Lib. II, Loc. 5, Cas. 3): "Let `HNE` be drawn according to the third
case, cutting off the given ratio `ZΛ` to `ΓN` … the line `HNE` is given in position, by what is shown in the third
case of the fourth locus." The lines of the case meet `AB` on `ΘM` (`Θ = HZ ∩ AB = M + s • u`); ratio `ZP : ΓN`. Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c33 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → g < s → s < 0 → a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, s ≤ n → n ≤ 0 → Ha.Ln M u v (M + h • u + k • v) n p →
      dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
      Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c33_true : c33 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hzk _ _ _ ha hb n p _ _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-5-3max (Lib. II, Loc. 5, Cas. 3): "Join `HM` and produce it to `K`: I say
that `HK` cuts off the ratio `ZM` to `MΓ`, greater than any ratio cut off by any line drawn through `H` and meeting
`ZM`." -/
def c34 : Prop :=
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
    Hb.solZ M b e g z s t (Hb.rMM g z) 0 (dist (M + z • e) M / dist M (M + (-g) • b)) ∧
    ∀ n r : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n r → n ≠ 0 →
      r < dist (M + z • e) M / dist M (M + (-g) • b)

theorem c34_true : c34 := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hgθ
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) * (0 - θ) / ((0 + g) * (s - 0)) = z / g := by
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hg.ne']; linear_combination (-g) * hTθ
  rw [eρ]
  simp only [Hb.l5MM hfr hs ht hzt hθ hg hgθ.le]
  refine ⟨⟨hθ0, le_rfl, R0⟩, ?_⟩
  rintro n r ⟨h1, h2, h3⟩ hn
  have := Hb.mono5 hT hgθ.le h1 (lt_of_le_of_ne h2 hn) hs
  rw [h3, R0] at this; exact this

/-- apollonius-cutting-off-of-a-ratio-ii-5-3c (Lib. II, Loc. 5, Cas. 3): "If the ratio given for construction is
equal to the ratio `MZ` to `ΓM`, the line `HK` alone solves the problem. If the given ratio is greater, it will not
be constructed. If less, … the problem can be done in one way only, by a line meeting `ΘM`." -/
def c35 : Prop :=
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
    (∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n (dist (M + z • e) M / dist M (M + (-g) • b))) ∧
    (∀ r : ℝ, dist (M + z • e) M / dist M (M + (-g) • b) < r →
      ¬ ∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n r) ∧
    ∀ r : ℝ, 0 < r → r < dist (M + z • e) M / dist M (M + (-g) • b) →
      ∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n r

theorem c35_true : c35 := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hgθ
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) * (0 - θ) / ((0 + g) * (s - 0)) = z / g := by
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hg.ne']; linear_combination (-g) * hTθ
  rw [eρ]
  simp only [Hb.l5MM hfr hs ht hzt hθ hg hgθ.le]
  refine ⟨⟨0, ⟨hθ0, le_rfl, R0⟩, ?_⟩, ?_, ?_⟩
  · rintro n ⟨h1, h2, h3⟩
    exact Hb.inj5 hT hgθ.le h1 hθ0 (by linarith) hs (h3.trans R0.symm)
  · rintro r hr ⟨n, h1, h2, h3⟩
    rcases eq_or_lt_of_le h2 with h | h
    · subst h; rw [R0] at h3; linarith
    · have := Hb.mono5 hT hgθ.le h1 h hs; rw [h3, R0] at this; linarith
  · intro r hr hr2
    have hrg : r * g < z := (lt_div_iff₀ hg).1 hr2
    obtain ⟨x, ⟨hx1, hx2, hx0⟩, -⟩ := Hb.one_root (α := r) (β := (t - z) - r * s + r * g)
      (γ := -((t - z) * θ) - r * g * s) hθ0
      (lt_of_eq_of_lt (b := r * ((θ + g) * (θ - s)) * (s * (z - r * g))) (by linear_combination (-(r * ((θ + g) * (θ - s)))) * hTθ)
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg (by linarith) (by linarith)))
          (mul_pos hs (by linarith))))
    have hxe : (t - z) * (x - θ) / ((x + g) * (s - x)) = r := by
      rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne']; linear_combination hx0
    refine ⟨x, ⟨hx1, hx2.le, hxe⟩, ?_⟩
    rintro n ⟨h1, h2, h3⟩
    exact Hb.inj5 hT hgθ.le h1 hx1 (by linarith) (by linarith) (h3.trans hxe.symm)

/-- apollonius-cutting-off-of-a-ratio-ii-5-4 (Lib. II, Loc. 5, Cas. 4): "Let `HΛ` be drawn in the fourth manner,
cutting off the given ratio `ZΛ` to `ΓE` … the line `HB` will be given in position: it is reduced to the same case
as the preceding problem." The lines of the case meet `ΔE` on `MΔ` (and so `AB` on `MB`); ratio `ZP : ΓN`. Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c36 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → g < s → s < 0 → a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, p ≤ 0 → Ha.Ln M u v (M + h • u + k • v) n p →
      dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
      Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c36_true : c36 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hzk _ _ _ ha hb n p _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-5-4min (Lib. II, Loc. 5, Cas. 4): "Join `HM` produced to `Λ`: I say that
`HΛ` cuts off the ratio `ZM` to `MΓ`, less than any ratio cut off by any line drawn through `H` and meeting
`MΣ`." -/
def c37 : Prop :=
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
    Hb.solZ M b e g z s t Hb.rBD 0 (dist (M + z • e) M / dist M (M + (-g) • b)) ∧
    ∀ n r : ℝ, Hb.solZ M b e g z s t Hb.rBD n r → n ≠ 0 →
      dist (M + z • e) M / dist M (M + (-g) • b) < r

theorem c37_true : c37 := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hgθ
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) * (0 - θ) / ((0 + g) * (s - 0)) = z / g := by
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hg.ne']; linear_combination (-g) * hTθ
  rw [eρ]
  simp only [Hb.lBD hfr hs ht hzt hθ hg hgθ.le hθ0]
  refine ⟨⟨le_rfl, hs, R0⟩, ?_⟩
  rintro n r ⟨h1, h2, h3⟩ hn
  have := Hb.mono5 hT hgθ.le hθ0 (lt_of_le_of_ne h1 (Ne.symm hn)) h2
  rw [h3, R0] at this; exact this

/-- apollonius-cutting-off-of-a-ratio-ii-5-4c (Lib. II, Loc. 5, Cas. 4): "If the ratio proposed is equal to the
ratio `ZM` to `MΓ`, the line `HΛ` alone satisfies the problem. If it is less, it will not be constructed. If
greater, … one line only, meeting `ΣM`, solves the problem." -/
def c38 : Prop :=
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
    (∃! n : ℝ, Hb.solZ M b e g z s t Hb.rBD n (dist (M + z • e) M / dist M (M + (-g) • b))) ∧
    (∀ r : ℝ, 0 < r → r < dist (M + z • e) M / dist M (M + (-g) • b) →
      ¬ ∃ n : ℝ, Hb.solZ M b e g z s t Hb.rBD n r) ∧
    ∀ r : ℝ, dist (M + z • e) M / dist M (M + (-g) • b) < r → ∃! n : ℝ, Hb.solZ M b e g z s t Hb.rBD n r

theorem c38_true : c38 := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hgθ
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) * (0 - θ) / ((0 + g) * (s - 0)) = z / g := by
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hg.ne']; linear_combination (-g) * hTθ
  rw [eρ]
  simp only [Hb.lBD hfr hs ht hzt hθ hg hgθ.le hθ0]
  refine ⟨⟨0, ⟨le_rfl, hs, R0⟩, ?_⟩, ?_, ?_⟩
  · rintro n ⟨h1, h2, h3⟩
    exact Hb.inj5 hT hgθ.le (by linarith) hθ0 h2 hs (h3.trans R0.symm)
  · rintro r - hr ⟨n, h1, h2, h3⟩
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; rw [R0] at h3; linarith
    · have := Hb.mono5 hT hgθ.le hθ0 h h2; rw [h3, R0] at this; linarith
  · intro r hr
    have hr0 : 0 < r := lt_trans (div_pos hz hg) hr
    have hrg : z < r * g := (div_lt_iff₀ hg).1 hr
    obtain ⟨x, ⟨hx1, hx2, hx0⟩, -⟩ := Hb.one_root (α := r) (β := (t - z) - r * s + r * g)
      (γ := -((t - z) * θ) - r * g * s) hs
      (lt_of_eq_of_lt (b := (s * (z - r * g)) * ((t - z) * (s - θ))) (by linear_combination (-((t - z) * (s - θ))) * hTθ)
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (by linarith)) (mul_pos hT (by linarith))))
    have hxe : (t - z) * (x - θ) / ((x + g) * (s - x)) = r := by
      rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne']; linear_combination hx0
    refine ⟨x, ⟨hx1.le, hx2, hxe⟩, ?_⟩
    rintro n ⟨h1, h2, h3⟩
    exact Hb.inj5 hT hgθ.le (by linarith) (by linarith) h2 hx2 (h3.trans hxe.symm)

/-- apollonius-cutting-off-of-a-ratio-ii-5-5 (Lib. II, Loc. 5, Cas. 5): "Let `ΛB` be drawn in the fifth manner,
cutting off from `ΓΛ`, `ZB` the given ratio `ZB` to `ΓΛ` … the line is given in position, by the resolution of the
fourth case of the fourth locus, which has no limits." The line meets `ΓM` and `ZE`; for every ratio such a line cuts it off as `ZP : ΓN` (no limits). Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c39 : Prop :=
  (∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
      Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
      ∀ r : ℝ, 0 < r → ∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rME g z) n r) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k s : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
      M + s • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → g < s → s < 0 → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, g < n → n ≤ 0 → z < p → Ha.Ln M u v (M + h • u + k • v) n p →
        dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c39_uniq :
  ∀ (M b e : Pt) (g z s t θ : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + θ • b, M + z • e} → -g < θ →
    ∀ r : ℝ, 0 < r → ∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rME g z) n r := by
  intro M b e g z s t θ hfr hg hz hs hzt hΘ hgθ
  obtain ⟨hθ, hθ0⟩ := Hb.pre hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have hTθ : (t - z) * θ = -(s * z) := by linear_combination -1 * hθ
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) * (0 - θ) / ((0 + g) * (s - 0)) = z / g := by
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hg.ne']; linear_combination (-g) * hTθ
  intro r hr
  simp only [Hb.lME hfr hs ht hzt hθ hg hgθ hθ0]
  obtain ⟨x, ⟨hx1, hx2, hx0⟩, hu⟩ := Hb.one_root (α := r) (β := -(t - z) - r * s + r * g)
    (γ := (t - z) * θ - r * g * s) hgθ
    (lt_of_eq_of_lt (b := ((t - z) * (g + θ)) * (r * ((θ + g) * (θ - s)))) (by ring)
      (mul_neg_of_pos_of_neg (mul_pos hT (by linarith))
        (mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg (by linarith) (by linarith)))))
  refine ⟨x, ⟨hx1, hx2, ?_⟩, ?_⟩
  · rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne']; linear_combination hx0
  · rintro n ⟨h1, h2, h3⟩
    rw [div_eq_iff (mul_pos (by linarith) (by linarith)).ne'] at h3
    exact hu n ⟨h1, h2, by linear_combination h3⟩

theorem c39_true : c39 := by
  refine ⟨fun M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr =>
    (c39_uniq M b e g z s t θ hfr hg hz hs hzt hΘ hθ r hr).exists, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ g z h k s hD _ hz hh hzk _ _ _ ha hb n p _ _ _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-! ## Locus 6: `HZ` passes through `Γ` -/

/-- apollonius-cutting-off-of-a-ratio-ii-6-1 (Lib. II, Loc. 6, Cas. 1): "Let the line through `H`, `Z` fall on the
point `Γ` … First let `HB` be drawn according to the first case, cutting off the given ratio `ZB` to `ΓΛ` … the line
is given in position" The line meets `ΓA` and `ZE`: a ratio `ZP : ΓN` is cut off by such a line exactly when it is less than `KZ : ΓN` ("oportet"). Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c40 : Prop :=
  (∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
      Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
      ∀ r : ℝ, 0 < r → ((∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r) ↔
        r < dist (M + t • e) (M + z • e) / dist (M + (-g) • b) (M + s • b))) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
      M + g • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, n < g → z < p → Ha.Ln M u v (M + h • u + k • v) n p →
        dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c40_uniq :
  ∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
    ∀ r : ℝ, 0 < r → r < dist (M + t • e) (M + z • e) / dist (M + (-g) • b) (M + s • b) →
      ∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r := by
  intro M b e g z s t hfr hg hz hs hzt hΘ
  obtain ⟨hθ, -⟩ := Hb.pre (θ := -g) hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) / (s - 0) = z / g := by
    rw [div_eq_div_iff (by linarith) hg.ne']; linear_combination hθ
  rw [Hb.dl he, Hb.dl hb, abs_of_pos hT, show -g - s = -(s + g) by ring, abs_neg,
    abs_of_pos (by linarith : 0 < s + g)]
  simp only [Hb.l6AE hfr hs ht hzt hθ hg]
  intro r hr hr2
  have h1 : r * (s + g) < t - z := (lt_div_iff₀ (by linarith)).1 hr2
  have h2 : s + g < (t - z) / r := (lt_div_iff₀ hr).2 (by linarith)
  refine ⟨s - (t - z) / r, ⟨by linarith, ?_⟩, ?_⟩
  · rw [sub_sub_cancel]; field_simp
  · rintro n ⟨hn1, hn2⟩
    rw [div_eq_iff (by linarith)] at hn2
    have : (t - z) / r = s - n := by rw [div_eq_iff hr.ne', hn2]; ring
    linarith

/-- apollonius-cutting-off-of-a-ratio-ii-6-1d (Lib. II, Loc. 6, Cas. 1): "The given ratio must be less than the
ratio `KZ` to `ΓN`." Every line of the first case cuts off `ZP : ΓN` less than `KZ : ΓN`. -/
def c41 : Prop :=
  ∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
    ∀ n r : ℝ, Hb.solZ M b e g z s t (Hb.rAE g z) n r →
      r < dist (M + t • e) (M + z • e) / dist (M + (-g) • b) (M + s • b)

theorem c41_true : c41 := by
  intro M b e g z s t hfr hg hz hs hzt hΘ
  obtain ⟨hθ, -⟩ := Hb.pre (θ := -g) hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) / (s - 0) = z / g := by
    rw [div_eq_div_iff (by linarith) hg.ne']; linear_combination hθ
  rw [Hb.dl he, Hb.dl hb, abs_of_pos hT, show -g - s = -(s + g) by ring, abs_neg,
    abs_of_pos (by linarith : 0 < s + g)]
  simp only [Hb.l6AE hfr hs ht hzt hθ hg]
  rintro n r ⟨h1, h2⟩
  rw [← h2]
  exact div_lt_div_of_pos_left hT (by linarith) (by linarith)

theorem c40_true : c40 := by
  refine ⟨fun M b e g z s t hfr hg hz hs hzt hΘ r hr =>
    ⟨fun ⟨n, hn⟩ => c41_true M b e g z s t hfr hg hz hs hzt hΘ n r hn,
      fun h => (c40_uniq M b e g z s t hfr hg hz hs hzt hΘ r hr h).exists⟩, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ g z h k hD _ hz hh hzk _ ha hb n p _ _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-6-2 (Lib. II, Loc. 6, Cas. 2): "Let `HΛ` be drawn in the second manner,
cutting off the given ratio `BZ` to `ΓΛ` … the line `HΛ` is given in position: for it is reduced to the second case
of the third locus." The lines of the case meet `AB` on `ΓM`; ratio `ZP : ΓN`. Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c42 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + g • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, g ≤ n → n ≤ 0 → Ha.Ln M u v (M + h • u + k • v) n p →
      dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
      Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c42_true : c42 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k hD _ hz hh hzk _ ha hb n p _ _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-6-2max (Lib. II, Loc. 6, Cas. 2): "Join `HM` produced to `E`: I say that
`HM` cuts off the ratio `ZM` to `MΓ`, greater than any ratio cut off by lines drawn through `H` and meeting `ΓM`." -/
def c43 : Prop :=
  ∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
    Hb.solZ M b e g z s t (Hb.rMM g z) 0 (dist (M + z • e) M / dist M (M + (-g) • b)) ∧
    ∀ n r : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n r → n ≠ 0 →
      r < dist (M + z • e) M / dist M (M + (-g) • b)

theorem c43_true : c43 := by
  intro M b e g z s t hfr hg hz hs hzt hΘ
  obtain ⟨hθ, -⟩ := Hb.pre (θ := -g) hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) / (s - 0) = z / g := by
    rw [div_eq_div_iff (by linarith) hg.ne']; linear_combination hθ
  rw [eρ]
  simp only [Hb.l6MM hfr hs ht hzt hθ hg]
  refine ⟨⟨by linarith, le_rfl, R0⟩, ?_⟩
  rintro n r ⟨h1, h2, h3⟩ hn
  rw [← h3, ← R0]
  exact div_lt_div_of_pos_left hT (by linarith) (by linarith [lt_of_le_of_ne h2 hn])

/-- apollonius-cutting-off-of-a-ratio-ii-6-2c (Lib. II, Loc. 6, Cas. 2): "If the proposed ratio is equal to the
ratio `ZM` to `ME`, the line `HM` itself solves the problem. If the given ratio is greater, it cannot be constructed.
If less, it is plain that, by the case named, a line can be drawn which, meeting `ΓM`, solves the problem." -/
def c44 : Prop :=
  ∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
    (∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n (dist (M + z • e) M / dist M (M + (-g) • b))) ∧
    (∀ r : ℝ, dist (M + z • e) M / dist M (M + (-g) • b) < r →
      ¬ ∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n r) ∧
    ∀ r : ℝ, 0 < r → r < dist (M + z • e) M / dist M (M + (-g) • b) →
      ∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rMM g z) n r

theorem c44_false : ¬ c44 := by
  intro h
  have hb : ‖(EuclideanSpace.single 0 1 : Pt)‖ = 1 := by simp
  have he : ‖(EuclideanSpace.single 1 1 : Pt)‖ = 1 := by simp
  have hD : det2 (EuclideanSpace.single 0 1 : Pt) (EuclideanSpace.single 1 1) ≠ 0 := by simp [det2]
  have hfr : Hb.fr (EuclideanSpace.single 0 1 : Pt) (EuclideanSpace.single 1 1) := ⟨hb, he, hD⟩
  obtain ⟨-, -, h3⟩ := h 0 _ _ 1 1 1 2 hfr one_pos one_pos one_pos (by norm_num)
    ((Hb.col_iff hD _ _ _ _).2 (by norm_num))
  obtain ⟨n, hn, -⟩ := h3 (1 / 4) (by norm_num) (by rw [Hb.dM1 he, Hb.dM2 hb]; norm_num)
  rw [Hb.l6MM hfr one_pos two_pos (by norm_num) (by norm_num) one_pos] at hn
  obtain ⟨h1, h2, h3⟩ := hn
  rw [div_eq_iff (by linarith)] at h3
  linarith

/-- apollonius-cutting-off-of-a-ratio-ii-6-3 (Lib. II, Loc. 6, Cas. 3): "Let `HΛ` be drawn in the third manner,
cutting off the given ratio `ZΛ` to `ΓB` … the line `HΛ` is given in position. It is reduced to the same case as
the preceding problem." The lines of the case meet `ΔE` on `MΔ`; ratio `ZP : ΓN`. Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c45 : Prop :=
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
    M + g • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → a₁ ≠ a₂ → b₁ ≠ b₂ →
    ∀ n p : ℝ, p ≤ 0 → Ha.Ln M u v (M + h • u + k • v) n p →
      dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
      Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

theorem c45_true : c45 := by
  intro M u v a₁ a₂ b₁ b₂ g z h k hD _ hz hh hzk _ ha hb n p _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-6-3min (Lib. II, Loc. 6, Cas. 3): "Join `HM` … it is plain that the line
`HM` cuts off the ratio `ZM` to `MΓ`, less than any other cut off by lines drawn through `H` and meeting the whole
line `MB`." (Halley prints "minores" here; his note says the codex has the contrary.) -/
def c46 : Prop :=
  ∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
    Hb.solZ M b e g z s t Hb.rBD 0 (dist (M + z • e) M / dist M (M + (-g) • b)) ∧
    ∀ n r : ℝ, Hb.solZ M b e g z s t Hb.rBD n r → n ≠ 0 →
      dist (M + z • e) M / dist M (M + (-g) • b) < r

theorem c46_true : c46 := by
  intro M b e g z s t hfr hg hz hs hzt hΘ
  obtain ⟨hθ, -⟩ := Hb.pre (θ := -g) hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) / (s - 0) = z / g := by
    rw [div_eq_div_iff (by linarith) hg.ne']; linear_combination hθ
  rw [eρ]
  simp only [Hb.l6BD hfr hs ht hzt hθ hg]
  refine ⟨⟨le_rfl, hs, R0⟩, ?_⟩
  rintro n r ⟨h1, h2, h3⟩ hn
  rw [← h3, ← R0]
  exact div_lt_div_of_pos_left hT (by linarith) (by linarith [lt_of_le_of_ne h1 (Ne.symm hn)])

/-- apollonius-cutting-off-of-a-ratio-ii-6-3c (Lib. II, Loc. 6, Cas. 3): "If the ratio to be constructed is equal to
the ratio `ZM` to `MΓ`, the line `HM` alone satisfies the problem. If less, it will not be constructed. If greater,
it is plain from the limits set out that the line solving the problem meets `MB`" (one line). -/
def c47 : Prop :=
  ∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
    (∃! n : ℝ, Hb.solZ M b e g z s t Hb.rBD n (dist (M + z • e) M / dist M (M + (-g) • b))) ∧
    (∀ r : ℝ, 0 < r → r < dist (M + z • e) M / dist M (M + (-g) • b) →
      ¬ ∃ n : ℝ, Hb.solZ M b e g z s t Hb.rBD n r) ∧
    ∀ r : ℝ, dist (M + z • e) M / dist M (M + (-g) • b) < r → ∃! n : ℝ, Hb.solZ M b e g z s t Hb.rBD n r

theorem c47_true : c47 := by
  intro M b e g z s t hfr hg hz hs hzt hΘ
  obtain ⟨hθ, -⟩ := Hb.pre (θ := -g) hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) / (s - 0) = z / g := by
    rw [div_eq_div_iff (by linarith) hg.ne']; linear_combination hθ
  rw [eρ]
  simp only [Hb.l6BD hfr hs ht hzt hθ hg]
  refine ⟨⟨0, ⟨le_rfl, hs, R0⟩, ?_⟩, ?_, ?_⟩
  · rintro n ⟨h1, h2, h3⟩
    have := h3.trans R0.symm
    rw [div_eq_div_iff (by linarith) (by linarith)] at this
    have := mul_left_cancel₀ hT.ne' this
    linarith
  · rintro r - hr ⟨n, h1, h2, h3⟩
    have : (t - z) / (s - 0) ≤ (t - z) / (s - n) := div_le_div_of_nonneg_left hT.le (by linarith) (by linarith)
    rw [R0, h3] at this; linarith
  · intro r hr
    have hr0 : 0 < r := lt_trans (div_pos hz hg) hr
    rw [← R0] at hr
    have h1 : t - z < r * s := by rw [sub_zero] at hr; exact (div_lt_iff₀ hs).1 hr
    have h2 : (t - z) / r < s := (div_lt_iff₀ hr0).2 (by linarith)
    have h3 : 0 < (t - z) / r := div_pos hT hr0
    refine ⟨s - (t - z) / r, ⟨by linarith, by linarith, ?_⟩, ?_⟩
    · rw [sub_sub_cancel]; field_simp
    · rintro n ⟨hn1, hn2, hn3⟩
      rw [div_eq_iff (by linarith)] at hn3
      have : (t - z) / r = s - n := by rw [div_eq_iff hr0.ne', hn3]; ring
      linarith

/-- apollonius-cutting-off-of-a-ratio-ii-6-4 (Lib. II, Loc. 6, Cas. 4): "Let `ΛHB` be drawn according to the fourth
case, cutting off the given ratio `BZ` to `ΓΛ` … the line is given in position … and it has no determination." The line meets `ΓB` and `ZE`; for every ratio such a line cuts it off as `ZP : ΓN` (no determination). Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c48 : Prop :=
  (∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
      Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
      ∀ r : ℝ, 0 < r → ∃ n : ℝ, Hb.solZ M b e g z s t (Hb.rBE z) n r) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (g z h k : ℝ), det2 u v ≠ 0 → g < 0 → 0 < z → 0 < h → z < k →
      M + g • u ∈ line[ℝ, M + h • u + k • v, M + z • v] → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, 0 < n → z < p → Ha.Ln M u v (M + h • u + k • v) n p →
        dist (M + z • v) (M + p • v) / dist (M + g • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + g • u) (M + z • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c48_uniq :
  ∀ (M b e : Pt) (g z s t : ℝ), Hb.fr b e → 0 < g → 0 < z → 0 < s → z < t →
    Collinear ℝ {M + s • b + t • e, M + (-g) • b, M + z • e} →
    ∀ r : ℝ, 0 < r → ∃! n : ℝ, Hb.solZ M b e g z s t (Hb.rBE z) n r := by
  intro M b e g z s t hfr hg hz hs hzt hΘ
  obtain ⟨hθ, -⟩ := Hb.pre (θ := -g) hfr hs hz hzt hΘ
  have ht : 0 < t := by linarith
  have hT : 0 < t - z := sub_pos.2 hzt
  have ⟨hb, he, hD⟩ := hfr
  have eρ : dist (M + z • e) M / dist M (M + (-g) • b) = z / g := by
    rw [Hb.dM1 he, Hb.dM2 hb, abs_neg, abs_of_pos hg, abs_of_pos hz]
  have R0 : (t - z) / (s - 0) = z / g := by
    rw [div_eq_div_iff (by linarith) hg.ne']; linear_combination hθ
  simp only [Hb.l6BE hfr hs ht hzt hθ hg]
  intro r hr
  have h3 : 0 < (t - z) / r := div_pos hT hr
  refine ⟨s + (t - z) / r, ⟨by linarith, ?_⟩, ?_⟩
  · rw [add_sub_cancel_left]; field_simp
  · rintro n ⟨hn1, hn2⟩
    rw [div_eq_iff (by linarith)] at hn2
    have : (t - z) / r = n - s := by rw [div_eq_iff hr.ne', hn2]; ring
    linarith

theorem c48_true : c48 := by
  refine ⟨fun M b e g z s t hfr hg hz hs hzt hΘ r hr =>
    (c48_uniq M b e g z s t hfr hg hz hs hzt hΘ r hr).exists, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ g z h k hD _ hz hh hzk _ ha hb n p _ _ hL hR
  exact anal_ptZ hD (hz.trans hzk).ne' hh.ne' ha hb hL hR

/-! ## Locus 7: `H` where the parallels through `Γ` and `Z` meet -/

/-- apollonius-cutting-off-of-a-ratio-ii-7-1 (Lib. II, Loc. 7, Cas. 1): "Let `H` be within the angle, and let the
lines `ΓH`, `HZ` be drawn through `H` parallel to the given lines, meeting them at `Γ` and `Z` … Let `ΛB` be drawn
in the first manner, cutting off the given ratio `ZB` to `ΛΓ`. Since `ZB` is to `ΛΓ` as the rectangle `ZB` by `ΛΓ`
to the square on `ΛΓ` … and the rectangle `BZ` by `ΛΓ` is given, because it is equal to the rectangle `ZH` by `HΓ`,
the line `ΓΛ` is given … and the line `ΛB` is given in position" `ZP · ΓN = ZH · HΓ` for the lines of the case (`N` beyond `Γ`, `P` beyond `Z`), and every ratio `ZP : ΓN` is cut off by such a line. In half a's frame: `Γ = M + h • u`, `Z = M + k • v`. Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c49 : Prop :=
  (∀ (M b e : Pt) (s t : ℝ), Hb.fr b e → 0 < s → 0 < t →
      (∀ n p : ℝ, s < n → t < p → Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} →
        dist (M + t • e) (M + p • e) * dist (M + s • b) (M + n • b) =
          dist (M + t • e) (M + s • b + t • e) * dist (M + s • b + t • e) (M + s • b)) ∧
      ∀ r : ℝ, 0 < r → ∃ n : ℝ, ∃ p : ℝ, s < n ∧ t < p ∧
        Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} ∧
        dist (M + t • e) (M + p • e) / dist (M + s • b) (M + n • b) = r) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (h k : ℝ), det2 u v ≠ 0 → 0 < h → 0 < k → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, h < n → k < p → Ha.Ln M u v (M + h • u + k • v) n p →
        dist (M + k • v) (M + p • v) / dist (M + h • u) (M + n • u) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + h • u) (M + k • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c49_uniq :
  ∀ (M b e : Pt) (s t : ℝ), Hb.fr b e → 0 < s → 0 < t →
    (∀ n p : ℝ, s < n → t < p → Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} →
      dist (M + t • e) (M + p • e) * dist (M + s • b) (M + n • b) =
        dist (M + t • e) (M + s • b + t • e) * dist (M + s • b + t • e) (M + s • b)) ∧
    ∀ r : ℝ, 0 < r → ∃! n : ℝ, ∃ p : ℝ, s < n ∧ t < p ∧
      Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} ∧
      dist (M + t • e) (M + p • e) / dist (M + s • b) (M + n • b) = r := by
  intro M b e s t ⟨hb, he, hD⟩ hs ht
  have dZH : dist (M + t • e) (M + s • b + t • e) = s := by
    rw [dist_eq_norm, show M + t • e - (M + s • b + t • e) = (-s) • b by module, norm_smul, hb, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos hs]
  have dHΓ : dist (M + s • b + t • e) (M + s • b) = t := by
    rw [dist_eq_norm, show M + s • b + t • e - (M + s • b) = t • e by abel, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_pos ht]
  simp only [Hb.col_iff hD, Hb.dl hb, Hb.dl he, dZH, dHΓ]
  refine ⟨?_, ?_⟩
  · intro n p h1 h2 h3
    rw [abs_of_neg (by linarith : t - p < 0), abs_of_neg (by linarith : s - n < 0)]
    linear_combination h3
  · intro r hr
    have hst : 0 < s * t / r := by positivity
    set q := Real.sqrt (s * t / r) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 hst
    have hq2 : q ^ 2 = s * t / r := Real.sq_sqrt hst.le
    refine ⟨s + q, ⟨t + s * t / q, by linarith, by linarith [div_pos (mul_pos hs ht) hq0], ?_, ?_⟩, ?_⟩
    · field_simp; ring
    · rw [show t - (t + s * t / q) = -(s * t / q) by ring, show s - (s + q) = -q by ring, abs_neg, abs_neg,
        abs_of_pos (div_pos (mul_pos hs ht) hq0), abs_of_pos hq0, div_div, ← sq, hq2]
      field_simp
    · rintro n ⟨p, h1, h2, h3, h4⟩
      rw [abs_of_neg (by linarith : t - p < 0), abs_of_neg (by linarith : s - n < 0), neg_div_neg_eq,
        div_eq_iff (by linarith)] at h4
      have e3 : (n - s) ^ 2 = s * t / r := by
        rw [eq_div_iff hr.ne']; linear_combination h3 + (n - s) * h4
      have : n - s = q := by rw [hq, ← e3, Real.sqrt_sq (by linarith)]
      linarith

theorem c49_true : c49 := by
  refine ⟨fun M b e s t hfr hs ht =>
    ⟨(c49_uniq M b e s t hfr hs ht).1, fun r hr => ((c49_uniq M b e s t hfr hs ht).2 r hr).exists⟩, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ h k hD hh hk ha hb n p _ _ hL hR
  exact anal_ptZ hD hk.ne' hh.ne' ha hb hL hR

/-- apollonius-cutting-off-of-a-ratio-ii-7-2 (Lib. II, Loc. 7, Cas. 2): "Let `HK` be drawn according to the second
case, cutting off the given ratio `ΓΛ` to `KZ`. … the rectangle `ΓΛ` by `KZ` is equal to the rectangle `ΓM` by
`MZ` … the square on `KZ` is given … Since `MΓ` is greater than `ΓΛ` and `MZ` less than `KZ` … the ratio to be
constructed must be less than `ΓM` to `MZ`" and its composition: "the line `KH` solves the problem, and I say it
alone." `ΓN · PZ = ΓM · MZ` and `ΓN : PZ < ΓM : MZ` for the lines of the case (`N` between `Γ` and `M`, `P` beyond `M` on `MΔ`); every ratio less than `ΓM : MZ` is cut off by exactly one such line. In half a's frame: `Γ = M + h • u`, `Z = M + k • v`. Every line of the case cutting off the given ratio has its points `N`, `P` constructible from the data (the analysis's "given in position", R14; stated in the frame `M, u, v` of half a, `Ha`). -/
def c50 : Prop :=
  (∀ (M b e : Pt) (s t : ℝ), Hb.fr b e → 0 < s → 0 < t →
      (∀ n p : ℝ, 0 < n → n < s → p < 0 → Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} →
        dist (M + s • b) (M + n • b) * dist (M + p • e) (M + t • e) = dist (M + s • b) M * dist M (M + t • e) ∧
        dist (M + s • b) (M + n • b) / dist (M + p • e) (M + t • e) < dist (M + s • b) M / dist M (M + t • e)) ∧
      ∀ r : ℝ, 0 < r → r < dist (M + s • b) M / dist M (M + t • e) →
        ∃! n : ℝ, ∃ p : ℝ, 0 < n ∧ n < s ∧ p < 0 ∧ Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} ∧
          dist (M + s • b) (M + n • b) / dist (M + p • e) (M + t • e) = r) ∧
  ∀ (M u v a₁ a₂ b₁ b₂ : Pt) (h k : ℝ), det2 u v ≠ 0 → 0 < h → 0 < k → a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∀ n p : ℝ, 0 < n → n < h → p < 0 → Ha.Ln M u v (M + h • u + k • v) n p →
        Ha.R (M + h • u) (M + k • v) (M + n • u) (M + p • v) = dist a₁ a₂ / dist b₁ b₂ →
        Ha.Con M u v (M + h • u) (M + k • v) (M + h • u + k • v) a₁ a₂ b₁ b₂ n p

private theorem c50_uniq :
  ∀ (M b e : Pt) (s t : ℝ), Hb.fr b e → 0 < s → 0 < t →
    (∀ n p : ℝ, 0 < n → n < s → p < 0 → Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} →
      dist (M + s • b) (M + n • b) * dist (M + p • e) (M + t • e) = dist (M + s • b) M * dist M (M + t • e) ∧
      dist (M + s • b) (M + n • b) / dist (M + p • e) (M + t • e) < dist (M + s • b) M / dist M (M + t • e)) ∧
    ∀ r : ℝ, 0 < r → r < dist (M + s • b) M / dist M (M + t • e) →
      ∃! n : ℝ, ∃ p : ℝ, 0 < n ∧ n < s ∧ p < 0 ∧ Collinear ℝ {M + s • b + t • e, M + n • b, M + p • e} ∧
        dist (M + s • b) (M + n • b) / dist (M + p • e) (M + t • e) = r := by
  intro M b e s t ⟨hb, he, hD⟩ hs ht
  simp only [Hb.col_iff hD, Hb.dl hb, Hb.dl he, Hb.dM1 hb, Hb.dM2 he, abs_of_pos hs, abs_of_pos ht]
  refine ⟨?_, ?_⟩
  · intro n p h1 h2 h3 h4
    rw [abs_of_pos (by linarith : 0 < s - n), abs_of_neg (by linarith : p - t < 0)]
    refine ⟨by linear_combination h4, ?_⟩
    rw [div_lt_div_iff₀ (by linarith) ht]
    nlinarith [mul_pos h1 ht, mul_neg_of_pos_of_neg hs h3]
  · intro r hr hr2
    have hrt : r * t < s := (lt_div_iff₀ ht).1 hr2
    have hrst : 0 < r * s * t := by positivity
    set q := Real.sqrt (r * s * t) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 hrst
    have hq2 : q ^ 2 = r * s * t := Real.sq_sqrt hrst.le
    have hqs : q < s := by nlinarith [mul_pos hs hs]
    have hst : t < s * t / q := by rw [lt_div_iff₀ hq0]; nlinarith
    refine ⟨s - q, ⟨t - s * t / q, by linarith, by linarith, by linarith, ?_, ?_⟩, ?_⟩
    · field_simp; ring
    · rw [show s - (s - q) = q by ring, show t - s * t / q - t = -(s * t / q) by ring, abs_neg,
        abs_of_pos hq0, abs_of_pos (by linarith), div_div_eq_mul_div, ← sq, hq2]
      field_simp
    · rintro n ⟨p, h1, h2, h3, h4, h5⟩
      rw [abs_of_pos (by linarith : 0 < s - n), abs_of_neg (by linarith : p - t < 0),
        div_eq_iff (by linarith)] at h5
      have e3 : (s - n) ^ 2 = r * s * t := by linear_combination r * h4 + (s - n) * h5
      have : s - n = q := by rw [hq, ← e3, Real.sqrt_sq (by linarith)]
      linarith

theorem c50_true : c50 := by
  refine ⟨c50_uniq, ?_⟩
  intro M u v a₁ a₂ b₁ b₂ h k hD hh hk ha hb n p _ _ _ hL hR
  exact anal_ptG hD hk.ne' hh.ne' ha hb hL hR

end OldestOpen.Listed.r4u03
