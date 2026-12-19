import Mathlib
import OldestOpen.Euclid.Basic
import OldestOpen.Euclid.BookI

/-!
# r4u02, half b: Apollonius, *Cutting off of a Ratio* (Halley's Latin, 1706): Book I, Loci 6–7; Book II, Locus 1

Conventions (not fixed by the rules):
* The plane is `Pt` of `Euclid/Basic.lean`. `Hb.pt O W x = O + x • (W - O)` is the point with coordinate `x` on the
  line `OW` (`x = 0` at `O`, `x = 1` at `W`); every point of that line has exactly one coordinate.
* Book I, Loci 6–7. The given lines meet at the given point `E`; `A` is a point of the line `AB`, so `x > 0` is
  the ray `EA` and `x < 0` the ray `EB`. The other line passes through `E` and the given point `Z`: `y > 1` is the
  ray `ZΓ` (beyond `Z`, away from `E`), `0 < y < 1` the segment `ZE`, `y < 0` the part beyond `E` (`ZΔ`).
  `A - E` and `Z - E` are linearly independent (two distinct lines). The given point is
  `H = Θ + h • (A - E)` with `Θ = pt E Z θ`, `θ, h > 0` (`Hb.CfgI`): `H` lies inside the angle `AEΓ` and the
  parallel `HΘ` to `AE` meets `EZ` at `Θ`. Locus 6 is `θ > 1` (`Z` between `E` and `Θ`), Locus 7 is `θ < 1`
  (`Θ` between `E` and `Z`). Every point inside the angle has such `θ, h`.
* A line through `H` meeting the two lines at `X = pt E A x` and `Y = pt E Z y` is `Hb.Tr E A Z H x y`
  (`X ≠ Y` and `H` on the line `XY`); the ratio it cuts off is `EX : ZY` (`Hb.rat`). A line through `H` is fixed
  by its point `Y`, so a set of lines is given as the set of the coordinates `y` (`Hb.SI`: the lines of a case
  that cut off the ratio `ρ`). The four cases are named by the two segments, as in the text.
* "Nearer" lines: of two lines of one case on the same side of the extreme line, the nearer is the one whose
  point on `EZ` lies between the extreme line's point and the other's.
* Each problem ("to draw through `H` a line cutting off a given ratio") is stated as the existence and number of
  such lines, together with their constructibility with straightedge and compass (R6; the analyses reduce them to
  applications of areas): `Hb.ConI`, `Hb.ConII` say that every line of the case cutting off a ratio given as the
  ratio of two segments `M₁M₂ : N₁N₂` has its point on `EZ` (Book II: on `AB`) constructible from the given points
  and the ends of the two segments. Elsewhere the given ratio is any positive real.
* Book II, Locus 1. The lines `AB`, `ΔE` meet at `M`; `Γ` lies on `AB` and `Z` on `ΔE`, both other than `M`.
  Points `pt M Γ s` and `pt M Z t`: `s < 1` is the ray `ΓB` (from `Γ` through `M`), `s > 1` the ray `ΓA`
  (beyond `Γ`), `0 < s < 1` the segment `ΓM`; `t > 1` the ray `ZE` (beyond `Z`), `0 < t < 1` the segment
  `ZM`, `t < 1` the ray `ZΔ` (from `Z` through `M`). `H = M + α • (M - Z) + β • (M - Γ)`, `α, β > 0`: `H` lies
  inside the angle `ΔMB`, vertical to the angle `ΓMZ` (`Hb.CfgII`). The ratio is `ΓN : ZP` (`Hb.rat2`), `N` on
  `AB`, `P` on `ΔE`. Uniqueness of a line is stated through one of its two points (the other is then fixed).
-/

namespace OldestOpen.Listed.r4u02

open OldestOpen.Euclid

namespace Hb

/-- The point with coordinate `x` on the line `OW`. -/
noncomputable def pt (O W : Pt) (x : ℝ) : Pt := O + x • (W - O)

/-- A line through `H` meeting the line `OW₁` at `pt O W₁ x` and the line `OW₂` at `pt O W₂ y`. -/
def Tr (O W₁ W₂ H : Pt) (x y : ℝ) : Prop :=
  pt O W₁ x ≠ pt O W₂ y ∧ ∃ t : ℝ, H = pt O W₁ x + t • (pt O W₂ y - pt O W₁ x)

/-- Book I: the ratio `EX : ZY` cut off by the line through `X = pt E A x`, `Y = pt E Z y`. -/
noncomputable def rat (O W₁ W₂ : Pt) (x y : ℝ) : ℝ := dist O (pt O W₁ x) / dist W₂ (pt O W₂ y)

/-- Book II: the ratio `ΓN : ZP` cut off by the line through `N = pt M Γ s`, `P = pt M Z t`. -/
noncomputable def rat2 (O W₁ W₂ : Pt) (x y : ℝ) : ℝ := dist W₁ (pt O W₁ x) / dist W₂ (pt O W₂ y)

/-- Book I, Loci 6–7: lines `EA`, `EZ` distinct; `H = Θ + h (A − E)`, `Θ = pt E Z θ`, `θ, h > 0`. -/
def CfgI (E A Z H : Pt) (θ h : ℝ) : Prop :=
  LinearIndependent ℝ ![A - E, Z - E] ∧ 0 < θ ∧ 0 < h ∧ H = pt E Z θ + h • (A - E)

/-- Book II, Locus 1: lines `MΓ`, `MZ` distinct; `H` inside the angle vertical to `ΓMZ`. -/
def CfgII (M Γ Z H : Pt) (α β : ℝ) : Prop :=
  LinearIndependent ℝ ![Γ - M, Z - M] ∧ 0 < α ∧ 0 < β ∧ H = M + α • (M - Z) + β • (M - Γ)

/-- Book I: the points `y` of the lines of the case `P` that cut off the ratio `ρ`. -/
def SI (E A Z H : Pt) (P : ℝ → ℝ → Prop) (ρ : ℝ) : Set ℝ :=
  {y | ∃ x, Tr E A Z H x y ∧ P x y ∧ rat E A Z x y = ρ}

noncomputable def G (θ y : ℝ) : ℝ := |y| / (|y - θ| * |1 - y|)
def Q1 (κ θ y : ℝ) : ℝ := κ * y ^ 2 + (-(1 + κ * (1 + θ))) * y + κ * θ
def Q2 (κ θ y : ℝ) : ℝ := κ * y ^ 2 + (1 - κ * (1 + θ)) * y + κ * θ

lemma tr_iff {O W₁ W₂ H : Pt} {a b : ℝ} (hli : LinearIndependent ℝ ![W₁ - O, W₂ - O])
    (hH : H = O + a • (W₂ - O) + b • (W₁ - O)) (ha : a ≠ 0) (hb : b ≠ 0) (x y : ℝ) :
    Tr O W₁ W₂ H x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ b * y + a * x = x * y := by
  rw [LinearIndependent.pair_iff] at hli
  unfold Tr pt
  constructor
  · rintro ⟨-, t, ht⟩
    have e : (b - x + t * x) • (W₁ - O) + (a - t * y) • (W₂ - O)
        = (O + a • (W₂ - O) + b • (W₁ - O))
          - (O + x • (W₁ - O) + t • (O + y • (W₂ - O) - (O + x • (W₁ - O)))) := by module
    rw [← hH, ← ht, sub_self] at e
    obtain ⟨e1, e2⟩ := hli _ _ e
    refine ⟨?_, ?_, ?_⟩
    · intro hx; apply hb; rw [hx] at e1; linarith
    · intro hy; apply ha; rw [hy] at e2; linarith
    · linear_combination y * e1 + x * e2
  · rintro ⟨hx, hy, he⟩
    refine ⟨fun heq => hx ?_, a / y, ?_⟩
    · have e : x • (W₁ - O) + (-y) • (W₂ - O) = (O + x • (W₁ - O)) - (O + y • (W₂ - O)) := by module
      rw [heq, sub_self] at e
      exact (hli _ _ e).1
    · have c1 : b - x + a / y * x = 0 := by
        have : a / y * x * y = a * x := by field_simp
        have h2 : (b - x + a / y * x) * y = 0 := by linear_combination he + this
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact h3
        · exact absurd h3 hy
      have c2 : a - a / y * y = 0 := by rw [div_mul_cancel₀ a hy, sub_self]
      have e : (O + a • (W₂ - O) + b • (W₁ - O))
          - (O + x • (W₁ - O) + (a / y) • (O + y • (W₂ - O) - (O + x • (W₁ - O))))
          = (b - x + a / y * x) • (W₁ - O) + (a - a / y * y) • (W₂ - O) := by module
      rw [c1, c2, zero_smul, zero_smul, add_zero, sub_eq_zero] at e
      rw [hH]; exact e

lemma d_pp (O W : Pt) (a b : ℝ) : dist (pt O W a) (pt O W b) = |a - b| * ‖W - O‖ := by
  rw [dist_eq_norm, show pt O W a - pt O W b = (a - b) • (W - O) by unfold pt; module, norm_smul,
    Real.norm_eq_abs]

lemma d_Op (O W : Pt) (b : ℝ) : dist O (pt O W b) = |b| * ‖W - O‖ := by
  rw [dist_eq_norm, show O - pt O W b = (-b) • (W - O) by unfold pt; module, norm_smul,
    Real.norm_eq_abs, abs_neg]

lemma d_pO (O W : Pt) (a : ℝ) : dist (pt O W a) O = |a| * ‖W - O‖ := by rw [dist_comm, d_Op]

lemma d_Wp (O W : Pt) (b : ℝ) : dist W (pt O W b) = |1 - b| * ‖W - O‖ := by
  rw [dist_eq_norm, show W - pt O W b = (1 - b) • (W - O) by unfold pt; module, norm_smul,
    Real.norm_eq_abs]

lemma d_pW (O W : Pt) (a : ℝ) : dist (pt O W a) W = |1 - a| * ‖W - O‖ := by rw [dist_comm, d_Wp]

lemma d_OW (O W : Pt) : dist O W = ‖W - O‖ := by rw [dist_comm, dist_eq_norm]

lemma d_WO (O W : Pt) : dist W O = ‖W - O‖ := dist_eq_norm W O

lemma d_ΘH (O W V : Pt) (a h : ℝ) : dist (pt O W a) (pt O W a + h • V) = |h| * ‖V‖ := by
  rw [dist_eq_norm, show pt O W a - (pt O W a + h • V) = (-h) • V by module, norm_smul,
    Real.norm_eq_abs, abs_neg]

/-! ### Real lemmas -/

lemma quad_form {a b c y₁ y₂ : ℝ} (h₁ : a * y₁ ^ 2 + b * y₁ + c = 0) (h₂ : a * y₂ ^ 2 + b * y₂ + c = 0)
    (hne : y₁ ≠ y₂) (z : ℝ) : a * z ^ 2 + b * z + c = a * (z - y₁) * (z - y₂) := by
  have hb : b = -a * (y₁ + y₂) := by
    have : (y₁ - y₂) * (a * (y₁ + y₂) + b) = 0 := by linear_combination h₁ - h₂
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  have hc : c = a * y₁ * y₂ := by rw [hb] at h₁; linear_combination h₁
  rw [hb, hc]; ring

lemma one_between {a b c l r : ℝ} (hlr : l ≤ r)
    (h : (a * l ^ 2 + b * l + c) * (a * r ^ 2 + b * r + c) < 0) :
    ∃ y₀, l < y₀ ∧ y₀ < r ∧ a * y₀ ^ 2 + b * y₀ + c = 0 ∧
      ∀ y, l < y → y < r → a * y ^ 2 + b * y + c = 0 → y = y₀ := by
  have hcont : ContinuousOn (fun y : ℝ => a * y ^ 2 + b * y + c) (Set.Icc l r) := by fun_prop
  have hex : ∃ y₀, l < y₀ ∧ y₀ < r ∧ a * y₀ ^ 2 + b * y₀ + c = 0 := by
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨y, ⟨hl, hr⟩, hy⟩ := intermediate_value_Ioo' hlr hcont (Set.mem_Ioo.2 ⟨h2, h1⟩)
      exact ⟨y, hl, hr, hy⟩
    · obtain ⟨y, ⟨hl, hr⟩, hy⟩ := intermediate_value_Ioo hlr hcont (Set.mem_Ioo.2 ⟨h1, h2⟩)
      exact ⟨y, hl, hr, hy⟩
  obtain ⟨y₀, h1, h2, h3⟩ := hex
  refine ⟨y₀, h1, h2, h3, fun y hl hr hy => ?_⟩
  by_contra hne
  have e := quad_form hy h3 hne
  rw [e l, e r] at h
  have e1 : 0 < (l - y) * (l - y₀) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have e2 : 0 < (r - y) * (r - y₀) := mul_pos (by linarith) (by linarith)
  have : a * (l - y) * (l - y₀) * (a * (r - y) * (r - y₀))
      = a ^ 2 * ((l - y) * (l - y₀) * ((r - y) * (r - y₀))) := by ring
  rw [this] at h
  exact absurd h (not_lt.2 (mul_nonneg (sq_nonneg a) (mul_pos e1 e2).le))

lemma one_above {a b c l : ℝ} (ha : 0 < a) (hl : a * l ^ 2 + b * l + c < 0) :
    ∃ y₀, l < y₀ ∧ a * y₀ ^ 2 + b * y₀ + c = 0 ∧ ∀ y, l < y → a * y ^ 2 + b * y + c = 0 → y = y₀ := by
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + (|a * l ^ 2 + b * l + c| + |2 * a * l + b|) / a := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    have : 0 ≤ (|a * l ^ 2 + b * l + c| + |2 * a * l + b|) / a := div_nonneg (by positivity) ha.le
    linarith
  have had : a * d = a + (|a * l ^ 2 + b * l + c| + |2 * a * l + b|) := by
    rw [hd, mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ ha.ne']
  have hr : 0 < a * (l + d) ^ 2 + b * (l + d) + c := by
    have e : a * (l + d) ^ 2 + b * (l + d) + c
        = (a * l ^ 2 + b * l + c) + d * (2 * a * l + b) + d * (a * d) := by ring
    rw [e, had]
    have h1 : 0 ≤ d * ((2 * a * l + b) + |2 * a * l + b|) :=
      mul_nonneg (by linarith) (by linarith [neg_abs_le (2 * a * l + b)])
    have h2 : 0 ≤ (d - 1) * |a * l ^ 2 + b * l + c| := mul_nonneg (by linarith) (abs_nonneg _)
    have h3 : 0 < d * a := mul_pos (by linarith) ha
    have e2 : (a * l ^ 2 + b * l + c) + d * (2 * a * l + b)
          + d * (a + (|a * l ^ 2 + b * l + c| + |2 * a * l + b|))
        = ((a * l ^ 2 + b * l + c) + |a * l ^ 2 + b * l + c|) + (d - 1) * |a * l ^ 2 + b * l + c|
          + d * ((2 * a * l + b) + |2 * a * l + b|) + d * a := by ring
    rw [e2]
    linarith [neg_abs_le (a * l ^ 2 + b * l + c)]
  obtain ⟨y₀, h1, -, h3, -⟩ := one_between (a := a) (b := b) (c := c) (l := l) (r := l + d)
    (by linarith) (mul_neg_of_neg_of_pos hl hr)
  refine ⟨y₀, h1, h3, fun y hy hy0 => ?_⟩
  by_contra hne
  have e := quad_form hy0 h3 hne l
  have : 0 < a * (l - y) * (l - y₀) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (by linarith)) (by linarith)
  linarith

lemma one_below {a b c r : ℝ} (ha : 0 < a) (hr : a * r ^ 2 + b * r + c < 0) :
    ∃ y₀, y₀ < r ∧ a * y₀ ^ 2 + b * y₀ + c = 0 ∧ ∀ y, y < r → a * y ^ 2 + b * y + c = 0 → y = y₀ := by
  obtain ⟨z, hz, hz0, hu⟩ := one_above (a := a) (b := -b) (c := c) (l := -r) ha
    (by have e : a * (-r) ^ 2 + -b * (-r) + c = a * r ^ 2 + b * r + c := by ring
        rw [e]; exact hr)
  refine ⟨-z, by linarith, by linear_combination hz0, fun y hy hy0 => ?_⟩
  have := hu (-y) (by linarith) (by linear_combination hy0)
  linarith

lemma set_above {Q : ℝ → ℝ} {a b c l : ℝ} (hQ : ∀ y, Q y = a * y ^ 2 + b * y + c) (ha : 0 < a)
    (hl : Q l < 0) : ∃ y₀, {y | l < y ∧ Q y = 0} = {y₀} := by
  rw [hQ] at hl
  obtain ⟨y₀, h1, h2, h3⟩ := one_above ha hl
  refine ⟨y₀, Set.ext fun y => ?_⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hQ]
  constructor
  · rintro ⟨hy, hy0⟩; exact h3 y hy hy0
  · rintro rfl; exact ⟨h1, h2⟩

lemma set_between {Q : ℝ → ℝ} {a b c l r : ℝ} (hQ : ∀ y, Q y = a * y ^ 2 + b * y + c) (hlr : l ≤ r)
    (h : Q l * Q r < 0) : ∃ y₀, {y | l < y ∧ y < r ∧ Q y = 0} = {y₀} := by
  rw [hQ, hQ] at h
  obtain ⟨y₀, h1, h2, h3, h4⟩ := one_between hlr h
  refine ⟨y₀, Set.ext fun y => ?_⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hQ]
  constructor
  · rintro ⟨hl, hr, hy0⟩; exact h4 y hl hr hy0
  · rintro rfl; exact ⟨h1, h2, h3⟩

lemma Q1_θ (κ θ : ℝ) : Q1 κ θ θ = -θ := by unfold Q1; ring
lemma Q1_one (κ θ : ℝ) : Q1 κ θ 1 = -1 := by unfold Q1; ring
lemma Q1_zero (κ θ : ℝ) : Q1 κ θ 0 = κ * θ := by unfold Q1; ring
lemma Q2_θ (κ θ : ℝ) : Q2 κ θ θ = θ := by unfold Q2; ring
lemma Q2_one (κ θ : ℝ) : Q2 κ θ 1 = 1 := by unfold Q2; ring
lemma Q2_zero (κ θ : ℝ) : Q2 κ θ 0 = κ * θ := by unfold Q2; ring
lemma Q2_m (κ s y : ℝ) : Q2 κ (s ^ 2) y = κ * (y - s) ^ 2 + (1 - κ * (1 - s) ^ 2) * y := by
  unfold Q2; ring
lemma Q2_p (κ s y : ℝ) : Q2 κ (s ^ 2) y = κ * (y + s) ^ 2 + (1 - κ * (1 + s) ^ 2) * y := by
  unfold Q2; ring

/-- Case "between θ and 1" (Q2): the three regimes. -/
lemma C2_reg {κ s l r : ℝ} (hκ : 0 < κ) (hl0 : 0 < l) (hls : l < s) (hsr : s < r)
    (hQl : 0 < Q2 κ (s ^ 2) l) (hQr : 0 < Q2 κ (s ^ 2) r) :
    (κ * (1 - s) ^ 2 = 1 → {y | l < y ∧ y < r ∧ Q2 κ (s ^ 2) y = 0} = {s}) ∧
    (κ * (1 - s) ^ 2 < 1 → {y | l < y ∧ y < r ∧ Q2 κ (s ^ 2) y = 0} = ∅) ∧
    (1 < κ * (1 - s) ^ 2 → ∃ y₁ y₂, y₁ < s ∧ s < y₂ ∧
      {y | l < y ∧ y < r ∧ Q2 κ (s ^ 2) y = 0} = {y₁, y₂}) := by
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · ext y
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Q2_m, hk, sub_self, zero_mul, add_zero]
    constructor
    · rintro ⟨-, -, hy⟩
      rcases mul_eq_zero.1 hy with h | h
      · exact absurd h hκ.ne'
      · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    · rintro rfl
      exact ⟨hls, hsr, by ring⟩
  · ext y
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hl _ hy
    rw [Q2_m] at hy
    have h1 : 0 < (1 - κ * (1 - s) ^ 2) * y := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ κ * (y - s) ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
    linarith
  · have hQs : Q2 κ (s ^ 2) s < 0 := by
      have e : Q2 κ (s ^ 2) s = (1 - κ * (1 - s) ^ 2) * s := by rw [Q2_m]; ring
      rw [e]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨y₁, h11, h12, h13, hu1⟩ := one_between (a := κ) (b := 1 - κ * (1 + s ^ 2))
      (c := κ * s ^ 2) hls.le (mul_neg_of_pos_of_neg hQl hQs)
    obtain ⟨y₂, h21, h22, h23, hu2⟩ := one_between (a := κ) (b := 1 - κ * (1 + s ^ 2))
      (c := κ * s ^ 2) hsr.le (mul_neg_of_neg_of_pos hQs hQr)
    refine ⟨y₁, y₂, h12, h21, ?_⟩
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hl, hr, hy⟩
      rcases lt_trichotomy y s with h | h | h
      · exact Or.inl (hu1 y hl h hy)
      · rw [h] at hy; exact absurd hy hQs.ne
      · exact Or.inr (hu2 y h hr hy)
    · rintro (h | h) <;> rw [h]
      · exact ⟨h11, by linarith, h13⟩
      · exact ⟨by linarith, h22, h23⟩

/-- Case "beyond E" (Q2 on y < 0): the three regimes. -/
lemma C4_reg {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    (κ * (1 + s) ^ 2 = 1 → {y | y < 0 ∧ Q2 κ (s ^ 2) y = 0} = {-s}) ∧
    (1 < κ * (1 + s) ^ 2 → {y | y < 0 ∧ Q2 κ (s ^ 2) y = 0} = ∅) ∧
    (κ * (1 + s) ^ 2 < 1 → ∃ y₁ y₂, y₁ < -s ∧ -s < y₂ ∧
      {y | y < 0 ∧ Q2 κ (s ^ 2) y = 0} = {y₁, y₂}) := by
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · ext y
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Q2_p, hk, sub_self, zero_mul, add_zero]
    constructor
    · rintro ⟨-, hy⟩
      rcases mul_eq_zero.1 hy with h | h
      · exact absurd h hκ.ne'
      · have := pow_eq_zero_iff two_ne_zero |>.1 h
        linarith
    · rintro rfl
      exact ⟨by linarith, by ring⟩
  · ext y
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hy0
    rw [Q2_p] at hy0
    have h1 : 0 < (1 - κ * (1 + s) ^ 2) * y := mul_pos_of_neg_of_neg (by linarith) hy
    have h2 : 0 ≤ κ * (y + s) ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
    linarith
  · have hQs : Q2 κ (s ^ 2) (-s) < 0 := by
      have e : Q2 κ (s ^ 2) (-s) = (1 - κ * (1 + s) ^ 2) * (-s) := by rw [Q2_p]; ring
      rw [e]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hQ0 : 0 < Q2 κ (s ^ 2) 0 := by rw [Q2_zero]; exact mul_pos hκ (pow_pos hs 2)
    obtain ⟨y₁, h11, h13, hu1⟩ := one_below (a := κ) (b := 1 - κ * (1 + s ^ 2))
      (c := κ * s ^ 2) hκ hQs
    obtain ⟨y₂, h21, h22, h23, hu2⟩ := one_between (a := κ) (b := 1 - κ * (1 + s ^ 2))
      (c := κ * s ^ 2) (l := -s) (r := 0) (by linarith) (mul_neg_of_neg_of_pos hQs hQ0)
    refine ⟨y₁, y₂, h11, h21, ?_⟩
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy, hy0⟩
      rcases lt_trichotomy y (-s) with h | h | h
      · exact Or.inl (hu1 y h hy0)
      · rw [h] at hy0; exact absurd hy0 hQs.ne
      · exact Or.inr (hu2 y h hy hy0)
    · rintro (h | h) <;> rw [h]
      · exact ⟨by linarith, h13⟩
      · exact ⟨h22, h23⟩

lemma kap_gt {c m ρ : ℝ} (hc : 0 < c) (hm : 0 < m) : 1 < ρ / c * m ↔ c / m < ρ := by
  rw [div_mul_eq_mul_div, one_lt_div hc, div_lt_iff₀ hm]

lemma kap_lt {c m ρ : ℝ} (hc : 0 < c) (hm : 0 < m) : ρ / c * m < 1 ↔ ρ < c / m := by
  rw [div_mul_eq_mul_div, div_lt_one hc, lt_div_iff₀ hm]

lemma kap_eq {c m ρ : ℝ} (hc : 0 < c) (hm : 0 < m) : ρ / c * m = 1 ↔ ρ = c / m := by
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hc.ne', eq_div_iff hm.ne']

lemma G_out {θ y : ℝ} (hy : 0 < y) (hD : 0 < (y - θ) * (y - 1)) :
    G θ y = y / ((y - θ) * (y - 1)) := by
  unfold G
  rw [← abs_mul, abs_of_pos hy, show (y - θ) * (1 - y) = -((y - θ) * (y - 1)) by ring, abs_neg,
    abs_of_pos hD]

lemma G_in {θ y : ℝ} (hy : 0 < y) (hD : 0 < (y - θ) * (1 - y)) :
    G θ y = y / ((y - θ) * (1 - y)) := by
  unfold G; rw [← abs_mul, abs_of_pos hy, abs_of_pos hD]

lemma G_neg {θ y : ℝ} (hθ : 0 < θ) (hy : y < 0) : G θ y = -y / ((θ - y) * (1 - y)) := by
  unfold G
  rw [abs_of_neg hy, abs_sub_comm y θ, abs_of_pos (by linarith : (0:ℝ) < θ - y),
    abs_of_pos (by linarith : (0:ℝ) < 1 - y)]

lemma eq_iff_aux {c ρ n D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    c * (n / D) = ρ ↔ ρ / c * D - n = 0 := by
  rw [mul_div_assoc', div_eq_iff hD.ne', sub_eq_zero, div_mul_eq_mul_div, div_eq_iff hc.ne']
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

lemma geq_out {c ρ θ y : ℝ} (hc : 0 < c) (hy : 0 < y) (hD : 0 < (y - θ) * (y - 1)) :
    c * G θ y = ρ ↔ Q1 (ρ / c) θ y = 0 := by
  rw [G_out hy hD, eq_iff_aux hc hD]
  unfold Q1
  constructor <;> intro h <;> linear_combination h

lemma geq_in {c ρ θ y : ℝ} (hc : 0 < c) (hy : 0 < y) (hD : 0 < (y - θ) * (1 - y)) :
    c * G θ y = ρ ↔ Q2 (ρ / c) θ y = 0 := by
  rw [G_in hy hD, eq_iff_aux hc hD]
  unfold Q2
  constructor <;> intro h <;> linear_combination (-1 : ℝ) * h

lemma geq_neg {c ρ θ y : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hy : y < 0) :
    c * G θ y = ρ ↔ Q2 (ρ / c) θ y = 0 := by
  rw [G_neg hθ hy, eq_iff_aux hc (mul_pos (by linarith) (by linarith))]
  unfold Q2
  constructor <;> intro h <;> linear_combination h

lemma xpos {h y θ : ℝ} (hh : 0 < h) :
    0 < h * y / (y - θ) ↔ (0 < y ∧ θ < y ∨ y < 0 ∧ y < θ) := by
  rw [div_pos_iff, sub_pos, sub_neg]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by nlinarith, h2⟩
    · exact Or.inr ⟨by nlinarith, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨mul_pos hh h1, h2⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hh h1, h2⟩

lemma xneg {h y θ : ℝ} (hh : 0 < h) :
    h * y / (y - θ) < 0 ↔ (0 < y ∧ y < θ ∨ y < 0 ∧ θ < y) := by
  rw [div_neg_iff, sub_pos, sub_neg]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by nlinarith, h2⟩
    · exact Or.inr ⟨by nlinarith, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨mul_pos hh h1, h2⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hh h1, h2⟩

/-- `G` at the point beyond `E`. -/
lemma G4_val {s : ℝ} (hs : 0 < s) : G (s ^ 2) (-s) = 1 / (1 + s) ^ 2 := by
  have hD : 0 < (s ^ 2 - -s) * (1 - -s) := mul_pos (by nlinarith) (by linarith)
  have hm : (0:ℝ) < (1 + s) ^ 2 := pow_pos (by linarith) 2
  rw [G_neg (θ := s ^ 2) (y := -s) (pow_pos hs 2) (by linarith), div_eq_div_iff hD.ne' hm.ne']
  ring

lemma G4_lt {s y : ℝ} (hs : 0 < s) (hy : y < 0) (hne : y ≠ -s) : G (s ^ 2) y < 1 / (1 + s) ^ 2 := by
  have hD : 0 < (s ^ 2 - y) * (1 - y) := mul_pos (by nlinarith) (by linarith)
  have hm : (0:ℝ) < (1 + s) ^ 2 := pow_pos (by linarith) 2
  rw [G_neg (pow_pos hs 2) hy, div_lt_div_iff₀ hD hm]
  have hne' : y + s ≠ 0 := fun h0 => hne (by linarith)
  have : 0 < (y + s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne'))
  have e : 1 * ((s ^ 2 - y) * (1 - y)) - -y * (1 + s) ^ 2 = (y + s) ^ 2 := by ring
  linarith

lemma G4_le {s y : ℝ} (hs : 0 < s) (hy : y < 0) : G (s ^ 2) y ≤ 1 / (1 + s) ^ 2 := by
  by_cases h : y = -s
  · rw [h, G4_val hs] <;> exact le_rfl
  · exact (G4_lt hs hy h).le

lemma G4_near {s y₁ y₂ : ℝ} (hs : 0 < s) (h1 : y₁ < 0) (h2 : y₂ < 0)
    (hc : y₂ < y₁ ∧ y₁ ≤ -s ∨ -s ≤ y₁ ∧ y₁ < y₂) : G (s ^ 2) y₂ < G (s ^ 2) y₁ := by
  have hD1 : 0 < (s ^ 2 - y₁) * (1 - y₁) := mul_pos (by nlinarith) (by linarith)
  have hD2 : 0 < (s ^ 2 - y₂) * (1 - y₂) := mul_pos (by nlinarith) (by linarith)
  rw [G_neg (pow_pos hs 2) h1, G_neg (pow_pos hs 2) h2, div_lt_div_iff₀ hD2 hD1]
  have key : 0 < (y₁ - y₂) * (y₁ * y₂ - s ^ 2) := by
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · apply mul_pos (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right (show s ≤ -y₁ by linarith) (show 0 ≤ -y₂ by linarith),
        mul_lt_mul_of_pos_left (show s < -y₂ by linarith) hs]
    · apply mul_pos_of_neg_of_neg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right (show -y₁ ≤ s by linarith) (show 0 ≤ -y₂ by linarith),
        mul_lt_mul_of_pos_left (show -y₂ < s by linarith) hs]
  have e : -y₁ * ((s ^ 2 - y₂) * (1 - y₂)) - -y₂ * ((s ^ 2 - y₁) * (1 - y₁))
      = (y₁ - y₂) * (y₁ * y₂ - s ^ 2) := by ring
  linarith

lemma G2_val {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) : G (s ^ 2) s = 1 / (1 - s) ^ 2 := by
  have h1 : 0 < (1 - s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hs1))))
  have hD : 0 < (s - s ^ 2) * (1 - s) := by
    have e : (s - s ^ 2) * (1 - s) = s * (1 - s) ^ 2 := by ring
    rw [e]; exact mul_pos hs h1
  rw [G_in hs hD, div_eq_div_iff hD.ne' h1.ne']
  ring

lemma G2_gt {s y : ℝ} (hy : 0 < y) (hD : 0 < (y - s ^ 2) * (1 - y)) (hne : y ≠ s) :
    1 / (1 - s) ^ 2 < G (s ^ 2) y := by
  have hne' : y - s ≠ 0 := sub_ne_zero.2 hne
  have h1 : 0 < (1 - s) ^ 2 := by
    rcases lt_trichotomy s 1 with h | h | h
    · exact pow_pos (by linarith) 2
    · rw [h] at hD; nlinarith [sq_nonneg (y - 1)]
    · have := mul_pos (sub_pos.2 h) (sub_pos.2 h); nlinarith
  rw [G_in hy hD, div_lt_div_iff₀ h1 hD]
  have : 0 < (y - s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne'))
  have e : y * (1 - s) ^ 2 - 1 * ((y - s ^ 2) * (1 - y)) = (y - s) ^ 2 := by ring
  linarith

lemma G2_ge {s y : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) (hy : 0 < y) (hD : 0 < (y - s ^ 2) * (1 - y)) :
    1 / (1 - s) ^ 2 ≤ G (s ^ 2) y := by
  by_cases h : y = s
  · rw [h, G2_val hs hs1] <;> exact le_rfl
  · exact (G2_gt hy hD h).le

lemma G2_near {s y₁ y₂ : ℝ} (hs : 0 < s) (h1 : 0 < y₁) (h2 : 0 < y₂) (hD1 : 0 < (y₁ - s ^ 2) * (1 - y₁))
    (hD2 : 0 < (y₂ - s ^ 2) * (1 - y₂)) (hc : y₂ < y₁ ∧ y₁ ≤ s ∨ s ≤ y₁ ∧ y₁ < y₂) :
    G (s ^ 2) y₁ < G (s ^ 2) y₂ := by
  rw [G_in h1 hD1, G_in h2 hD2, div_lt_div_iff₀ hD1 hD2]
  have key : 0 < (y₂ - y₁) * (y₁ * y₂ - s ^ 2) := by
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩
    · apply mul_pos_of_neg_of_neg (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right b h2.le, mul_lt_mul_of_pos_left (show y₂ < s by linarith) hs]
    · apply mul_pos (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right a h2.le, mul_lt_mul_of_pos_left (show s < y₂ by linarith) hs]
  have e : y₂ * ((y₁ - s ^ 2) * (1 - y₁)) - y₁ * ((y₂ - s ^ 2) * (1 - y₂))
      = (y₂ - y₁) * (y₁ * y₂ - s ^ 2) := by ring
  linarith

lemma cancel_aux {hp q Zl n D : ℝ} (hhp : 0 < hp) (hq : 0 < q) (hZ : 0 < Zl) (hD : 0 < D)
    (e : hp / (Zl * q) = hp / q * (n / D)) : D = n * Zl := by
  rw [div_mul_div_comm, div_eq_div_iff (mul_pos hZ hq).ne' (mul_pos hq hD).ne'] at e
  have : hp * q * (D - n * Zl) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_pos hhp hq).ne'
  · linarith

lemma sqrt4 {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) : √(4 * (s ^ 2 * q * q)) = 2 * s * q := by
  rw [show 4 * (s ^ 2 * q * q) = (2 * s * q) ^ 2 by ring]
  exact Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hs) hq)

lemma sqrt4' {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) : √(4 * (q * (s ^ 2 * q))) = 2 * s * q := by
  rw [show 4 * (q * (s ^ 2 * q)) = (2 * s * q) ^ 2 by ring]
  exact Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hs) hq)

/-! ### Book I -/

section BookI
variable {E A Z H : Pt} {θ h s : ℝ}

lemma cfg_tr (hc : CfgI E A Z H θ h) (x y : ℝ) :
    Tr E A Z H x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ h * y + θ * x = x * y :=
  tr_iff hc.1 hc.2.2.2 hc.2.1.ne' hc.2.2.1.ne' x y

lemma cfg_pq (hc : CfgI E A Z H θ h) : 0 < ‖A - E‖ ∧ 0 < ‖Z - E‖ := by
  have u0 : A - E ≠ 0 := by simpa using hc.1.ne_zero 0
  have v0 : Z - E ≠ 0 := by simpa using hc.1.ne_zero 1
  exact ⟨norm_pos_iff.2 u0, norm_pos_iff.2 v0⟩

lemma cfg_rat (hc : CfgI E A Z H θ h) {x y : ℝ} (ht : Tr E A Z H x y) :
    y ≠ 0 ∧ y ≠ θ ∧ x = h * y / (y - θ) ∧ rat E A Z x y = h * ‖A - E‖ / ‖Z - E‖ * G θ y := by
  obtain ⟨-, hy, he⟩ := (cfg_tr hc x y).1 ht
  have hh := hc.2.2.1
  have hyθ : y ≠ θ := by
    intro hyt
    rw [hyt] at he hy
    have : h * θ = 0 := by linear_combination he
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hh.ne' h1
    · exact hy h1
  have hx : x = h * y / (y - θ) := by
    rw [eq_div_iff (sub_ne_zero.2 hyθ)]; linear_combination (-1 : ℝ) * he
  refine ⟨hy, hyθ, hx, ?_⟩
  unfold rat G
  rw [d_Op, d_Wp, hx, abs_div, abs_mul, abs_of_pos hh]
  ring

lemma cfg_mk (hc : CfgI E A Z H θ h) {y : ℝ} (hy : y ≠ 0) (hyθ : y ≠ θ) :
    Tr E A Z H (h * y / (y - θ)) y := by
  have hh := hc.2.2.1
  have hd : y - θ ≠ 0 := sub_ne_zero.2 hyθ
  rw [cfg_tr hc]
  refine ⟨div_ne_zero (mul_ne_zero hh.ne' hy) hd, hy, ?_⟩
  have key : h * y / (y - θ) * (y - θ) = h * y := div_mul_cancel₀ _ hd
  linear_combination (-1 : ℝ) * key

lemma cfg_S (hc : CfgI E A Z H θ h) (P : ℝ → ℝ → Prop) (I : ℝ → Prop)
    (hPI : ∀ y, y ≠ 0 → y ≠ θ → (P (h * y / (y - θ)) y ↔ I y)) (hI0 : ¬ I 0) (hIθ : ¬ I θ)
    (ρ y : ℝ) : y ∈ SI E A Z H P ρ ↔ I y ∧ h * ‖A - E‖ / ‖Z - E‖ * G θ y = ρ := by
  simp only [SI, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, ht, hP, hr⟩
    obtain ⟨hy, hyθ, hx, hrat⟩ := cfg_rat hc ht
    rw [hx] at hP
    exact ⟨(hPI y hy hyθ).1 hP, by rw [← hrat]; exact hr⟩
  · rintro ⟨hI, hr⟩
    have hy : y ≠ 0 := fun h0 => hI0 (h0 ▸ hI)
    have hyθ : y ≠ θ := fun h0 => hIθ (h0 ▸ hI)
    have ht := cfg_mk hc hy hyθ
    exact ⟨_, ht, (hPI y hy hyθ).2 hI, ((cfg_rat hc ht).2.2.2).trans hr⟩

lemma cpos (hc : CfgI E A Z H θ h) : 0 < h * ‖A - E‖ / ‖Z - E‖ := by
  obtain ⟨hp, hq⟩ := cfg_pq hc
  exact div_pos (mul_pos hc.2.2.1 hp) hq

/-- Locus 6, case 1 (`ZΓ`, `EA`). -/
lemma S6_1 (hc : CfgI E A Z H θ h) (h1 : 1 < θ) (ρ : ℝ) :
    SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ = {y | θ < y ∧ Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) θ y = 0} := by
  have hPI : ∀ y, y ≠ 0 → y ≠ θ → (0 < h * y / (y - θ) ∧ 1 < y ↔ θ < y) := by
    intro y _ _
    rw [xpos hc.2.2.1]
    constructor
    · rintro ⟨(⟨_, h2⟩ | ⟨h2, _⟩), h3⟩
      · exact h2
      · linarith
    · intro h2; exact ⟨Or.inl ⟨by linarith, h2⟩, by linarith⟩
  ext y
  rw [cfg_S hc (fun x y => 0 < x ∧ 1 < y) (fun y => θ < y) hPI (not_lt.2 hc.2.1.le) (lt_irrefl θ)]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hI, hr⟩
    exact ⟨hI, (geq_out (cpos hc) (by linarith) (mul_pos (by linarith) (by linarith))).1 hr⟩
  · rintro ⟨hI, hr⟩
    exact ⟨hI, (geq_out (cpos hc) (by linarith) (mul_pos (by linarith) (by linarith))).2 hr⟩

/-- Locus 6, case 2 (`ZΓ`, `EB`). -/
lemma S6_2 (hc : CfgI E A Z H θ h) (h1 : 1 < θ) (ρ : ℝ) :
    SI E A Z H (fun x y => x < 0 ∧ 1 < y) ρ
      = {y | 1 < y ∧ y < θ ∧ Q2 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) θ y = 0} := by
  have hPI : ∀ y, y ≠ 0 → y ≠ θ → (h * y / (y - θ) < 0 ∧ 1 < y ↔ 1 < y ∧ y < θ) := by
    intro y _ _
    rw [xneg hc.2.2.1]
    constructor
    · rintro ⟨(⟨_, h2⟩ | ⟨h2, _⟩), h3⟩
      · exact ⟨h3, h2⟩
      · linarith
    · rintro ⟨h2, h3⟩; exact ⟨Or.inl ⟨by linarith, h3⟩, h2⟩
  ext y
  rw [cfg_S hc (fun x y => x < 0 ∧ 1 < y) (fun y => 1 < y ∧ y < θ) hPI (fun h0 => by linarith [h0.1])
    (fun h0 => lt_irrefl θ h0.2)]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h2, h3⟩, hr⟩
    exact ⟨h2, h3, (geq_in (cpos hc) (by linarith)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))).1 hr⟩
  · rintro ⟨h2, h3, hr⟩
    exact ⟨⟨h2, h3⟩, (geq_in (cpos hc) (by linarith)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 hr⟩

/-- Locus 6, case 3 (`ZE`, `EB`). -/
lemma S6_3 (hc : CfgI E A Z H θ h) (h1 : 1 < θ) (ρ : ℝ) :
    SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ
      = {y | 0 < y ∧ y < 1 ∧ Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) θ y = 0} := by
  have hPI : ∀ y, y ≠ 0 → y ≠ θ → (h * y / (y - θ) < 0 ∧ 0 < y ∧ y < 1 ↔ 0 < y ∧ y < 1) := by
    intro y _ _
    rw [xneg hc.2.2.1]
    constructor
    · rintro ⟨-, h2, h3⟩; exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩; exact ⟨Or.inl ⟨h2, by linarith⟩, h2, h3⟩
  ext y
  rw [cfg_S hc (fun x y => x < 0 ∧ 0 < y ∧ y < 1) (fun y => 0 < y ∧ y < 1) hPI
    (fun h0 => lt_irrefl 0 h0.1) (fun h0 => by linarith [h0.2])]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h2, h3⟩, hr⟩
    exact ⟨h2, h3, (geq_out (cpos hc) h2 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).1 hr⟩
  · rintro ⟨h2, h3, hr⟩
    exact ⟨⟨h2, h3⟩, (geq_out (cpos hc) h2 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 hr⟩

/-- Loci 6 and 7, case 4 (`ZΔ` beyond `E`, `EA`). -/
lemma S_4 (hc : CfgI E A Z H θ h) (ρ : ℝ) :
    SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = {y | y < 0 ∧ Q2 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) θ y = 0} := by
  have hθ := hc.2.1
  have hPI : ∀ y, y ≠ 0 → y ≠ θ → (0 < h * y / (y - θ) ∧ y < 0 ↔ y < 0) := by
    intro y _ _
    rw [xpos hc.2.2.1]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2; exact ⟨Or.inr ⟨h2, by linarith⟩, h2⟩
  ext y
  rw [cfg_S hc (fun x y => 0 < x ∧ y < 0) (fun y => y < 0) hPI (lt_irrefl 0) (not_lt.2 hθ.le)]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hI, hr⟩; exact ⟨hI, (geq_neg (cpos hc) hθ hI).1 hr⟩
  · rintro ⟨hI, hr⟩; exact ⟨hI, (geq_neg (cpos hc) hθ hI).2 hr⟩

/-- Locus 7, case 1 (`ZΓ`, `EA`). -/
lemma S7_1 (hc : CfgI E A Z H θ h) (h1 : θ < 1) (ρ : ℝ) :
    SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ = {y | 1 < y ∧ Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) θ y = 0} := by
  have hPI : ∀ y, y ≠ 0 → y ≠ θ → (0 < h * y / (y - θ) ∧ 1 < y ↔ 1 < y) := by
    intro y _ _
    rw [xpos hc.2.2.1]
    constructor
    · rintro ⟨-, h3⟩; exact h3
    · intro h2; exact ⟨Or.inl ⟨by linarith, by linarith⟩, h2⟩
  ext y
  rw [cfg_S hc (fun x y => 0 < x ∧ 1 < y) (fun y => 1 < y) hPI (by norm_num)
    (not_lt.2 h1.le)]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hI, hr⟩
    exact ⟨hI, (geq_out (cpos hc) (by linarith) (mul_pos (by linarith) (by linarith))).1 hr⟩
  · rintro ⟨hI, hr⟩
    exact ⟨hI, (geq_out (cpos hc) (by linarith) (mul_pos (by linarith) (by linarith))).2 hr⟩

/-- Locus 7, case 2 (`ZE`, `EA`). -/
lemma S7_2 (hc : CfgI E A Z H θ h) (h1 : θ < 1) (ρ : ℝ) :
    SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ
      = {y | θ < y ∧ y < 1 ∧ Q2 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) θ y = 0} := by
  have hθ := hc.2.1
  have hPI : ∀ y, y ≠ 0 → y ≠ θ → (0 < h * y / (y - θ) ∧ 0 < y ∧ y < 1 ↔ θ < y ∧ y < 1) := by
    intro y _ _
    rw [xpos hc.2.2.1]
    constructor
    · rintro ⟨(⟨_, h2⟩ | ⟨h2, _⟩), h3, h4⟩
      · exact ⟨h2, h4⟩
      · linarith
    · rintro ⟨h2, h3⟩; exact ⟨Or.inl ⟨by linarith, h2⟩, by linarith, h3⟩
  ext y
  rw [cfg_S hc (fun x y => 0 < x ∧ 0 < y ∧ y < 1) (fun y => θ < y ∧ y < 1) hPI
    (fun h0 => by linarith [h0.1]) (fun h0 => lt_irrefl θ h0.1)]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h2, h3⟩, hr⟩
    exact ⟨h2, h3, (geq_in (cpos hc) (by linarith) (mul_pos (by linarith) (by linarith))).1 hr⟩
  · rintro ⟨h2, h3, hr⟩
    exact ⟨⟨h2, h3⟩, (geq_in (cpos hc) (by linarith) (mul_pos (by linarith) (by linarith))).2 hr⟩

/-- Locus 7, case 3 (`ZE`, `EB`). -/
lemma S7_3 (hc : CfgI E A Z H θ h) (h1 : θ < 1) (ρ : ℝ) :
    SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ
      = {y | 0 < y ∧ y < θ ∧ Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) θ y = 0} := by
  have hPI : ∀ y, y ≠ 0 → y ≠ θ → (h * y / (y - θ) < 0 ∧ 0 < y ∧ y < 1 ↔ 0 < y ∧ y < θ) := by
    intro y _ _
    rw [xneg hc.2.2.1]
    constructor
    · rintro ⟨(⟨_, h2⟩ | ⟨h2, _⟩), h3, h4⟩
      · exact ⟨h3, h2⟩
      · linarith
    · rintro ⟨h2, h3⟩; exact ⟨Or.inl ⟨h2, h3⟩, h2, by linarith⟩
  ext y
  rw [cfg_S hc (fun x y => x < 0 ∧ 0 < y ∧ y < 1) (fun y => 0 < y ∧ y < θ) hPI
    (fun h0 => lt_irrefl 0 h0.1) (fun h0 => lt_irrefl θ h0.2)]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h2, h3⟩, hr⟩
    exact ⟨h2, h3, (geq_out (cpos hc) h2 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).1 hr⟩
  · rintro ⟨h2, h3, hr⟩
    exact ⟨⟨h2, h3⟩, (geq_out (cpos hc) h2 (mul_pos_of_neg_of_neg (by linarith) (by linarith))).2 hr⟩

lemma vals (hc : CfgI E A Z H (s ^ 2) h) :
    dist (pt E Z (s ^ 2)) H = h * ‖A - E‖ ∧ dist (pt E Z (s ^ 2)) E = s ^ 2 * ‖Z - E‖ ∧
      dist E Z = ‖Z - E‖ ∧ dist Z E = ‖Z - E‖ ∧ dist E (pt E Z (s ^ 2)) = s ^ 2 * ‖Z - E‖ := by
  have hs2 : 0 < s ^ 2 := hc.2.1
  refine ⟨?_, ?_, d_OW E Z, d_WO E Z, ?_⟩
  · rw [hc.2.2.2, d_ΘH, abs_of_pos hc.2.2.1]
  · rw [d_pO, abs_of_pos hs2]
  · rw [d_Op, abs_of_pos hs2]

/-- The greatest ratio of case 4, Locus 6 form. -/
lemma valP (hc : CfgI E A Z H (s ^ 2) h) (hs : 0 < s) :
    dist (pt E Z (s ^ 2)) H / (dist (pt E Z (s ^ 2)) E + dist E Z
      + √(4 * (dist (pt E Z (s ^ 2)) E * dist E Z))) = h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 := by
  obtain ⟨d1, d2, d3, -, -⟩ := vals hc
  rw [d1, d2, d3, sqrt4 hs.le (norm_nonneg _), div_div]
  congr 1; ring

/-- The least ratio of case 2, Locus 6 form. -/
lemma valM (hc : CfgI E A Z H (s ^ 2) h) (hs : 0 < s) :
    dist (pt E Z (s ^ 2)) H / (dist (pt E Z (s ^ 2)) E + dist E Z
      - √(4 * (dist (pt E Z (s ^ 2)) E * dist E Z))) = h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 := by
  obtain ⟨d1, d2, d3, -, -⟩ := vals hc
  rw [d1, d2, d3, sqrt4 hs.le (norm_nonneg _), div_div]
  congr 1; ring

/-- The greatest ratio of case 4, Locus 7 form. -/
lemma valP' (hc : CfgI E A Z H (s ^ 2) h) (hs : 0 < s) :
    dist (pt E Z (s ^ 2)) H / (dist Z E + dist (pt E Z (s ^ 2)) E
      + √(4 * (dist (pt E Z (s ^ 2)) E * dist Z E))) = h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 := by
  obtain ⟨d1, d2, -, d4, -⟩ := vals hc
  rw [d1, d2, d4, sqrt4 hs.le (norm_nonneg _), div_div]
  congr 1; ring

/-- The least ratio of case 2, Locus 7 form. -/
lemma valM' (hc : CfgI E A Z H (s ^ 2) h) (hs : 0 < s) :
    dist (pt E Z (s ^ 2)) H / (dist Z E + dist (pt E Z (s ^ 2)) E
      - √(4 * (dist Z E * dist (pt E Z (s ^ 2)) E))) = h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 := by
  obtain ⟨d1, d2, -, d4, -⟩ := vals hc
  rw [d1, d2, d4, sqrt4' hs.le (norm_nonneg _), div_div]
  congr 1; ring

/-- The extreme line of case 4 (through the point `-s` beyond `E`): greatest ratio and nearer lines. -/
lemma max4 (hc : CfgI E A Z H (s ^ 2) h) (hs : 0 < s) {x₀ : ℝ} (ht₀ : Tr E A Z H x₀ (-s)) :
    rat E A Z x₀ (-s) = h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 ∧
    (∀ x y, Tr E A Z H x y → 0 < x → y < 0 → y ≠ -s → rat E A Z x y < rat E A Z x₀ (-s)) ∧
    (∀ x₁ y₁ x₂ y₂, Tr E A Z H x₁ y₁ → 0 < x₁ → y₁ < 0 → Tr E A Z H x₂ y₂ → 0 < x₂ → y₂ < 0 →
      (y₂ < y₁ ∧ y₁ ≤ -s ∨ -s ≤ y₁ ∧ y₁ < y₂) → rat E A Z x₂ y₂ < rat E A Z x₁ y₁) := by
  have hc0 := cpos hc
  have r0 := (cfg_rat hc ht₀).2.2.2
  rw [G4_val hs, mul_one_div] at r0
  refine ⟨r0, ?_, ?_⟩
  · intro x y ht _ hy hne
    rw [(cfg_rat hc ht₀).2.2.2, (cfg_rat hc ht).2.2.2, G4_val hs]
    exact mul_lt_mul_of_pos_left (G4_lt hs hy hne) hc0
  · intro x₁ y₁ x₂ y₂ ht₁ _ hy₁ ht₂ _ hy₂ hcase
    rw [(cfg_rat hc ht₁).2.2.2, (cfg_rat hc ht₂).2.2.2]
    exact mul_lt_mul_of_pos_left (G4_near hs hy₁ hy₂ hcase) hc0

/-- Composition of case 4 (both loci). -/
lemma comp4 (hc : CfgI E A Z H (s ^ 2) h) (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ = h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 → SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = {-s}) ∧
    (h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 < ρ → SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
    (ρ < h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 → ∃ y₁ y₂, y₁ < -s ∧ -s < y₂ ∧
      SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = {y₁, y₂}) := by
  have hc0 := cpos hc
  have hm : (0:ℝ) < (1 + s) ^ 2 := pow_pos (by linarith) 2
  obtain ⟨r1, r2, r3⟩ := C4_reg (div_pos hρ hc0) hs
  rw [S_4 hc]
  exact ⟨fun he => r1 ((kap_eq hc0 hm).2 he), fun hg => r2 ((kap_gt hc0 hm).2 hg),
    fun hl => r3 ((kap_lt hc0 hm).2 hl)⟩

/-- Composition of case 2, Locus 7 (`ZE`, `EA`). -/
lemma comp2 (hc : CfgI E A Z H (s ^ 2) h) (hs : 0 < s) (hs1 : s < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ = h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 → SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = {s}) ∧
    (ρ < h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 → SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = ∅) ∧
    (h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 < ρ → ∃ y₁ y₂, y₁ < s ∧ s < y₂ ∧
      SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = {y₁, y₂}) := by
  have hc0 := cpos hc
  have hm : (0:ℝ) < (1 - s) ^ 2 := pow_pos (by linarith) 2
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  obtain ⟨r1, r2, r3⟩ := C2_reg (div_pos hρ hc0) hs2 (by nlinarith : s ^ 2 < s) hs1
    (by rw [Q2_θ]; exact hs2) (by rw [Q2_one]; norm_num)
  rw [S7_2 hc (by nlinarith) ρ]
  exact ⟨fun he => r1 ((kap_eq hc0 hm).2 he), fun hg => r2 ((kap_lt hc0 hm).2 hg),
    fun hl => r3 ((kap_gt hc0 hm).2 hl)⟩

end BookI

/-! ### Book II -/

section BookII
variable {M Γ Z H : Pt} {α β : ℝ}

lemma cfg2_tr (hc : CfgII M Γ Z H α β) (s t : ℝ) :
    Tr M Γ Z H s t ↔ s ≠ 0 ∧ t ≠ 0 ∧ -β * t + -α * s = s * t :=
  tr_iff hc.1 (by rw [hc.2.2.2]; module) (neg_ne_zero.2 hc.2.1.ne') (neg_ne_zero.2 hc.2.2.1.ne') s t

lemma cfg2_pq (hc : CfgII M Γ Z H α β) : 0 < ‖Γ - M‖ ∧ 0 < ‖Z - M‖ := by
  have u0 : Γ - M ≠ 0 := by simpa using hc.1.ne_zero 0
  have v0 : Z - M ≠ 0 := by simpa using hc.1.ne_zero 1
  exact ⟨norm_pos_iff.2 u0, norm_pos_iff.2 v0⟩

lemma rat2_eq (s t : ℝ) : rat2 M Γ Z s t = |1 - s| * ‖Γ - M‖ / (|1 - t| * ‖Z - M‖) := by
  unfold rat2; rw [d_Wp, d_Wp]

lemma ΓMZ : dist Γ M / dist M Z = ‖Γ - M‖ / ‖Z - M‖ := by rw [d_WO M Γ, d_OW M Z]

/-- Case 2 (`ZM`, `ΓB`): every such line cuts off a ratio greater than `ΓM : MZ`. -/
lemma nec2 (hc : CfgII M Γ Z H α β) {s t : ℝ} (ht : Tr M Γ Z H s t) (hs : s < 1) (ht0 : 0 < t)
    (ht1 : t < 1) : dist Γ M / dist M Z < rat2 M Γ Z s t := by
  obtain ⟨hp, hq⟩ := cfg2_pq hc
  obtain ⟨-, -, rel⟩ := (cfg2_tr hc s t).1 ht
  have hs0 : s < 0 := by nlinarith [mul_pos hc.2.2.1 ht0, hc.2.1]
  rw [ΓMZ, rat2_eq, abs_of_pos (by linarith : (0:ℝ) < 1 - s), abs_of_pos (by linarith : (0:ℝ) < 1 - t),
    div_lt_div_iff₀ hq (mul_pos (by linarith : (0:ℝ) < 1 - t) hq)]
  nlinarith [mul_pos (mul_pos hp hq) (by linarith : (0:ℝ) < t - s)]

/-- Case 4 (`ZΔ`, `ΓM`): every such line cuts off a ratio less than `ΓM : MZ`. -/
lemma nec4 (hc : CfgII M Γ Z H α β) {s t : ℝ} (ht : Tr M Γ Z H s t) (hs0 : 0 < s) (hs1 : s < 1)
    (ht1 : t < 1) : rat2 M Γ Z s t < dist Γ M / dist M Z := by
  obtain ⟨hp, hq⟩ := cfg2_pq hc
  obtain ⟨-, -, rel⟩ := (cfg2_tr hc s t).1 ht
  have ht0 : t < 0 := by nlinarith [mul_pos hc.2.1 hs0, hc.2.2.1]
  rw [ΓMZ, rat2_eq, abs_of_pos (by linarith : (0:ℝ) < 1 - s), abs_of_pos (by linarith : (0:ℝ) < 1 - t),
    div_lt_div_iff₀ (mul_pos (by linarith : (0:ℝ) < 1 - t) hq) hq]
  nlinarith [mul_pos (mul_pos hp hq) (by linarith : (0:ℝ) < s - t)]

end BookII

/-! ### Straightedge and compass in a frame `M, M + u, M + v` (for the constructibility of the lines found) -/

section Kon

open OldestOpen.Euclid.BookI.Prop43to46Aux (C_trans C_inter C_reflect C_apex apex sqrt3_sq mem_line_det
  dist_eq_of_sq dist_sq2 det2 ext2)

/-- A frame of constructible points. -/
private structure Fr (S : Set Pt) (M u v : Pt) : Prop where
  hM : Constructible S M
  hu : Constructible S (M + u)
  hv : Constructible S (M + v)
  hD : det2 u v ≠ 0

private lemma fr_u_ne {u v : Pt} (hD : det2 u v ≠ 0) : u ≠ 0 := by
  rintro rfl; apply hD; simp [det2]

private lemma fr_det2 {u v : Pt} (h : LinearIndependent ℝ ![u, v]) : det2 u v ≠ 0 := by
  intro hd
  have h' := LinearIndependent.pair_iff.1 h
  have e1 : (v 1) • u + (-(u 1)) • v = 0 := by
    apply ext2
    · simp only [det2] at hd; simp; linarith
    · simp; ring
  have e0 : (v 0) • u + (-(u 0)) • v = 0 := by
    apply ext2
    · simp; ring
    · simp only [det2] at hd; simp; linarith
  obtain ⟨-, b1⟩ := h' _ _ e1
  obtain ⟨-, b0⟩ := h' _ _ e0
  have hu : u = 0 := ext2 (by simp; linarith) (by simp; linarith)
  have := (h' 1 0 (by simp [hu])).1
  norm_num at this

private lemma fr_tr0 {S : Set Pt} {M u v : Pt} (hM : Constructible S M) (hu : Constructible S (M + u))
    (hv : Constructible S (M + v)) (hD : det2 u v ≠ 0) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + x • v) := by
  have hd := C_trans hu hv hx
  refine C_inter hM hv hx hd ?_ ?_ ?_
  · have : det2 (M + v - M) (M + x • u + (M + v - (M + u)) - (M + x • u)) = det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

section
variable {S : Set Pt} {M u v : Pt}

private lemma fr_symm (F : Fr S M u v) : Fr S M v u :=
  ⟨F.hM, F.hv, F.hu, by intro h; apply F.hD; simp only [det2] at h ⊢; linarith⟩

private lemma fr_tr (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + x • v) :=
  fr_tr0 F.hM F.hu F.hv F.hD hx

private lemma fr_one (F : Fr S M u v) : Constructible S (M + (1 : ℝ) • u) := by rw [one_smul]; exact F.hu

private lemma fr_add (F : Fr S M u v) {x y : ℝ} (hx : Constructible S (M + x • u))
    (hy : Constructible S (M + y • u)) : Constructible S (M + (x + y) • u) := by
  have := C_trans F.hM hx hy
  rw [show M + (x + y) • u = M + y • u + (M + x • u - M) by module]; exact this

private lemma fr_neg (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) :
    Constructible S (M + (-x) • u) := by
  have := C_reflect hx F.hM
  rw [show M + (-x) • u = M + (M - (M + x • u)) by module]; exact this

private lemma fr_mul (F : Fr S M u v) {x y : ℝ} (hx : Constructible S (M + x • u))
    (hy : Constructible S (M + y • u)) : Constructible S (M + (x * y) • u) := by
  have hyv := fr_tr F hy
  have hd := C_trans F.hv hx hyv
  refine C_inter F.hM F.hu hyv hd ?_ ?_ ?_
  · have : det2 (M + u - M) (M + y • v + (M + x • u - (M + v)) - (M + y • v)) = -det2 u v := by
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact neg_ne_zero.mpr F.hD
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma fr_inv (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) (hx0 : x ≠ 0) :
    Constructible S (M + x⁻¹ • u) := by
  have hd := C_trans hx F.hv F.hu
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  have h1 : Constructible S (M + x⁻¹ • v) := by
    refine C_inter F.hM F.hv F.hu hd ?_ ?_ ?_
    · have : det2 (M + v - M) (M + u + (M + v - (M + x • u)) - (M + u)) = x * det2 u v := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_ne_zero hx0 F.hD
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(u 0 * v 1 - u 1 * v 0)) * hxx
  exact fr_tr (fr_symm F) h1

private lemma fr_sqrt (F : Fr S M u v) {x : ℝ} (hx : Constructible S (M + x • u)) (hx0 : 0 ≤ x) :
    Constructible S (M + √x • u) := by
  have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra hc
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact F.hD (by simp [det2, h0, h1])
  have hu0 : u ≠ 0 := fr_u_ne F.hD
  have hm1 : Constructible S (M + (-1 : ℝ) • u) := fr_neg F (fr_one F)
  have hne : M + (-1 : ℝ) • u ≠ M + u := by
    intro h
    apply hu0
    have h2 : (2 : ℝ) • u = 0 := by
      calc (2 : ℝ) • u = (M + u) - (M + (-1 : ℝ) • u) := by module
        _ = 0 := by rw [h, sub_self]
    have := congrArg (fun w : Pt => (1 / 2 : ℝ) • w) h2
    simpa [smul_smul] using this
  have hs3 : (-(√3 / 2)) ^ 2 = 3 / 4 := by rw [neg_sq]; exact sqrt3_sq
  have e1 := C_apex hm1 F.hu hne sqrt3_sq
  have e2 := C_apex hm1 F.hu hne hs3
  have hC : Constructible S (M + ((x - 1) / 2) • u) := by
    have := fr_mul F (fr_add F hx (fr_neg F (fr_one F))) (fr_inv F (fr_add F (fr_one F) (fr_one F)) (by norm_num))
    rw [show (x - 1) / 2 = (x + -1) * (1 + 1)⁻¹ by ring]; exact this
  have hsq : √x ^ 2 = x := Real.sq_sqrt hx0
  have hapne : apex (M + (-1 : ℝ) • u) (M + u) (√3 / 2) ≠ apex (M + (-1 : ℝ) • u) (M + u) (-(√3 / 2)) := by
    intro h
    have key : det2 (apex (M + (-1 : ℝ) • u) (M + u) (-(√3 / 2)) - apex (M + (-1 : ℝ) • u) (M + u) (√3 / 2)) u
        = 2 * √3 * (u 0 ^ 2 + u 1 ^ 2) := by
      simp [apex, det2]; ring
    rw [h, sub_self] at key
    have h0 : det2 (0 : Pt) u = 0 := by simp [det2]
    have : 0 < 2 * √3 * (u 0 ^ 2 + u 1 ^ 2) := by positivity
    linarith
  have hY : Constructible S (M + √x • (!₂[-u 1, u 0] : Pt)) := by
    refine Constructible.lineCircle e1 e2 hC hx hapne ?_ ?_
    · rw [mem_line_det hapne]; simp [apex, det2]; ring
    · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp
      linear_combination (u 0 ^ 2 + u 1 ^ 2) * hsq
  have hMu : M ≠ M + u := by
    intro h; apply hu0
    calc u = (M + u) - M := by abel
      _ = 0 := by rw [← h, sub_self]
  refine Constructible.lineCircle F.hM F.hu F.hM hY hMu ?_ ?_
  · rw [OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff]; exact ⟨√x, by simp⟩
  · apply dist_eq_of_sq; rw [dist_sq2, dist_sq2]; simp; ring

private lemma fr_quad (F : Fr S M u v) {a b c n : ℝ} (ha : Constructible S (M + a • u))
    (hb : Constructible S (M + b • u)) (hc : Constructible S (M + c • u)) (ha0 : a ≠ 0)
    (h : a * n ^ 2 + b * n + c = 0) : Constructible S (M + n • u) := by
  have hd : Constructible S (M + (b ^ 2 - 4 * a * c) • u) := by
    have := fr_add F (fr_mul F hb hb) (fr_neg F (fr_mul F (fr_add F (fr_add F ha ha) (fr_add F ha ha)) hc))
    rw [show b ^ 2 - 4 * a * c = b * b + -((a + a + (a + a)) * c) by ring]; exact this
  have hdisc : b ^ 2 - 4 * a * c = (2 * a * n + b) ^ 2 := by linear_combination (-4 * a) * h
  have hs := fr_sqrt F hd (by rw [hdisc]; positivity)
  rw [hdisc, Real.sqrt_sq_eq_abs] at hs
  have ht : Constructible S (M + (2 * a * n + b) • u) := by
    rcases abs_cases (2 * a * n + b) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rwa [h1] at hs
    · rw [h1] at hs
      have := fr_neg F hs
      rwa [neg_neg] at this
  have h2a : a + a ≠ 0 := by intro h'; apply ha0; linarith
  have := fr_mul F (fr_add F ht (fr_neg F hb)) (fr_inv F (fr_add F ha ha) h2a)
  rw [show (2 * a * n + b + -b) * (a + a)⁻¹ = n by
    rw [show 2 * a * n + b + -b = n * (a + a) by ring, mul_inv_cancel_right₀ h2a]] at this
  exact this

/-- The two coordinates of a constructible point. -/
private lemma fr_coord (F : Fr S M u v) {h k : ℝ} (hH : Constructible S (M + h • u + k • v)) :
    Constructible S (M + h • u) ∧ Constructible S (M + k • u) := by
  constructor
  · have hd := C_trans F.hM F.hv hH
    refine C_inter F.hM F.hu hH hd ?_ ?_ ?_
    · have : det2 (M + u - M) (M + h • u + k • v + (M + v - M) - (M + h • u + k • v)) = det2 u v := by
        simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact F.hD
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hd := C_trans F.hM F.hu hH
    have : Constructible S (M + k • v) := by
      refine C_inter F.hM F.hv hH hd ?_ ?_ ?_
      · have : det2 (M + v - M) (M + h • u + k • v + (M + u - M) - (M + h • u + k • v)) = -det2 u v := by
          simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; exact neg_ne_zero.mpr F.hD
      · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact fr_tr (fr_symm F) this

/-- A length between constructible points, measured in units of `‖u‖`, is a constructible coordinate. -/
private lemma fr_len (F : Fr S M u v) {a b : Pt} (ha : Constructible S a)
    (hb : Constructible S b) : Constructible S (M + (dist a b / ‖u‖) • u) := by
  have hu0 : u ≠ 0 := fr_u_ne F.hD
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  have hMu : M ≠ M + u := by
    intro h; apply hu0
    calc u = (M + u) - M := by abel
      _ = 0 := by rw [← h, sub_self]
  refine Constructible.lineCircle F.hM F.hu F.hM (C_trans ha hb F.hM) hMu ?_ ?_
  · rw [OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff]; exact ⟨dist a b / ‖u‖, by simp⟩
  · rw [dist_eq_norm (M + (dist a b / ‖u‖) • u) M, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg dist_nonneg (norm_nonneg _)), div_mul_cancel₀ _ hn,
      dist_eq_norm (M + (b - a)) M, add_sub_cancel_left, dist_eq_norm, norm_sub_rev]

/-- `±1` is a constructible coordinate. -/
private lemma fr_sgn (F : Fr S M u v) {s : ℝ} (hs : s = 1 ∨ s = -1) : Constructible S (M + s • u) := by
  rcases hs with rfl | rfl
  · exact fr_one F
  · exact fr_neg F (fr_one F)

end

private lemma sgn_of (t : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |t| = s * t := by
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ⟨1, Or.inl rfl, by rw [h1]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [h1]; ring⟩

private lemma sgn_ne {s : ℝ} (hs : s = 1 ∨ s = -1) : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num

end Kon

/-- R6, Book I: every line of the case `P` through `H` that cuts off a given ratio `M₁M₂ : N₁N₂` (two segments with
distinct ends) meets `EZ` at a point constructible with straightedge and compass from `E`, `A`, `Z`, `H` and the ends
of the two segments. -/
def ConI (E A Z H : Pt) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ M₁ M₂ N₁ N₂ : Pt, M₁ ≠ M₂ → N₁ ≠ N₂ → ∀ y ∈ SI E A Z H P (dist M₁ M₂ / dist N₁ N₂),
    Constructible {E, A, Z, H, M₁, M₂, N₁, N₂} (pt E Z y)

/-- R6, Book II: every line of the case `P` through `H` that cuts off a given ratio `M₁M₂ : N₁N₂` (two segments with
distinct ends) meets `AB` at a point constructible from `M`, `Γ`, `Z`, `H` and the ends of the two segments (with
the given point `H`, this fixes the line). -/
def ConII (M Γ Z H : Pt) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ M₁ M₂ N₁ N₂ : Pt, M₁ ≠ M₂ → N₁ ≠ N₂ → ∀ s t, Tr M Γ Z H s t → P s t →
    rat2 M Γ Z s t = dist M₁ M₂ / dist N₁ N₂ →
    Constructible {M, Γ, Z, H, M₁, M₂, N₁, N₂} (pt M Γ s)

section Kon
open OldestOpen.Euclid.BookI.Prop43to46Aux (det2)

private lemma fr_det2' {u v : Pt} (h : LinearIndependent ℝ ![v, u]) : det2 u v ≠ 0 := by
  intro hd; apply fr_det2 h; simp only [det2] at hd ⊢; linarith

lemma conI {E A Z H : Pt} {θ h : ℝ} (hc : CfgI E A Z H θ h) (P : ℝ → ℝ → Prop) : ConI E A Z H P := by
  obtain ⟨hli, hθ, hh, hH⟩ := hc
  intro M₁ M₂ N₁ N₂ hM hN y hy
  obtain ⟨x, hT, -, hr⟩ := hy
  set D : Set Pt := {E, A, Z, H, M₁, M₂, N₁, N₂} with hDdef
  have mem : ∀ p, (p = E ∨ p = A ∨ p = Z ∨ p = H ∨ p = M₁ ∨ p = M₂ ∨ p = N₁ ∨ p = N₂) → Constructible D p :=
    fun p hp => Constructible.base (by simp only [hDdef, Set.mem_insert_iff, Set.mem_singleton_iff]; exact hp)
  have hH' : H = E + θ • (Z - E) + h • (A - E) := by rw [hH]; unfold pt; abel
  obtain ⟨hx0, hy0, he⟩ := (tr_iff hli hH' hθ.ne' hh.ne' x y).1 hT
  by_cases hy1 : y = 1
  · rw [hy1, show pt E Z 1 = Z by unfold pt; module]; exact mem _ (by simp)
  have hA : 0 < ‖A - E‖ := norm_pos_iff.2 (by simpa using hli.ne_zero 0)
  have hZ : 0 < ‖Z - E‖ := norm_pos_iff.2 (by simpa using hli.ne_zero 1)
  have d1 : 0 < dist M₁ M₂ := dist_pos.2 hM
  have d2 : 0 < dist N₁ N₂ := dist_pos.2 hN
  have h1y : 0 < |1 - y| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hy1))
  have hyθ : y - θ ≠ 0 := by
    intro h0
    have : y = θ := by linarith
    rw [this] at he
    have : h * θ = 0 := by linear_combination he
    exact (mul_pos hh hθ).ne' this
  have hxv : x = h * y / (y - θ) := by rw [eq_div_iff hyθ]; linear_combination (-1 : ℝ) * he
  unfold rat at hr
  rw [d_Op, d_Wp, div_eq_div_iff (by positivity) (by positivity), hxv, abs_div, abs_mul, abs_of_pos hh] at hr
  have hyθ' : 0 < |y - θ| := abs_pos.2 hyθ
  have key : h * |y| * ‖A - E‖ * dist N₁ N₂ = dist M₁ M₂ * ‖Z - E‖ * (|1 - y| * |y - θ|) := by
    field_simp at hr; linear_combination hr
  have F : Fr D E (Z - E) (A - E) :=
    ⟨mem _ (by simp), by rw [add_sub_cancel]; exact mem _ (by simp),
      by rw [add_sub_cancel]; exact mem _ (by simp), fr_det2' hli⟩
  obtain ⟨Kθ, Kh⟩ := fr_coord F (by rw [← hH']; exact mem _ (by simp))
  have K1 := fr_len F (mem M₁ (by simp)) (mem M₂ (by simp))
  have K2 := fr_len F (mem N₁ (by simp)) (mem N₂ (by simp))
  have Kw := fr_len F (mem E (by simp)) (mem A (by simp))
  rw [dist_comm, dist_eq_norm] at Kw
  obtain ⟨s1, hs1, e1⟩ := sgn_of y
  obtain ⟨s2, hs2, e2⟩ := sgn_of ((1 - y) * (y - θ))
  rw [e1, ← abs_mul, e2] at key
  show Constructible D (E + y • (Z - E))
  set n := ‖Z - E‖
  set p1 := dist M₁ M₂ / n
  set p2 := dist N₁ N₂ / n
  set w := ‖A - E‖ / n
  have hp1 : p1 ≠ 0 := by positivity
  refine fr_quad F (a := -(p1 * s2)) (b := p1 * s2 * (1 + θ) + -(h * w * p2 * s1)) (c := -(p1 * s2 * θ))
    (fr_neg F (fr_mul F K1 (fr_sgn F hs2)))
    (fr_add F (fr_mul F (fr_mul F K1 (fr_sgn F hs2)) (fr_add F (fr_one F) Kθ))
      (fr_neg F (fr_mul F (fr_mul F (fr_mul F Kh Kw) K2) (fr_sgn F hs1))))
    (fr_neg F (fr_mul F (fr_mul F K1 (fr_sgn F hs2)) Kθ)) (neg_ne_zero.2 (mul_ne_zero hp1 (sgn_ne hs2))) ?_
  have e : -(p1 * s2) * y ^ 2 + (p1 * s2 * (1 + θ) + -(h * w * p2 * s1)) * y + -(p1 * s2 * θ) =
      (dist M₁ M₂ * n * (s2 * ((1 - y) * (y - θ))) - h * (s1 * y) * ‖A - E‖ * dist N₁ N₂) / n ^ 2 := by
    simp only [p1, p2, w]; field_simp; ring
  rw [e, ← key, sub_self, zero_div]

lemma conII {M Γ Z H : Pt} {α β : ℝ} (hc : CfgII M Γ Z H α β) (P : ℝ → ℝ → Prop) : ConII M Γ Z H P := by
  obtain ⟨hli, hα, hβ, hH⟩ := hc
  intro M₁ M₂ N₁ N₂ hM hN s t hT _ hr
  set D : Set Pt := {M, Γ, Z, H, M₁, M₂, N₁, N₂} with hDdef
  have mem : ∀ p, (p = M ∨ p = Γ ∨ p = Z ∨ p = H ∨ p = M₁ ∨ p = M₂ ∨ p = N₁ ∨ p = N₂) → Constructible D p :=
    fun p hp => Constructible.base (by simp only [hDdef, Set.mem_insert_iff, Set.mem_singleton_iff]; exact hp)
  have hH' : H = M + (-α) • (Z - M) + (-β) • (Γ - M) := by rw [hH]; module
  obtain ⟨hs0, ht0, he⟩ := (tr_iff hli hH' (neg_ne_zero.2 hα.ne') (neg_ne_zero.2 hβ.ne') s t).1 hT
  have hΓ : 0 < ‖Γ - M‖ := norm_pos_iff.2 (by simpa using hli.ne_zero 0)
  have hZ : 0 < ‖Z - M‖ := norm_pos_iff.2 (by simpa using hli.ne_zero 1)
  have d1 : 0 < dist M₁ M₂ := dist_pos.2 hM
  have d2 : 0 < dist N₁ N₂ := dist_pos.2 hN
  have F : Fr D M (Z - M) (Γ - M) :=
    ⟨mem _ (by simp), by rw [add_sub_cancel]; exact mem _ (by simp),
      by rw [add_sub_cancel]; exact mem _ (by simp), fr_det2' hli⟩
  obtain ⟨Kα, Kβ⟩ := fr_coord F (by rw [← hH']; exact mem _ (by simp))
  have Kα' := fr_neg F Kα
  have Kβ' := fr_neg F Kβ
  rw [neg_neg] at Kα' Kβ'
  have hta : t + α ≠ 0 := by
    intro h0
    have : t = -α := by linarith
    rw [this] at he
    have : β * α = 0 := by linear_combination he
    exact (mul_pos hβ hα).ne' this
  have hsv : s = -β * t / (t + α) := by rw [eq_div_iff hta]; linear_combination (-1 : ℝ) * he
  -- the point on `ΔE`
  have Kt : Constructible D (M + t • (Z - M)) := by
    by_cases ht1 : t = 1
    · rw [ht1, one_smul, add_sub_cancel]; exact mem _ (by simp)
    have h1t : 0 < |1 - t| := abs_pos.2 (sub_ne_zero.2 (Ne.symm ht1))
    have hta' : 0 < |t + α| := abs_pos.2 hta
    have h1s : 1 - s = ((1 + β) * t + α) / (t + α) := by rw [hsv]; field_simp; ring
    unfold rat2 at hr
    rw [d_Wp, d_Wp, div_eq_div_iff (by positivity) (by positivity), h1s, abs_div] at hr
    have key : |(1 + β) * t + α| * ‖Γ - M‖ * dist N₁ N₂ = dist M₁ M₂ * ‖Z - M‖ * (|1 - t| * |t + α|) := by
      field_simp at hr; linear_combination hr
    have K1 := fr_len F (mem M₁ (by simp)) (mem M₂ (by simp))
    have K2 := fr_len F (mem N₁ (by simp)) (mem N₂ (by simp))
    have Kw := fr_len F (mem M (by simp)) (mem Γ (by simp))
    rw [dist_comm, dist_eq_norm] at Kw
    obtain ⟨s1, hs1, e1⟩ := sgn_of ((1 + β) * t + α)
    obtain ⟨s2, hs2, e2⟩ := sgn_of ((1 - t) * (t + α))
    rw [e1, ← abs_mul, e2] at key
    set n := ‖Z - M‖
    set p1 := dist M₁ M₂ / n
    set p2 := dist N₁ N₂ / n
    set w := ‖Γ - M‖ / n
    have hp1 : p1 ≠ 0 := by positivity
    refine fr_quad F (a := -(p1 * s2)) (b := p1 * s2 * (1 + -α) + -(w * p2 * s1 * (1 + β)))
      (c := p1 * s2 * α + -(w * p2 * s1 * α))
      (fr_neg F (fr_mul F K1 (fr_sgn F hs2)))
      (fr_add F (fr_mul F (fr_mul F K1 (fr_sgn F hs2)) (fr_add F (fr_one F) Kα))
        (fr_neg F (fr_mul F (fr_mul F (fr_mul F Kw K2) (fr_sgn F hs1)) (fr_add F (fr_one F) Kβ'))))
      (fr_add F (fr_mul F (fr_mul F K1 (fr_sgn F hs2)) Kα')
        (fr_neg F (fr_mul F (fr_mul F (fr_mul F Kw K2) (fr_sgn F hs1)) Kα')))
      (neg_ne_zero.2 (mul_ne_zero hp1 (sgn_ne hs2))) ?_
    have e : -(p1 * s2) * t ^ 2 + (p1 * s2 * (1 + -α) + -(w * p2 * s1 * (1 + β))) * t +
        (p1 * s2 * α + -(w * p2 * s1 * α)) =
        (dist M₁ M₂ * n * (s2 * ((1 - t) * (t + α))) - s1 * ((1 + β) * t + α) * ‖Γ - M‖ * dist N₁ N₂) /
          n ^ 2 := by
      simp only [p1, p2, w]; field_simp; ring
    rw [e, ← key, sub_self, zero_div]
  -- the point on `AB`, `s = -β t / (t + α)`
  have Kt' : Constructible D (M + t • (Z - M)) := Kt
  have Ks : Constructible D (M + s • (Z - M)) := by
    have := fr_mul F (fr_mul F (fr_neg F Kβ') Kt') (fr_inv F (fr_add F Kt' Kα') hta)
    rw [hsv, div_eq_mul_inv]; exact this
  show Constructible D (M + s • (Γ - M))
  exact fr_tr F Ks

end Kon

end Hb

/-! ## Book I, Locus 6 (the parallel through `H` falls beyond `Z`) -/

/-- apollonius-cutting-off-of-a-ratio-i-6-4max (Lib. I, Loc. 6, Cas. 4): "Let the mean proportional EΛ
between ΘE, EZ be taken, and HΛ joined; HΛ cuts off the ratio EK : ZΛ greater than any other line drawn through
H and meeting ZΔ, EA. Moreover, lines nearer to HΛ cut off greater ratios than those farther from it."
`Λ = pt E Z (-√θ)` beyond `E` (`EΛ² = ΘE·EZ`). -/
def c26 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → 1 < θ →
    ∀ x₀, Hb.Tr E A Z H x₀ (-√θ) →
      (∀ x y, Hb.Tr E A Z H x y → 0 < x → y < 0 → y ≠ -√θ →
        Hb.rat E A Z x y < Hb.rat E A Z x₀ (-√θ)) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z H x₁ y₁ → 0 < x₁ → y₁ < 0 → Hb.Tr E A Z H x₂ y₂ → 0 < x₂ → y₂ < 0 →
        (y₂ < y₁ ∧ y₁ ≤ -√θ ∨ -√θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₂ y₂ < Hb.rat E A Z x₁ y₁)

theorem c26_true : c26 := by
  intro E A Z H θ h hc _ x₀ ht₀
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le] at ht₀ ⊢
  exact (Hb.max4 hc hs ht₀).2

/-- apollonius-cutting-off-of-a-ratio-i-6-4c (Lib. I, Loc. 6, Cas. 4): "If the line HΛ satisfies the proposed
problem, it alone does so; if the ratio is greater than EK : ZΛ, the problem is impossible ...; but if a ratio
less than EK : ZΛ is proposed, the area is applied in two ways, on either side of the point Λ, and both lines
HΠ, HP solve the problem. Also the lines nearer to HΛ on either side cut off greater ratios than those farther
from it." -/
def c27 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → 1 < θ →
    Hb.ConI E A Z H (fun x y => 0 < x ∧ y < 0) ∧
    ∀ x₀, Hb.Tr E A Z H x₀ (-√θ) → ∀ ρ, 0 < ρ →
      (ρ = Hb.rat E A Z x₀ (-√θ) → Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = {-√θ}) ∧
      (Hb.rat E A Z x₀ (-√θ) < ρ → Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (ρ < Hb.rat E A Z x₀ (-√θ) → ∃ y₁ y₂, y₁ < -√θ ∧ -√θ < y₂ ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = {y₁, y₂}) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z H x₁ y₁ → 0 < x₁ → y₁ < 0 → Hb.Tr E A Z H x₂ y₂ → 0 < x₂ → y₂ < 0 →
        (y₂ < y₁ ∧ y₁ ≤ -√θ ∨ -√θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₂ y₂ < Hb.rat E A Z x₁ y₁)

theorem c27_true : c27 := by
  intro E A Z H θ h hc _
  refine ⟨Hb.conI hc _, ?_⟩
  intro x₀ ht₀ ρ hρ
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le] at ht₀ ⊢
  obtain ⟨r0, -, hnear⟩ := Hb.max4 hc hs ht₀
  rw [r0]
  obtain ⟨k1, k2, k3⟩ := Hb.comp4 hc hs hρ
  exact ⟨k1, k2, k3, hnear⟩

/-- apollonius-cutting-off-of-a-ratio-i-6-4val (Lib. I, Loc. 6, Cas. 4): "The extreme ratio becomes known thus:
... EK is to ΛZ as ΘH to the line composed of both ΘE, EZ and the line whose square is four times the rectangle
ΘE·EZ." Stated as: this is the greatest of the ratios cut off by lines through `H` meeting `ZΔ` and `EA`. -/
def c28 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → 1 < θ →
    IsGreatest {r | ∃ x y, Hb.Tr E A Z H x y ∧ 0 < x ∧ y < 0 ∧ r = Hb.rat E A Z x y}
      (dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z
        + √(4 * (dist (Hb.pt E Z θ) E * dist E Z))))

private lemma great4 {E A Z H : Pt} {s h : ℝ} (hc : Hb.CfgI E A Z H (s ^ 2) h) (hs : 0 < s) :
    IsGreatest {r | ∃ x y, Hb.Tr E A Z H x y ∧ 0 < x ∧ y < 0 ∧ r = Hb.rat E A Z x y}
      (h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2) := by
  have hh := hc.2.2.1
  have hc0 := Hb.cpos hc
  have hy0 : (-s) ≠ 0 := neg_ne_zero.2 hs.ne'
  have hyθ : (-s) ≠ s ^ 2 := ne_of_lt (by nlinarith)
  have ht0 := Hb.cfg_mk hc hy0 hyθ
  refine ⟨⟨_, -s, ht0, ?_, by linarith, ((Hb.max4 hc hs ht0).1).symm⟩, ?_⟩
  · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hh (by linarith)) (by nlinarith)
  · rintro r ⟨x, y, ht, _, hy, rfl⟩
    rw [(Hb.cfg_rat hc ht).2.2.2]
    have := mul_le_mul_of_nonneg_left (Hb.G4_le hs hy) hc0.le
    rwa [mul_one_div] at this

theorem c28_true : c28 := by
  intro E A Z H θ h hc _
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  rw [Hb.valP hc hs]
  exact great4 hc hs

/-- apollonius-cutting-off-of-a-ratio-i-6-dior (Lib. I, Loc. 6, summary): "It is evident that in no case can it
be constructed in all the modes. ... The least ratio in the second mode is ΘH : ZM [ΘH to the excess of ΘE + EZ
over the line whose square is 4·ΘE·EZ], the greatest in the fourth mode ΘH : ZΞ [ΘH to ΘE + EZ with that line];
ΘH : ZM is greater than ΘH : ZΞ. If the given ratio is as ΘH : ZM, it is constructed in three ways, by the first
and third cases and singly by the second, not by the fourth; if it is less than ΘH : ZM and greater than ΘH : ZΞ,
in two ways only, the first and third; if greater than ΘH : ZM, in four ways, the first, the third, and twice by
the second, not by the fourth; if it is the greatest, as ΘH : ZΞ, in three ways, the first, the third, and singly
by the fourth, not by the second; if less than ΘH : ZΞ, in four ways, the first, the third and twice by the
fourth, not by the second." Cases: 1 `ZΓ, EA`; 2 `ZΓ, EB`; 3 `ZE, EB`; 4 `ZΔ, EA`. -/
def c29 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → 1 < θ →
    dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z + √(4 * (dist (Hb.pt E Z θ) E * dist E Z)))
      < dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z - √(4 * (dist (Hb.pt E Z θ) E * dist E Z))) ∧
    ∀ ρ, 0 < ρ →
      ¬ ((Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).Nonempty ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 1 < y) ρ).Nonempty ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).Nonempty ∧
        (Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ).Nonempty) ∧
      (ρ = dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z
          - √(4 * (dist (Hb.pt E Z θ) E * dist E Z))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 1 < y) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z
          + √(4 * (dist (Hb.pt E Z θ) E * dist E Z))) < ρ ∧
        ρ < dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z
          - √(4 * (dist (Hb.pt E Z θ) E * dist E Z))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => x < 0 ∧ 1 < y) ρ = ∅ ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z
          - √(4 * (dist (Hb.pt E Z θ) E * dist E Z))) < ρ →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 1 < y) ρ).ncard = 2 ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (ρ = dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z
          + √(4 * (dist (Hb.pt E Z θ) E * dist E Z))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => x < 0 ∧ 1 < y) ρ = ∅ ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ).ncard = 1) ∧
      (ρ < dist (Hb.pt E Z θ) H / (dist (Hb.pt E Z θ) E + dist E Z
          + √(4 * (dist (Hb.pt E Z θ) E * dist E Z))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => x < 0 ∧ 1 < y) ρ = ∅ ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ).ncard = 2)

theorem c29_true : c29 := by
  intro E A Z H θ h hc h1
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  have hs1 : 1 < s := by nlinarith
  have hc0 := Hb.cpos hc
  have hm1 : (0:ℝ) < (1 - s) ^ 2 := by have := mul_pos (sub_pos.2 hs1) (sub_pos.2 hs1); nlinarith
  have hm2 : (0:ℝ) < (1 + s) ^ 2 := pow_pos (by linarith) 2
  rw [Hb.valM hc hs, Hb.valP hc hs]
  have hGL : h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 < h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 := by
    rw [div_lt_div_iff₀ hm2 hm1]; nlinarith [mul_pos hc0 hs]
  refine ⟨hGL, fun ρ hρ => ?_⟩
  obtain ⟨y1, e1⟩ := Hb.set_above (Q := Hb.Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) (s ^ 2)) (fun _ => rfl)
    (div_pos hρ hc0) (l := s ^ 2) (by rw [Hb.Q1_θ]; exact neg_neg_of_pos (pow_pos hs 2))
  obtain ⟨y3, e3⟩ := Hb.set_between (Q := Hb.Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) (s ^ 2)) (l := 0) (r := 1)
    (fun _ => rfl) zero_le_one (by rw [Hb.Q1_zero, Hb.Q1_one]; nlinarith [mul_pos (div_pos hρ hc0) (pow_pos hs 2)])
  obtain ⟨r2e, r2n, r2t⟩ := Hb.C2_reg (div_pos hρ hc0) one_pos hs1 (by nlinarith : s < s ^ 2)
    (by rw [Hb.Q2_one]; norm_num) (by rw [Hb.Q2_θ]; exact pow_pos hs 2)
  obtain ⟨k1, k2, k3⟩ := Hb.comp4 hc hs hρ
  have n1 := congrArg Set.ncard e1
  have n3 := congrArg Set.ncard e3
  rw [Set.ncard_singleton] at n1 n3
  rw [Hb.S6_1 hc h1, Hb.S6_2 hc h1, Hb.S6_3 hc h1]
  have L1 : ρ = h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 → ρ / (h * ‖A - E‖ / ‖Z - E‖) * (1 - s) ^ 2 = 1 :=
    (Hb.kap_eq hc0 hm1).2
  have L2 : ρ < h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 → ρ / (h * ‖A - E‖ / ‖Z - E‖) * (1 - s) ^ 2 < 1 :=
    (Hb.kap_lt hc0 hm1).2
  have L3 : h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 < ρ → 1 < ρ / (h * ‖A - E‖ / ‖Z - E‖) * (1 - s) ^ 2 :=
    (Hb.kap_gt hc0 hm1).2
  refine ⟨?_, fun he => ?_, fun hb => ?_, fun hg => ?_, fun he => ?_, fun hl => ?_⟩
  · rintro ⟨-, h2, -, h4⟩
    rcases lt_or_ge ρ (h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2) with hlt | hge
    · rw [r2n (L2 hlt)] at h2; exact Set.not_nonempty_empty h2
    · rw [k2 (by linarith)] at h4; exact Set.not_nonempty_empty h4
  · exact ⟨n1, by rw [r2e (L1 he), Set.ncard_singleton], n3, k2 (by rw [he]; exact hGL)⟩
  · exact ⟨n1, r2n (L2 hb.2), n3, k2 hb.1⟩
  · obtain ⟨y₁, y₂, hy1, hy2, e2⟩ := r2t (L3 hg)
    exact ⟨n1, by rw [e2, Set.ncard_pair (ne_of_lt (by linarith))], n3, k2 (by linarith)⟩
  · exact ⟨n1, r2n (L2 (by rw [he]; exact hGL)), n3, by rw [k1 he, Set.ncard_singleton]⟩
  · obtain ⟨y₁, y₂, hy1, hy2, e4⟩ := k3 hl
    exact ⟨n1, r2n (L2 (by linarith)), n3, by rw [e4, Set.ncard_pair (ne_of_lt (by linarith))]⟩

/-! ## Book I, Locus 7 (the parallel through `H` falls between `E` and `Z`) -/

/-- apollonius-cutting-off-of-a-ratio-i-7-1 (Lib. I, Loc. 7, Cas. 1): "Let KHΛ be drawn cutting off from ZΓ, EA
the ratio EΛ : ZK equal to the given ratio. Let EΛ : ZK = ΘH : ZM ... then rectangle EΘ·MZ equals rectangle ΘK·KM;
applying it to the given line ΘM exceeding by a square, the point K is had ... I say also that it alone does
this." `M` is taken on `ZΓ` with `ΘH : ZM` the given ratio; then `M` lies between `Z` and `K`. -/
def c30 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    Hb.ConI E A Z H (fun x y => 0 < x ∧ 1 < y) ∧
    (∀ ρ, 0 < ρ → ∃! y, y ∈ Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ) ∧
    (∀ x y m, Hb.Tr E A Z H x y → 0 < x → 1 < y → 1 < m →
      dist (Hb.pt E Z θ) H / dist Z (Hb.pt E Z m) = Hb.rat E A Z x y →
      m < y ∧ dist (Hb.pt E Z θ) (Hb.pt E Z y) * dist (Hb.pt E Z y) (Hb.pt E Z m)
        = dist E (Hb.pt E Z θ) * dist Z (Hb.pt E Z m))

private lemma uniq_of_eq {S : Set ℝ} {y₀ : ℝ} (e : S = {y₀}) : ∃! y, y ∈ S :=
  ⟨y₀, by simp [e], fun y hy => by simpa [e] using hy⟩

theorem c30_true : c30 := by
  intro E A Z H θ h hc h1
  refine ⟨Hb.conI hc _, ?_⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  have hc0 := Hb.cpos hc
  obtain ⟨hp, hq⟩ := Hb.cfg_pq hc
  have hh := hc.2.2.1
  refine ⟨fun ρ hρ => ?_, fun x y m ht hx hy1 hm1 hrat => ?_⟩
  · obtain ⟨y1, e1⟩ := Hb.set_above (Q := Hb.Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) (s ^ 2)) (fun _ => rfl)
      (div_pos hρ hc0) (l := 1) (by rw [Hb.Q1_one]; norm_num)
    exact uniq_of_eq ((Hb.S7_1 hc h1 ρ).trans e1)
  · obtain ⟨-, -, -, hr⟩ := Hb.cfg_rat hc ht
    have hD : 0 < (y - s ^ 2) * (y - 1) := mul_pos (by linarith) (by linarith)
    rw [hr, Hb.G_out (by linarith) hD, (Hb.vals hc).1, Hb.d_Wp,
      abs_of_neg (by linarith : 1 - m < 0)] at hrat
    have key := Hb.cancel_aux (mul_pos hh hp) hq (by linarith : (0:ℝ) < -(1 - m)) hD hrat
    have A1 : y * (y - m) = s ^ 2 * (y - 1) := by linear_combination key
    have hym : m < y := by
      nlinarith [mul_pos (pow_pos hs 2) (by linarith : (0:ℝ) < y - 1)]
    refine ⟨hym, ?_⟩
    rw [Hb.d_pp, Hb.d_pp, Hb.d_Op, Hb.d_Wp, abs_of_neg (by linarith : s ^ 2 - y < 0),
      abs_of_pos (by linarith : 0 < y - m), abs_of_pos (pow_pos hs 2),
      abs_of_neg (by linarith : 1 - m < 0)]
    have h3 : y * ((y - s ^ 2) * (y - m)) = y * (s ^ 2 * (m - 1)) := by
      linear_combination (y - s ^ 2) * A1 + s ^ 2 * key
    have h4 := mul_left_cancel₀ (ne_of_gt (by linarith : (0:ℝ) < y)) h3
    linear_combination ‖Z - E‖ ^ 2 * h4

/-- apollonius-cutting-off-of-a-ratio-i-7-2 (Lib. I, Loc. 7, Cas. 2): "Let KΛ be drawn cutting off from ZE, EA
the ratio EΛ : KZ equal to the given ratio. Let ΘH : ZM = EΛ : ZK ... EK is greater than KΘ, therefore KZ is
greater than ZM ... the rectangle EΘ·ZM equals the rectangle KΘ·KM ... to be applied to the known line ΘM
deficient by a square." `M` is taken on the ray `ZE` with `ΘH : ZM` the given ratio. -/
def c31 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    ∀ x y m, Hb.Tr E A Z H x y → 0 < x → 0 < y → y < 1 → m < 1 →
      dist (Hb.pt E Z θ) H / dist Z (Hb.pt E Z m) = Hb.rat E A Z x y →
      θ < y ∧ y < m ∧ dist (Hb.pt E Z θ) (Hb.pt E Z y) * dist (Hb.pt E Z y) (Hb.pt E Z m)
        = dist E (Hb.pt E Z θ) * dist Z (Hb.pt E Z m)

theorem c31_true : c31 := by
  intro E A Z H θ h hc h1 x y m ht hx hy0 hy1 hm1 hrat
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  obtain ⟨hp, hq⟩ := Hb.cfg_pq hc
  have hh := hc.2.2.1
  obtain ⟨-, -, hx', hr⟩ := Hb.cfg_rat hc ht
  have hsy : s ^ 2 < y := by
    rw [hx', Hb.xpos hh] at hx
    rcases hx with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2
    · linarith
  have hD : 0 < (y - s ^ 2) * (1 - y) := mul_pos (by linarith) (by linarith)
  rw [hr, Hb.G_in hy0 hD, (Hb.vals hc).1, Hb.d_Wp, abs_of_pos (by linarith : (0:ℝ) < 1 - m)] at hrat
  have key := Hb.cancel_aux (mul_pos hh hp) hq (by linarith : (0:ℝ) < 1 - m) hD hrat
  have A1 : y * (m - y) = s ^ 2 * (1 - y) := by linear_combination key
  have hym : y < m := by
    nlinarith [mul_pos (pow_pos hs 2) (by linarith : (0:ℝ) < 1 - y)]
  refine ⟨hsy, hym, ?_⟩
  rw [Hb.d_pp, Hb.d_pp, Hb.d_Op, Hb.d_Wp, abs_of_neg (by linarith : s ^ 2 - y < 0),
    abs_of_neg (by linarith : y - m < 0), abs_of_pos (pow_pos hs 2),
    abs_of_pos (by linarith : (0:ℝ) < 1 - m)]
  have h3 : y * ((y - s ^ 2) * (m - y)) = y * (s ^ 2 * (1 - m)) := by
    linear_combination (y - s ^ 2) * A1 + s ^ 2 * key
  have h4 := mul_left_cancel₀ (ne_of_gt hy0) h3
  linear_combination ‖Z - E‖ ^ 2 * h4

/-- apollonius-cutting-off-of-a-ratio-i-7-2d (Lib. I, Loc. 7, Cas. 2): "... so that the point K be had on the line
ΘM: but this cannot be done generally. Therefore it is not always, nor in every case, possible to compose the
problem." -/
def c32 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    ∃ ρ, 0 < ρ ∧ Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = ∅

theorem c32_true : c32 := by
  intro E A Z H θ h hc h1
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  have hs1 : s < 1 := by nlinarith
  have hc0 := Hb.cpos hc
  have hm : (0:ℝ) < (1 - s) ^ 2 := pow_pos (by linarith) 2
  have hv : 0 < h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 := div_pos hc0 hm
  refine ⟨h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 / 2, half_pos hv, ?_⟩
  exact (Hb.comp2 hc hs hs1 (half_pos hv)).2.1 (by linarith)

/-- apollonius-cutting-off-of-a-ratio-i-7-2ext (Lib. I, Loc. 7, Cas. 2): "It is done singularly if the point K is
found in the middle of ΘM. ... Suppose ΘM bisected at K and the rectangle ΘE·MZ equal to ΘK·KM; ... therefore KE
is a mean proportional between ZE and ΘE. ... The lemma is composed thus: let EK be taken a mean proportional
between ZE, EΘ, and KM equal to ΘK. The point M falls on this side of Z, because ZK is greater than KΘ. ... I say
that the rectangle ZM·ΘE equals ΘK·KM, and that EΛ : KZ = ΘH : ZM." `K = pt E Z √θ`, `M = pt E Z (2√θ − θ)`. -/
def c33 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    (∀ m, m < 1 → dist (Hb.pt E Z θ) E * dist Z (Hb.pt E Z m)
        = dist (Hb.pt E Z θ) (Hb.pt E Z ((θ + m) / 2)) * dist (Hb.pt E Z ((θ + m) / 2)) (Hb.pt E Z m) →
      dist E (Hb.pt E Z ((θ + m) / 2)) ^ 2 = dist Z E * dist E (Hb.pt E Z θ)) ∧
    dist (Hb.pt E Z θ) (Hb.pt E Z √θ) < dist (Hb.pt E Z √θ) Z ∧
    (√θ < 2 * √θ - θ ∧ 2 * √θ - θ < 1) ∧
    dist Z (Hb.pt E Z (2 * √θ - θ)) * dist (Hb.pt E Z θ) E
      = dist (Hb.pt E Z θ) (Hb.pt E Z √θ) * dist (Hb.pt E Z √θ) (Hb.pt E Z (2 * √θ - θ)) ∧
    ∀ x, Hb.Tr E A Z H x √θ → Hb.rat E A Z x √θ = dist (Hb.pt E Z θ) H / dist Z (Hb.pt E Z (2 * √θ - θ))

/-- The analysis shared by the two extreme cases (`K` the midpoint of `ΘM`). -/
private lemma ext_analysis {E Z : Pt} {s m : ℝ} (hm : m < 1)
    (hyp : dist (Hb.pt E Z (s ^ 2)) E * dist Z (Hb.pt E Z m)
      = dist (Hb.pt E Z (s ^ 2)) (Hb.pt E Z ((s ^ 2 + m) / 2))
        * dist (Hb.pt E Z ((s ^ 2 + m) / 2)) (Hb.pt E Z m)) :
    dist E (Hb.pt E Z ((s ^ 2 + m) / 2)) ^ 2 = dist Z E * dist E (Hb.pt E Z (s ^ 2)) := by
  rw [Hb.d_pO, Hb.d_Wp, Hb.d_pp, Hb.d_pp, abs_of_nonneg (sq_nonneg s),
    abs_of_pos (by linarith : (0:ℝ) < 1 - m),
    show s ^ 2 - (s ^ 2 + m) / 2 = (s ^ 2 - m) / 2 by ring,
    show (s ^ 2 + m) / 2 - m = (s ^ 2 - m) / 2 by ring] at hyp
  have e : |(s ^ 2 - m) / 2| * ‖Z - E‖ * (|(s ^ 2 - m) / 2| * ‖Z - E‖)
      = (|(s ^ 2 - m) / 2| * |(s ^ 2 - m) / 2|) * ‖Z - E‖ ^ 2 := by ring
  rw [e, abs_mul_abs_self] at hyp
  rw [Hb.d_Op, Hb.d_WO E Z, Hb.d_Op, abs_of_nonneg (sq_nonneg s), mul_pow, sq_abs]
  linear_combination (-1 : ℝ) * hyp

theorem c33_true : c33 := by
  intro E A Z H θ h hc h1
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le]
  have hs1 : s < 1 := by nlinarith
  obtain ⟨hp, hq⟩ := Hb.cfg_pq hc
  have hh := hc.2.2.1
  have hm : (0:ℝ) < (1 - s) ^ 2 := pow_pos (by linarith) 2
  have hss : s ^ 2 < s := by nlinarith
  refine ⟨fun m hm1 hyp => ext_analysis hm1 hyp, ?_, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
  · rw [Hb.d_pp, Hb.d_pW, abs_of_neg (by linarith : s ^ 2 - s < 0), abs_of_pos (by linarith : (0:ℝ) < 1 - s)]
    nlinarith [mul_pos hm hq]
  · rw [Hb.d_Wp, Hb.d_pO, Hb.d_pp, Hb.d_pp, abs_of_pos (by nlinarith : (0:ℝ) < 1 - (2 * s - s ^ 2)),
      abs_of_pos (pow_pos hs 2), abs_of_neg (by linarith : s ^ 2 - s < 0),
      abs_of_neg (by nlinarith : s - (2 * s - s ^ 2) < 0)]
    ring
  · intro x ht
    rw [(Hb.cfg_rat hc ht).2.2.2, Hb.G2_val hs (ne_of_lt hs1), (Hb.vals hc).1, Hb.d_Wp,
      abs_of_pos (by nlinarith : (0:ℝ) < 1 - (2 * s - s ^ 2)), mul_one_div, div_div]
    congr 1; ring

/-- apollonius-cutting-off-of-a-ratio-i-7-2min (Lib. I, Loc. 7, Cas. 2): "... it must be inquired whether the line
KΛ cuts off the ratio EΛ : KZ greater or less than all lines drawn through H meeting EA, ZE ... the line KA cuts
off a smaller ratio than NΞ; and it is manifest that of all lines through H cutting ΘZ, EA, KΛ cuts off the least
ratio. ... Therefore lines nearer to KΛ always cut off smaller ratios than lines farther from it."
`K = pt E Z √θ` (`EK` the mean proportional between `ZE`, `EΘ`). -/
def c34 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    ∀ x₀, Hb.Tr E A Z H x₀ √θ →
      (∀ x y, Hb.Tr E A Z H x y → 0 < x → 0 < y → y < 1 → y ≠ √θ →
        Hb.rat E A Z x₀ √θ < Hb.rat E A Z x y) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z H x₁ y₁ → 0 < x₁ → 0 < y₁ → y₁ < 1 →
        Hb.Tr E A Z H x₂ y₂ → 0 < x₂ → 0 < y₂ → y₂ < 1 →
        (y₂ < y₁ ∧ y₁ ≤ √θ ∨ √θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₁ y₁ < Hb.rat E A Z x₂ y₂)

private lemma min2 {E A Z H : Pt} {s h : ℝ} (hc : Hb.CfgI E A Z H (s ^ 2) h) (hs : 0 < s) (hs1 : s < 1)
    {x₀ : ℝ} (ht₀ : Hb.Tr E A Z H x₀ s) :
    Hb.rat E A Z x₀ s = h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 ∧
    (∀ x y, Hb.Tr E A Z H x y → 0 < x → 0 < y → y < 1 → s ^ 2 < y) ∧
    (∀ x y, Hb.Tr E A Z H x y → 0 < x → 0 < y → y < 1 → y ≠ s →
        Hb.rat E A Z x₀ s < Hb.rat E A Z x y) ∧
    (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z H x₁ y₁ → 0 < x₁ → 0 < y₁ → y₁ < 1 →
        Hb.Tr E A Z H x₂ y₂ → 0 < x₂ → 0 < y₂ → y₂ < 1 →
        (y₂ < y₁ ∧ y₁ ≤ s ∨ s ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₁ y₁ < Hb.rat E A Z x₂ y₂) := by
  have hh := hc.2.2.1
  have hc0 := Hb.cpos hc
  have r0 := (Hb.cfg_rat hc ht₀).2.2.2
  rw [Hb.G2_val hs (ne_of_lt hs1), mul_one_div] at r0
  have btw : ∀ x y, Hb.Tr E A Z H x y → 0 < x → 0 < y → y < 1 → s ^ 2 < y := by
    intro x y ht hx _ _
    obtain ⟨-, -, hx', -⟩ := Hb.cfg_rat hc ht
    rw [hx', Hb.xpos hh] at hx
    rcases hx with ⟨-, h2⟩ | ⟨h2, -⟩
    · exact h2
    · linarith
  refine ⟨r0, btw, ?_, ?_⟩
  · intro x y ht hx hy0 hy1 hne
    rw [(Hb.cfg_rat hc ht₀).2.2.2, (Hb.cfg_rat hc ht).2.2.2, Hb.G2_val hs (ne_of_lt hs1)]
    exact mul_lt_mul_of_pos_left (Hb.G2_gt hy0
      (mul_pos (by linarith [btw x y ht hx hy0 hy1]) (by linarith)) hne) hc0
  · intro x₁ y₁ x₂ y₂ ht₁ hx₁ hy₁ hy₁' ht₂ hx₂ hy₂ hy₂' hcase
    rw [(Hb.cfg_rat hc ht₁).2.2.2, (Hb.cfg_rat hc ht₂).2.2.2]
    exact mul_lt_mul_of_pos_left (Hb.G2_near hs hy₁ hy₂
      (mul_pos (by linarith [btw x₁ y₁ ht₁ hx₁ hy₁ hy₁']) (by linarith))
      (mul_pos (by linarith [btw x₂ y₂ ht₂ hx₂ hy₂ hy₂']) (by linarith)) hcase) hc0

theorem c34_true : c34 := by
  intro E A Z H θ h hc h1 x₀ ht₀
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le] at ht₀ ⊢
  have hs1 : s < 1 := by nlinarith
  obtain ⟨-, -, m1, m2⟩ := min2 hc hs hs1 ht₀
  exact ⟨m1, m2⟩

/-- apollonius-cutting-off-of-a-ratio-i-7-2c (Lib. I, Loc. 7, Cas. 2): "The line KΛ cuts off the ratio EΛ : KZ less
than any other ... The proposed ratio is either the same as EΛ : KZ, or less, or greater. If the same, KΛ satisfies
the problem, and it alone ... If less, the problem is impossible ... If greater ... the rectangle is applied to ΘO
deficient by a square in two ways, on either side of the point K ... both lines satisfy the problem. And it is
manifest that the lines nearer to KΛ on either side cut off smaller ratios than those farther from it." -/
def c35 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    Hb.ConI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ∧
    ∀ x₀, Hb.Tr E A Z H x₀ √θ → ∀ ρ, 0 < ρ →
      (ρ = Hb.rat E A Z x₀ √θ → Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = {√θ}) ∧
      (ρ < Hb.rat E A Z x₀ √θ → Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = ∅) ∧
      (Hb.rat E A Z x₀ √θ < ρ → ∃ y₁ y₂, y₁ < √θ ∧ √θ < y₂ ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = {y₁, y₂}) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z H x₁ y₁ → 0 < x₁ → 0 < y₁ → y₁ < 1 →
        Hb.Tr E A Z H x₂ y₂ → 0 < x₂ → 0 < y₂ → y₂ < 1 →
        (y₂ < y₁ ∧ y₁ ≤ √θ ∨ √θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₁ y₁ < Hb.rat E A Z x₂ y₂)

theorem c35_true : c35 := by
  intro E A Z H θ h hc h1
  refine ⟨Hb.conI hc _, ?_⟩
  intro x₀ ht₀ ρ hρ
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le] at ht₀ ⊢
  have hs1 : s < 1 := by nlinarith
  obtain ⟨r0, -, -, hnear⟩ := min2 hc hs hs1 ht₀
  rw [r0]
  obtain ⟨k1, k2, k3⟩ := Hb.comp2 hc hs hs1 hρ
  exact ⟨k1, k2, k3, hnear⟩

/-- apollonius-cutting-off-of-a-ratio-i-7-2val (Lib. I, Loc. 7, Cas. 2): "The extreme ratio is determined thus ...
that least ratio is equal to the ratio of ΘH to the excess by which ZE, ΘE together exceed the line whose square is
four times the rectangle ZE·ΘE." Stated as: this is the least of the ratios cut off by lines through `H` meeting
`ZE` and `EA`. -/
def c36 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    IsLeast {r | ∃ x y, Hb.Tr E A Z H x y ∧ 0 < x ∧ 0 < y ∧ y < 1 ∧ r = Hb.rat E A Z x y}
      (dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
        - √(4 * (dist Z E * dist (Hb.pt E Z θ) E))))

theorem c36_true : c36 := by
  intro E A Z H θ h hc h1
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  have hs1 : s < 1 := by nlinarith
  have hh := hc.2.2.1
  have hc0 := Hb.cpos hc
  rw [Hb.valM' hc hs]
  have hss : s ^ 2 < s := by nlinarith
  have ht0 := Hb.cfg_mk hc (y := s) hs.ne' (ne_of_gt hss)
  obtain ⟨r0, btw, -, -⟩ := min2 hc hs hs1 ht0
  refine ⟨⟨_, s, ht0, ?_, hs, hs1, r0.symm⟩, ?_⟩
  · exact div_pos (mul_pos hh hs) (by linarith)
  · rintro r ⟨x, y, ht, hx, hy0, hy1, rfl⟩
    rw [(Hb.cfg_rat hc ht).2.2.2]
    have := mul_le_mul_of_nonneg_left (Hb.G2_ge hs (ne_of_lt hs1) hy0
      (mul_pos (by linarith [btw x y ht hx hy0 hy1]) (by linarith))) hc0.le
    rwa [mul_one_div] at this

/-- apollonius-cutting-off-of-a-ratio-i-7-3 (Lib. I, Loc. 7, Cas. 3): "Let KΛ be drawn cutting off from EB, ZE the
ratio ΛE : ZK equal to the given ratio, and let ΘH : ZM = ΛE : ZK ... compounding, EΘ : ΘK = KM : MZ, whence the
rectangle ΘE·MZ equals MK·KΘ ... applying it to the given line MΘ exceeding by a square, the point K is given ...
I say also that it alone does this." `M` is taken on `ZΓ` with `ΘH : ZM` the given ratio; `K` then lies beyond `Θ`
from `M`. -/
def c37 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    Hb.ConI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ∧
    (∀ ρ, 0 < ρ → ∃! y, y ∈ Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ) ∧
    (∀ x y m, Hb.Tr E A Z H x y → x < 0 → 0 < y → y < 1 → 1 < m →
      dist (Hb.pt E Z θ) H / dist Z (Hb.pt E Z m) = Hb.rat E A Z x y →
      y < θ ∧ dist (Hb.pt E Z m) (Hb.pt E Z y) * dist (Hb.pt E Z y) (Hb.pt E Z θ)
        = dist (Hb.pt E Z θ) E * dist (Hb.pt E Z m) Z)

theorem c37_true : c37 := by
  intro E A Z H θ h hc h1
  refine ⟨Hb.conI hc _, ?_⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  have hc0 := Hb.cpos hc
  obtain ⟨hp, hq⟩ := Hb.cfg_pq hc
  have hh := hc.2.2.1
  refine ⟨fun ρ hρ => ?_, fun x y m ht hx hy0 hy1 hm1 hrat => ?_⟩
  · obtain ⟨y3, e3⟩ := Hb.set_between (Q := Hb.Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) (s ^ 2)) (l := 0)
      (r := s ^ 2) (fun _ => rfl) (sq_nonneg s)
      (by rw [Hb.Q1_zero, Hb.Q1_θ]; nlinarith [div_pos hρ hc0, pow_pos hs 2, mul_pos (div_pos hρ hc0) (pow_pos hs 2)])
    exact uniq_of_eq ((Hb.S7_3 hc h1 ρ).trans e3)
  · obtain ⟨-, -, hx', hr⟩ := Hb.cfg_rat hc ht
    have hys : y < s ^ 2 := by
      rw [hx', Hb.xneg hh] at hx
      rcases hx with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2
      · linarith
    have hD : 0 < (y - s ^ 2) * (y - 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    rw [hr, Hb.G_out hy0 hD, (Hb.vals hc).1, Hb.d_Wp, abs_of_neg (by linarith : 1 - m < 0)] at hrat
    have key := Hb.cancel_aux (mul_pos hh hp) hq (by linarith : (0:ℝ) < -(1 - m)) hD hrat
    have A1 : y * (m - y) = s ^ 2 * (1 - y) := by linear_combination (-1 : ℝ) * key
    refine ⟨hys, ?_⟩
    rw [Hb.d_pp, Hb.d_pp, Hb.d_pO, Hb.d_pW, abs_of_pos (by linarith : (0:ℝ) < m - y),
      abs_of_neg (by linarith : y - s ^ 2 < 0), abs_of_pos (pow_pos hs 2),
      abs_of_neg (by linarith : 1 - m < 0)]
    have h3 : y * ((m - y) * (s ^ 2 - y)) = y * (s ^ 2 * (m - 1)) := by
      linear_combination (s ^ 2 - y) * A1 + s ^ 2 * key
    have h4 := mul_left_cancel₀ (ne_of_gt hy0) h3
    linear_combination ‖Z - E‖ ^ 2 * h4

/-- apollonius-cutting-off-of-a-ratio-i-7-4 (Lib. I, Loc. 7, Cas. 4): "Let HK be drawn in the fourth mode cutting
off from EA, ZΔ the ratio EΛ : KZ equal to the given ratio. Let ΘH : ZM = EΛ : KZ ... alternately ΘH : EΛ, that is
ΘK : KE, as MZ : ZK; and by conversion ΘK : ΘE = ZM : MK; so the rectangle ΘE·ZM equals ΘK·KM ... applying it to
the given line ΘM deficient by a square, the point K becomes known." `M` is taken on the ray `ZE` with `ΘH : ZM`
the given ratio; then `M` lies beyond `K`. -/
def c38 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    ∀ x y m, Hb.Tr E A Z H x y → 0 < x → y < 0 → m < 1 →
      dist (Hb.pt E Z θ) H / dist Z (Hb.pt E Z m) = Hb.rat E A Z x y →
      m < y ∧ dist (Hb.pt E Z θ) (Hb.pt E Z y) * dist (Hb.pt E Z y) (Hb.pt E Z m)
        = dist (Hb.pt E Z θ) E * dist Z (Hb.pt E Z m)

theorem c38_true : c38 := by
  intro E A Z H θ h hc h1 x y m ht hx hy hm1 hrat
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  obtain ⟨hp, hq⟩ := Hb.cfg_pq hc
  have hh := hc.2.2.1
  obtain ⟨-, -, -, hr⟩ := Hb.cfg_rat hc ht
  have hD : 0 < (s ^ 2 - y) * (1 - y) := mul_pos (by nlinarith) (by linarith)
  rw [hr, Hb.G_neg (pow_pos hs 2) hy, (Hb.vals hc).1, Hb.d_Wp,
    abs_of_pos (by linarith : (0:ℝ) < 1 - m)] at hrat
  have key := Hb.cancel_aux (mul_pos hh hp) hq (by linarith : (0:ℝ) < 1 - m) hD hrat
  have A1 : -y * (y - m) = s ^ 2 * (1 - y) := by linear_combination (-1 : ℝ) * key
  have hym : m < y := by
    nlinarith [mul_pos (pow_pos hs 2) (by linarith : (0:ℝ) < 1 - y)]
  refine ⟨hym, ?_⟩
  rw [Hb.d_pp, Hb.d_pp, Hb.d_pO, Hb.d_Wp, abs_of_pos (by nlinarith : (0:ℝ) < s ^ 2 - y),
    abs_of_pos (by linarith : (0:ℝ) < y - m), abs_of_pos (pow_pos hs 2),
    abs_of_pos (by linarith : (0:ℝ) < 1 - m)]
  have h3 : -y * ((s ^ 2 - y) * (y - m)) = -y * (s ^ 2 * (1 - m)) := by
    linear_combination (s ^ 2 - y) * A1 + s ^ 2 * key
  have h4 := mul_left_cancel₀ (ne_of_gt (by linarith : (0:ℝ) < -y)) h3
  linear_combination ‖Z - E‖ ^ 2 * h4

/-- apollonius-cutting-off-of-a-ratio-i-7-4d (Lib. I, Loc. 7, Cas. 4): "... that application cannot always be
made, for the causes just stated, unless the ratio be within certain limits; and so the construction of the problem
cannot always be effected." -/
def c39 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    (∃ ρ, 0 < ρ ∧ Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
    ∃ ρ, 0 < ρ ∧ (Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ).Nonempty

theorem c39_true : c39 := by
  intro E A Z H θ h hc h1
  refine ⟨?_, ?_⟩
  swap
  · obtain ⟨hli, hθ, hh, hH⟩ := hc
    have hH' : H = E + θ • (Z - E) + h • (A - E) := by rw [hH]; unfold Hb.pt; abel
    have hx : 0 < h / (1 + θ) := by positivity
    have hT : Hb.Tr E A Z H (h / (1 + θ)) (-1) := (Hb.tr_iff hli hH' hθ.ne' hh.ne' _ _).2
      ⟨hx.ne', by norm_num, by field_simp; ring⟩
    refine ⟨Hb.rat E A Z (h / (1 + θ)) (-1), ?_, -1, h / (1 + θ), hT, ⟨hx, by norm_num⟩, rfl⟩
    have hA : 0 < ‖A - E‖ := norm_pos_iff.2 (by simpa using hli.ne_zero 0)
    have hZ : 0 < ‖Z - E‖ := norm_pos_iff.2 (by simpa using hli.ne_zero 1)
    unfold Hb.rat; rw [Hb.d_Op, Hb.d_Wp]; norm_num; positivity
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  have hc0 := Hb.cpos hc
  have hv : 0 < h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 := div_pos hc0 (pow_pos (by linarith) 2)
  refine ⟨2 * (h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2), mul_pos two_pos hv, ?_⟩
  exact (Hb.comp4 hc hs (mul_pos two_pos hv)).2.1 (by linarith)

/-- apollonius-cutting-off-of-a-ratio-i-7-4ext (Lib. I, Loc. 7, Cas. 4): "It is done singularly if the point K is
found in the middle of ΘM ... let ZM·ΘE equal ΘK·KM ... therefore EK is a mean proportional between ZE, EΘ ...
The proposition is composed thus: let EK be taken a mean proportional between ZE, EΘ, and KM made equal to KΘ, and
KH joined. I say that the rectangle ZM·EΘ equals ΘK·KM, and that EΛ : ZK = ΘH : ZM." `K = pt E Z (−√θ)`,
`M = pt E Z (−2√θ − θ)`. -/
def c40 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    (∀ m, m < 1 → dist (Hb.pt E Z θ) E * dist Z (Hb.pt E Z m)
        = dist (Hb.pt E Z θ) (Hb.pt E Z ((θ + m) / 2)) * dist (Hb.pt E Z ((θ + m) / 2)) (Hb.pt E Z m) →
      dist E (Hb.pt E Z ((θ + m) / 2)) ^ 2 = dist Z E * dist E (Hb.pt E Z θ)) ∧
    dist Z (Hb.pt E Z (-2 * √θ - θ)) * dist E (Hb.pt E Z θ)
      = dist (Hb.pt E Z θ) (Hb.pt E Z (-√θ)) * dist (Hb.pt E Z (-√θ)) (Hb.pt E Z (-2 * √θ - θ)) ∧
    ∀ x, Hb.Tr E A Z H x (-√θ) →
      Hb.rat E A Z x (-√θ) = dist (Hb.pt E Z θ) H / dist Z (Hb.pt E Z (-2 * √θ - θ))

theorem c40_true : c40 := by
  intro E A Z H θ h hc h1
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le]
  refine ⟨fun m hm1 hyp => ext_analysis hm1 hyp, ?_, ?_⟩
  · rw [Hb.d_Wp, Hb.d_Op, Hb.d_pp, Hb.d_pp, abs_of_pos (by nlinarith : (0:ℝ) < 1 - (-2 * s - s ^ 2)),
      abs_of_pos (pow_pos hs 2), abs_of_pos (by nlinarith : (0:ℝ) < s ^ 2 - -s),
      abs_of_pos (by nlinarith : (0:ℝ) < -s - (-2 * s - s ^ 2))]
    ring
  · intro x ht
    rw [(Hb.cfg_rat hc ht).2.2.2, Hb.G4_val hs, (Hb.vals hc).1, Hb.d_Wp,
      abs_of_pos (by nlinarith : (0:ℝ) < 1 - (-2 * s - s ^ 2)), mul_one_div, div_div]
    congr 1; ring

/-- apollonius-cutting-off-of-a-ratio-i-7-4max (Lib. I, Loc. 7, Cas. 4): "It is now to be inquired whether the line
HK cuts off the ratio EΛ : ZK less or greater than any other line through H meeting ZΔ, EA ... among all lines
through H cutting ZΔ, EA the line HK cuts off the greatest ratio EΛ : ZK. I say moreover that the lines nearer to
HK cut off greater ratios than lines farther from it." `K = pt E Z (−√θ)`. -/
def c41 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    ∀ x₀, Hb.Tr E A Z H x₀ (-√θ) →
      (∀ x y, Hb.Tr E A Z H x y → 0 < x → y < 0 → y ≠ -√θ →
        Hb.rat E A Z x y < Hb.rat E A Z x₀ (-√θ)) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z H x₁ y₁ → 0 < x₁ → y₁ < 0 → Hb.Tr E A Z H x₂ y₂ → 0 < x₂ → y₂ < 0 →
        (y₂ < y₁ ∧ y₁ ≤ -√θ ∨ -√θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₂ y₂ < Hb.rat E A Z x₁ y₁)

theorem c41_true : c41 := by
  intro E A Z H θ h hc _ x₀ ht₀
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le] at ht₀ ⊢
  exact (Hb.max4 hc hs ht₀).2

/-- apollonius-cutting-off-of-a-ratio-i-7-4c (Lib. I, Loc. 7, Cas. 4): "This line HK cuts off the ratio EΛ : ZK
greater than any other line through H meeting ZΔ, EA. The proposed ratio is either EΛ : ZK, or greater, or less:
if equal, the line HΛK satisfies the problem; if greater, the problem is impossible, since the proposed ratio is
greater than the greatest; if less ... the rectangle is applied to ΘO deficient by a square in two ways, on either
side of the point K ... both HN, HP satisfy the problem. It is manifest that lines nearer to HK on either side cut
off greater ratios than lines farther from it." -/
def c42 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    Hb.ConI E A Z H (fun x y => 0 < x ∧ y < 0) ∧
    ∀ x₀, Hb.Tr E A Z H x₀ (-√θ) → ∀ ρ, 0 < ρ →
      (ρ = Hb.rat E A Z x₀ (-√θ) → Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = {-√θ}) ∧
      (Hb.rat E A Z x₀ (-√θ) < ρ → Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (ρ < Hb.rat E A Z x₀ (-√θ) → ∃ y₁ y₂, y₁ < -√θ ∧ -√θ < y₂ ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = {y₁, y₂}) ∧
      (∀ x₁ y₁ x₂ y₂, Hb.Tr E A Z H x₁ y₁ → 0 < x₁ → y₁ < 0 → Hb.Tr E A Z H x₂ y₂ → 0 < x₂ → y₂ < 0 →
        (y₂ < y₁ ∧ y₁ ≤ -√θ ∨ -√θ ≤ y₁ ∧ y₁ < y₂) → Hb.rat E A Z x₂ y₂ < Hb.rat E A Z x₁ y₁)

theorem c42_true : c42 := by
  intro E A Z H θ h hc _
  refine ⟨Hb.conI hc _, ?_⟩
  intro x₀ ht₀ ρ hρ
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  simp only [Real.sqrt_sq hs.le] at ht₀ ⊢
  obtain ⟨r0, -, hnear⟩ := Hb.max4 hc hs ht₀
  rw [r0]
  obtain ⟨k1, k2, k3⟩ := Hb.comp4 hc hs hρ
  exact ⟨k1, k2, k3, hnear⟩

/-- apollonius-cutting-off-of-a-ratio-i-7-4val (Lib. I, Loc. 7, Cas. 4): "The greatest ratio is determined thus:
since that greatest ratio is EΛ : ZK, or ΘH : ZM, ... the ratio will be as ΘH to the line composed of both ZE, ΘE
and of the line whose square is four times the rectangle ΘE·ZE." Stated as: this is the greatest of the ratios
cut off by lines through `H` meeting `ZΔ` and `EA`. -/
def c43 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    IsGreatest {r | ∃ x y, Hb.Tr E A Z H x y ∧ 0 < x ∧ y < 0 ∧ r = Hb.rat E A Z x y}
      (dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
        + √(4 * (dist (Hb.pt E Z θ) E * dist Z E))))

theorem c43_true : c43 := by
  intro E A Z H θ h hc _
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  rw [Hb.valP' hc hs]
  exact great4 hc hs

/-- apollonius-cutting-off-of-a-ratio-i-7-dior (Lib. I, Loc. 7, summary): "Let the mean proportional between ZE, EΘ
be taken and put on either side of E, as EK, EN ... EΛ : ZK is the least ratio in the second case, i.e. ΘH : ZM,
and EΞ : NZ, i.e. ΘH : ZO, the greatest in the fourth mode; and ΘH : ZM is greater than ΘH : ZO. If the ratio is
ΘH : ZM, the problem is done in three ways, the first, the third, and singly by the second, not at all by the
fourth; if less than ΘH : ZM but greater than ΘH : ZO, in two ways, the first and third ...; if greater than
ΘH : ZM, in four ways, the first, the third, and twice by the second, not by the fourth; if equal to ΘH : ZO, in
three ways, the first, the third, and singly by the fourth, not by the second; if less than ΘH : ZO, in four
ways, the first, the third, and twice by the fourth, not at all by the second." The least and greatest ratios
are given by their values (records i-7-2val, i-7-4val). Cases: 1 `ZΓ, EA`; 2 `ZE, EA`; 3 `ZE, EB`; 4 `ZΔ, EA`. -/
def c44 : Prop :=
  ∀ (E A Z H : Pt) (θ h : ℝ), Hb.CfgI E A Z H θ h → θ < 1 →
    dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E + √(4 * (dist (Hb.pt E Z θ) E * dist Z E)))
      < dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E - √(4 * (dist Z E * dist (Hb.pt E Z θ) E))) ∧
    ∀ ρ, 0 < ρ →
      (ρ = dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
          - √(4 * (dist Z E * dist (Hb.pt E Z θ) E))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
          + √(4 * (dist (Hb.pt E Z θ) E * dist Z E))) < ρ ∧
        ρ < dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
          - √(4 * (dist Z E * dist (Hb.pt E Z θ) E))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = ∅ ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
          - √(4 * (dist Z E * dist (Hb.pt E Z θ) E))) < ρ →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ).ncard = 2 ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ = ∅) ∧
      (ρ = dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
          + √(4 * (dist (Hb.pt E Z θ) E * dist Z E))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = ∅ ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ).ncard = 1) ∧
      (ρ < dist (Hb.pt E Z θ) H / (dist Z E + dist (Hb.pt E Z θ) E
          + √(4 * (dist (Hb.pt E Z θ) E * dist Z E))) →
        (Hb.SI E A Z H (fun x y => 0 < x ∧ 1 < y) ρ).ncard = 1 ∧
        Hb.SI E A Z H (fun x y => 0 < x ∧ 0 < y ∧ y < 1) ρ = ∅ ∧
        (Hb.SI E A Z H (fun x y => x < 0 ∧ 0 < y ∧ y < 1) ρ).ncard = 1 ∧
        (Hb.SI E A Z H (fun x y => 0 < x ∧ y < 0) ρ).ncard = 2)

theorem c44_true : c44 := by
  intro E A Z H θ h hc h1
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ θ = s ^ 2 :=
    ⟨√θ, Real.sqrt_pos.2 hc.2.1, (Real.sq_sqrt hc.2.1.le).symm⟩
  have hs1 : s < 1 := by nlinarith
  have hc0 := Hb.cpos hc
  have hm1 : (0:ℝ) < (1 - s) ^ 2 := pow_pos (by linarith) 2
  have hm2 : (0:ℝ) < (1 + s) ^ 2 := pow_pos (by linarith) 2
  rw [Hb.valM' hc hs, Hb.valP' hc hs]
  have hGL : h * ‖A - E‖ / ‖Z - E‖ / (1 + s) ^ 2 < h * ‖A - E‖ / ‖Z - E‖ / (1 - s) ^ 2 := by
    rw [div_lt_div_iff₀ hm2 hm1]; nlinarith [mul_pos hc0 hs]
  refine ⟨hGL, fun ρ hρ => ?_⟩
  obtain ⟨y1, e1⟩ := Hb.set_above (Q := Hb.Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) (s ^ 2)) (fun _ => rfl)
    (div_pos hρ hc0) (l := 1) (by rw [Hb.Q1_one]; norm_num)
  obtain ⟨y3, e3⟩ := Hb.set_between (Q := Hb.Q1 (ρ / (h * ‖A - E‖ / ‖Z - E‖)) (s ^ 2)) (l := 0)
    (r := s ^ 2) (fun _ => rfl) (sq_nonneg s)
    (by rw [Hb.Q1_zero, Hb.Q1_θ]; nlinarith [mul_pos (div_pos hρ hc0) (pow_pos hs 2), pow_pos hs 2])
  obtain ⟨r2e, r2n, r2t⟩ := Hb.comp2 hc hs hs1 hρ
  obtain ⟨k1, k2, k3⟩ := Hb.comp4 hc hs hρ
  have n1 := congrArg Set.ncard e1
  have n3 := congrArg Set.ncard e3
  rw [Set.ncard_singleton] at n1 n3
  rw [Hb.S7_1 hc h1, Hb.S7_3 hc h1]
  refine ⟨fun he => ?_, fun hb => ?_, fun hg => ?_, fun he => ?_, fun hl => ?_⟩
  · exact ⟨n1, by rw [r2e he, Set.ncard_singleton], n3, k2 (by rw [he]; exact hGL)⟩
  · exact ⟨n1, r2n hb.2, n3, k2 hb.1⟩
  · obtain ⟨y₁, y₂, hy1, hy2, e2⟩ := r2t hg
    exact ⟨n1, by rw [e2, Set.ncard_pair (ne_of_lt (by linarith))], n3, k2 (by linarith)⟩
  · exact ⟨n1, r2n (by rw [he]; exact hGL), n3, by rw [k1 he, Set.ncard_singleton]⟩
  · obtain ⟨y₁, y₂, hy1, hy2, e4⟩ := k3 hl
    exact ⟨n1, r2n (by linarith), n3, by rw [e4, Set.ncard_pair (ne_of_lt (by linarith))]⟩

/-! ## Book II, Locus 1 -/

/-- Book II, Locus 1: `Θ`, the meeting point of `ΓH` with `ΔE`. -/
private lemma theta_eq {M Γ Z H : Pt} {α β θ : ℝ} (hc : Hb.CfgII M Γ Z H α β)
    (hθ : H ∈ line[ℝ, Γ, Hb.pt M Z θ]) :
    H = Γ + (1 + β) • (Hb.pt M Z θ - Γ) ∧ (1 + β) * θ = -α := by
  obtain ⟨hli, hα, hβ, hH⟩ := hc
  rw [OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff] at hθ
  obtain ⟨r, hr⟩ := hθ
  have e1 : (r - 1 - β) • (Γ - M) + (-α - r * θ) • (Z - M) = 0 := by
    rw [← sub_eq_zero.2 hr, hH]; unfold Hb.pt; module
  obtain ⟨k1, k2⟩ := LinearIndependent.pair_iff.1 hli _ _ e1
  have hr' : r = 1 + β := by linarith
  subst hr'
  exact ⟨hr, by linear_combination -k2⟩

private lemma c45_step {M Γ Z H : Pt} {α β : ℝ} (hc : Hb.CfgII M Γ Z H α β) (θ : ℝ)
    (hθ : H ∈ line[ℝ, Γ, Hb.pt M Z θ]) (n t : ℝ) (hn : n ≠ 1)
    (ht : Hb.pt M Z θ + t • (Γ - M) ∈ line[ℝ, Hb.pt M Γ n, H]) :
    dist Γ (Hb.pt M Γ n) / dist (Hb.pt M Z θ) (Hb.pt M Z θ + t • (Γ - M)) =
      dist Γ H / dist H (Hb.pt M Z θ) := by
  obtain ⟨hHr, hθv⟩ := theta_eq hc hθ
  obtain ⟨hli, hα, hβ, hH⟩ := hc
  rw [OldestOpen.Euclid.BookI.Prop43to46Aux.mem_line_iff] at ht
  obtain ⟨q, hq⟩ := ht
  have e2 : (t - n + q * β + q * n) • (Γ - M) + (θ + q * α) • (Z - M) = 0 := by
    rw [← sub_eq_zero.2 hq, hH]; unfold Hb.pt; module
  obtain ⟨k1, k2⟩ := LinearIndependent.pair_iff.1 hli _ _ e2
  have hg : 0 < ‖Γ - M‖ := norm_pos_iff.2 (by simpa using hli.ne_zero 0)
  have hw : 0 < ‖Hb.pt M Z θ - Γ‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have e3 : (-1 : ℝ) • (Γ - M) + θ • (Z - M) = 0 := by rw [← h0]; unfold Hb.pt; module
    have := (LinearIndependent.pair_iff.1 hli _ _ e3).1
    norm_num at this
  have hq1 : q * (1 + β) = 1 := by
    have : α * (q * (1 + β) - 1) = 0 := by linear_combination (1 + β) * k2 - hθv
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hα.ne'
    · linarith
  have htv : t * (1 + β) = β * (n - 1) := by linear_combination (1 + β) * k1 - (β + n) * hq1
  have h1n : 0 < |1 - n| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hn))
  have hb1 : (0 : ℝ) < 1 + β := by linarith
  have htabs : |t| * (1 + β) = β * |1 - n| := by
    rw [← abs_of_pos hb1, ← abs_mul, htv, abs_mul, abs_of_pos hβ, abs_sub_comm]
  have ht0 : 0 < |t| := by
    have hne : |t| ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at htabs; have := mul_pos hβ h1n; linarith
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
  rw [Hb.d_Wp, Hb.d_ΘH, hHr, dist_eq_norm Γ, dist_eq_norm _ (Hb.pt M Z θ),
    show Γ - (Γ + (1 + β) • (Hb.pt M Z θ - Γ)) = (-(1 + β)) • (Hb.pt M Z θ - Γ) by module,
    show Γ + (1 + β) • (Hb.pt M Z θ - Γ) - Hb.pt M Z θ = β • (Hb.pt M Z θ - Γ) by module,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hb1, abs_of_pos hβ,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-(‖Γ - M‖ * ‖Hb.pt M Z θ - Γ‖)) * htabs

private lemma c49_step {M Γ Z H : Pt} {α β : ℝ} (hc : Hb.CfgII M Γ Z H α β) (θ : ℝ)
    (hθ : H ∈ line[ℝ, Γ, Hb.pt M Z θ]) (s t : ℝ) (ht : Hb.Tr M Γ Z H s t) (hs0 : 0 < s) (hs1 : s < 1) :
    Sbtw ℝ (Hb.pt M Z θ) (Hb.pt M Z t) M := by
  obtain ⟨-, hθv⟩ := theta_eq hc hθ
  obtain ⟨hli, hα, hβ, hH⟩ := hc
  have hH' : H = M + (-α) • (Z - M) + (-β) • (Γ - M) := by rw [hH]; module
  obtain ⟨-, -, he⟩ := (Hb.tr_iff hli hH' (neg_ne_zero.2 hα.ne') (neg_ne_zero.2 hβ.ne') s t).1 ht
  have hMZ : M ≠ Z := by
    intro h0; have := hli.ne_zero 1; simp [h0] at this
  have hts : t * (s + β) = -α * s := by linear_combination (-1 : ℝ) * he
  have ht0 : t < 0 := by
    by_contra hc'; push_neg at hc'
    nlinarith [mul_pos hα hs0, mul_nonneg hc' (by linarith : (0:ℝ) ≤ s + β)]
  have hθt : θ < t := by
    have h1 : 0 < s + β := by linarith
    have h2 : (0 : ℝ) < 1 + β := by linarith
    have : θ * (s + β) * (1 + β) < t * (s + β) * (1 + β) := by
      have l : θ * (s + β) * (1 + β) = -α * (s + β) := by linear_combination (s + β) * hθv
      have r : t * (s + β) * (1 + β) = -α * s * (1 + β) := by linear_combination (1 + β) * hts
      rw [l, r]; nlinarith [mul_pos (mul_pos hα hβ) (sub_pos.2 hs1)]
    have := lt_of_mul_lt_mul_right this h2.le
    exact lt_of_mul_lt_mul_right this h1.le
  have hθ0 : θ ≠ 0 := (by linarith : θ < 0).ne
  have key : Sbtw ℝ θ t 0 := by
    rw [sbtw_iff_mem_image_Ioo_and_ne]
    refine ⟨⟨(t - θ) / (0 - θ), ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩,
      ?_⟩, hθ0⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    field_simp; ring
  have e : ∀ r, Hb.pt M Z r = AffineMap.lineMap M Z r := fun r => by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Hb.pt, add_comm]
  have := (AffineMap.lineMap_injective ℝ hMZ).sbtw_map_iff.2 key
  rw [e, e]; simpa using this

/-- apollonius-cutting-off-of-a-ratio-ii-1-1 (Lib. II, Loc. 1, Cas. 1): "Let two lines given in position, AB, ΔE,
cut one another at M; on AB take the point Γ, on ΔE the point Z, and let the given point H be within the angle
ΔMB. ... Let the line HP be drawn cutting off from ΓB, ZE the ratio ΓN : ZP equal to the given ratio ... [by
Book I, Locus 4, Case 1] the line HP solves the problem, and it alone." -/
def c45 : Prop :=
  ∀ (M Γ Z H : Pt) (α β : ℝ), Hb.CfgII M Γ Z H α β →
    Hb.ConII M Γ Z H (fun s t => s < 1 ∧ 1 < t) ∧
    (∀ ρ, 0 < ρ → ∃! t, ∃ s, Hb.Tr M Γ Z H s t ∧ (s < 1 ∧ 1 < t) ∧ Hb.rat2 M Γ Z s t = ρ) ∧
    ∀ θ, H ∈ line[ℝ, Γ, Hb.pt M Z θ] → ∀ n t : ℝ, n ≠ 1 →
      Hb.pt M Z θ + t • (Γ - M) ∈ line[ℝ, Hb.pt M Γ n, H] →
      dist Γ (Hb.pt M Γ n) / dist (Hb.pt M Z θ) (Hb.pt M Z θ + t • (Γ - M)) = dist Γ H / dist H (Hb.pt M Z θ)

theorem c45_true : c45 := by
  intro M Γ Z H α β hc
  refine ⟨Hb.conII hc _, ?_, c45_step hc⟩
  intro ρ hρ
  obtain ⟨hp, hq⟩ := Hb.cfg2_pq hc
  have hα := hc.2.1
  have hβ := hc.2.2.1
  have hQ1 : ρ * ‖Z - M‖ * 1 ^ 2 + (ρ * ‖Z - M‖ * (α - 1) - ‖Γ - M‖ * (1 + β)) * 1
      + (-(ρ * ‖Z - M‖ + ‖Γ - M‖) * α) < 0 := by
    have e : ρ * ‖Z - M‖ * 1 ^ 2 + (ρ * ‖Z - M‖ * (α - 1) - ‖Γ - M‖ * (1 + β)) * 1
        + (-(ρ * ‖Z - M‖ + ‖Γ - M‖) * α) = -(‖Γ - M‖ * (1 + α + β)) := by ring
    rw [e]; exact neg_neg_of_pos (mul_pos hp (by linarith))
  obtain ⟨t₀, ht₀, hQt, hu⟩ := Hb.one_above (mul_pos hρ hq) hQ1
  have hta : 0 < t₀ + α := by linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ * (t₀ + α) = -β * t₀ := ⟨_, div_mul_cancel₀ _ hta.ne'⟩
  have hs0 : s₀ < 0 := by nlinarith [mul_pos hβ (by linarith : (0:ℝ) < t₀)]
  refine ⟨t₀, ⟨s₀, ?_, ⟨by linarith, ht₀⟩, ?_⟩, ?_⟩
  · rw [Hb.cfg2_tr hc]
    exact ⟨hs0.ne, by linarith, by linear_combination (-1 : ℝ) * hs₀⟩
  · rw [Hb.rat2_eq, abs_of_pos (by linarith : (0:ℝ) < 1 - s₀), abs_of_neg (by linarith : 1 - t₀ < 0),
      div_eq_iff (mul_pos (by linarith : (0:ℝ) < -(1 - t₀)) hq).ne']
    have key : (t₀ + α) * ((1 - s₀) * ‖Γ - M‖ - ρ * (-(1 - t₀) * ‖Z - M‖)) = 0 := by
      linear_combination (-1 : ℝ) * hQt - ‖Γ - M‖ * hs₀
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  · rintro t ⟨s, htr, ⟨hs1, ht1⟩, hr⟩
    obtain ⟨-, -, rel⟩ := (Hb.cfg2_tr hc s t).1 htr
    rw [Hb.rat2_eq, abs_of_pos (by linarith : (0:ℝ) < 1 - s), abs_of_neg (by linarith : 1 - t < 0),
      div_eq_iff (mul_pos (by linarith : (0:ℝ) < -(1 - t)) hq).ne'] at hr
    exact hu t ht1 (by linear_combination (-(t + α)) * hr + ‖Γ - M‖ * rel)

/-- apollonius-cutting-off-of-a-ratio-ii-1-2 (Lib. II, Loc. 1, Cas. 2): "Let the line HP be drawn cutting off from
ZM, ΓB the ratio ΓN : ZP equal to the given ratio ... [Book I, Locus 4, Case 2]. For the composition it is required
that the given ratio be greater than ΓM : MZ; for since ΓN is greater than ΓM and ZP less than ZM, ΓN : ZP is
greater than ΓM : MZ. ... Let the given ratio, greater than ΓM : MZ, be N : O ... the line HP satisfies the problem,
and it alone." -/
def c46 : Prop :=
  ∀ (M Γ Z H : Pt) (α β : ℝ), Hb.CfgII M Γ Z H α β →
    Hb.ConII M Γ Z H (fun s t => s < 1 ∧ 0 < t ∧ t < 1) ∧
    (∀ s t, Hb.Tr M Γ Z H s t → s < 1 → 0 < t → t < 1 → dist Γ M / dist M Z < Hb.rat2 M Γ Z s t) ∧
    ∀ ρ, dist Γ M / dist M Z < ρ →
      ∃! t, ∃ s, Hb.Tr M Γ Z H s t ∧ (s < 1 ∧ 0 < t ∧ t < 1) ∧ Hb.rat2 M Γ Z s t = ρ

theorem c46_true : c46 := by
  intro M Γ Z H α β hc
  refine ⟨Hb.conII hc _, ?_⟩
  refine ⟨fun s t ht hs ht0 ht1 => Hb.nec2 hc ht hs ht0 ht1, fun ρ hρ => ?_⟩
  obtain ⟨hp, hq⟩ := Hb.cfg2_pq hc
  have hα := hc.2.1
  have hβ := hc.2.2.1
  rw [Hb.ΓMZ, div_lt_iff₀ hq] at hρ
  have hprod : ((-(ρ * ‖Z - M‖)) * 0 ^ 2 + (ρ * ‖Z - M‖ * (1 - α) - ‖Γ - M‖ * (1 + β)) * 0
      + (ρ * ‖Z - M‖ - ‖Γ - M‖) * α) * ((-(ρ * ‖Z - M‖)) * 1 ^ 2
      + (ρ * ‖Z - M‖ * (1 - α) - ‖Γ - M‖ * (1 + β)) * 1 + (ρ * ‖Z - M‖ - ‖Γ - M‖) * α) < 0 := by
    have e1 : (-(ρ * ‖Z - M‖)) * 0 ^ 2 + (ρ * ‖Z - M‖ * (1 - α) - ‖Γ - M‖ * (1 + β)) * 0
        + (ρ * ‖Z - M‖ - ‖Γ - M‖) * α = (ρ * ‖Z - M‖ - ‖Γ - M‖) * α := by ring
    have e2 : (-(ρ * ‖Z - M‖)) * 1 ^ 2 + (ρ * ‖Z - M‖ * (1 - α) - ‖Γ - M‖ * (1 + β)) * 1
        + (ρ * ‖Z - M‖ - ‖Γ - M‖) * α = -(‖Γ - M‖ * (1 + α + β)) := by ring
    rw [e1, e2]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) hα) (neg_neg_of_pos (mul_pos hp (by linarith)))
  obtain ⟨t₀, ht₀, ht₁, hQt, hu⟩ := Hb.one_between zero_le_one hprod
  have hta : 0 < t₀ + α := by linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ * (t₀ + α) = -β * t₀ := ⟨_, div_mul_cancel₀ _ hta.ne'⟩
  have hs0 : s₀ < 0 := by nlinarith [mul_pos hβ (by linarith : (0:ℝ) < t₀)]
  refine ⟨t₀, ⟨s₀, ?_, ⟨by linarith, ht₀, ht₁⟩, ?_⟩, ?_⟩
  · rw [Hb.cfg2_tr hc]
    exact ⟨hs0.ne, ht₀.ne', by linear_combination (-1 : ℝ) * hs₀⟩
  · rw [Hb.rat2_eq, abs_of_pos (by linarith : (0:ℝ) < 1 - s₀), abs_of_pos (by linarith : (0:ℝ) < 1 - t₀),
      div_eq_iff (mul_pos (by linarith : (0:ℝ) < 1 - t₀) hq).ne']
    have key : (t₀ + α) * ((1 - s₀) * ‖Γ - M‖ - ρ * ((1 - t₀) * ‖Z - M‖)) = 0 := by
      linear_combination (-1 : ℝ) * hQt - ‖Γ - M‖ * hs₀
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  · rintro t ⟨s, htr, ⟨hs1, ht0, ht1⟩, hr⟩
    obtain ⟨-, -, rel⟩ := (Hb.cfg2_tr hc s t).1 htr
    rw [Hb.rat2_eq, abs_of_pos (by linarith : (0:ℝ) < 1 - s), abs_of_pos (by linarith : (0:ℝ) < 1 - t),
      div_eq_iff (mul_pos (by linarith : (0:ℝ) < 1 - t) hq).ne'] at hr
    exact hu t ht0 ht1 (by linear_combination (-(t + α)) * hr + ‖Γ - M‖ * rel)

/-- apollonius-cutting-off-of-a-ratio-ii-1-2d (Lib. II, Loc. 1, Cas. 2): "For the composition it is required that
the given ratio be greater than ΓM : MZ. For since ΓN is greater than ΓM, and ZP less than ZM, the ratio ΓN : ΓM is
greater than ZP : ZM; and alternately ΓN : ZP is greater than ΓM : MZ." -/
def c47 : Prop :=
  ∀ (M Γ Z H : Pt) (α β : ℝ), Hb.CfgII M Γ Z H α β →
    ∀ s t, Hb.Tr M Γ Z H s t → s < 1 → 0 < t → t < 1 → dist Γ M / dist M Z < Hb.rat2 M Γ Z s t

theorem c47_true : c47 := fun _ _ _ _ _ _ hc _ _ ht hs ht0 ht1 => Hb.nec2 hc ht hs ht0 ht1

/-- apollonius-cutting-off-of-a-ratio-ii-1-3 (Lib. II, Loc. 1, Cas. 3): "Let HP be drawn in the third mode cutting
off from ΓA, ZΔ the ratio ΓP : ZN equal to the given ratio ... [Book I, Locus 4, Case 3] ... the line HP satisfies
the problem, and it alone." The line is identified by its point `P = pt M Γ s` on `ΓA`. -/
def c48 : Prop :=
  ∀ (M Γ Z H : Pt) (α β : ℝ), Hb.CfgII M Γ Z H α β →
    Hb.ConII M Γ Z H (fun s t => 1 < s ∧ t < 1) ∧ ∀ ρ, 0 < ρ →
    ∃! s, ∃ t, Hb.Tr M Γ Z H s t ∧ (1 < s ∧ t < 1) ∧ Hb.rat2 M Γ Z s t = ρ

theorem c48_true : c48 := by
  intro M Γ Z H α β hc
  refine ⟨Hb.conII hc _, ?_⟩
  intro ρ hρ
  obtain ⟨hp, hq⟩ := Hb.cfg2_pq hc
  have hα := hc.2.1
  have hβ := hc.2.2.1
  have hQ1 : ‖Γ - M‖ * 1 ^ 2 + (‖Γ - M‖ * (β - 1) - ρ * ‖Z - M‖ * (1 + α)) * 1
      + (-(‖Γ - M‖ + ρ * ‖Z - M‖) * β) < 0 := by
    have e : ‖Γ - M‖ * 1 ^ 2 + (‖Γ - M‖ * (β - 1) - ρ * ‖Z - M‖ * (1 + α)) * 1
        + (-(‖Γ - M‖ + ρ * ‖Z - M‖) * β) = -(ρ * ‖Z - M‖ * (1 + α + β)) := by ring
    rw [e]; exact neg_neg_of_pos (mul_pos (mul_pos hρ hq) (by linarith))
  obtain ⟨s₀, hs₀1, hQs, hu⟩ := Hb.one_above hp hQ1
  have hsb : 0 < s₀ + β := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ * (s₀ + β) = -α * s₀ := ⟨_, div_mul_cancel₀ _ hsb.ne'⟩
  have ht0 : t₀ < 0 := by nlinarith [mul_pos hα (by linarith : (0:ℝ) < s₀)]
  refine ⟨s₀, ⟨t₀, ?_, ⟨hs₀1, by linarith⟩, ?_⟩, ?_⟩
  · rw [Hb.cfg2_tr hc]
    exact ⟨by linarith, ht0.ne, by linear_combination (-1 : ℝ) * ht₀⟩
  · rw [Hb.rat2_eq, abs_of_neg (by linarith : 1 - s₀ < 0), abs_of_pos (by linarith : (0:ℝ) < 1 - t₀),
      div_eq_iff (mul_pos (by linarith : (0:ℝ) < 1 - t₀) hq).ne']
    have key : (s₀ + β) * (-(1 - s₀) * ‖Γ - M‖ - ρ * ((1 - t₀) * ‖Z - M‖)) = 0 := by
      linear_combination hQs + ρ * ‖Z - M‖ * ht₀
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  · rintro s ⟨t, htr, ⟨hs1, ht1⟩, hr⟩
    obtain ⟨-, -, rel⟩ := (Hb.cfg2_tr hc s t).1 htr
    rw [Hb.rat2_eq, abs_of_neg (by linarith : 1 - s < 0), abs_of_pos (by linarith : (0:ℝ) < 1 - t),
      div_eq_iff (mul_pos (by linarith : (0:ℝ) < 1 - t) hq).ne'] at hr
    exact hu s hs1 (by linear_combination (s + β) * hr + ρ * ‖Z - M‖ * rel)

/-- apollonius-cutting-off-of-a-ratio-ii-1-4 (Lib. II, Loc. 1, Cas. 4): "Let HP be drawn in the fourth case,
cutting off from ΓM, ZΔ segments ΓP, ZN in the given ratio ... [Book I, Locus 4, Case 2]. It is necessary for the
construction that the proposed ratio be less than ΓM : MZ ... Let the given ratio N : O be less than ΓM : MZ ...
the line HP satisfies the problem." -/
def c49 : Prop :=
  ∀ (M Γ Z H : Pt) (α β : ℝ), Hb.CfgII M Γ Z H α β →
    Hb.ConII M Γ Z H (fun s t => 0 < s ∧ s < 1 ∧ t < 1) ∧
    ((∀ s t, Hb.Tr M Γ Z H s t → 0 < s → s < 1 → t < 1 → Hb.rat2 M Γ Z s t < dist Γ M / dist M Z) ∧
    ∀ ρ, 0 < ρ → ρ < dist Γ M / dist M Z →
      ∃ s t, Hb.Tr M Γ Z H s t ∧ (0 < s ∧ s < 1 ∧ t < 1) ∧ Hb.rat2 M Γ Z s t = ρ) ∧
    ∀ θ, H ∈ line[ℝ, Γ, Hb.pt M Z θ] → ∀ s t, Hb.Tr M Γ Z H s t → 0 < s → s < 1 → t < 1 →
      Sbtw ℝ (Hb.pt M Z θ) (Hb.pt M Z t) M

theorem c49_true : c49 := by
  intro M Γ Z H α β hc
  refine ⟨Hb.conII hc _, ?_, fun θ hθ s t ht hs0 hs1 _ => c49_step hc θ hθ s t ht hs0 hs1⟩
  refine ⟨fun s t ht hs0 hs1 ht1 => Hb.nec4 hc ht hs0 hs1 ht1, fun ρ hρ hρ' => ?_⟩
  obtain ⟨hp, hq⟩ := Hb.cfg2_pq hc
  have hα := hc.2.1
  have hβ := hc.2.2.1
  rw [Hb.ΓMZ, lt_div_iff₀ hq] at hρ'
  have hprod : ((-‖Γ - M‖) * 0 ^ 2 + (‖Γ - M‖ * (1 - β) - ρ * ‖Z - M‖ * (1 + α)) * 0
      + (‖Γ - M‖ - ρ * ‖Z - M‖) * β) * ((-‖Γ - M‖) * 1 ^ 2
      + (‖Γ - M‖ * (1 - β) - ρ * ‖Z - M‖ * (1 + α)) * 1 + (‖Γ - M‖ - ρ * ‖Z - M‖) * β) < 0 := by
    have e1 : (-‖Γ - M‖) * 0 ^ 2 + (‖Γ - M‖ * (1 - β) - ρ * ‖Z - M‖ * (1 + α)) * 0
        + (‖Γ - M‖ - ρ * ‖Z - M‖) * β = (‖Γ - M‖ - ρ * ‖Z - M‖) * β := by ring
    have e2 : (-‖Γ - M‖) * 1 ^ 2 + (‖Γ - M‖ * (1 - β) - ρ * ‖Z - M‖ * (1 + α)) * 1
        + (‖Γ - M‖ - ρ * ‖Z - M‖) * β = -(ρ * ‖Z - M‖ * (1 + α + β)) := by ring
    rw [e1, e2]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith) hβ) (neg_neg_of_pos (mul_pos (mul_pos hρ hq) (by linarith)))
  obtain ⟨s₀, hs₀, hs₁, hQs, -⟩ := Hb.one_between zero_le_one hprod
  have hsb : 0 < s₀ + β := by linarith
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ * (s₀ + β) = -α * s₀ := ⟨_, div_mul_cancel₀ _ hsb.ne'⟩
  have ht0 : t₀ < 0 := by nlinarith [mul_pos hα (by linarith : (0:ℝ) < s₀)]
  refine ⟨s₀, t₀, ?_, ⟨hs₀, hs₁, by linarith⟩, ?_⟩
  · rw [Hb.cfg2_tr hc]
    exact ⟨hs₀.ne', ht0.ne, by linear_combination (-1 : ℝ) * ht₀⟩
  · rw [Hb.rat2_eq, abs_of_pos (by linarith : (0:ℝ) < 1 - s₀), abs_of_pos (by linarith : (0:ℝ) < 1 - t₀),
      div_eq_iff (mul_pos (by linarith : (0:ℝ) < 1 - t₀) hq).ne']
    have key : (s₀ + β) * ((1 - s₀) * ‖Γ - M‖ - ρ * ((1 - t₀) * ‖Z - M‖)) = 0 := by
      linear_combination hQs + ρ * ‖Z - M‖ * ht₀
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith

/-- apollonius-cutting-off-of-a-ratio-ii-1-4d (Lib. II, Loc. 1, Cas. 4): "It is necessary for the construction that
the proposed ratio be less than ΓM : MZ. For since MΓ is greater than ΓP, and MZ less than ZN, MΓ : ΓP is greater
than MZ : ZN; alternately MΓ : MZ is greater than ΓP : ZN. But ΓP : ZN is the given ratio; so the ratio proposed
for construction must be less than ΓM : MZ." -/
def c50 : Prop :=
  ∀ (M Γ Z H : Pt) (α β : ℝ), Hb.CfgII M Γ Z H α β →
    ∀ s t, Hb.Tr M Γ Z H s t → 0 < s → s < 1 → t < 1 → Hb.rat2 M Γ Z s t < dist Γ M / dist M Z

theorem c50_true : c50 := fun _ _ _ _ _ _ hc _ _ ht hs0 hs1 ht1 => Hb.nec4 hc ht hs0 hs1 ht1

end OldestOpen.Listed.r4u02
